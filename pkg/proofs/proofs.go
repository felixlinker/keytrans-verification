package proofs

import (
	"crypto/sha256"
	"errors"

	"github.com/felixlinker/keytrans-verification/pkg/utils"
)

type NodeValue = []byte

/*@
pred NodeValuesInv(vs []NodeValue) {
	forall i int :: {vs[i]} 0 <= i && i < len(vs) ==> acc(&vs[i]) && acc(utils.BytesMem(vs[i]))
}
@*/

type BinaryLadderStep struct {
	Proof []byte // opaque proof[VRF.Np] — variable length per VRF scheme

	// "The commitment field is omitted only for versions of the label that
	// don't exist and for the target version of the label, as the commitment to
	// the target version is computed from opening and value."  (§13.1)
	Commitment []byte // optional<HashValue>
}

/*@
pred (s *BinaryLadderStep) Inv() {
	acc(s) && acc(utils.BytesMem(s.Proof)) && (s.Commitment != nil ==> acc(utils.BytesMem(s.Commitment)))
}

pred BinaryLadderStepsInv(steps []*BinaryLadderStep) {
	forall i int :: {&steps[i]} 0 <= i && i < len(steps) ==> acc(&steps[i]) && acc(steps[i].Inv())
}
@*/

type InclusionProof struct {
	Elements []NodeValue // HashValue elements — log-tree inclusion/consistency batch proof
}

/*@
pred (i *InclusionProof) Inv() {
	acc(i) && acc(NodeValuesInv(i.Elements))
}
@*/

// Values for PrefixSearchResult.Result_type
type PrefixSearchResultType byte

const (
	Reserved           PrefixSearchResultType = 0
	Inclusion          PrefixSearchResultType = 1
	NonInclusionLeaf   PrefixSearchResultType = 2
	NonInclusionParent PrefixSearchResultType = 3
)

// A leaf in a prefix tree
type PrefixLeaf struct {
	// Vrf_output for the search key and version pair stored at this leaf.
	Vrf_output []byte
	// Commitment to the public key of the search key and version pair.
	Commitment []byte
}

/*@
pred (l *PrefixLeaf) Inv() {
	acc(l) &&
	// VRF outputs are truncated to the cipher suite's hash length:
	utils.BytesMem(l.Vrf_output) && len(l.Vrf_output) == sha256.Size &&
	utils.BytesMem(l.Commitment)
}
@*/

type PrefixSearchResult struct {
	ResultType PrefixSearchResultType
	Leaf       *PrefixLeaf
	Depth      uint8
}

/*@
pred (p *PrefixSearchResult) Inv() {
	acc(p) && (p.Leaf != nil ==> acc(p.Leaf.Inv()))
}

pred PrefixSearchResultsInv(rs []*PrefixSearchResult) {
	forall i int :: {rs[i]} 0 <= i && i < len(rs) ==> acc(&rs[i]) && acc(rs[i].Inv())
}
@*/

type PrefixProof struct {
	Results  []*PrefixSearchResult
	Elements []NodeValue
}

/*@
pred (p *PrefixProof) Inv() {
	acc(p) && PrefixSearchResultsInv(p.Results) && NodeValuesInv(p.Elements)
}

pred PrefixProofsInv(ps []*PrefixProof) {
	forall i int :: {ps[i]} 0 <= i && i < len(ps) ==> acc(&ps[i]) && acc(ps[i].Inv())
}
@*/

// @ requires  noPerm < p
// @ preserves PrefixProofsInv(prfs)
// @ preserves acc(ls.Inv(), p)
func PullLeaves(prfs []*PrefixProof, ls *Lookups /*@, ghost p perm @*/) (err error) {
	// The ladder is positional: entry i proves the version at ladder index i,
	// so each step's search key is the VRF of its own version.
	// @ unfold acc(ls.Inv(), p)
	// @ assume 0 <= ls.Version
	steps /*@, idx @*/ := FullBinaryLadderSteps(ls.Version /*@, ls.Version @*/)
	// @ fold acc(ls.Inv(), p)

	// @ unfold BinaryLadderInv(steps)
	// @ invariant PrefixProofsInv(prfs)
	// @ invariant acc(steps, 1/2)
	// @ invariant acc(ls.Inv(), p)
	// @ invariant 0 <= i && i <= len(prfs)
	for i := 0; i < len(prfs) && err == nil; i++ {
		// @ unfold PrefixProofsInv(prfs)
		err = pullLeaves(prfs[i], ls, steps /*@, p/4 @*/)
		// @ fold PrefixProofsInv(prfs)
	}
	return
}

// @ requires  noPerm < p
// @ preserves prf.Inv()
// @ preserves acc(ls.Inv(), p)
// @ preserves acc(steps, 1/4)
func pullLeaves(prf *PrefixProof, ls *Lookups, steps []uint64 /*@, ghost p perm @*/) (err error) {
	// @ unfold prf.Inv()
	if len(steps) < len(prf.Results) {
		err = errors.New("too few binary ladder steps")
	} else {
		// @ invariant acc(prf) && PrefixSearchResultsInv(prf.Results) && NodeValuesInv(prf.Elements)
		// @ invariant acc(ls.Inv(), p)
		// @ invariant 0 <= i && i <= len(prf.Results) && i <= len(steps)
		// @ invariant acc(steps, 1/4)
		for i := 0; i < len(prf.Results) && i < len(steps) && err == nil; i++ {
			// @ unfold PrefixSearchResultsInv(prf.Results)
			// @ unfold prf.Results[i].Inv()
			if prf.Results[i].ResultType == Inclusion {
				// @ unfold acc(ls.Inv(), p)
				vrfOutput, vrfOk := utils.MapGet(ls.VrfOutputs, steps[i] /*@, p @*/)
				commitment, commitmentOk := utils.MapGet(ls.Commitments, steps[i] /*@, p @*/)
				// @ fold acc(ls.Inv(), p)
				if !vrfOk || !commitmentOk {
					err = errors.New("binary ladder misses commitment")
				} else if len(vrfOutput) != sha256.Size {
					// TODO: record length in MapSet() so that it can be guaranteed by MapGet() under SliceMapInv()
					err = errors.New("VRF did not verify")
				} else {
					// Copy commitment
					leaf /*@@@*/ := PrefixLeaf{
						Vrf_output: vrfOutput,
						Commitment: commitment,
					}
					prf.Results[i].Leaf = &leaf
					// @ fold prf.Results[i].Leaf.Inv()
				}
			}
			// @ fold prf.Results[i].Inv()
			// @ fold PrefixSearchResultsInv(prf.Results)
		}
	}
	// @ fold prf.Inv()
	return
}

type CombinedTreeProof struct {
	Timestamps    []uint64
	Prefix_proofs []*PrefixProof
	Prefix_roots  []NodeValue
	Inclusion     *InclusionProof
}

/*@
pred (c *CombinedTreeProof) Inv() {
	acc(c) && acc(c.Timestamps) && PrefixProofsInv(c.Prefix_proofs) &&
	NodeValuesInv(c.Prefix_roots) && acc(c.Inclusion.Inv())
}
@*/
