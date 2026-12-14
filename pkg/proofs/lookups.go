package proofs

import (
	"errors"

	"github.com/felixlinker/keytrans-verification/pkg/crypto"
	"github.com/felixlinker/keytrans-verification/pkg/utils"
)

type Lookups struct {
	Label       []byte
	Version     uint64
	VrfOutputs  map[uint64][]byte
	Commitments map[uint64][]byte
}

/*@
pred (ls *Lookups) Inv() {
	acc(ls) && acc(utils.BytesMem(ls.Label)) && acc(utils.SliceMapInv(ls.VrfOutputs)) && acc(utils.SliceMapInv(ls.Commitments))
}
@*/

// @ requires noPerm < p
// @ requires 0 <= version
// @ preserves acc(utils.BytesMem(label), p) && acc(utils.BytesMem(pk), p) && acc(BinaryLadderStepsInv(fullLadder), p)
// @ preserves acc(utils.BytesMem(targetCommitment), p)
// @ ensures err == nil ==> acc(ls.Inv())
func MkLookups(label []byte, version uint64, pk []byte, fullLadder []*BinaryLadderStep, targetCommitment []byte /*@, ghost p perm @*/) (ls *Lookups, err error) {
	ls = nil
	err = nil
	steps /*@, idx @*/ := FullBinaryLadderSteps(version /*@, version @*/)
	if len(steps) != len(fullLadder) {
		err = errors.New("wrong number of binary ladder steps")
	} else {
		vrfOutputs := make(map[uint64][]byte, len(steps))
		commitments := make(map[uint64][]byte, len(steps)/2)
		// @ fold acc(utils.SliceMapInv(vrfOutputs))
		// @ fold acc(utils.SliceMapInv(commitments))
		// @ unfold acc(BinaryLadderInv(steps))

		// @ invariant 0 <= i && i <= len(fullLadder)
		// @ invariant acc(utils.BytesMem(label), p) && acc(utils.BytesMem(pk), p) && acc(steps) && acc(utils.SliceMapInv(vrfOutputs)) && acc(utils.SliceMapInv(commitments))
		// @ invariant len(steps) == len(fullLadder)
		// @ invariant acc(BinaryLadderStepsInv(fullLadder), p)
		// @ invariant acc(utils.BytesMem(targetCommitment), p)
		for i := 0; i < len(fullLadder) && err == nil; i++ {
			// @ unfold acc(BinaryLadderStepsInv(fullLadder), p)
			// @ unfold acc(fullLadder[i].Inv(), p)
			ladderVersion := steps[i]
			leafData := fullLadder[i]

			if searchKey, ok := crypto.VRF_verify(pk, label, ladderVersion, leafData.Proof /*@, p @*/); !ok {
				err = errors.New("VRF verification failed")
			} else {
				utils.MapSet(ladderVersion, utils.Copy(searchKey /*@, perm(1/2) @*/), vrfOutputs)

				c := leafData.Commitment
				if ladderVersion == version {
					// "Verify that [...] no commitment value is provided for the
					// target version."  (§13.1)
					if c != nil {
						err = errors.New("received non-empty commitment for the target version")
					}
					c = targetCommitment
				} else if ladderVersion < version && c == nil {
					err = errors.New("missing commitment")
				}
				if err == nil && ladderVersion <= version {
					utils.MapSet(ladderVersion, utils.Copy(c /*@, p @*/), commitments)
				}
			}
			// @ fold acc(fullLadder[i].Inv(), p)
			// @ fold acc(BinaryLadderStepsInv(fullLadder), p)
		}

		ls = &Lookups{
			Label:       utils.Copy(label /*@, p/2 @*/),
			Version:     version,
			VrfOutputs:  vrfOutputs,
			Commitments: commitments,
		}
		// @ fold acc(ls.Inv())
	}
	return
}

