package search

import (
	"bytes"
	"errors"

	"github.com/felixlinker/keytrans-verification/pkg/proofs"
	"github.com/felixlinker/keytrans-verification/pkg/trees/prefix"
	"github.com/felixlinker/keytrans-verification/pkg/utils"
)

// ##(--hyperMode extended)

// Check that the prefix tree has a greatest version for the respective label
// that is consistent with the claimed greatest version. This is the case
// whenever err == nil. Furthermore, if r != nil, the greatest version of the
// key is committed to by the respectively returned value.
// @ requires  noPerm < p
// @ preserves acc(ls.Inv(), p)
// @ preserves acc(t.Inv(), p)
// @ ensures   err == nil && r != nil ==> utils.BytesMem(r)
func CheckPrefixTree(ls *proofs.Lookups, t *prefix.Tree /*@, ghost p perm @*/) (r []byte, err error) {
	// @ unfold acc(ls.Inv(), p)
	// @ assume 0 <= ls.Version
	steps /*@, idx @*/ := proofs.FullBinaryLadderSteps(ls.Version /*@, ls.Version @*/)
	// @ fold acc(ls.Inv(), p)
	// @ unfold acc(proofs.BinaryLadderInv(steps))

	done := false
	// @ invariant 0 <= i && i <= len(steps)
	// @ invariant acc(steps) && acc(ls.Inv(), p) && acc(t.Inv(), p)
	// @ invariant r != nil ==> utils.BytesMem(r)
	for i := 0; i < len(steps) && err == nil && !done; i++ {
		lookup := steps[i]
		// @ unfold acc(ls.Inv(), p)
		if searchKey, ok := utils.MapGet(ls.VrfOutputs, lookup /*@, p @*/); !ok {
			err = errors.New("vrfOutputs incomplete")
		} else {
			if c, ok := t.Search(searchKey /*@, p @*/); !ok {
				err = errors.New("failed expected prefix tree lookup")
			} else {
				if lookup <= ls.Version {
					if c == nil {
						r = nil
						done = true
						// r == nil && err == nil means that the prefix tree has a greatest
						// version smaller than the expected one, which can be consistent with
						// a greatest version lookup.
					} else if cExpected, ok := utils.MapGet(ls.Commitments, lookup /*@, p @*/); !ok {
						err = errors.New("commitments incomplete")
					} else {
						// @ unfold acc(utils.BytesMem(cExpected), p)
						// @ unfold acc(utils.BytesMem(c), perm(1/2))
						equal := bytes.Equal(cExpected, c /*@, p, perm(1/2) @*/)
						// @ fold acc(utils.BytesMem(c), perm(1/2))
						// @ fold acc(utils.BytesMem(cExpected), p)
						if !equal {
							err = errors.New("failed expected prefix tree lookup")
						} else if lookup == ls.Version {
							r = c
						}
					}
				} else if c != nil {
					err = errors.New("inclusion but expected non-inclusion")
				}
			}
		}
		// @ fold acc(ls.Inv(), p)
	}
	return
}
