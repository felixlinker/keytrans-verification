package crypto

import (
	"bytes"
	"crypto/hmac"
	"crypto/sha256"

	"github.com/felixlinker/keytrans-verification/pkg/utils"
)

type UpdateValue struct {
	Value []byte
}

/*@
pred (u *UpdateValue) Inv() {
	acc(u) && acc(u.Value)
}
@*/

// @ requires  noPerm < p
// @ preserves acc(v.Inv(), p)
func (v *UpdateValue) Marshal( /*@ ghost p perm @*/ ) (r []byte) {
	// @ unfold acc(v.Inv(), p)
	buf := bytes.NewBuffer(nil)
	buf.Write(utils.Uint32(uint32(len(v.Value))))
	buf.Write(v.Value)
	// @ fold acc(v.Inv(), p)
	return buf.Bytes()
}

// @ requires acc(v)
// @ ensures  err == nil ==> v.Inv()
func (v *UpdateValue) Unmarshal(buf *bytes.Buffer) (err error) {
	if p, e := utils.ReadBytes(buf, 32/8); e != nil {
		err = e
	} else {
		v.Value = p
		// @ fold v.Inv()
	}
	return
}

type CommitmentValue struct {
	Opening []byte
	Label   []byte
	Version uint64
	Update  *UpdateValue
}

/*@
pred (cv *CommitmentValue) Inv() {
	acc(cv) &&
	utils.BytesMem(cv.Opening) &&
	utils.BytesMem(cv.Label) &&
	cv.Update.Inv()
}
@*/

// @ preserves noPerm < p && acc(cv.Inv(), p)
// @ ensures   acc(r)
func (cv *CommitmentValue) Marshal( /*@ ghost p perm @*/ ) (r []byte) {
	buf := bytes.NewBuffer(nil)
	// @ unfold acc(cv.Inv(), p)
	buf.Write(cv.Opening)
	buf.WriteByte(utils.Uint8(len(cv.Label)))
	buf.Write(cv.Label)
	// NB. We represent `version` internally as a uint64; see
	// client.SearchResponse.
	buf.Write(utils.Uint32(uint32(cv.Version)))
	buf.Write(cv.Update.Marshal( /*@ p @*/ ))
	// @ fold acc(cv.Inv(), p)
	return buf.Bytes()
}

// "Commitments are computed with HMAC [RFC2104] using the hash function
// specified by the cipher suite."  (§11.6)
// @ preserves noPerm < p && acc(cv.Inv(), p)
// @ ensures ok ==> utils.BytesMem(r)
func ComputeCommitment(cv *CommitmentValue /*@, ghost p perm @*/) (r []byte, ok bool) {
	// See https://www.ietf.org/archive/id/draft-ietf-keytrans-protocol-04.html#section-15.1-8.3.1
	kc := []byte{0xd8, 0x21, 0xf8, 0x79, 0x0d, 0x97, 0x70, 0x97, 0x96, 0xb4, 0xd7, 0x90, 0x33, 0x57, 0xc3, 0xf5}

	// CommitmentValue has label<0..2^8-1> and a uint32 version; fail closed
	// rather than let Marshal() wrap.
	// @ unfold acc(cv.Inv(), p)
	labelLen := len(cv.Label)
	version := cv.Version
	// @ fold acc(cv.Inv(), p)
	if labelLen > MaxLabelLen || version > MaxUint32 {
		return nil, false
	}

	mac := hmac.New(sha256.New, kc /*@, perm(1/2) @*/)
	mac.Write(cv.Marshal( /*@ p @*/ ) /*@, p @*/)

	// Convert from hash.Hash to bytes.
	r = mac.Sum(nil /*@, noPerm @*/)
	if r == nil {
		return nil, false
	}

	// @ fold utils.BytesMem(r)
	return r, true
}

// Given a commitment and a CommitmentValue, compute the expected commitment for
// the CommitmentValue and check that it matches the given commitment.
// @ preserves noPerm < p && acc(utils.BytesMem(commitment), p) && acc(cv.Inv(), p)
func VerifyCommitmentValue(commitment []byte, cv *CommitmentValue /*@, ghost p perm @*/) bool {
	expected, ok := ComputeCommitment(cv /*@, p @*/)
	if !ok {
		return false
	}

	// @ unfold acc(utils.BytesMem(commitment), p)
	// @ unfold utils.BytesMem(expected)
	r := hmac.Equal(commitment, expected /*@, p @*/)
	// @ fold utils.BytesMem(expected)
	// @ fold acc(utils.BytesMem(commitment), p)
	return r
}

// @ requires  noPerm < p
// @ preserves acc(utils.BytesMem(prefix_tree), p)
// @ ensures   utils.BytesMem(r)
func LogEntryHash(timestamp uint64, prefix_tree []byte /*@, ghost p perm @*/) (r []byte) {
	// @ unfold acc(utils.BytesMem(prefix_tree), p)
	input := append( /*@ p, @*/ utils.Uint64(timestamp), prefix_tree...)
	// @ fold acc(utils.BytesMem(prefix_tree), p)
	// @ fold utils.BytesMem(input)
	return Sum(input /*@, p @*/)
}
