import ProximityPrize.SubmissionBinaryLower.ProbeTrim72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial B6444Field
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem large32 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree≤52)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨_,u⟩:=axes72 f hd 32 52 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree≤(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 52 (256*S.e.natDegree) (256*r):=
   changed72 (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 64 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g':¬4∣r
 ·exact rect72 u v 40 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g'':¬8∣r
 ·exact rect72 u v 43 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 64 3 2047 241 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem large16 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+16) (cc:p.natDegree≤36)
 (tail:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+12<(p+C a*(Polynomial.X^16*S.e)).natDegree):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨_,u⟩:=axes72 f hd 16 36 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree≤(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 36 (512*S.e.natDegree) (512*r):=
   changed72 (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 47 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 64 3 1023 235 _ 2 7 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem base16 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (s:ℕ)
 (pd:p.natDegree=S.e.natDegree+s) (case:s=16∨s=48) (cc:p.natDegree≤39):
 Cut S ((61439+S.U.natDegree)/15):=by
 obtain ⟨u,v⟩:=axes72 f hd s 39 pd (by omega) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact rect72 u v 7 1 4095 15 _ 1 (s/16) rfl (by omega) (by use s/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem base48 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (s:ℕ)
 (pd:p.natDegree=S.e.natDegree+s) (case:s=16∨s=48) (cc:p.natDegree≤52):
 Cut S ((53247+S.U.natDegree)/13):=by
 obtain ⟨u,v⟩:=axes72 f hd s 52 pd (by omega) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact rect72 u v 6 1 4095 13 _ 1 (s/16) rfl (by omega) (by use s/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
