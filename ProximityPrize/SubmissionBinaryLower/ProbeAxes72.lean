import ProximityPrize.SubmissionBinaryLower.ProbeBasis72
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial B6444Field
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem rect72 {a b c d A B C D T U:ℕ} (u:Axis S a b c d T) (v:Axis S A B C D U)
 (m n k r M j q:ℕ) (t:T=2^j*(k+1)) (t':U=q*(k+1)) (odd:Odd q) (small:n<2^j)
 (rp:0<r) (rl:r≤S.ℓ) (high:m*(d+T)+n*(D+U)+k<(M+1)*r)
 (count:(m*c+n*C+k+1)*r<(m+1)*(n+1)*(k+1)):Cut S M:=by
 apply grid u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
 rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
 simp only [t,t',mul_zero,add_zero,←mul_assoc,←add_mul] at eq
 have ex:=congrArg (fun b:ℕ=>b%(k+1)) eq
 rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
 rw[ex] at eq
 replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
 have code:l.val*q ≡ l'.val*q [MOD 2^j]:=by
  have e:=congrArg (fun b:ℕ=>b%(2^j)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
  exact e
 have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
   ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
 rw[ll] at eq
 have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2^j) (Nat.add_right_cancel eq)
 ext <;> dsimp only <;> omega
theorem axes72 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (s c:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s) (cc:p.natDegree≤c):
 Axis S 1 0 c 0 8192 ∧ Axis S 0 256 0 (256*S.e.natDegree) (256*s):=by
 obtain ⟨a,b⟩:=f.hiAxis61 hd (by decide) c (by omega)
 have hn:h≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact ⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,hn,hd,b⟩⟩,
    (f.axes rfl (T:=256*s) (c:=S.e.natDegree+c) (by omega) (by omega)).2⟩
theorem normal72 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (s:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s)
 (lower:27≤p.natDegree) (ne:¬16∣s) (cc:p.natDegree≤52):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨u,v⟩:=axes72 f hd s 52 pd sp cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 by_cases g:¬2∣s
 ·exact rect72 u v 12 31 255 121 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g':¬4∣s
 ·exact rect72 u v 14 15 511 99 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g'':¬8∣s
 ·exact rect72 u v 16 7 1023 75 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact rect72 u v 13 3 2047 42 _ 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
