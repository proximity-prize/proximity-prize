import ProximityPrize.SubmissionBinaryLower.ProbeBasis72
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial Fq
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{h l p:F[X]}
lemma ad1{a b c d A B C D T U:ℕ}(u:abG S a b c d T)(v:abG S A B C D U)
 (m n k r M j q:ℕ)(t:T=2^j*(k+1))(G:U=q*(k+1))(o:Odd q)(p:n<2^j)
 (E:0<r)(z:r<=S.ℓ)(h:m*(d+T)+n*(D+U)+k<(M+1)*r)
 (f:(m*c+n*C+k+1)*r<(m+1)*(n+1)*(k+1)):Pb S M:=by
 apply FU u v (flat S) m n 0 k r M E z _ (by simpa using h) (by simpa using f)
 rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
 simp only[t,G,mul_zero,add_zero,<-mul_assoc,<-add_mul] at eq
 have s:=congrArg (fun b:ℕ=>b%(k+1)) eq
 rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at s
 rw[s] at eq
 replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
 have g:l.val*q ≡ l'.val*q [MOD 2^j]:=by
  have e:=congrArg (fun b:ℕ=>b%(2^j)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
  exact e
 have y:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
   ((Nat.coprime_two_left.mpr o).pow_left j) g) (by omega) (by omega)
 rw[y] at eq
 have H:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2^j) (Nat.add_right_cancel eq)
 ext<;>dsimp only<;>omega
lemma aDU(f:Frame S 256 8192 h l p)(d:h.natDegree=8192)
 (s c:ℕ)(m:p.natDegree=S.e.natDegree+s)(sp:0<s)(k:p.natDegree<=c):
 abG S 1 0 c 0 8192/\abG S 0 256 0 (256*S.e.natDegree) (256*s):=by
 obtain⟨a,b⟩:=f.u4e d (by decide) c (by omega)
 have g:h≠0:=fun j=>by rw[j,natDegree_zero] at d;omega
 have n:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,g,d,b⟩⟩,
  (f.ae1 rfl (T:=256*s) (c:=S.e.natDegree+c) (by omega) (by omega)).2⟩
lemma hDa(f:Frame S 256 8192 h l p)(d:h.natDegree=8192)
 (s:ℕ)(j:p.natDegree=S.e.natDegree+s)(sp:0<s)
 (a:27<=p.natDegree)(m:¬16∣s)(b:p.natDegree<=52):
 Pb S ((20480+3*S.U.natDegree)/11):=by
 obtain⟨u,v⟩:=aDU f d s 52 j sp b
 have n:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 by_cases g:¬2∣s
 ·exact ad1 u v 12 31 255 121 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases k:¬4∣s
 ·exact ad1 u v 14 15 511 99 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases c:¬8∣s
 ·exact ad1 u v 16 7 1023 75 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact ad1 u v 13 3 2047 42 _ 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
