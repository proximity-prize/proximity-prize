import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Hv
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma lpB(n:ℕ)(h:4∣n):2∣n.choose 2:=by
 obtain⟨u,rfl⟩:=h
 rw[Nat.choose_two_right]
 have e:(4*u)*(4*u-1)=2*(2*(u*(4*u-1))):=by ring
 rw[e,Nat.mul_div_cancel_left _ (by decide)]
 exact dvd_mul_right _ _
lemma ue4:
  jF.derivative=C (jF.coeff 1)/\jF.coeff 1≠0 /\
   hasseDeriv 2 jF=C (jF.coeff 2):=by
 obtain⟨bbd,hnz⟩:=uzT 21 le_rfl
 rw[upX] at bbd hnz
 refine⟨?_,hnz,?_⟩
 ·apply Polynomial.ext
  intro i
  by_cases zero:i=0
  ·subst i
   simp[coeff_derivative]
  have a:jF.coeff (i+1)*((i:K)+1)=0:=by
   by_cases h:jF.coeff (i+1)=0
   ·simp[h]
   obtain⟨d,e⟩:=bbd (i+1) h
   have c:1<=d:=by
    by_contra! q
    have f:d=0:=by omega
    simp[f] at e
    omega
   have b:2∣i+1:=by
    rw[e]
    simpa only[pow_one] using (pow_dvd_pow (2:ℕ) c)
   have x:((i+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr b
   simpa only[Nat.cast_add,Nat.cast_one,mul_zero] using congrArg (jF.coeff (i+1) * ·) x
  simpa [coeff_derivative,coeff_C,zero] using a
 ·apply Polynomial.ext
  intro i
  by_cases zero:i=0
  ·subst i
   simp[hasseDeriv_coeff]
  have a:((Nat.choose (i+2) 2:ℕ):K)*jF.coeff (i+2)=0:=by
   by_cases h:jF.coeff (i+2)=0
   ·simp[h]
   obtain⟨d,e⟩:=bbd (i+2) h
   have c:2<=d:=by
    by_contra! q
    interval_cases d<;>norm_num at e<;>omega
   have b:4∣i+2:=by
    rw[e]
    exact pow_dvd_pow (2:ℕ) c
   rw[(CharP.cast_eq_zero_iff K 2 _).mpr (lpB _ b),zero_mul]
  simpa [hasseDeriv_coeff,coeff_C,zero] using a
lemma u7l:
  ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 jF=κ*jF.derivative:=by
 obtain⟨d,nd,h⟩:=ue4
 refine⟨C (jF.coeff 2/jF.coeff 1),(natDegree_C _).le,?_⟩
 rw[d,h,<-C_mul,div_mul_cancel₀ _ nd]
lemma UZ:jF.natDegree=2097152:=by
 unfold jF
 rw[natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero (BinaryIRSProfile.domain i))]
 simp[BinaryIRSProfile.card_index]
lemma ujw(i:I):jF.eval (BinaryIRSProfile.domain i)=0:=by
 unfold jF
 simp only[eval_prod,eval_sub,eval_X,eval_C]
 exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
