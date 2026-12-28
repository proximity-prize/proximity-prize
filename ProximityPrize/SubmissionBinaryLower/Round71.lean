import ProximityPrize.SubmissionBinaryLower.SingleRatio72
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative


variable {Y₀ M f W : FractionRing (Polynomial F)} {l : ℕ}
def usl (big:Bool) (m q:ℤ) : Prop :=
 if big then m%2=0 ∨ (m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4) ≤ q

private lemma uDIS {m a b:ℤ} (sm:l<3)
 (low:m-m%2≤(2:ℤ)^l*a) (hi:a-a%2≤b) :
 max (m-m%8) (m+2-(m+2)%8-4) ≤ (2:ℤ)^l*b := by
 rw[max_le_iff]
 interval_cases l <;> norm_num at * <;> omega

private lemma uBFC (mn:M≠0) (sm:l<4)
 (de:∂ M=W^(2^l)) (dw:∂ W≠0) (x:F) :
 usl (decide (l=3)) (ord x M) ((2:ℤ)^l * ord x (∂ W)) := by
 have wn:=nz dw
 have dm:∂ M≠0:=by rw[de];exact pow_ne_zero _ wn
 unfold usl
 split
 ·rename_i h
  have eq:l=3:=of_decide_eq_true h
  by_cases ht:ord x M%2=0
  ·exact Or.inl ht
  have a:=(uq2 x mn (by omega)).2
  rw[de,ord_pow x wn,eq] at a
  norm_num at a
  omega
 ·rename_i h
  have hl:l≠3:=by intro eq;exact h (decide_eq_true eq)
  have a:=ugV x mn dm
  rw[de,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at a
  exact uDIS (by omega : l<3) a (ugV x wn dw)

def uAn4 (Y₀ f:E) : Prop :=
 ∃ (big:Bool) (zh:E), spatialDegree zh≤0 ∧
  (∀ x:F, usl big (ord x (Y₀*f)) (ord x zh+ord x (Y₀*f))) ∧
  (∀ x:F, Near Y₀ f x → usl big (ord x Y₀+ord x (f+1)) (ord x zh+ord x Y₀)) ∧
  (big=true → uAQw Y₀ f ∨ Hard72 Y₀ f)

private lemma uju (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (de:∂ (Y₀*f)=W^(2^l)) (dw:∂ W≠0)
 (pick:l=3 → uAQw Y₀ f ∨ Hard72 Y₀ f) : uAn4 Y₀ f := by
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have dwn:=pow_ne_zero (2^l) dw
 refine ⟨decide (l=3),(∂ W)^(2^l)/(Y₀*f),?_,?_,?_,fun q=>pick (of_decide_eq_true q)⟩
 ·have a:=ujh (Y₀*f) dm
  have b:=ujh W dw
  rw[de,udA wn] at a
  rw[ufz dwn mn,udA dw]
  exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega : spatialDegree (∂ W)≤spatialDegree W) (by positivity)) (by omega))
 ·intro x
  rw[ord_div x dwn mn,sub_add_cancel,ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
  exact uBFC mn sm de dw x
 rintro x ⟨_,_,_,hu,_⟩
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de':∂ (Y₀*(f+1))=(W+V)^(2^l):=by
  rw[cancel_pow,←hv,←de,mul_add,mul_one,ufR]
 have dz:∂ (W+V)=∂ W:=ds_shift dv
 have dn:∂ (W+V)≠0:=by rw[dz];exact dw
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have low:=uBFC (mul_ne_zero s.nz (nz fn)) sm de' dn x
 rw[ord_mul x s.nz (nz fn),dz] at low
 rw[ord_div x dwn mn,ord_mul x s.nz (nz df),hu,_root_.add_zero,sub_add_cancel,
    ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
 exact low

def SecondSplit76 (Y₀ f T:E) : Prop :=
 ((∀x:F, -4≤ord x T) ∧ spatialDegree T≤ -2) ∨
 ((∀x:F, ord x (Y₀*f)%8≤1) ∧ spatialDegree T≤ -8)

private theorem secondSplit76 (s:Split Y₀) (mn:Y₀*f≠0) (dm:∂ (Y₀*f)≠0)
    (R:E) (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ))
    (sm:l<4) (de:∂ (Y₀*f)=W^(2^l)) (dw:∂ W≠0) :
    SecondSplit76 Y₀ f ((∂ W/W)^(2^l)):=by
 have wn:=nz dw
 have ln:=div_ne_zero dw wn
 have bound:=utG wn dw
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply dw
  rw[←de]
  exact uzS (rationalOdd (Y₀*f))
 have degree : spatialDegree ((∂ W/W)^(2^l))≤ -((2:ℤ)^l):=by
  rw[udA ln,Nat.cast_pow,Nat.cast_ofNat]
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left bound (show 0≤(2:ℤ)^l by positivity)
 by_cases large:l=3
 ·subst l
  right
  constructor
  ·intro x
   have b:=uAk3 mn dm x
   have d:=uDPn s _ R eq (div_ne_zero mn dm) x
   rw[ord_div x mn dm,de,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at b d
   norm_num at b d
   by_cases neg:ord x (Y₀*f)-8*ord x W<0
   ·obtain ⟨k,hk⟩:=d (by omega)
    omega
   omega
  ·norm_num at degree ⊢
   exact degree
 left
 have small:l=1 ∨ l=2:=by omega
 constructor
 ·intro x
  have lower:=ugV x wn dw
  rw[ord_pow x ln,ord_div x dw wn,Nat.cast_pow,Nat.cast_ofNat]
  rcases small with h|h <;> rw[h] <;> norm_num <;> omega
 ·rcases small with h|h <;> subst l <;> norm_num at degree ⊢ <;> omega

theorem uDij76 (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E, spatialDegree T≤0 ∧
   ((First Y₀ f T ∧ uAn4 Y₀ f) ∨ (Second Y₀ f T ∧ SecondSplit76 Y₀ f T)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>uA8P s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨⟨pay,?_⟩,secondSplit76 s mn dm R dr sm de dw⟩⟩
  ·rw[udA wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨uA8Q s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,uBDf s mn dm hs eq du,Or.inl ⟨⟨uAkz s mn dm hs eq du,?_⟩,uju s df sm de dw (by intro il;subst l;exact fork72 s df de dw hs eq du)⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
theorem uDij (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E, spatialDegree T≤0 ∧ ((First Y₀ f T ∧ uAn4 Y₀ f) ∨ Second Y₀ f T) := by
 rcases uDij76 s df tw with power | ⟨T,deg,first|⟨second,_⟩⟩
 ·exact .inl power
 ·exact .inr ⟨T,deg,.inl first⟩
 ·exact .inr ⟨T,deg,.inr second⟩

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
