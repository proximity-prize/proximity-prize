import ProximityPrize.SubmissionBinaryLower.SingleRatio72
import ProximityPrize.SubmissionBinaryLower.TZ5Locator67
set_option Elab.async false
set_option linter.all false

section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial B6407NativePlace
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative


variable {Y₀ M f W : FractionRing (Polynomial F)} {l : ℕ}
def Round71 (big:Bool) (m q:ℤ) : Prop :=
 if big then m%2=0 ∨ (m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4) ≤ q

private lemma round_small71 {m a b:ℤ} (sm:l<3)
 (low:m-m%2≤(2:ℤ)^l*a) (hi:a-a%2≤b) :
 max (m-m%8) (m+2-(m+2)%8-4) ≤ (2:ℤ)^l*b := by
 rw[max_le_iff]
 interval_cases l <;> norm_num at * <;> omega

private lemma round_rule71 (mn:M≠0) (sm:l<4)
 (de:∂ M=W^(2^l)) (dw:∂ W≠0) (x:F) :
 Round71 (decide (l=3)) (ord x M) ((2:ℤ)^l * ord x (∂ W)) := by
 have wn:=nz dw
 have dm:∂ M≠0:=by rw[de];exact pow_ne_zero _ wn
 unfold Round71
 split
 ·rename_i h
  have eq:l=3:=of_decide_eq_true h
  by_cases ht:ord x M%2=0
  ·exact Or.inl ht
  have a:=(rational_derivative_odd_order x mn (by omega)).2
  rw[de,ord_pow x wn,eq] at a
  norm_num at a
  omega
 ·rename_i h
  have hl:l≠3:=by intro eq;exact h (decide_eq_true eq)
  have a:=rational_derivative_lower_order x mn dm
  rw[de,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at a
  exact round_small71 (by omega : l<3) a (rational_derivative_lower_order x wn dw)

def Extra71 (Y₀ f:E) : Prop :=
 ∃ (big:Bool) (zh:E), spatialDegree zh≤0 ∧
  (∀ x:F, Round71 big (ord x (Y₀*f)) (ord x zh+ord x (Y₀*f))) ∧
  (∀ x:F, Near Y₀ f x → Round71 big (ord x Y₀+ord x (f+1)) (ord x zh+ord x Y₀)) ∧
  (big=true → Light72 Y₀ f ∨ Hard72 Y₀ f)

private lemma extra71 (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (de:∂ (Y₀*f)=W^(2^l)) (dw:∂ W≠0)
 (pick:l=3 → Light72 Y₀ f ∨ Hard72 Y₀ f) : Extra71 Y₀ f := by
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have dwn:=pow_ne_zero (2^l) dw
 refine ⟨decide (l=3),(∂ W)^(2^l)/(Y₀*f),?_,?_,?_,fun q=>pick (of_decide_eq_true q)⟩
 ·have a:=rational_derivative_spatial_degree_le (Y₀*f) dm
  have b:=rational_derivative_spatial_degree_le W dw
  rw[de,spatialDegree_pow wn] at a
  rw[spatialDegree_div dwn mn,spatialDegree_pow dw]
  exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega : spatialDegree (∂ W)≤spatialDegree W) (by positivity)) (by omega))
 ·intro x
  rw[ord_div x dwn mn,sub_add_cancel,ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
  exact round_rule71 mn sm de dw x
 rintro x ⟨_,_,_,hu,_⟩
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de':∂ (Y₀*(f+1))=(W+V)^(2^l):=by
  rw[cancel_pow,←hv,←de,mul_add,mul_one,rationalDerivative_add]
 have dz:∂ (W+V)=∂ W:=ds_shift dv
 have dn:∂ (W+V)≠0:=by rw[dz];exact dw
 have fn:∂ (f+1)≠0:=by rw[rationalDerivative_add,derivative_one,_root_.add_zero];exact df
 have low:=round_rule71 (mul_ne_zero s.nz (nz fn)) sm de' dn x
 rw[ord_mul x s.nz (nz fn),dz] at low
 rw[ord_div x dwn mn,ord_mul x s.nz (nz df),hu,_root_.add_zero,sub_add_cancel,
    ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
 exact low

theorem three71 (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E, spatialDegree T≤0 ∧ ((First Y₀ f T ∧ Extra71 Y₀ f) ∨ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases terminal_power_or_derivative (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases terminal_power_or_derivative (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=terminal_log_degree (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>log_at_point s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[spatialDegree_pow wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨log_mod68 s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,ratio_at_infty s mn dm hs eq du,Or.inl ⟨⟨ratio_at_point s mn dm hs eq du,?_⟩,extra71 s df sm de dw (by intro il;subst l;exact fork72 s df de dw hs eq du)⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
