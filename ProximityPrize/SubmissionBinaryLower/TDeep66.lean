import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Deep66
open Polynomial B6407NativePlace
open scoped BigOperators Classical
set_option maxHeartbeats 900000
section
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma nz {a:E} (da:rationalDerivative a≠0) : a≠0 := by
 intro eq
 apply da
 exact (rational_derivative_eq_zero_iff_square a).mpr ⟨0,by rw[eq,zero_pow (by decide)]⟩
lemma derivative_bound (x:F) {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l)) :
    ord x A-ord x A%2-(2:ℤ)^l ≤
      (2:ℤ)^l*ord x (rationalDerivative R) := by
 have h:=rational_derivative_lower_order x An dA
 rw[form,ord_pow x (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 have p:=rational_derivative_lower_order x (nz dR) dR
 have q:=mul_le_mul_of_nonneg_left (show ord x R-1≤ord x (rationalDerivative R) by omega)
    (show 0≤(2:ℤ)^l by positivity)
 rw[mul_sub,mul_one] at q
 omega
lemma near_bound (x:F) {y₀ f R U:E} (Yn:y₀≠0) (df:rationalDerivative f≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative (y₀*f)=R^(2^l))
    (dy:rationalDerivative y₀=(U^2)^(2^l)) :
    ord x y₀+ord x (f+1)-(ord x y₀+ord x (f+1))%2-(2:ℤ)^l ≤
      (2:ℤ)^l*ord x (rationalDerivative R) := by
 have dx:rationalDerivative (R+U^2)=rationalDerivative R:=by
  rw[rationalDerivative_add,(rational_derivative_eq_zero_iff_square (U^2)).mpr ⟨U,rfl⟩,add_zero]
 have dxn:rationalDerivative (R+U^2)≠0:=by rw[dx];exact dR
 have eq:rationalDerivative (y₀*(f+1))=(R+U^2)^(2^l):=by
  rw[mul_add,mul_one,rationalDerivative_add,form,dy,add_pow_char_pow _ _ 2 l]
 have de:rationalDerivative (y₀*(f+1))≠0:=by rw[eq]; exact pow_ne_zero _ (nz dxn)
 have h:=derivative_bound x (mul_ne_zero Yn (add_one df)) de dxn l eq
 rw[ord_mul x Yn (add_one df),dx] at h
 exact h

lemma rounded {E₀ W z d:ℤ} (dp:0<d) (dv:2*d∣W-z)
    (low:z+E₀-E₀%2-d≤W) :
    (0≤E₀ → 0≤W-z) ∧ (E₀<0 → 2*E₀-2≤W-z) := by
 have h:0≤W-z ∨ W-z≤ -(2*d):=by
  by_cases hn:0≤W-z
  ·exact .inl hn
  have t:=Int.le_of_dvd (show 0< -(W-z) by omega) (dvd_neg.mpr dv)
  exact .inr (by omega)
 rcases h with h|h
 ·omega
 have ne:E₀≠0:=by intro e;rw[e] at low;omega
 omega
lemma small_zero (x:F) {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l))
    (z:ℤ) (zd:2*(2:ℤ)^l∣z) :
    let m:=ord x A-z
    let y:=(2:ℤ)^l*ord x (rationalDerivative R)-ord x A
    (0≤m → -m≤y) ∧ (m<0 → m-2≤y) := by
 dsimp only
 have d0:=derivative_bound x An dA dR l form
 have even:2∣z:=dvd_trans (dvd_mul_right _ _) zd
 have parity:(ord x A-z)%2=ord x A%2:=by omega
 have ds:2∣ord x (rationalDerivative R):=by
  have rn:rationalOdd R≠0:=by intro h;apply dR;rw[rationalDerivative,h,zero_pow (by decide)]
  rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
 have d1:2*(2:ℤ)^l∣(2:ℤ)^l*ord x (rationalDerivative R):=by
  rw[mul_comm (2:ℤ)];exact mul_dvd_mul_left _ ds
 have h:=rounded (E₀:=ord x A-z) (by positivity) (dvd_sub d1 zd) (by rw[parity];omega)
 omega

lemma sum_power [IsAlgClosed F] {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l))
    (S:Finset F) (cover:terminalSupport (rationalDerivative R) ⊆ S)
    (cover':terminalSupport A ⊆ S) :
    (∑x∈S,((2:ℤ)^l*ord x (rationalDerivative R)-ord x A))≤0 := by
 rw[Finset.sum_sub_distrib,←Finset.mul_sum,terminal_sum_degree _ _ cover,terminal_sum_degree _ _ cover']
 have h:=terminal_log_degree An dA
 have h':=terminal_log_degree (nz dR) dR
 rw[spatialDegree_div dA An,form,spatialDegree_pow (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 rw[spatialDegree_div dR (nz dR)] at h'
 have k:=mul_le_mul_of_nonneg_left (show spatialDegree (rationalDerivative R)≤spatialDegree R by omega)
  (show 0≤(2:ℤ)^l by positivity)
 omega

lemma sum_first [IsAlgClosed F] {A:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (S:Finset F) (cover:terminalSupport (rationalDerivative A) ⊆ S)
    (cover':terminalSupport A ⊆ S) :
    (∑x∈S,(ord x (rationalDerivative A)-ord x A))≤0:=by
 rw[Finset.sum_sub_distrib,terminal_sum_degree _ _ cover,terminal_sum_degree _ _ cover']
 have h:=terminal_log_degree An dA
 rw[spatialDegree_div dA An] at h
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60.Deep66
