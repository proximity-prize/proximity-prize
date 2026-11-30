import ProximityPrize.SubmissionBinaryLower.P64C6Res
import ProximityPrize.SubmissionBinaryLower.P64C6Graded
set_option Elab.async false

-- merged module P64C6Coordinates
section Merged_P64C6Coordinates
set_option Elab.async false

/-!
# Flow coordinates for the trivariate challenge polynomials

The challenge stores `F[Z][X][Y]`. The flow keeps `F[X]` as the coefficient
ring and translates the other two variables around `(P(X), z)`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Coordinates

open Polynomial P64C6Flow P64C6Theta BCHKSSubstitutionVanish

section Shift

variable {B : Type*} [CommRing B]

noncomputable def shiftHom (u v : B) :
    Polynomial (Polynomial B) →+* Polynomial (Polynomial B) :=
  (Polynomial.mapRingHom (Polynomial.taylorAlgHom u).toRingHom).comp
    (Polynomial.taylorAlgHom (Polynomial.C v)).toRingHom


lemma Ev_shift (x y : PowerSeries B) (u v : B) (f : Polynomial (Polynomial B)) :
    Ev x y (shiftHom u v f) = Ev (x + PowerSeries.C v) (y + PowerSeries.C u) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial a p =>
      simp [shiftHom, taylor_apply, Ev_apply, eval₂_comp, eval₂_pow, eval₂_add,
        eval₂_C, eval₂_X]

lemma shift_mem {G : Grading B} {u v W : ℤ} {p : Polynomial (Polynomial B)} {x y : B}
    (hp : ((G.poly u).poly v).mem W p) (hx : G.mem u x) (hy : G.mem v y) :
    ((G.poly u).poly v).mem W (shiftHom x y p) := by
  apply Grading.map_mem (Polynomial.taylorAlgHom x).toRingHom
    (fun _ _ h => Grading.taylor_mem h hx)
  exact Grading.taylor_mem hp (Grading.poly_C hy)

end Shift

section Coordinates

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

/-- Interchange the two coefficient variables, leaving the outer `Y` variable fixed. -/
noncomputable def reorder : Tri →+* Tri :=
  Polynomial.mapRingHom Polynomial.Bivariate.swap.toRingHom

noncomputable def center (P : F[X]) (z : F) : Tri →+* Tri :=
  (shiftHom (Polynomial.C z) P).comp reorder

lemma coeff_swap (p : Polynomial (Polynomial F)) (a b : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff b).coeff a = (p.coeff a).coeff b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp_all
      | monomial m c =>
          rw [Polynomial.Bivariate.swap_monomial_monomial]
          simp only [coeff_monomial, Finsupp.single_apply]
          split_ifs <;> simp_all [coeff_monomial, Finsupp.single_apply]

lemma eval_swap (p : Polynomial (Polynomial F)) (z : F) :
    (Polynomial.Bivariate.swap p).eval (Polynomial.C z) =
      p.map (Polynomial.evalRingHom z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp_all
      | monomial m c =>
          rw [Polynomial.Bivariate.swap_monomial_monomial]
          simp [← C_mul_X_pow_eq_monomial]
          ring

lemma eval_reorder (R : Tri) (P : F[X]) (z : F) :
    (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P = triEval R z P := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS => simp [hR, hS, triEval, specializeZ]
  | monomial a p =>
      simp [reorder, eval_swap, triEval, specializeZ, coe_evalRingHom]

lemma center_coeff_zero (R : Tri) (P : F[X]) (z : F) :
    (((center P z R).coeff 0).coeff 0) = triEval R z P := by
  simp only [center, shiftHom, RingHom.comp_apply, Polynomial.coe_mapRingHom, coeff_map]
  change ((Polynomial.taylor (Polynomial.C z)
    ((Polynomial.taylor (Polynomial.C P) (reorder R)).coeff 0)).coeff 0) = _
  rw [taylor_coeff_zero, taylor_coeff_zero]
  calc _ = (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P := by
        simpa only [coe_evalRingHom, eval_C] using
          (Polynomial.eval₂_at_apply (p := reorder R)
            (Polynomial.evalRingHom (Polynomial.C z)) (Polynomial.C P)).symm
    _ = _ := eval_reorder R P z

lemma center_derivative (R : Tri) (P : F[X]) (z : F) :
    center P z (Polynomial.derivative R) = Polynomial.derivative (center P z R) := by
  simp [center, shiftHom, reorder, taylor_apply, derivative_map, derivative_comp]

lemma center_coeff_one (R : Tri) (P : F[X]) (z : F) :
    (((center P z R).coeff 1).coeff 0) = triEval (Polynomial.derivative R) z P := by
  rw [← center_coeff_zero, center_derivative, coeff_derivative]
  simp

noncomputable def derivativeAlong (R : Tri) (P : F[X]) (z : F) : F[X] :=
  triEval (Polynomial.derivative R) z P

/-- The finite flow, expressed on the original challenge coordinates. -/
noncomputable def theta (R : Tri) (P : F[X]) (z : F) (m : ℕ) :
    Tri →+* PowerSeries (F[X]) :=
  (jet (center P z R) (derivativeAlong R P z) m).comp (center P z)

lemma theta_eq_curveEval (R H : Tri) (P : F[X]) (z : F) (m : ℕ) :
    theta R P z m H = P64C6Res.curveEval
      (PowerSeries.C P + flow (center P z R) (derivativeAlong R P z) m)
      (Polynomial.C z) ((derivativeAlong R P z) ^ 2) (reorder H) := by
  rw [theta, RingHom.comp_apply, center, RingHom.comp_apply, jet, RingHom.comp_apply, Ev_shift]
  simp only [P64C6Res.curveEval, parameter, add_comm]

lemma theta_self (R : Tri) (P : F[X]) (z : F) (m : ℕ) (hR : triEval R z P = 0) :
    (PowerSeries.X : PowerSeries (F[X])) ^ (m + 1) ∣ theta R P z m R := by
  rw [theta, RingHom.comp_apply]
  apply X_pow_dvd_jet_self
  · rwa [center_coeff_zero]
  · exact center_coeff_one R P z

lemma constantCoeff_theta (R H : Tri) (P : F[X]) (z : F) (m : ℕ) :
    PowerSeries.constantCoeff (theta R P z m H) = triEval H z P := by
  rw [theta, RingHom.comp_apply, constantCoeff_jet, center_coeff_zero]

end Coordinates

end P64C6Coordinates
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Coordinates

-- merged module P64C6Degree
section Merged_P64C6Degree
set_option Elab.async false

/-!
# Spatial degree bounds for the finite flow

The coefficient of order `ρ` after flow evaluation has degree at most
`W + 2ρ(w - D)`. The zero polynomial is treated separately so the bound also
has its intended meaning when an intermediate integer bound is negative.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Degree

open Polynomial P64C6Flow P64C6Theta P64C6Coordinates

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

lemma natDegree_swap_coeff_le (p : Polynomial (Polynomial F)) (b : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff b).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  rw [coeff_swap, Polynomial.coeff_eq_zero_of_natDegree_lt ha, Polynomial.coeff_zero]

lemma reorder_degree (R : Tri) (D W : ℕ) (hR : wd R D ≤ W) :
    (((degGrading F).poly 0).poly D).mem W (reorder R) := by
  intro a b
  simp only [reorder, Polynomial.coe_mapRingHom, coeff_map]
  change (degGrading F).mem ((W : ℤ) - a * D - b * 0)
    (((Polynomial.Bivariate.swap (R.coeff a)).coeff b))
  rw [mul_zero, sub_zero]
  by_cases hz : (Polynomial.Bivariate.swap (R.coeff a)).coeff b = 0
  · exact Or.inl hz
  right
  have ha : R.coeff a ≠ 0 := by
    intro h
    simp [h] at hz
  have h1 := natDegree_swap_coeff_le (R.coeff a) b
  have h2 := (P64Caps.Weighted.coeffWeight_le_of_ne R D a ha).trans hR
  have h1' : (((Polynomial.Bivariate.swap (R.coeff a)).coeff b).natDegree : ℤ) ≤
      (R.coeff a).natDegree := by exact_mod_cast h1
  have h2' : ((R.coeff a).natDegree : ℤ) + D * a ≤ W := by exact_mod_cast h2
  nlinarith

/-- The Taylor coefficient of `V^a W^b` has spatial degree at most `W - aD`. -/
lemma center_degree (R : Tri) (P : F[X]) (z : F) (D W : ℕ)
    (hR : wd R D ≤ W) (hP : P.natDegree ≤ D) (a b : ℕ) :
    (degGrading F).mem ((W : ℤ) - a * D) (((center P z R).coeff a).coeff b) := by
  have hc : (((degGrading F).poly 0).poly D).mem W (center P z R) := by
    rw [center, RingHom.comp_apply]
    apply shift_mem (reorder_degree R D W hR)
    · exact Or.inr (by simp)
    · exact Or.inr (by exact_mod_cast hP)
  have h := hc a b
  simpa [Grading.poly] using h

/-- The derivative along the curve has spatial degree at most `w - D`. -/
lemma derivativeAlong_degree (R : Tri) (P : F[X]) (z : F) (D w : ℕ)
    (hR : wd R D ≤ w) (hP : P.natDegree ≤ D) :
    (degGrading F).mem ((w : ℤ) - D) (derivativeAlong R P z) := by
  rw [derivativeAlong, ← center_coeff_one]
  simpa using center_degree R P z D w hR hP 1 0

/-- The complete linear degree profile of the finite flow. -/
theorem theta_degree (R H : Tri) (P : F[X]) (z : F) (D w W m : ℕ)
    (hR : wd R D ≤ w) (hH : wd H D ≤ W) (hP : P.natDegree ≤ D) :
    Prof (degGrading F) W (2 * ((w : ℤ) - D)) (theta R P z m H) := by
  rw [theta, RingHom.comp_apply]
  apply prof_jet (u := D) (v := (w : ℤ) - D)
    (derivativeAlong_degree R P z D w hR hP)
  · intro a b
    convert center_degree R P z D w hR hP a b using 1
    congr 1
    ring
  · exact center_degree H P z D W hH hP

theorem coeff_theta_degree (R H : Tri) (P : F[X]) (z : F) (D w W m ρ : ℕ)
    (hR : wd R D ≤ w) (hH : wd H D ≤ W) (hP : P.natDegree ≤ D)
    (hne : PowerSeries.coeff ρ (theta R P z m H) ≠ 0) :
    ((PowerSeries.coeff ρ (theta R P z m H)).natDegree : ℤ) ≤
      W + 2 * ((w : ℤ) - D) * ρ :=
  (theta_degree R H P z D w W m hR hH hP ρ).resolve_left hne

end P64C6Degree
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Degree

-- merged module P64C6Count
section Merged_P64C6Count
set_option Elab.async false

/-!
# From coefficient orders to the resultant count

This is the counting part of the finite flow argument. The local flatness
lemmas supply the orders used here. The bounds concern the original
trivariate representation and do not require a spatial specialization.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Count

open Polynomial P64C6Coordinates P64C6Degree BCHKSSubstitutionVanish

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

lemma reorder_natDegree (R : Tri) : (reorder R).natDegree = R.natDegree :=
  Polynomial.natDegree_map_eq_of_injective Polynomial.Bivariate.swap.injective R

lemma reorder_ne_zero {R : Tri} (hR : R ≠ 0) : reorder R ≠ 0 :=
  (Polynomial.map_ne_zero_iff Polynomial.Bivariate.swap.injective).mpr hR

lemma reorder_irreducible {R : Tri} (hR : Irreducible R) : Irreducible (reorder R) :=
  (MulEquiv.irreducible_iff
    (f := (Polynomial.mapEquiv Polynomial.Bivariate.swap.toRingEquiv).toMulEquiv)).mpr hR

lemma reorder_coeff_degree (R : Tri) (d : ℕ)
    (hR : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ d) (j : ℕ) :
    ((reorder R).coeff j).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro b hb
  ext a
  simp only [reorder, Polynomial.coe_mapRingHom, coeff_map, coeff_zero]
  change ((Polynomial.Bivariate.swap (R.coeff j)).coeff b).coeff a = 0
  rw [coeff_swap]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hR j a).trans_lt hb)

/-- Local multiplicities whose sum exceeds the spatial degree force a coefficient to vanish. -/
theorem coeff_theta_eq_zero_of_orders {ι : Type*} (R H : Tri) (P : F[X]) (z : F)
    (D w W m ρ : ℕ) (hR : wd R D ≤ w) (hH : wd H D ≤ W) (hP : P.natDegree ≤ D)
    (ω : ι ↪ F) (A : Finset ι) (orders : ι → ℕ)
    (ho : ∀ i ∈ A, (Polynomial.X - Polynomial.C (ω i)) ^ orders i ∣
      PowerSeries.coeff ρ (theta R P z m H))
    (hgt : (W : ℤ) + 2 * ((w : ℤ) - D) * ρ < ∑ i ∈ A, (orders i : ℤ)) :
    PowerSeries.coeff ρ (theta R P z m H) = 0 := by
  classical
  by_contra hne
  have hdeg := coeff_theta_degree R H P z D w W m ρ hR hH hP hne
  have hc : ∑ i ∈ A, orders i ≤ (PowerSeries.coeff ρ (theta R P z m H)).natDegree := by
    calc ∑ i ∈ A, orders i ≤
          ∑ i ∈ A, (PowerSeries.coeff ρ (theta R P z m H)).rootMultiplicity (ω i) :=
        Finset.sum_le_sum fun i hi => (Polynomial.le_rootMultiplicity_iff hne).mpr (ho i hi)
      _ ≤ _ := P64Cofactor.sum_rootMultiplicity_le_natDegree _ ω A
  have hc' : ∑ i ∈ A, (orders i : ℤ) ≤
      ((PowerSeries.coeff ρ (theta R P z m H)).natDegree : ℤ) := by exact_mod_cast hc
  omega

/-- Resultant orders for the original challenge coordinates. -/
theorem sum_theta_orders_le (R H : Tri) (hirr : Irreducible R)
    (hH : H ≠ 0) (hsmall : H.natDegree < R.natDegree)
    (dR dH : ℕ) (hRdeg : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ dR)
    (hHdeg : ∀ j a, ((H.coeff j).coeff a).natDegree ≤ dH)
    (S : Finset F) (P : F → F[X]) (r : F → ℕ) (m : ℕ)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hr : ∀ z ∈ S, r z ≤ m + 1)
    (hvan : ∀ z ∈ S, ∀ ρ < r z, PowerSeries.coeff ρ (theta R (P z) z m H) = 0) :
    ∑ z ∈ S, r z ≤ H.natDegree * dR + R.natDegree * dH := by
  have hn : ¬ reorder R ∣ reorder H := by
    intro hd
    have hh := Polynomial.natDegree_le_of_dvd hd (reorder_ne_zero hH)
    rw [reorder_natDegree, reorder_natDegree] at hh
    omega
  have hpos : 0 < (reorder R).natDegree := by rw [reorder_natDegree]; omega
  let zs : F ↪ F[X] := ⟨Polynomial.C, Polynomial.C_injective⟩
  let y : F → PowerSeries (F[X]) := fun z => PowerSeries.C (P z) +
    P64C6Theta.flow (center (P z) z R) (derivativeAlong R (P z) z) m
  have hc := P64C6Res.sum_orders_le (reorder R) (reorder H)
    (reorder_irreducible hirr) hpos hn dR dH
    (reorder_coeff_degree R dR hRdeg) (reorder_coeff_degree H dH hHdeg)
    zs S r y (fun z => (derivativeAlong R (P z) z) ^ 2)
    (fun z hz => pow_ne_zero _ (hderiv z hz))
    (fun z hz => ?_) (fun z hz => ?_)
  · simpa only [reorder_natDegree] using hc
  · dsimp only [y, zs, Function.Embedding.coeFn_mk]
    rw [← theta_eq_curveEval]
    exact dvd_trans (pow_dvd_pow _ (hr z hz)) (theta_self R (P z) z m (hcurve z hz))
  · dsimp only [y, zs, Function.Embedding.coeFn_mk]
    rw [← theta_eq_curveEval]
    exact PowerSeries.X_pow_dvd_iff.mpr (hvan z hz)

end P64C6Count
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Count

-- merged module P64C6Shear
section Merged_P64C6Shear
set_option Elab.async false

/-!
# Comparing the flow in moving line coordinates

A line displacement is a polynomial `η(W)` with zero constant coefficient.
The finite flow is unchanged, through its truncation order, when this
displacement is absorbed into the outer coordinate. This also applies to
Frobenius-twisted lines, whose displacement is a higher power of `W`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Shear

open Polynomial P64C6Flow P64C6Theta

variable {B : Type*} [CommRing B]

noncomputable def shear (η : Polynomial B) :
    Polynomial (Polynomial B) →+* Polynomial (Polynomial B) :=
  Polynomial.compRingHom (Polynomial.X + Polynomial.C η)

lemma Ev_shear (x y : PowerSeries B) (η : Polynomial B) (f : Polynomial (Polynomial B)) :
    Ev x y (shear η f) = Ev (x + η.eval₂ PowerSeries.C y) y f := by
  simp [shear, Ev_apply, eval₂_comp, eval₂_add, eval₂_C, eval₂_X]

lemma shear_coeff_zero (η : Polynomial B) (hη : η.coeff 0 = 0)
    (f : Polynomial (Polynomial B)) :
    ((shear η f).coeff 0).coeff 0 = (f.coeff 0).coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial a p =>
      have hη' : η.eval 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using hη
      simp [shear, coeff_zero_eq_eval_zero, eval_comp, hη', eval_pow, Finsupp.single_apply]
      split_ifs <;> simp [*]

lemma shear_derivative (η : Polynomial B) (f : Polynomial (Polynomial B)) :
    shear η (Polynomial.derivative f) = Polynomial.derivative (shear η f) := by
  simp [shear, derivative_comp]

lemma shear_coeff_one (η : Polynomial B) (hη : η.coeff 0 = 0)
    (f : Polynomial (Polynomial B)) :
    ((shear η f).coeff 1).coeff 0 = (f.coeff 1).coeff 0 := by
  have h := shear_coeff_zero η hη (Polynomial.derivative f)
  rw [shear_derivative, coeff_derivative, coeff_derivative] at h
  simpa using h

noncomputable def correction (η : Polynomial B) (s : B) : PowerSeries B :=
  PowerSeries.C s * PowerSeries.X * η.divX.eval₂ PowerSeries.C (parameter s)

lemma constantCoeff_correction (η : Polynomial B) (s : B) :
    PowerSeries.constantCoeff (correction η s) = 0 := by
  simp [correction]

lemma correction_spec (η : Polynomial B) (hη : η.coeff 0 = 0) (s : B) :
    PowerSeries.C s * correction η s = η.eval₂ PowerSeries.C (parameter s) := by
  have heq : Polynomial.X * η.divX = η := by
    simpa [hη] using Polynomial.X_mul_divX_add η
  conv_rhs => rw [← heq, eval₂_mul, eval₂_X]
  simp only [correction, parameter, pow_two, map_mul]
  ring

/-- Evaluation preserves congruence in its outer argument. -/
lemma Ev_sub_dvd (f : Polynomial (Polynomial B)) (y x x' : PowerSeries B) :
    x - x' ∣ Ev x y f - Ev x' y f := by
  have h := Polynomial.sub_dvd_eval_sub x x'
    (f.map (Polynomial.eval₂RingHom PowerSeries.C y))
  simpa [Polynomial.eval_map, Ev_apply] using h

lemma Ev_correction (f : Polynomial (Polynomial B)) (η : Polynomial B)
    (hη : η.coeff 0 = 0) (s : B) (x : PowerSeries B) :
    Ev (PowerSeries.C s * (x - correction η s)) (parameter s) (shear η f) =
      Ev (PowerSeries.C s * x) (parameter s) f := by
  rw [Ev_shear, ← correction_spec η hη s]
  rw [mul_sub, sub_add_cancel]

variable [IsDomain B]

lemma X_pow_dvd_of_C_mul {c : B} (hc : c ≠ 0) {x : PowerSeries B} {n : ℕ}
    (h : (PowerSeries.X : PowerSeries B) ^ n ∣ PowerSeries.C c * x) :
    (PowerSeries.X : PowerSeries B) ^ n ∣ x := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  have heq := h k hk
  rw [PowerSeries.coeff_C_mul] at heq
  exact (mul_eq_zero.mp heq).resolve_left hc

/-- The corrected iterate solves the shifted equation to the same order. -/
lemma corrected_residual (f : Polynomial (Polynomial B)) (η : Polynomial B)
    (hη : η.coeff 0 = 0) (s : B) (hs : s ≠ 0) (m : ℕ)
    (h00 : (f.coeff 0).coeff 0 = 0) (h10 : (f.coeff 1).coeff 0 = s) :
    let x := iter (red f s) m - correction η s
    (PowerSeries.X : PowerSeries B) ^ (m + 1) ∣
      x + Ev x PowerSeries.X (red (shear η f) s) := by
  dsimp only
  apply X_pow_dvd_of_C_mul (pow_ne_zero 2 hs)
  rw [← red_spec (shear η f) s
    (by rw [shear_coeff_zero η hη, h00]) (by rw [shear_coeff_one η hη, h10])]
  change PowerSeries.X ^ (m + 1) ∣
    Ev (PowerSeries.C s * (iter (red f s) m - correction η s)) (parameter s) (shear η f)
  rw [Ev_correction f η hη s]
  exact X_pow_dvd_jet_self f s m h00 h10

/-- Uniqueness identifies the corrected iterate with the local one. -/
lemma corrected_iter_congr (f : Polynomial (Polynomial B)) (η : Polynomial B)
    (hη : η.coeff 0 = 0) (s : B) (hs : s ≠ 0) (m : ℕ)
    (h00 : (f.coeff 0).coeff 0 = 0) (h10 : (f.coeff 1).coeff 0 = s) :
    (PowerSeries.X : PowerSeries B) ^ (m + 1) ∣
      (iter (red f s) m - correction η s) - iter (red (shear η f) s) m := by
  apply eq_mod_of_residual (red (shear η f) s) (red_coeff_one_zero _ _) m
  · simp [constantCoeff_iter _ (red_coeff_zero_zero f s), constantCoeff_correction]
  · exact constantCoeff_iter _ (red_coeff_zero_zero _ _) m
  · exact corrected_residual f η hη s hs m h00 h10
  · exact iter_residual _ (red_coeff_zero_zero _ _) (red_coeff_one_zero _ _) m

theorem jet_shear_congr (f H : Polynomial (Polynomial B)) (η : Polynomial B)
    (hη : η.coeff 0 = 0) (s : B) (hs : s ≠ 0) (m : ℕ)
    (h00 : (f.coeff 0).coeff 0 = 0) (h10 : (f.coeff 1).coeff 0 = s) :
    (PowerSeries.X : PowerSeries B) ^ (m + 1) ∣
      jet f s m H - jet (shear η f) s m (shear η H) := by
  have hc := dvd_mul_of_dvd_right (corrected_iter_congr f η hη s hs m h00 h10)
    (PowerSeries.C s)
  rw [mul_sub] at hc
  have he := dvd_trans hc (Ev_sub_dvd (shear η H) (parameter s) _ _)
  rw [Ev_correction H η hη s] at he
  exact he

theorem coeff_jet_shear (f H : Polynomial (Polynomial B)) (η : Polynomial B)
    (hη : η.coeff 0 = 0) (s : B) (hs : s ≠ 0) (m ρ : ℕ) (hρ : ρ ≤ m)
    (h00 : (f.coeff 0).coeff 0 = 0) (h10 : (f.coeff 1).coeff 0 = s) :
    PowerSeries.coeff ρ (jet f s m H) =
      PowerSeries.coeff ρ (jet (shear η f) s m (shear η H)) := by
  have h := PowerSeries.X_pow_dvd_iff.mp (jet_shear_congr f H η hη s hs m h00 h10) ρ (by omega)
  simpa only [map_sub, sub_eq_zero] using h

/-- Transport a local profile back to the global flow, through its truncation order. -/
theorem jet_order_of_shear {G : Grading B} {L N : ℤ}
    (f H : Polynomial (Polynomial B)) (η : Polynomial B) (hη : η.coeff 0 = 0)
    (s : B) (hs : s ≠ 0) (m ρ : ℕ) (hρ : ρ ≤ m)
    (h00 : (f.coeff 0).coeff 0 = 0) (h10 : (f.coeff 1).coeff 0 = s)
    (hsg : G.mem L s)
    (hf : ∀ a b : ℕ, G.mem (1 + L - a) (((shear η f).coeff a).coeff b))
    (hH : ∀ a b : ℕ, G.mem (N - a) (((shear η H).coeff a).coeff b)) :
    G.mem (N + 2 * L * ρ) (PowerSeries.coeff ρ (jet f s m H)) := by
  rw [coeff_jet_shear f H η hη s hs m ρ hρ h00 h10]
  exact prof_jet (u := 1) hsg (by simpa using hf) (by simpa using hH) m ρ

end P64C6Shear
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Shear

-- merged module P64C6Line
section Merged_P64C6Line
set_option Elab.async false

/-!
# Local order profiles in line coordinates

After shifting a line to `U = V = 0`, substitute `U = X - x` and
`V = Δ(X) + V`. If `X - x` divides `Δ`, total order at the line becomes
a divisibility profile on the coefficients of `V`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Line

open Polynomial P64C6Flow P64C6Coordinates P64C6Shear

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

/-- Substitute `z + W` in a coefficient polynomial, retaining `F[X]` as the base ring. -/
noncomputable def paramHom (z : F) : F[X] →+* Polynomial (Polynomial F) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.X + Polynomial.C (Polynomial.C z))

noncomputable def lineExpand (x : F) (Δ : F[X]) (z : F) : Tri →+* Tri :=
  Polynomial.eval₂RingHom (R := Polynomial (Polynomial F)) (S := Tri)
    (Polynomial.eval₂RingHom (R := Polynomial F) (S := Tri)
      (Polynomial.C.comp (paramHom z))
      (Polynomial.C (Polynomial.C ((Polynomial.X : F[X]) - Polynomial.C x))))
    (Polynomial.X + Polynomial.C (Polynomial.C Δ))

lemma ord_poly_nonpos (π : F[X]) (n : ℤ) (hn : n ≤ 0) (p : Polynomial (Polynomial F)) :
    ((Grading.ord π).poly 0).mem n p := by
  intro b
  change π ^ (n - b * 0).toNat ∣ p.coeff b
  simp [Int.toNat_eq_zero.mpr hn]

theorem lineExpand_order (S : Tri) (x z : F) (Δ : F[X]) (μ : ℕ)
    (hS : ∀ a b, a + b < μ → (S.coeff b).coeff a = 0)
    (hΔ : Polynomial.X - Polynomial.C x ∣ Δ) :
    (((Grading.ord (Polynomial.X - Polynomial.C x)).poly 0).poly 1).mem μ
      (lineExpand x Δ z S) := by
  let π : F[X] := Polynomial.X - Polynomial.C x
  let G := ((Grading.ord π).poly 0).poly 1
  have hπ : (Grading.ord π).mem 1 π := by simp [Grading.ord]
  have hΔ' : (Grading.ord π).mem 1 Δ := by simpa [Grading.ord, π] using hΔ
  apply Grading.eval₂_mem G _ S
    (G.add_mem (Grading.poly_X _ _) (Grading.poly_C (Grading.poly_C hΔ')))
  intro b
  apply Grading.eval₂_mem G _ (S.coeff b)
    (Grading.poly_C (Grading.poly_C hπ))
  intro a
  by_cases hlt : a + b < μ
  · rw [hS a b hlt, map_zero]
    exact G.zero_mem _
  · apply Grading.poly_C
    apply ord_poly_nonpos
    push_cast
    omega

noncomputable def displacement (y : F[X]) (z : F) : Polynomial (Polynomial F) :=
  paramHom z y - Polynomial.C (Polynomial.C (y.eval z))

lemma displacement_zero (y : F[X]) (z : F) : (displacement y z).coeff 0 = 0 := by
  induction y using Polynomial.induction_on' with
  | add p q hp hq => simp [displacement, map_add] at hp hq ⊢; linear_combination hp + hq
  | monomial a c =>
      simp [displacement, paramHom, coeff_zero_eq_eval_zero, eval₂_monomial,
        eval_pow, eval_mul]

/-- The local expansion agrees with the moving-line shear of the curve-centred polynomial. -/
lemma lineExpand_shift (R : Tri) (x z : F) (P y : F[X]) :
    lineExpand x (P - Polynomial.C (y.eval z)) z (P64LineOrder.lineShift R x y) =
      shear (displacement y z) (center P z R) := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS =>
      simpa [P64LineOrder.lineShift, Polynomial.Bivariate.shift, add_comp] using congrArg₂ (· + ·) hR hS
  | monomial j p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simpa [P64LineOrder.lineShift, Polynomial.Bivariate.shift, add_comp] using congrArg₂ (· + ·) hp hq
      | monomial a p =>
          induction p using Polynomial.induction_on' with
          | add p q hp hq =>
              simpa [P64LineOrder.lineShift, Polynomial.Bivariate.shift, add_comp] using congrArg₂ (· + ·) hp hq
          | monomial b c =>
              simp [lineExpand, P64LineOrder.lineShift, Polynomial.Bivariate.shift,
                shear, center, shiftHom, reorder, paramHom, displacement,
                Polynomial.Bivariate.swap_monomial_monomial, Polynomial.taylor_apply,
                Polynomial.eval₂_pow, Polynomial.eval₂_add,
                Polynomial.eval₂_mul, Polynomial.eval₂_monomial]
              simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
              ring

/-- Line order becomes the coefficient profile for the sheared, curve-centred polynomial. -/
lemma shear_center_order (R : Tri) (x z : F) (P y : F[X]) (μ : ℕ)
    (hR : P64LineOrder.OrdGE R x y μ) (hmatch : P.eval x = y.eval z) (a b : ℕ) :
    (Grading.ord (Polynomial.X - Polynomial.C x)).mem ((μ : ℤ) - a)
      (((shear (displacement y z) (center P z R)).coeff a).coeff b) := by
  have hΔ : Polynomial.X - Polynomial.C x ∣ P - Polynomial.C (y.eval z) := by
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot, hmatch]
  have h := lineExpand_order (P64LineOrder.lineShift R x y) x z
    (P - Polynomial.C (y.eval z)) μ hR hΔ
  rw [lineExpand_shift] at h
  simpa [Grading.poly] using h a b

/-- Vanishing along a line increases the order of every finite-flow coefficient. -/
theorem theta_order (R H : Tri) (x z : F) (P y : F[X]) (μ ν m ρ : ℕ)
    (hμ : 1 ≤ μ) (hρ : ρ ≤ m)
    (hR : P64LineOrder.OrdGE R x y μ) (hH : P64LineOrder.OrdGE H x y ν)
    (hmatch : P.eval x = y.eval z) (hcurve : BCHKSSubstitutionVanish.triEval R z P = 0)
    (hs : derivativeAlong R P z ≠ 0) :
    (Polynomial.X - Polynomial.C x) ^ (ν + 2 * ρ * (μ - 1)) ∣
      PowerSeries.coeff ρ (theta R P z m H) := by
  let π : F[X] := Polynomial.X - Polynomial.C x
  let f := center P z R
  let η := displacement y z
  have hη : η.coeff 0 = 0 := displacement_zero y z
  have h00 : (f.coeff 0).coeff 0 = 0 := by
    rw [center_coeff_zero]; exact hcurve
  have h10 : (f.coeff 1).coeff 0 = derivativeAlong R P z := center_coeff_one R P z
  have hsg : (Grading.ord π).mem ((μ : ℤ) - 1) (derivativeAlong R P z) := by
    have h := shear_center_order R x z P y μ hR hmatch 1 0
    rw [shear_coeff_one _ (displacement_zero y z), center_coeff_one] at h
    exact h
  have ho := jet_order_of_shear (G := Grading.ord π) (L := (μ : ℤ) - 1) (N := ν)
    f (center P z H) η hη (derivativeAlong R P z) hs m ρ hρ h00 h10 hsg
    (fun a b => by
      rw [show (1 : ℤ) + ((μ : ℤ) - 1) - a = μ - a by ring]
      exact shear_center_order R x z P y μ hR hmatch a b)
    (shear_center_order H x z P y ν hH hmatch)
  change π ^ ((ν : ℤ) + 2 * ((μ : ℤ) - 1) * ρ).toNat ∣ _ at ho
  have he : ((ν : ℤ) + 2 * ((μ : ℤ) - 1) * ρ).toNat = ν + 2 * ρ * (μ - 1) := by
    have hi : (ν : ℤ) + 2 * ((μ : ℤ) - 1) * ρ = (ν + 2 * ρ * (μ - 1) : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hμ]
      push_cast
      ring
    rw [hi, Int.toNat_natCast]
  rw [he] at ho
  exact ho

/-- A local cofactor may be removed because the defining equation vanishes to the truncation order. -/
theorem theta_flat_order (R H G : Tri) (x z : F) (P y : F[X]) (μ ν m ρ : ℕ)
    (hμ : 1 ≤ μ) (hρ : ρ ≤ m)
    (hR : P64LineOrder.OrdGE R x y μ)
    (hflat : P64LineOrder.OrdGE (H + R * G) x y ν)
    (hmatch : P.eval x = y.eval z) (hcurve : BCHKSSubstitutionVanish.triEval R z P = 0)
    (hs : derivativeAlong R P z ≠ 0) :
    (Polynomial.X - Polynomial.C x) ^ (ν + 2 * ρ * (μ - 1)) ∣
      PowerSeries.coeff ρ (theta R P z m H) := by
  have ho := theta_order R (H + R * G) x z P y μ ν m ρ hμ hρ hR hflat hmatch hcurve hs
  have hmul : (PowerSeries.X : PowerSeries (F[X])) ^ (m + 1) ∣ theta R P z m (R * G) := by
    rw [map_mul]
    exact dvd_mul_of_dvd_left (theta_self R P z m hcurve) _
  have hcoeff := PowerSeries.X_pow_dvd_iff.mp hmul ρ (by omega)
  have hev : theta R P z m (H + R * G) = theta R P z m H + theta R P z m (R * G) :=
    (theta R P z m).map_add H (R * G)
  rw [hev, map_add, hcoeff, add_zero] at ho
  exact ho

end P64C6Line
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Line

-- merged module P64C6Step
section Merged_P64C6Step
set_option Elab.async false

/-!
# The finite Stepanov implication for a flat auxiliary polynomial

Once a nonzero auxiliary polynomial of outer degree below that of `R` is
available, line flatness forces parameter orders in its resultant with `R`.
The dimension count that constructs the auxiliary is separate.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Step

open Polynomial P64C6Coordinates P64C6Count P64C6Line BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

lemma forcing_inequality (A : Finset ι) (ν μ : ι → ℕ) (W w D ρ : ℕ)
    (hb : 2 * (ρ : ℤ) * ((w : ℤ) - D - ∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ)) <
      (∑ i ∈ A, (ν i : ℤ)) - W) :
    (W : ℤ) + 2 * ((w : ℤ) - D) * ρ <
      ∑ i ∈ A, ((ν i + 2 * ρ * (μ i - 1) : ℕ) : ℤ) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith

/-- A flat auxiliary polynomial bounds the total order of all selected bad parameters. -/
theorem sum_forced_orders_le (R H : Tri) (hirr : Irreducible R)
    (hH : H ≠ 0) (hsmall : H.natDegree < R.natDegree)
    (D w W dR e m : ℕ) (hRw : wd R D ≤ w) (hHw : wd H D ≤ W)
    (hRdeg : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ dR)
    (hHdeg : ∀ j a, ((H.coeff j).coeff a).natDegree ≤ e)
    (ω : ι ↪ F) (y : ι → F[X]) (μ ν : ι → ℕ) (G : ι → Tri)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (r : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hr : ∀ z ∈ S, r z ≤ m + 1)
    (hμ : ∀ z ∈ S, ∀ i ∈ A z, 1 ≤ μ i)
    (hRord : ∀ z ∈ S, ∀ i ∈ A z, P64LineOrder.OrdGE R (ω i) (y i) (μ i))
    (hflat : ∀ z ∈ S, ∀ i ∈ A z, P64LineOrder.OrdGE (H + R * G i) (ω i) (y i) (ν i))
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hb : ∀ z ∈ S, ∀ ρ < r z,
      2 * (ρ : ℤ) * ((w : ℤ) - D - ∑ i ∈ A z, ((μ i - 1 : ℕ) : ℤ)) <
        (∑ i ∈ A z, (ν i : ℤ)) - W) :
    ∑ z ∈ S, r z ≤ H.natDegree * dR + R.natDegree * e := by
  apply sum_theta_orders_le R H hirr hH hsmall dR e hRdeg hHdeg S P r m hcurve hderiv hr
  intro z hz ρ hρ
  have hρm : ρ ≤ m := by have := hr z hz; omega
  apply coeff_theta_eq_zero_of_orders R H (P z) z D w W m ρ hRw hHw (hP z hz)
    ω (A z) (fun i => ν i + 2 * ρ * (μ i - 1))
  · intro i hi
    exact theta_flat_order R H (G i) (ω i) z (P z) (y i) (μ i) (ν i) m ρ
      (hμ z hz i hi) hρm (hRord z hz i hi) (hflat z hz i hi)
      (hmatch z hz i hi) (hcurve z hz) (hderiv z hz)
  · exact forcing_inequality (A z) ν μ W w D ρ (hb z hz ρ hρ)

end P64C6Step
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Step
