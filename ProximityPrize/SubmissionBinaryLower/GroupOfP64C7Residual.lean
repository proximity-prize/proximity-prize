import ProximityPrize.SubmissionBinaryLower.P64C6Res
import ProximityPrize.SubmissionBinaryLower.P64C6Graded
import ProximityPrize.SubmissionBinaryLower.GroupOfExceptionalSupport
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C6Theta

-- Source unit P64C6Step.lean
section UnitOfP64C6Step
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
end UnitOfP64C6Step

-- Source unit P64C6Weights.lean
section UnitOfP64C6Weights
set_option Elab.async false

-- merged module P64C6Flat
section Merged_P64C6Flat
set_option Elab.async false

/-!
# The flat auxiliary kernel and uniqueness of its local cofactors

The unknowns are the global auxiliary coefficients and one bounded cofactor
per line. Cofactor uniqueness makes every nonzero kernel vector have a
nonzero global auxiliary component.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Flat

open Polynomial P64Found P64LineOrder Module

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

noncomputable def lineShiftLM (x : F) (y : F[X]) : Tri →ₗ[F] Tri where
  toFun R := lineShift R x y
  map_add' R H := by simp [lineShift, Polynomial.Bivariate.shift]
  map_smul' a R := by simp [lineShift, Polynomial.Bivariate.shift, Algebra.smul_def]

section Kernel

variable {ι : Type*} [Fintype ι]

noncomputable def constraints (R : Tri) (B : Finset (ℕ × ℕ × ℕ))
    (C T : ι → Finset (ℕ × ℕ × ℕ)) (x : ι → F) (y : ι → F[X]) :
    ((B → F) × (∀ i, C i → F)) →ₗ[F] (∀ i, T i → F) :=
  LinearMap.pi fun i =>
    let first : ((B → F) × (∀ i, C i → F)) →ₗ[F] Tri :=
      (lineShiftLM (x i) (y i)).comp
        ((comb3 B).comp (LinearMap.fst F (B → F) (∀ i, C i → F)))
    let second : ((B → F) × (∀ i, C i → F)) →ₗ[F] Tri :=
      (LinearMap.mulLeft F (lineShift R (x i) (y i))).comp
        ((comb3 (C i)).comp
          ((LinearMap.proj i : (∀ i, C i → F) →ₗ[F] (C i → F)).comp
            (LinearMap.snd F (B → F) (∀ i, C i → F))))
    (extr3 (T i)).comp
      ((first + second) : ((B → F) × (∀ i, C i → F)) →ₗ[F] Tri)


/-- More unknowns than equations, together with cofactor uniqueness, gives a nonzero auxiliary. -/
theorem exists_flat_coefficients (R : Tri) (B : Finset (ℕ × ℕ × ℕ))
    (C T : ι → Finset (ℕ × ℕ × ℕ)) (x : ι → F) (y : ι → F[X])
    (hcard : (∑ i, (T i).card) < B.card + ∑ i, (C i).card)
    (huniq : ∀ i (c : C i → F),
      extr3 (T i) (lineShift R (x i) (y i) * comb3 (C i) c) = 0 → c = 0) :
    ∃ (c : B → F) (g : ∀ i, C i → F), c ≠ 0 ∧
      ∀ i, extr3 (T i) (lineShift (comb3 B c) (x i) (y i) +
        lineShift R (x i) (y i) * comb3 (C i) (g i)) = 0 := by
  classical
  have hdim : finrank F (∀ i, T i → F) < finrank F ((B → F) × (∀ i, C i → F)) := by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype] using hcard
  have hk := LinearMap.ker_ne_bot_of_finrank_lt
    (f := constraints R B C T x y) hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change constraints R B C T x y v = 0 at hv
  have hvi : ∀ i, extr3 (T i) (lineShift (comb3 B v.1) (x i) (y i) +
      lineShift R (x i) (y i) * comb3 (C i) (v.2 i)) = 0 :=
    fun i => congrFun hv i
  refine ⟨v.1, v.2, ?_, hvi⟩
  intro hzero
  have hg : v.2 = 0 := by
    funext i
    apply huniq i
    have hi := hvi i
    rw [hzero, map_zero, show lineShift 0 (x i) (y i) = 0 by
      simp [lineShift, Polynomial.Bivariate.shift], zero_add] at hi
    exact hi
  exact hv0 (Prod.ext hzero hg)

end Kernel

/-- A supported cofactor cannot disappear in the truncated product constraints. -/
theorem cofactor_unique (S : Tri) (hS : S ≠ 0) (s q d g : ℕ)
    (hSw : WtLE 0 q 1 d S) (C T : Finset (ℕ × ℕ × ℕ))
    (hCo : ∀ p ∈ C, p.1 + p.2.1 < s - tord S)
    (hCw : ∀ p ∈ C, q * p.2.1 + p.2.2 ≤ g)
    (hT : ∀ a b l, a + b < s → q * b + l ≤ d + g → (a, b, l) ∈ T)
    (c : C → F) (hc : extr3 T (S * comb3 C c) = 0) : c = 0 := by
  classical
  let G := comb3 C c
  have hGmem : G ∈ supp C := comb3_mem_supp C c
  by_cases hG : G = 0
  · apply comb3_injective C
    simpa [G] using hG
  have hGw : WtLE 0 q 1 g G := by
    intro a b l hn
    have hp : (a, b, l) ∈ C := by
      by_contra hnot
      exact hn (hGmem a b l hnot)
    simpa using hCw _ hp
  have hSGw := hSw.mul hGw
  have hSG : S * G ≠ 0 := mul_ne_zero hS hG
  have ho : s ≤ tord (S * G) := by
    apply (le_tord_iff hSG).mpr
    intro a b hab
    ext l
    change c3 (S * G) a b l = 0
    by_cases hp : (a, b, l) ∈ T
    · exact congrFun hc ⟨(a, b, l), hp⟩
    · by_contra hn
      apply hp
      apply hT a b l hab
      simpa using hSGw a b l hn
  rw [tord_mul hS hG] at ho
  have hGo := (le_tord_iff hG).mp (show s - tord S ≤ tord G by omega)
  funext p
  have hpair := hGo p.1.1 p.1.2.1 (hCo p.1 p.2)
  have hentry := c3_comb3 C c p.1.1 p.1.2.1 p.1.2.2
  rw [dite_eq_left p.2] at hentry
  have hz : c3 G p.1.1 p.1.2.1 p.1.2.2 = 0 := by simp [c3, hpair]
  exact hentry.symm.trans hz

end P64C6Flat
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Flat

-- merged module P64C6Boxes
section Merged_P64C6Boxes
set_option Elab.async false

/-!
# Finite coefficient boxes for flat interpolation

Exponent triples are `(a,b,l)` for `X^a Y^b Z^l`. The parameter `q` is the
weight of `Y` in the `(Y,Z)` cap, including the Frobenius-twisted case.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Boxes

private def tag (b : ℕ) : ℕ × ℕ ↪ ℕ × ℕ × ℕ where
  toFun p := (p.1, b, p.2)
  inj' p r h := Prod.ext
    (congrArg (fun t : ℕ × ℕ × ℕ => t.1) h)
    (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h)

def slice (b A L : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range A ×ˢ Finset.range L).map (tag b)

lemma mem_slice (b A L a b' l : ℕ) :
    (a, b', l) ∈ slice b A L ↔ b' = b ∧ a < A ∧ l < L := by
  simp only [slice, Finset.mem_map, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a', l'⟩, ⟨ha, hl⟩, he⟩
    have h := Prod.mk.inj he
    have h' := Prod.mk.inj h.2
    exact ⟨h'.1.symm, h.1 ▸ ha, h'.2 ▸ hl⟩
  · rintro ⟨rfl, ha, hl⟩
    exact ⟨(a, l), ⟨ha, hl⟩, rfl⟩

lemma card_slice (b A L : ℕ) : (slice b A L).card = A * L := by
  simp [slice]

def box (h : ℕ) (A L : ℕ → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range h).biUnion fun b => slice b (A b) (L b)

lemma mem_box (h : ℕ) (A L : ℕ → ℕ) (a b l : ℕ) :
    (a, b, l) ∈ box h A L ↔ b < h ∧ a < A b ∧ l < L b := by
  simp only [box, Finset.mem_biUnion, Finset.mem_range, mem_slice]
  constructor
  · rintro ⟨b', hb, he, ha, hl⟩
    subst b'
    exact ⟨hb, ha, hl⟩
  · rintro ⟨hb, ha, hl⟩
    exact ⟨b, hb, rfl, ha, hl⟩

theorem card_box (h : ℕ) (A L : ℕ → ℕ) :
    (box h A L).card = ∑ b ∈ Finset.range h, A b * L b := by
  rw [box, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ => card_slice b (A b) (L b)
  · intro b _ b' _ hne
    apply Finset.disjoint_left.mpr
    rintro ⟨a, c, l⟩ h1 h2
    have he1 := (mem_slice b (A b) (L b) a c l).mp h1
    have he2 := (mem_slice b' (A b') (L b') a c l).mp h2
    exact hne (he1.1.symm.trans he2.1)

/-- Global auxiliary: outer degree `< h`, spatial weight `≤ W`, parameter weight `≤ e`. -/
def auxiliary (D W q e h : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box h (fun b => W + 1 - D * b) (fun b => e + 1 - q * b)

lemma mem_auxiliary (D W q e h a b l : ℕ) :
    (a, b, l) ∈ auxiliary D W q e h ↔
      b < h ∧ a + D * b ≤ W ∧ q * b + l ≤ e := by
  rw [auxiliary, mem_box]
  omega

theorem card_auxiliary (D W q e h : ℕ) :
    (auxiliary D W q e h).card =
      ∑ b ∈ Finset.range h, (W + 1 - D * b) * (e + 1 - q * b) := card_box _ _ _

/-- Line equations: total normal order `< s`, parameter weight `≤ e`. -/
def conditions (s q e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box s (fun b => s - b) (fun b => e + 1 - q * b)

lemma mem_conditions (s q e a b l : ℕ) :
    (a, b, l) ∈ conditions s q e ↔ a + b < s ∧ q * b + l ≤ e := by
  rw [conditions, mem_box]
  omega

theorem card_conditions (s q e : ℕ) :
    (conditions s q e).card = ∑ b ∈ Finset.range s, (s - b) * (e + 1 - q * b) :=
  card_box _ _ _

/-- A rectangle inside the auxiliary box gives its leading quadratic lower bound. -/
theorem auxiliary_lower (D W q e h : ℕ) :
    h * (W - h * D) * (e - q * h) ≤ (auxiliary D W q e h).card := by
  rw [card_auxiliary]
  calc h * (W - h * D) * (e - q * h) =
        ∑ b ∈ Finset.range h, (W - h * D) * (e - q * h) := by simp [Nat.mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b hb
      have hbh : b ≤ h := Nat.le_of_lt (Finset.mem_range.mp hb)
      have hD := Nat.mul_le_mul_left D hbh
      have hq := Nat.mul_le_mul_left q hbh
      apply Nat.mul_le_mul
      · rw [Nat.mul_comm h D]
        omega
      · omega

end P64C6Boxes
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Boxes

-- merged module P64C6Weights
section Merged_P64C6Weights
set_option Elab.async false

/-!
# Support and line-shift bounds for the flat interpolation boxes
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Weights

open Polynomial P64Found P64C6Flow P64C6Coordinates P64C6Boxes

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma weight_of_supp {T : Finset (ℕ × ℕ × ℕ)} {R : Tri} {α β γ k : ℕ}
    (hR : R ∈ supp T) (hT : ∀ p ∈ T, α * p.1 + β * p.2.1 + γ * p.2.2 ≤ k) :
    WtLE α β γ k R := by
  intro a b l hn
  apply hT (a, b, l)
  by_contra ht
  exact hn (hR a b l ht)

lemma weight_add {R H : Tri} {α β γ k : ℕ}
    (hR : WtLE α β γ k R) (hH : WtLE α β γ k H) : WtLE α β γ k (R + H) := by
  intro a b l hn
  by_cases hr : c3 R a b l = 0
  · apply hH a b l
    simpa [c3_add, hr] using hn
  · exact hR a b l hr

lemma parameter_weight_iff (R : Tri) (q e : ℕ) :
    WtLE 0 q 1 e R ↔ (((degGrading F).poly 0).poly q).mem e R := by
  constructor
  · intro h b a
    by_cases hz : (R.coeff b).coeff a = 0
    · exact Or.inl hz
    right
    have hl : c3 R a b ((R.coeff b).coeff a).natDegree ≠ 0 := by
      simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr hz
    have hb := h a b _ hl
    have hbi : (q : ℤ) * b + ((R.coeff b).coeff a).natDegree ≤ e := by
      exact_mod_cast (by simpa using hb : q * b + ((R.coeff b).coeff a).natDegree ≤ e)
    change (((R.coeff b).coeff a).natDegree : ℤ) ≤ (e : ℤ) - b * q - a * 0
    nlinarith
  · intro h a b l hn
    have hz : (R.coeff b).coeff a ≠ 0 := by
      intro hz
      simp [c3, hz] at hn
    have hb := (h b a).resolve_left hz
    have hl : l ≤ ((R.coeff b).coeff a).natDegree := Polynomial.le_natDegree_of_ne_zero hn
    have hli : (l : ℤ) ≤ ((R.coeff b).coeff a).natDegree := by exact_mod_cast hl
    have he : (q : ℤ) * b + l ≤ e := by
      change (((R.coeff b).coeff a).natDegree : ℤ) ≤ (e : ℤ) - b * q - a * 0 at hb
      nlinarith
    simpa using (show q * b + l ≤ e by exact_mod_cast he)

/-- A line with parameter degree at most `q` preserves the weighted parameter cap. -/
lemma lineShift_weight (R : Tri) (x : F) (y : F[X]) (q e : ℕ)
    (hR : WtLE 0 q 1 e R) (hy : y.natDegree ≤ q) :
    WtLE 0 q 1 e (P64LineOrder.lineShift R x y) := by
  apply (parameter_weight_iff _ q e).mpr
  change (((degGrading F).poly 0).poly q).mem e (shiftHom (Polynomial.C x) y R)
  apply shift_mem ((parameter_weight_iff R q e).mp hR)
  · exact Or.inr (by simp)
  · exact Or.inr (by exact_mod_cast hy)

lemma spatial_weight (R : Tri) (D W : ℕ) (hR : WtLE 1 D 0 W R) :
    P64Caps.Weighted.weightedSupportDegree R D ≤ W := by
  classical
  unfold P64Caps.Weighted.weightedSupportDegree
  apply Finset.sup_le
  intro b hb
  have hb0 : R.coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
  have ha0 : (R.coeff b).coeff (R.coeff b).natDegree ≠ 0 := by
    simpa using Polynomial.leadingCoeff_ne_zero.mpr hb0
  obtain ⟨l, hl⟩ := Polynomial.nonempty_support_iff.mpr ha0
  have h := hR (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp hl)
  simpa using h

lemma outer_degree_of_supp {T : Finset (ℕ × ℕ × ℕ)} {R : Tri} {h : ℕ}
    (hne : R ≠ 0) (hR : R ∈ supp T) (hT : ∀ p ∈ T, p.2.1 < h) : R.natDegree < h := by
  have hb0 : R.coeff R.natDegree ≠ 0 := by simpa using Polynomial.leadingCoeff_ne_zero.mpr hne
  obtain ⟨a, ha⟩ := Polynomial.nonempty_support_iff.mpr hb0
  obtain ⟨l, hl⟩ := Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
  apply hT (a, R.natDegree, l)
  by_contra ht
  exact (Polynomial.mem_support_iff.mp hl) (hR a R.natDegree l ht)

lemma auxiliary_caps {R : Tri} (D W q e h : ℕ) (hne : R ≠ 0)
    (hR : R ∈ supp (auxiliary D W q e h)) :
    P64Caps.Weighted.weightedSupportDegree R D ≤ W ∧ R.natDegree < h ∧ WtLE 0 q 1 e R := by
  refine ⟨spatial_weight R D W (weight_of_supp hR ?_), outer_degree_of_supp hne hR ?_,
    weight_of_supp hR ?_⟩
  · rintro ⟨a, b, l⟩ hp
    simpa using ((mem_auxiliary D W q e h a b l).mp hp).2.1
  · rintro ⟨a, b, l⟩ hp
    exact ((mem_auxiliary D W q e h a b l).mp hp).1
  · rintro ⟨a, b, l⟩ hp
    simpa using ((mem_auxiliary D W q e h a b l).mp hp).2.2

/-- All coefficients of normal order below `s` are among the selected constraints. -/
lemma order_of_constraints (R : Tri) (s q e : ℕ) (hR : WtLE 0 q 1 e R)
    (hc : extr3 (conditions s q e) R = 0) :
    ∀ a b, a + b < s → (R.coeff b).coeff a = 0 := by
  intro a b hab
  ext l
  change c3 R a b l = 0
  by_contra hn
  have hwt := hR a b l hn
  have hp : (a, b, l) ∈ conditions s q e :=
    (mem_conditions s q e a b l).mpr ⟨hab, by simpa using hwt⟩
  exact hn (congrFun hc ⟨(a, b, l), hp⟩)

section Inverse

variable {B : Type*} [CommRing B]

lemma shiftHom_inverse (u v : B) (R : Polynomial (Polynomial B)) :
    shiftHom u v (shiftHom (-u) (-v) R) = R := by
  have hh : (shiftHom u v).comp (shiftHom (-u) (-v)) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [shiftHom, Polynomial.taylor_taylor]
    · simp [shiftHom, Polynomial.taylor_apply]
  exact RingHom.congr_fun hh R

end Inverse

end P64C6Weights
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Weights
end UnitOfP64C6Weights

-- Source unit P64C7Lift.lean
section UnitOfP64C7Lift
set_option Elab.async false

-- merged module P64C7Boxes
section Merged_P64C7Boxes
set_option Elab.async false

/-!
# Coefficient boxes in the bounded-pole rank comparison
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Boxes

open P64C6Boxes P64Found

def inputBox (s h q e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box h (fun _ => s) (fun b => e + 1 - q * b)

def broadBox (s h q e : ℕ) : Finset (ℕ × ℕ × ℕ) := inputBox s (h + s) q (e + q * s)

def multiplesBox (s q d e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box s (fun _ => s) (fun b => e + q * s + 1 - (d + q * b))

lemma mem_input (s h q e a b l : ℕ) :
    (a, b, l) ∈ inputBox s h q e ↔ a < s ∧ b < h ∧ q * b + l ≤ e := by
  rw [inputBox, mem_box]
  omega

lemma mem_broad (s h q e a b l : ℕ) :
    (a, b, l) ∈ broadBox s h q e ↔ a < s ∧ b < h + s ∧ q * b + l ≤ e + q * s :=
  mem_input s (h + s) q (e + q * s) a b l

lemma mem_multiples (s q d e a b l : ℕ) :
    (a, b, l) ∈ multiplesBox s q d e ↔ a < s ∧ b < s ∧ d + q * b + l ≤ e + q * s := by
  rw [multiplesBox, mem_box]
  omega

lemma card_input (s h q e : ℕ) :
    (inputBox s h q e).card = ∑ b ∈ Finset.range h, s * (e + 1 - q * b) := card_box _ _ _

lemma card_multiples (s q d e : ℕ) :
    (multiplesBox s q d e).card =
      ∑ b ∈ Finset.range s, s * (e + q * s + 1 - (d + q * b)) := card_box _ _ _

private def liftTag (p : ℕ × ℕ) : ℕ ↪ ℕ × ℕ × ℕ where
  toFun l := (p.1, p.2, l)
  inj' _ _ he := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he

def liftSlice (p : ℕ × ℕ) (L : ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range L).map (liftTag p)

lemma mem_liftSlice (p : ℕ × ℕ) (L a b l : ℕ) :
    (a, b, l) ∈ liftSlice p L ↔ (a, b) = p ∧ l < L := by
  simp only [liftSlice, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨l', hl, he⟩
    have h1 : p.1 = a := congrArg (fun t : ℕ × ℕ × ℕ => t.1) he
    have h2 : p.2 = b := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he
    have h3 : l' = l := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he
    exact ⟨Prod.ext h1.symm h2.symm, h3 ▸ hl⟩
  · rintro ⟨he, hl⟩
    subst p
    exact ⟨l, hl, rfl⟩

def lifted (Λ : Finset (ℕ × ℕ)) (q E : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Λ.biUnion fun p => liftSlice p (E + 1 - q * p.2)

lemma mem_lifted (Λ : Finset (ℕ × ℕ)) (q E a b l : ℕ) :
    (a, b, l) ∈ lifted Λ q E ↔ (a, b) ∈ Λ ∧ q * b + l ≤ E := by
  simp only [lifted, Finset.mem_biUnion, mem_liftSlice]
  constructor
  · rintro ⟨p, hp, he, hl⟩
    subst p
    exact ⟨hp, by change l < E + 1 - q * b at hl; omega⟩
  · rintro ⟨hp, hl⟩
    exact ⟨(a, b), hp, rfl, by change l < E + 1 - q * b; omega⟩

theorem card_lifted (Λ : Finset (ℕ × ℕ)) (q E : ℕ) :
    (lifted Λ q E).card = ∑ p ∈ Λ, (E + 1 - q * p.2) := by
  rw [lifted, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    simp [liftSlice]
  · intro p _ p' _ hne
    apply Finset.disjoint_left.mpr
    rintro ⟨a, b, l⟩ h1 h2
    exact hne (((mem_liftSlice _ _ _ _ _).mp h1).1.symm.trans
      ((mem_liftSlice _ _ _ _ _).mp h2).1)

theorem lifted_lower (Λ : Finset (ℕ × ℕ)) (q E ν : ℕ)
    (hΛ : ∀ p ∈ Λ, p.2 < ν) :
    Λ.card * (E + 1 - q * (ν - 1)) ≤ (lifted Λ q E).card := by
  rw [card_lifted]
  calc Λ.card * (E + 1 - q * (ν - 1)) = ∑ _ ∈ Λ, (E + 1 - q * (ν - 1)) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hmul := Nat.mul_le_mul_left q (show p.2 ≤ ν - 1 by have := hΛ p hp; omega)
      omega

variable {F : Type*} [Field F]

lemma lifted_support (Λ : Finset (ℕ × ℕ)) (q E : ℕ)
    (R : Polynomial (Polynomial (Polynomial F))) (hR : R ∈ supp (lifted Λ q E))
    (a b : ℕ) (hp : (a, b) ∉ Λ) : (R.coeff b).coeff a = 0 := by
  ext l
  exact hR a b l (fun ht => hp ((mem_lifted Λ q E a b l).mp ht).1)

end P64C7Boxes
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Boxes

-- merged module P64C7Lift
section Merged_P64C7Lift
set_option Elab.async false

/-!
# Lifting independent monomials from the fraction field

The WS/HS basis is chosen over `F(Z)`. Its independence implies that the
bounded `F[Z]`-span of the same monomials meets `(U^s,V^s,S)` only at zero.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Lift

open Polynomial P64Found P64C7 P64C7Boxes

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "Frac" => FractionRing (Polynomial F)

noncomputable def toFrac : Tri →+* Polynomial (Polynomial Frac) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) Frac))

lemma toFrac_mem_boxIdeal (s : ℕ) (S R : Tri) (hR : R ∈ boxIdeal s S) :
    toFrac R ∈ boxIdeal s (toFrac S) := by
  classical
  have hmap : Ideal.map toFrac (boxIdeal s S) ≤ boxIdeal s (toFrac S) := by
    rw [boxIdeal, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [toFrac] using U_pow_mem s (toFrac S)
    · simpa [toFrac] using V_pow_mem s (toFrac S)
    · exact S_mem _ _
  exact hmap (Ideal.mem_map_of_mem toFrac hR)

lemma toFrac_atU0 (S : Tri) :
    (toFrac S).map (Polynomial.constantCoeff (R := Frac)) =
      (S.map (Polynomial.constantCoeff (R := Polynomial F))).map (algebraMap (Polynomial F) Frac) := by
  ext b
  simp [toFrac, Polynomial.coeff_map]

lemma toFrac_order (S : Tri) (μ : ℕ) (hS : OrdAtLeast μ S) : OrdAtLeast μ (toFrac S) := by
  intro a b hab
  simp [toFrac, Polynomial.coeff_map, hS a b hab]

lemma toFrac_eq_sum (R : Tri) (Λ : Finset (ℕ × ℕ))
    (hR : ∀ a b, (a, b) ∉ Λ → (R.coeff b).coeff a = 0) :
    toFrac R = ∑ p ∈ Λ, algebraMap (Polynomial F) Frac ((R.coeff p.2).coeff p.1) •
      mono (K := Frac) p.1 p.2 := by
  classical
  rw [← Finset.sum_coe_sort]
  apply Polynomial.ext
  intro b
  apply Polynomial.ext
  intro a
  rw [coeff_sum_mono]
  simp only [toFrac, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  by_cases hp : (a, b) ∈ Λ
  · simp [hp]
  · simp [hp, hR a b hp]

theorem exists_lifted_independent (s μ ν : ℕ) (S : Tri) (R'' : Polynomial (Polynomial F))
    (hS : OrdAtLeast μ S)
    (hS0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) = Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) :
    ∃ Λ : Finset (ℕ × ℕ), (∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) ∧
      (tri s).card - (tri (s - μ)).card ≤ Λ.card ∧
      ∀ q E (R : Tri), R ∈ supp (lifted Λ q E) → R ∈ boxIdeal s S → R = 0 := by
  classical
  let f : Polynomial F →+* Frac := algebraMap (Polynomial F) Frac
  have hf : Function.Injective f := IsFractionRing.injective (Polynomial F) Frac
  have hS0' : (toFrac S).map (Polynomial.constantCoeff (R := Frac)) =
      Polynomial.X ^ ν * R''.map f := by
    rw [toFrac_atU0, hS0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hu' : (R''.map f).coeff 0 ≠ 0 := by
    intro hz
    apply hu
    apply hf
    simpa using hz
  obtain ⟨Λ, hΛ, hcard, hind⟩ := exists_indep_monomials s μ ν (toFrac S) (R''.map f)
    (toFrac_order S μ hS) hS0' hu'
  refine ⟨Λ, hΛ, hcard, ?_⟩
  intro q E R hRT hRJ
  have hm := toFrac_mem_boxIdeal s S R hRJ
  rw [toFrac_eq_sum R Λ (lifted_support Λ q E R hRT)] at hm
  have hz := hind (fun p => f ((R.coeff p.2).coeff p.1)) hm
  apply Polynomial.ext
  intro b
  apply Polynomial.ext
  intro a
  by_cases hp : (a, b) ∈ Λ
  · apply hf
    simpa using hz (a, b) hp
  · exact lifted_support Λ q E R hRT a b hp

end P64C7Lift
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Lift
end UnitOfP64C7Lift

-- Source unit P64C7Multiples.lean
section UnitOfP64C7Multiples
set_option Elab.async false

/-!
# The dimension contribution of multiples of the local equation
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Multiples

open Polynomial P64Found P64C7Boxes P64C7Truncation Module

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma product_covered (S G : Tri) (s h q d e : ℕ) (hY : S.natDegree ≤ h)
    (hW : WtLE 0 q 1 d S) (hG : G ∈ supp (multiplesBox s q d e))
    (a b l : ℕ) (ha : a < s) (hne : c3 (S * G) a b l ≠ 0) :
    (a, b, l) ∈ broadBox s h q e := by
  classical
  by_contra hnot
  apply hne
  rw [c3_mul]
  refine Finset.sum_eq_zero fun bb hbb => Finset.sum_eq_zero fun aa haa =>
    Finset.sum_eq_zero fun ll hll => ?_
  by_cases hs : c3 S aa.1 bb.1 ll.1 = 0
  · simp [hs]
  by_cases hg : c3 G aa.2 bb.2 ll.2 = 0
  · simp [hg]
  have hSb : S.coeff bb.1 ≠ 0 := by
    intro hz
    simp [c3, hz] at hs
  have hb1 : bb.1 ≤ h := (Polynomial.le_natDegree_of_ne_zero hSb).trans hY
  have hp : (aa.2, bb.2, ll.2) ∈ multiplesBox s q d e := by
    by_contra hp
    exact hg (hG aa.2 bb.2 ll.2 hp)
  have hM := (mem_multiples s q d e aa.2 bb.2 ll.2).mp hp
  have hS := hW aa.1 bb.1 ll.1 hs
  have hb := Finset.HasAntidiagonal.mem_antidiagonal.mp hbb
  have hl := Finset.HasAntidiagonal.mem_antidiagonal.mp hll
  have ht : (a, b, l) ∈ broadBox s h q e := by
    apply (mem_broad s h q e a b l).mpr
    refine ⟨ha, by omega, ?_⟩
    rw [← hb, ← hl]
    nlinarith only [hS, hM.2.2]
  exact False.elim (hnot ht)

noncomputable def quotientMap (s : ℕ) (S : Tri) (BT : Finset (ℕ × ℕ × ℕ)) :
    supp (F := F) BT →ₗ[F] (Tri ⧸ residualIdeal s S) :=
  (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.domRestrict (supp BT)

theorem multiples_le_kernel (S : Tri) (s h q d e : ℕ)
    (hS : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S) :
    (multiplesBox s q d e).card ≤
      finrank F (LinearMap.ker (quotientMap s S (broadBox s h q e))) := by
  let BT := broadBox s h q e
  let MT := multiplesBox s q d e
  have hMT : ∀ p ∈ MT, p.1 < s := by
    rintro ⟨a, b, l⟩ hp
    exact ((mem_multiples s q d e a b l).mp hp).1
  have hcov : ∀ G ∈ supp (F := F) MT, ∀ a b l,
      a < s → c3 (S * G) a b l ≠ 0 → (a, b, l) ∈ BT :=
    fun G hG a b l ha hn => product_covered S G s h q d e hY hW hG a b l ha hn
  have hinj := multipleMap_injective S s BT MT hS hMT hcov
  have hsub : LinearMap.range (multipleMap S BT MT) ≤
      LinearMap.ker (quotientMap s S BT) := by
    rintro _ ⟨G, rfl⟩
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mkₐ F _ _ = 0
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (multipleMap_mem S s BT MT hcov G)
  calc MT.card = finrank F (supp (F := F) MT) := (finrank_supp MT).symm
    _ = finrank F (LinearMap.range (multipleMap S BT MT)) :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono hsub

theorem quotient_budget (S : Tri) (s h q d e : ℕ)
    (hS : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S) :
    finrank F (LinearMap.range (quotientMap s S (broadBox s h q e))) +
      (multiplesBox s q d e).card ≤ (broadBox s h q e).card := by
  have hm := multiples_le_kernel S s h q d e hS hY hW
  have hr := LinearMap.finrank_range_add_finrank_ker (quotientMap s S (broadBox s h q e))
  rw [finrank_supp] at hr
  omega

end P64C7Multiples
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C7Multiples

-- Source unit P64C7Residual.lean
section UnitOfP64C7Residual
set_option Elab.async false

-- merged module P64C7Rank
section Merged_P64C7Rank
set_option Elab.async false

/-!
# The bounded-pole count in rank form

The image of `V^s` times the input box and the independent lifted monomials
form disjoint subspaces of the broad-box image. Truncated multiples of `S`
provide the complementary lower bound on its kernel.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Rank

open Polynomial P64Found P64C7 P64C7Boxes P64C7Truncation P64C7Multiples P64C7Lift Module

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma Vpow_support (G : Tri) (s h q e : ℕ) (hG : G ∈ supp (inputBox s h q e)) :
    (Polynomial.X : Tri) ^ s * G ∈ supp (broadBox s h q e) := by
  intro a b l hnot
  unfold c3
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hb
  · apply hG a (b - s) l
    intro hp
    have hm := (mem_input s h q e a (b - s) l).mp hp
    apply hnot
    apply (mem_broad s h q e a b l).mpr
    refine ⟨hm.1, by omega, ?_⟩
    have heq : q * b = q * (b - s) + q * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb]
    omega
  · simp

lemma lifted_subset_broad (Λ : Finset (ℕ × ℕ)) (s h q e ν : ℕ)
    (hΛ : ∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) :
    lifted Λ q (e + q * s) ⊆ broadBox s h q e := by
  rintro ⟨a, b, l⟩ hp
  obtain ⟨hpair, hwt⟩ := (mem_lifted Λ q (e + q * s) a b l).mp hp
  have hb := hΛ (a, b) hpair
  exact (mem_broad s h q e a b l).mpr ⟨hb.1, by omega, hwt⟩

lemma residual_le_box (s : ℕ) (S : Tri) : residualIdeal s S ≤ boxIdeal s S := by
  apply Ideal.span_le.mpr
  intro R hR
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rcases hR with rfl | rfl
  · simpa [U] using U_pow_mem s S
  · exact S_mem _ _

noncomputable def phi (S : Tri) (s h q e : ℕ) :
    supp (F := F) (inputBox s h q e) →ₗ[F] (Tri ⧸ residualIdeal s S) :=
  (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.comp
    ((LinearMap.mulLeft F ((Polynomial.X : Tri) ^ s)).comp (supp (inputBox s h q e)).subtype)

lemma range_phi_le (S : Tri) (s h q e : ℕ) :
    LinearMap.range (phi S s h q e) ≤
      LinearMap.range (quotientMap s S (broadBox s h q e)) := by
  rintro _ ⟨G, rfl⟩
  exact ⟨⟨_, Vpow_support G.1 s h q e G.2⟩, rfl⟩

lemma range_lift_le (S : Tri) (Λ : Finset (ℕ × ℕ)) (s h q e ν : ℕ)
    (hΛ : ∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) :
    LinearMap.range (quotientMap s S (lifted Λ q (e + q * s))) ≤
      LinearMap.range (quotientMap s S (broadBox s h q e)) := by
  rintro _ ⟨G, rfl⟩
  exact ⟨⟨G.1, supp_mono (lifted_subset_broad Λ s h q e ν hΛ) G.2⟩, rfl⟩

lemma lifted_map_injective (S : Tri) (s : ℕ) (LT : Finset (ℕ × ℕ × ℕ))
    (hind : ∀ R ∈ supp (F := F) LT, R ∈ boxIdeal s S → R = 0) :
    Function.Injective (quotientMap s S LT) := by
  apply (injective_iff_map_eq_zero (quotientMap s S LT)).mpr
  intro G hG
  apply Subtype.ext
  apply hind G.1 G.2
  apply residual_le_box s S
  change Ideal.Quotient.mkₐ F _ G.1 = 0 at hG
  rw [Ideal.Quotient.mkₐ_eq_mk] at hG
  exact Ideal.Quotient.eq_zero_iff_mem.mp hG

lemma ranges_disjoint (S : Tri) (s h q e : ℕ) (LT : Finset (ℕ × ℕ × ℕ))
    (hind : ∀ R ∈ supp (F := F) LT, R ∈ boxIdeal s S → R = 0) :
    Disjoint (LinearMap.range (phi S s h q e)) (LinearMap.range (quotientMap s S LT)) := by
  rw [disjoint_iff_inf_le]
  rintro v ⟨⟨G, hG⟩, ⟨L, hL⟩⟩
  have heq : Ideal.Quotient.mkₐ F (residualIdeal s S) L.1 =
      Ideal.Quotient.mkₐ F (residualIdeal s S) ((Polynomial.X : Tri) ^ s * G.1) := hL.trans hG.symm
  simp only [Ideal.Quotient.mkₐ_eq_mk] at heq
  have hd := Ideal.Quotient.eq.mp heq
  have hv : (Polynomial.X : Tri) ^ s * G.1 ∈ boxIdeal s S :=
    Ideal.mul_mem_right _ _ (V_pow_mem s S)
  have hLj : L.1 ∈ boxIdeal s S := by
    have hh := add_mem (residual_le_box s S hd) hv
    simpa only [sub_add_cancel] using hh
  have hzero := hind L.1 L.2 hLj
  rw [Submodule.mem_bot]
  calc v = quotientMap s S LT L := hL.symm
    _ = 0 := by
      change Ideal.Quotient.mkₐ F _ L.1 = 0
      rw [hzero, map_zero]

theorem rank_bound_of_independent (S : Tri) (s h q d e ν : ℕ) (Λ : Finset (ℕ × ℕ))
    (hS : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S)
    (hΛ : ∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s)
    (hind : ∀ R ∈ supp (F := F) (lifted Λ q (e + q * s)), R ∈ boxIdeal s S → R = 0) :
    finrank F (LinearMap.range (phi S s h q e)) + (multiplesBox s q d e).card +
      (lifted Λ q (e + q * s)).card ≤ (broadBox s h q e).card := by
  let L := LinearMap.range (quotientMap s S (lifted Λ q (e + q * s)))
  let V := LinearMap.range (phi S s h q e)
  have hLdim : finrank F L = (lifted Λ q (e + q * s)).card := by
    rw [LinearMap.finrank_range_of_inj (lifted_map_injective S s _ hind), finrank_supp]
  have hdis : Disjoint V L := ranges_disjoint S s h q e _ hind
  have hsup : V ⊔ L ≤ LinearMap.range (quotientMap s S (broadBox s h q e)) :=
    sup_le (range_phi_le S s h q e) (range_lift_le S Λ s h q e ν hΛ)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq V L
  rw [hdis.eq_bot, finrank_bot, add_zero, hLdim] at hd
  have hu := Submodule.finrank_mono hsup
  have hm := quotient_budget S s h q d e hS hY hW
  change finrank F V + (multiplesBox s q d e).card + (lifted Λ q (e + q * s)).card ≤ _
  omega

/-- Theorem DLT in rank form, including the independent-monomial cardinality bound. -/
theorem rank_bound (S : Tri) (s μ ν h q d e : ℕ) (R'' : Polynomial (Polynomial F))
    (hS : OrdAtLeast μ S)
    (hS0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) = Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S) :
    ∃ Λ : Finset (ℕ × ℕ), (∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) ∧
      (tri s).card - (tri (s - μ)).card ≤ Λ.card ∧
      finrank F (LinearMap.range (phi S s h q e)) + (multiplesBox s q d e).card +
        (lifted Λ q (e + q * s)).card ≤ (broadBox s h q e).card := by
  have hR'' : R'' ≠ 0 := by intro hz; simp [hz] at hu
  have hSmap : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0 := by
    rw [hS0]
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hR''
  obtain ⟨Λ, hΛ, hcard, hind⟩ := exists_lifted_independent s μ ν S R'' hS hS0 hu
  exact ⟨Λ, hΛ, hcard, rank_bound_of_independent S s h q d e ν Λ hSmap hY hW hΛ (hind q _)⟩

end P64C7Rank
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Rank

-- merged module P64C7Counts
section Merged_P64C7Counts
set_option Elab.async false

/-!
# A polynomial upper bound for the bounded-pole rank

The leading terms are `s(h-mu)e + (d-q*mu)s²`. The lower-order terms are
bounded without evaluating a coefficient box or dividing a large sum.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Counts

open P64Found P64C7 P64C7Boxes P64C7Rank Module

lemma broad_split (s h q e : ℕ) :
    (broadBox s h q e).card =
      (∑ b ∈ Finset.range s, s * (e + q * s + 1 - q * b)) + (inputBox s h q e).card := by
  rw [broadBox, card_input, Nat.add_comm h s, Finset.sum_range_add, card_input]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [Nat.mul_add]
  omega

theorem broad_budget (s h q d e : ℕ) :
    (broadBox s h q e).card ≤ (multiplesBox s q d e).card +
      (inputBox s h q e).card + s * s * d := by
  have ht : ∀ b ∈ Finset.range s, s * (e + q * s + 1 - q * b) ≤
      s * (e + q * s + 1 - (d + q * b)) + s * d := by
    intro b _
    calc _ ≤ s * ((e + q * s + 1 - (d + q * b)) + d) :=
        Nat.mul_le_mul_left s (by omega)
      _ = _ := by ring
  have hs := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib, ← card_multiples] at hs
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
  rw [broad_split]
  nlinarith

lemma input_upper (s h q e : ℕ) : (inputBox s h q e).card ≤ s * h * (e + 1) := by
  rw [card_input]
  calc _ ≤ ∑ _ ∈ Finset.range h, s * (e + 1) :=
        Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left s (Nat.sub_le _ _)
    _ = _ := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

lemma card_tri_sum (s : ℕ) : (tri s).card = ∑ i ∈ Finset.range s, (i + 1) := by
  have hh := Finset.sum_range_succ' (fun i : ℕ => i) s
  simp only [add_zero] at hh
  rw [card_tri, ← hh, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm s (s + 1)]

lemma triangle_gap_lower (s μ : ℕ) (hμ : μ ≤ s) :
    μ * (s - μ) ≤ (tri s).card - (tri (s - μ)).card := by
  let t := s - μ
  have he : t + μ = s := Nat.sub_add_cancel hμ
  have hc : (tri s).card = (tri t).card + ∑ i ∈ Finset.range μ, (t + i + 1) := by
    conv_lhs => rw [← he, card_tri_sum, Finset.sum_range_add]
    rw [card_tri_sum]
  have hl : μ * t ≤ ∑ i ∈ Finset.range μ, (t + i + 1) := by
    calc μ * t = ∑ _ ∈ Finset.range μ, t := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by omega
  change μ * t ≤ (tri s).card - (tri t).card
  omega

theorem lifted_lower_coarse (Λ : Finset (ℕ × ℕ)) (s μ ν q e : ℕ)
    (hμ : μ ≤ s) (hν : ν ≤ s) (hΛ : ∀ p ∈ Λ, p.2 < ν)
    (hcard : (tri s).card - (tri (s - μ)).card ≤ Λ.card) :
    μ * (s - μ) * (e + q * (s - ν)) ≤ (lifted Λ q (e + q * s)).card := by
  have hbase := lifted_lower Λ q (e + q * s) ν hΛ
  have hsize := (triangle_gap_lower s μ hμ).trans hcard
  have he : q * (s - ν) + q * ν = q * s := by rw [← Nat.mul_add, Nat.sub_add_cancel hν]
  have hm := Nat.mul_le_mul_left q (Nat.sub_le ν 1)
  have hw : e + q * (s - ν) ≤ e + q * s + 1 - q * (ν - 1) := by omega
  exact (Nat.mul_le_mul hsize hw).trans hbase

def upper (s h q d μ ν e : ℕ) : ℕ :=
  s * (h - μ) * e + (d - q * μ) * s * s +
    s * (h + q * μ * ν + q * μ * μ) + μ * μ * e

lemma upper_algebra (s h q d μ ν e r : ℕ) (hμh : μ ≤ h) (hμs : μ ≤ s)
    (hνs : ν ≤ s) (hqd : q * μ ≤ d)
    (hb : r + μ * (s - μ) * (e + q * (s - ν)) ≤ s * h * (e + 1) + s * s * d) :
    r ≤ upper s h q d μ ν e := by
  have he : (upper s h q d μ ν e : ℤ) + (μ * (s - μ) * (e + q * (s - ν)) : ℕ) =
      (s * h * (e + 1) + s * s * d : ℕ) + (q : ℤ) * μ * μ * ν := by
    unfold upper
    push_cast
    rw [Nat.cast_sub hμh, Nat.cast_sub hqd, Nat.cast_sub hμs, Nat.cast_sub hνs]
    push_cast
    ring
  have hb' : (r : ℤ) + (μ * (s - μ) * (e + q * (s - ν)) : ℕ) ≤
      (s * h * (e + 1) + s * s * d : ℕ) := by exact_mod_cast hb
  have hn : (0 : ℤ) ≤ (q : ℤ) * μ * μ * ν := by positivity
  have hr : (r : ℤ) ≤ upper s h q d μ ν e := by omega
  exact_mod_cast hr

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

/-- The leading-coefficient form of DLT, with an explicit finite remainder. -/
theorem rank_upper (S : Tri) (s μ ν h q d e : ℕ) (R'' : Polynomial (Polynomial F))
    (hS : OrdAtLeast μ S)
    (hS0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) = Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S)
    (hμh : μ ≤ h) (hμs : μ ≤ s) (hνs : ν ≤ s) (hqd : q * μ ≤ d) :
    finrank F (LinearMap.range (phi S s h q e)) ≤ upper s h q d μ ν e := by
  obtain ⟨Λ, hΛ, hcard, hrank⟩ := rank_bound S s μ ν h q d e R'' hS hS0 hu hY hW
  have hΛν : ∀ p ∈ Λ, p.2 < ν := fun p hp =>
    lt_of_lt_of_le (hΛ p hp).2 (Nat.min_le_left _ _)
  have hl := lifted_lower_coarse Λ s μ ν q e hμs hνs hΛν hcard
  have hb := broad_budget s h q d e
  have hi := input_upper s h q e
  apply upper_algebra s h q d μ ν e _ hμh hμs hνs hqd
  omega

end P64C7Counts
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Counts

-- merged module P64C7Auxiliary
section Merged_P64C7Auxiliary
set_option Elab.async false

/-!
# A global auxiliary from the residual rank bound

The coefficient restriction maps a globally bounded polynomial to its local
box. A nonzero kernel element gives residual divisibility in the original
line coordinates.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Auxiliary

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Weights P64C6Boxes
  P64C7Truncation P64C7Boxes P64C7Rank Module

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

noncomputable def xLine (x : F) : Tri :=
  Polynomial.C (Polynomial.X - Polynomial.C (Polynomial.C x))

noncomputable def yLine (y : F[X]) : Tri :=
  Polynomial.X - Polynomial.C (Polynomial.C y)

def Residual (R H : Tri) (x : F) (y : F[X]) (s : ℕ) : Prop :=
  ∃ A B : Tri, yLine y ^ s * H = xLine x ^ s * A + R * B

lemma lineShift_degree_le (R : Tri) (x : F) (y : F[X]) :
    (lineShift R x y).natDegree ≤ R.natDegree := by
  change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree ≤ R.natDegree
  exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)

noncomputable def restriction (x : F) (y : F[X]) (D W q e h s : ℕ) :
    supp (F := F) (auxiliary D W q e h) →ₗ[F] supp (F := F) (inputBox s h q e) :=
  LinearMap.codRestrict (supp (inputBox s h q e))
    ((cut (inputBox s h q e)).comp
      ((P64C6Flat.lineShiftLM x y).comp (supp (auxiliary D W q e h)).subtype))
    (fun H => cut_mem _ _)


lemma shift_covered (x : F) (y : F[X]) (D W q e h s : ℕ)
    (hy : y.natDegree ≤ q) (H : Tri) (hH : H ∈ supp (auxiliary D W q e h)) :
    ∀ a b l, a < s → c3 (lineShift H x y) a b l ≠ 0 →
      (a, b, l) ∈ inputBox s h q e := by
  intro a b l ha hn
  have hne : H ≠ 0 := by
    intro hz
    simp [hz, lineShift, Polynomial.Bivariate.shift, c3] at hn
  have hc := auxiliary_caps D W q e h hne hH
  have hw := lineShift_weight H x y q e hc.2.2 hy a b l hn
  have hb0 : (lineShift H x y).coeff b ≠ 0 := by
    intro hz
    simp [c3, hz] at hn
  have hb := (Polynomial.le_natDegree_of_ne_zero hb0).trans (lineShift_degree_le H x y)
  exact (mem_input s h q e a b l).mpr ⟨ha, hb.trans_lt hc.2.1, by simpa using hw⟩

lemma residual_of_mem (R H : Tri) (x : F) (y : F[X]) (s : ℕ)
    (hm : (Polynomial.X : Tri) ^ s * lineShift H x y ∈ residualIdeal s (lineShift R x y)) :
    Residual R H x y s := by
  obtain ⟨A, B, he⟩ := Ideal.mem_span_pair.mp hm
  let inv := shiftHom (-(Polynomial.C x)) (-y)
  have hi (G : Tri) : inv (lineShift G x y) = G := by
    change shiftHom (-(Polynomial.C x)) (-y) (shiftHom (Polynomial.C x) y G) = G
    simpa [inv] using shiftHom_inverse (-(Polynomial.C x)) (-y) G
  have hx : inv (U : Tri) = xLine x := by
    simp [inv, U, xLine, shiftHom, Polynomial.taylor_apply, sub_eq_add_neg]
  have hv : inv (Polynomial.X : Tri) = yLine y := by
    simp [inv, yLine, shiftHom, Polynomial.taylor_apply, sub_eq_add_neg]
  have he' := congrArg inv he
  simp only [map_add, map_mul, map_pow, hi, hx, hv] at he'
  exact ⟨inv A, inv B, by simpa only [mul_comm] using he'.symm⟩

/-- The finite DLT dimension inequality gives a bounded, nonzero residual auxiliary. -/
theorem exists_auxiliary (R : Tri) (x : F) (y : F[X]) (D W q e h d s μ ν : ℕ)
    (R'' : Polynomial (Polynomial F)) (hy : y.natDegree ≤ q)
    (hRμ : OrdGE R x y μ)
    (hR0 : (lineShift R x y).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : R.natDegree ≤ h) (hW : WtLE 0 q 1 d R)
    (hμh : μ ≤ h) (hμs : μ ≤ s) (hνs : ν ≤ s) (hqd : q * μ ≤ d)
    (hdim : P64C7Counts.upper s h q d μ ν e < (auxiliary D W q e h).card) :
    ∃ H : Tri, H ≠ 0 ∧ P64Caps.Weighted.weightedSupportDegree H D ≤ W ∧
      H.natDegree < h ∧ WtLE 0 q 1 e H ∧ Residual R H x y s := by
  classical
  let S := lineShift R x y
  let f := (phi S s h q e).comp (restriction x y D W q e h s)
  have hr := P64C7Counts.rank_upper S s μ ν h q d e R'' hRμ hR0 hu
    ((lineShift_degree_le R x y).trans hY) (lineShift_weight R x y q d hW hy)
    hμh hμs hνs hqd
  have hf : finrank F (LinearMap.range f) ≤ P64C7Counts.upper s h q d μ ν e :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hr
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hz
    have he := f.finrank_range_add_finrank_ker
    rw [hz, finrank_bot, add_zero, finrank_supp] at he
    omega
  obtain ⟨H, hH, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hn' : H.1 ≠ 0 := fun hz => hn (Subtype.ext hz)
  have hc := auxiliary_caps D W q e h hn' H.2
  refine ⟨H.1, hn', hc.1, hc.2.1, hc.2.2, residual_of_mem R H.1 x y s ?_⟩
  have hm : (Polynomial.X : Tri) ^ s * cut (inputBox s h q e) (lineShift H.1 x y) ∈
      residualIdeal s S := by
    change Ideal.Quotient.mkₐ F _ _ = 0 at hH
    rw [Ideal.Quotient.mkₐ_eq_mk] at hH
    exact Ideal.Quotient.eq_zero_iff_mem.mp hH
  obtain ⟨A, hA⟩ := U_pow_dvd_sub_cut s (inputBox s h q e) (lineShift H.1 x y)
    (shift_covered x y D W q e h s hy H.1 H.2)
  have hd : lineShift H.1 x y - cut (inputBox s h q e) (lineShift H.1 x y) ∈
      residualIdeal s S := by
    rw [hA]
    exact Ideal.mul_mem_right _ _ (residual_U_mem s S)
  have ht := add_mem (Ideal.mul_mem_left _ ((Polynomial.X : Tri) ^ s) hd) hm
  simpa only [mul_sub, sub_add_cancel] using ht

end P64C7Auxiliary
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Auxiliary

-- merged module P64C7Residual
section Merged_P64C7Residual
set_option Elab.async false

/-!
# Residual divisibility along the finite flow

At a point missing from a curve, the vertical factor has constant coefficient
coprime to the horizontal prime. Coefficient induction cancels that factor
without constructing an infinite implicit-function solution.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Residual

open Polynomial P64C6Coordinates P64C7Auxiliary BCHKSSubstitutionVanish

section Cancellation

variable {B : Type*} [CommRing B] [IsDomain B]

theorem cancel_coefficients (π : B) (hπ : Prime π) (s m : ℕ)
    (g h : PowerSeries B) (hunit : ¬ π ∣ PowerSeries.constantCoeff g)
    (hprod : ∀ ρ ≤ m, π ^ s ∣ PowerSeries.coeff ρ (g * h)) :
    ∀ ρ ≤ m, π ^ s ∣ PowerSeries.coeff ρ h := by
  classical
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | ind ρ ih =>
    intro hρ
    have hsum : π ^ s ∣ ∑ p ∈ (Finset.antidiagonal ρ).erase (0, ρ),
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h := by
      apply Finset.dvd_sum
      intro p hp
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      have he := Finset.mem_antidiagonal.mp hp
      have hlt : p.2 < ρ := by
        by_contra hn
        apply hne
        apply Prod.ext <;> omega
      exact dvd_mul_of_dvd_right (ih p.2 hlt (hlt.le.trans hρ)) _
    have hh := hprod ρ hρ
    rw [PowerSeries.coeff_mul,
      ← Finset.sum_erase_add _ _ (show (0, ρ) ∈ Finset.antidiagonal ρ by simp)] at hh
    have hc : π ^ s ∣ PowerSeries.coeff 0 g * PowerSeries.coeff ρ h := by
      simpa only [add_sub_cancel_left] using dvd_sub hh hsum
    exact hπ.pow_dvd_of_dvd_mul_left s
      (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hunit) hc

end Cancellation

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma theta_xLine (R : Tri) (P : F[X]) (x z : F) (m : ℕ) :
    theta R P z m (xLine x) = PowerSeries.C (Polynomial.X - Polynomial.C x) := by
  rw [theta_eq_curveEval]
  simp [xLine, reorder, P64C6Res.curveEval, P64C6Flow.Ev,
    Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_C_C]

lemma triEval_yLine (P y : F[X]) (z : F) :
    triEval (yLine y) z P = P - Polynomial.C (y.eval z) := by
  simp [yLine, triEval, specializeZ]

/-- A residual auxiliary contributes the full horizontal multiplicity at a missing point. -/
theorem theta_residual_order (R H : Tri) (x z : F) (P y : F[X]) (s m ρ : ℕ)
    (hflat : Residual R H x y s) (hmiss : P.eval x ≠ y.eval z)
    (hcurve : triEval R z P = 0) (hρ : ρ ≤ m) :
    (Polynomial.X - Polynomial.C x) ^ s ∣ PowerSeries.coeff ρ (theta R P z m H) := by
  obtain ⟨A, B, he⟩ := hflat
  let π : F[X] := Polynomial.X - Polynomial.C x
  let g := theta R P z m (yLine y) ^ s
  have hunit : ¬ π ∣ PowerSeries.constantCoeff g := by
    rw [Polynomial.dvd_iff_isRoot]
    change ¬ Polynomial.eval x (PowerSeries.constantCoeff g) = 0
    dsimp [g]
    rw [map_pow, constantCoeff_theta, triEval_yLine]
    simpa using pow_ne_zero s (sub_ne_zero.mpr hmiss)
  apply cancel_coefficients π (Polynomial.prime_X_sub_C x) s m g (theta R P z m H) hunit
    (fun k hk => ?_) ρ hρ
  have hmul : (PowerSeries.X : PowerSeries (F[X])) ^ (m + 1) ∣ theta R P z m (R * B) := by
    rw [map_mul]
    exact dvd_mul_of_dvd_left (theta_self R P z m hcurve) _
  have hz := PowerSeries.X_pow_dvd_iff.mp hmul k (by omega)
  have ht := congrArg (theta R P z m) he
  rw [map_mul, map_pow, map_add, map_mul, map_pow, theta_xLine] at ht
  change g * theta R P z m H = _ at ht
  rw [ht, map_add, hz, add_zero, ← map_pow, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

end P64C7Residual
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Residual
end UnitOfP64C7Residual
