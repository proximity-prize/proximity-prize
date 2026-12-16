import ProximityPrize.SubmissionBinaryLower.QuarticResidue6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial B6401ContactKerD B6401ResLineOrd B6407SeedResidue P64LineOrder BCHKSSubstitutionVanish

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X

private theorem spatial_preserves_div (m r n : ℕ) (p : Polynomial K[X])
    (h : X^n∣p) : X^n∣spatial m r p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  simp [h j hj]

private theorem minorCoeff_div (m r s i j : ℕ) (a b : Polynomial K[X])
    (h₁ : X^i∣a) (h₂ : X^j∣b) : X^(i+j)∣minorCoeff m r s a b := by
  rw [minorCoeff,pow_add]
  exact dvd_sub
    (mul_dvd_mul (spatial_preserves_div m r i a h₁) (spatial_preserves_div m s j b h₂))
    (mul_dvd_mul (spatial_preserves_div m s i a h₁) (spatial_preserves_div m r j b h₂))

private theorem quadratic_order (b c : Polynomial K[X]) {n : ℕ}
    (h₀ : X^n∣c) (h₂ : X^(n-2)∣b) : BiOrdGE (quadratic b c) n := by
  rw [X_pow_dvd_iff] at h₀ h₂
  intro a j h
  rcases eq_or_ne j 0 with rfl | j0
  · simpa [quadratic] using h₀ a (by omega)
  rcases eq_or_ne j 2 with rfl | j2
  · simpa [quadratic] using h₂ a (by omega)
  simp [quadratic,coeff_C_of_ne_zero j0,j2]

private theorem quadratic_space (b c : Polynomial K[X]) {n : ℕ}
    (h₀ : X^n∣c) (h₂ : X^n∣b) : C (X^n : Polynomial K[X])∣quadratic b c := by
  unfold quadratic
  let hom : Polynomial K[X]→+*BiPoly (Polynomial K) := C
  have c0 := _root_.map_dvd hom h₀
  have c2 := _root_.map_dvd hom h₂
  exact dvd_add c0 (dvd_mul_of_dvd_left c2 _)

def missOrder (k : ℕ) : ℕ := if k=2 then 1 else if k=3 then 2 else 0
def fitOrder (k : ℕ) : ℕ := (2*k-1)+(2*k-1-4)

private theorem fit_sub_two (k : ℕ) :
    fitOrder k-2=(2*k-1)-4+((2*k-1)-2) := by unfold fitOrder; omega

private theorem miss_bounds (k : ℕ) (hk : k≤3) :
    missOrder k≤(2*k-1)-4+(2*k-1) ∧ missOrder k≤(2*k-1)-4+((2*k-1)-2) := by
  interval_cases k <;> decide

theorem local_minor (m r s k : ℕ) (kcap : k≤3) (x : K) (y : K[X])
    (hy : Sparse m (y^2)) (a b c : Polynomial K[X])
    (h : BiOrdGE (lineShiftHom x y (quartic a b c)) (2*k-1)) :
    OrdGE (minor m r s (quartic a b c)) x y (fitOrder k) ∧
      C (X^(missOrder k) : Polynomial K[X])∣lineShiftHom x y (minor m r s (quartic a b c)) := by
  let A := translateX x a
  let B := translateX x b
  let C' := translateX x c+C (y^2)*translateX x b+C (y^4)*translateX x a
  let n := 2*k-1
  rw [shift_quartic] at h
  have dA : X^(n-4)∣ A := by
    rw [X_pow_dvd_iff]
    intro i hi
    simpa only [quartic_four] using h i 4 (by omega)
  have dB : X^(n-2)∣B := by
    rw [X_pow_dvd_iff]
    intro i hi
    simpa only [quartic_two] using h i 2 (by omega)
  have dC : X^n∣C' := by
    rw [X_pow_dvd_iff]
    intro i hi
    simpa only [quartic_zero] using h i 0 (by omega)
  have shift := shift_minor m r s x y hy a b c
  have cb := minorCoeff_div m r s _ _ A B dA dB
  have cc := minorCoeff_div m r s _ _ A C' dA dC
  constructor
  · change BiOrdGE (lineShiftHom x y (minor m r s (quartic a b c))) (fitOrder k)
    rw [shift]
    apply quadratic_order
    · change X^(fitOrder k)∣minorCoeff m r s A C'
      rwa [show fitOrder k=n-4+n by unfold fitOrder n; omega]
    · change X^(fitOrder k-2)∣minorCoeff m r s A B
      rw [fit_sub_two]
      exact cb
  · rw [shift]
    obtain ⟨e1,e2⟩ := miss_bounds k kcap
    have m₀ : (X : Polynomial K[X])^(missOrder k)∣minorCoeff m r s A C' :=
      (pow_dvd_pow _ e1).trans cc
    have m₂ : (X : Polynomial K[X])^(missOrder k)∣minorCoeff m r s A B :=
      (pow_dvd_pow _ e2).trans cb
    exact quadratic_space (minorCoeff m r s A B) (minorCoeff m r s A C') m₀ m₂

theorem miss_root (G : BiPoly (Polynomial K)) (x z : K) (y P : K[X]) (n : ℕ)
    (shift : C (X^n : Polynomial K[X])∣lineShiftHom x y G)
    (nonzero : triEval G z P≠0) :
    n≤(triEval G z P).rootMultiplicity x := by
  let M := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  have reduced := _root_.map_dvd M shift
  have dvd : C (X^n : K[X])∣specializeZ (lineShift G x y) z := by
    simpa only [M,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      specializeZ,lineShiftHom_apply] using reduced
  have comp : X^n∣(triEval G z P).comp (X+C x) := by
    have eq := specializeZ_shift G (C x) y z
    rw [eval_C] at eq
    have ident := comp_eval_eq_shift_eval_tail (specializeZ G z) P x (y.eval z)
    rw [←eq] at ident
    have identical : (triEval G z P).comp (X+C x) =
        (specializeZ (lineShift G x y) z).eval (P.comp (X+C x)-C (y.eval z)) := ident
    rw [identical]
    simpa only [coe_evalRingHom,eval_C] using
      _root_.map_dvd (evalRingHom (P.comp (X+C x)-C (y.eval z))) dvd
  rw [Polynomial.rootMultiplicity_eq_rootMultiplicity]
  have ne : (triEval G z P).comp (X+C x)≠0 :=
    Polynomial.comp_X_add_C_eq_zero_iff.not.mpr nonzero
  rw [Polynomial.le_rootMultiplicity_iff ne]
  simpa using comp

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
