import ProximityPrize.SubmissionLower.CropWeight
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial

variable {R K : Type*} [CommRing R] [Field K]

/-- Numerators of the inverse triangular substitution at the scaled variables. -/
def nums (H A B G D E : R) : Fin 3 → J R :=
  let z₀ : J R := MvPolynomial.X 0 - C G
  let z₁ : J R := MvPolynomial.X 1 - C A * z₀ - C H * C D
  let z₂ : J R := MvPolynomial.X 2 - C A * z₁ - C B * C H * z₀ - C H ^ 2 * C E
  ![z₀,z₁,z₂]

def back (φ : R →+* K) (b : K) (z : Fin 3 → J R) : J R →+* J K :=
  eval₂Hom (C.comp φ) (fun j => C b ^ (j.val + 1) * MvPolynomial.map φ (z j))

theorem back_monomial (φ : R →+* K) (b : K) (z : Fin 3 → J R) (e : Exp) (a : R) :
    back φ b z (monomial e a) = C b ^ wt e *
      MvPolynomial.map φ (C a * z 0 ^ e 0 * z 1 ^ e 1 * z 2 ^ e 2) := by
  rw [mon_eq]
  simp only [back, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
    MvPolynomial.map_C, wt, pow_add, pow_mul]
  norm_num
  ring

theorem integral (φ : R →+* K) (H : R) (b : K) (hb : φ H * b = 1)
    (z : Fin 3 → J R) {Q : J R} {L : ℕ} (hQ : small Q L) (hd : C (H^L) ∣ Q) :
    ∃ U : J R, MvPolynomial.map φ U = back φ b z Q := by
  classical
  have hc : (C b : J K) * C (φ H) = 1 := by rw [mul_comm, ← map_mul, hb, map_one]
  have hterm (e : Exp) (he : e ∈ Q.support) :
      ∃ T : J R, MvPolynomial.map φ T = back φ b z (monomial e (Q.coeff e)) := by
    obtain ⟨V,hV⟩ := hd
    have hcoeff : Q.coeff e = H^L * V.coeff e := by rw [hV,coeff_C_mul]
    let B := C (V.coeff e) * z 0 ^ e 0 * z 1 ^ e 1 * z 2 ^ e 2
    refine ⟨C (H^(L-wt e)) * B,?_⟩
    have hsplit : (C (φ H) : J K)^L =
        C (φ H) ^ wt e * C (φ H) ^ (L-wt e) := by
      rw [← pow_add, Nat.add_sub_of_le (hQ _ he)]
    have hpow : (C b : J K)^wt e * C (φ H)^wt e = 1 :=
      by rw [← mul_pow,hc,one_pow]
    have hmul := congrArg (fun x => x * (C (φ H) ^ (L-wt e) * MvPolynomial.map φ B)) hpow
    rw [back_monomial,hcoeff]
    simp only [B, map_mul, map_pow, MvPolynomial.map_C] at hmul ⊢
    rw [hsplit]
    linear_combination -hmul
  choose! T hT using hterm
  refine ⟨∑ e ∈ Q.support, T e,?_⟩
  rw [map_sum, Finset.sum_congr rfl hT, ← map_sum, ← Q.as_sum]

private theorem calc0 {a b : R} (h : a*b = 1) (x g : R) : a*(b*(x-g))+g=x := by
  linear_combination (x-g) * h
private theorem calc1 {a b : R} (h : a*b = 1) (x z d t : R) :
    a*(b^2*(x-t*z-a*d)) + t*(b*z) + d = b*x := by
  linear_combination (b*(x-t*z-a*d)-d) * h
private theorem calc2 {a b : R} (h : a*b = 1) (x z y e t u : R) :
    a*(b^3*(x-t*y-u*a*z-a^2*e)) + t*(b^2*y) + u*(b*z) + e = b^2*x := by
  linear_combination (b^2*(x-t*y-u*a*z-a^2*e)-u*b*z-(1+a*b)*e) * h

theorem back_fwd_x (φ : R →+* K) (H A B G D E : R) (b : K) (hb : φ H * b = 1)
    (i : Fin 3) :
    back φ b (nums H A B G D E) (fwd H A B G D E (MvPolynomial.X i)) = C b ^ i.val * MvPolynomial.X i := by
  have hc : (C (φ H) : J K) * C b = 1 := by rw [← map_mul, hb, map_one]
  fin_cases i <;>
    simp only [fwd, eval₂Hom_X', transform, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, back, map_add, map_mul,
      eval₂Hom_C, RingHom.comp_apply, nums, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
      map_pow] <;> norm_num
  · exact calc0 hc _ _
  · exact calc1 hc _ _ _ _
  · exact calc2 hc _ _ _ _ _ _

theorem back_fwd_coeff (φ : R →+* K) (H A B G D E : R) (b : K) (hb : φ H * b = 1)
    (P : J R) (e : Exp) :
    (back φ b (nums H A B G D E) (fwd H A B G D E P)).coeff e =
      b ^ idx e * φ (P.coeff e) := by
  classical
  have hm (m : Exp) (a : R) :
      back φ b (nums H A B G D E) (fwd H A B G D E (monomial m a)) =
      monomial m (b ^ idx m * φ a) := by
    have hC : back φ b (nums H A B G D E) (fwd H A B G D E (C a)) = C (φ a) := by
      simp only [fwd, back, eval₂Hom_C, RingHom.comp_apply]
    rw [mon_eq,mon_eq]
    simp only [map_mul, map_pow, back_fwd_x φ H A B G D E b hb, hC, idx, pow_add, pow_mul]
    norm_num
    ring
  conv_lhs => rw [P.as_sum, map_sum, map_sum, coeff_sum]
  simp_rw [hm,coeff_monomial]
  by_cases he : e ∈ P.support
  · simp [he]
  · simp [he,notMem_support_iff.mp he]

theorem div_of_fwd [IsDomain R] (H A B G D E : R) (hH : H ≠ 0)
    {P : J R} {L : ℕ} (hP : small P L) (hd : C (H ^ L) ∣ fwd H A B G D E P)
    (e : Exp) : H ^ idx e ∣ P.coeff e := by
  let φ := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  let b := (φ H)⁻¹
  have hb : φ H * b = 1 := mul_inv_cancel₀ ((map_ne_zero_iff φ hinj).mpr hH)
  obtain ⟨Q,hQ⟩ := integral φ H b hb (nums H A B G D E) (fwd_small _ _ _ _ _ _ hP) hd
  refine ⟨Q.coeff e,hinj ?_⟩
  have h := congrArg (fun T : J (FractionRing R) => T.coeff e) hQ
  change (MvPolynomial.map φ Q).coeff e = _ at h
  rw [coeff_map,back_fwd_coeff _ _ _ _ _ _ _ _ hb] at h
  rw [map_mul,map_pow,h,← mul_assoc,← mul_pow,hb,one_pow,one_mul]

end
end Atlas71.Crop.Pole
