import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Ndom

private theorem cancel_2047 (x y : K) (xn : x ≠ 0) (yn : y ≠ 0)
    (eq : x^2047 = y^2047) : x = y := by
  have cp : Nat.Coprime (Nat.card Kˣ) 2047 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, show Fintype.card K = 2^192 from BF64.card_ext3]
    decide
  have h : Units.mk0 x xn = Units.mk0 y yn := by
    apply (powCoprime cp).injective
    rw [powCoprime_apply, powCoprime_apply]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact eq
  exact congrArg Units.val h

private theorem too_few_values (Y₁ : K[X]) (dy : Y₁.natDegree = 1024)
    (u v : K) (vn : v ≠ 0)
    (eq : ∀ i : I, u * Y₁.eval (BinaryIRSProfile.domain i) +
      v * (Y₁.eval (BinaryIRSProfile.domain i))^2048 = 0) : False := by
  let f (i : I) := Y₁.eval (BinaryIRSProfile.domain i)
  have root (i : I) (n : f i ≠ 0) : v * (f i)^2047 = -u := by
    apply mul_right_cancel₀ n
    rw [mul_assoc, ← pow_succ, neg_mul]
    exact eq_neg_of_add_eq_zero_right (eq i)
  have two : ∃ a : K, ∀ i, f i = 0 ∨ f i = a := by
    by_cases some : ∃ i, f i ≠ 0
    · obtain ⟨i,hi⟩ := some
      refine ⟨f i, fun j => or_iff_not_imp_left.mpr fun hj => ?_⟩
      exact cancel_2047 _ _ hj hi (mul_left_cancel₀ vn ((root j hj).trans (root i hi).symm))
    · exact ⟨0, fun j => Or.inl (by by_contra h; exact some ⟨j,h⟩)⟩
  obtain ⟨a,ha⟩ := two
  have h : Y₁ * (Y₁-C a) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ BinaryIRSProfile.domain.injective
    · intro i
      rw [eval_mul, eval_sub, eval_C]
      change f i * (f i - a) = 0
      rcases ha i with t | t
      · rw [t, zero_mul]
      · rw [t, sub_self, mul_zero]
    · have d := natDegree_mul_le (p:=Y₁) (q:=Y₁-C a)
      rw [natDegree_sub_C, dy] at d
      rw [BinaryIRSProfile.card_index]
      omega
  rcases mul_eq_zero.mp h with h|h
  · rw [h,natDegree_zero] at dy
    contradiction
  · rw [sub_eq_zero.mp h, natDegree_C] at dy
    contradiction

private theorem source_not_square (M J e Y₁ : K[X]) (γ : K) (en : e ≠ 0) (gn : γ ≠ 0)
    (de : e.natDegree = 0) (dy : Y₁.natDegree = 1024)
    (dm : M.natDegree = 2097152) (du : IsUnit M.derivative)
    (roots : ∀ i : I, M.eval (BinaryIRSProfile.domain i) = 0)
    (src : M * e^2048 = C γ * Y₁ + J^2048) : (J * e * Y₁).derivative ≠ 0 := by
  have mn : M ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at dm
    contradiction
  have dj : J.natDegree = 1024 := by
    have dm' : (M * e^2048).natDegree = 2097152 := by
      rw [natDegree_mul mn (pow_ne_zero _ en), natDegree_pow, de, dm]
    have diff : (C γ * Y₁).natDegree < (M * e^2048).natDegree := by
      rw [natDegree_C_mul gn, dy, dm']
      decide
    have l := natDegree_sub_eq_left_of_natDegree_lt diff
    have form : M * e^2048 - C γ * Y₁ = J^2048 := by rw [src, add_sub_cancel_left]
    rw [form, natDegree_pow, dm'] at l
    omega
  have eu : IsUnit e := by
    obtain ⟨x, rfl⟩ := natDegree_eq_zero.mp de
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp en))
  have sq (p : K[X]) : (p^2048).derivative = 0 := by
    rw [show (2048:ℕ) = 1024*2 by decide, pow_mul, pow_two, derivative_mul,
      mul_comm (derivative _)]
    exact CharTwo.add_self_eq_zero _
  have yu : IsUnit Y₁.derivative := by
    have dst := congrArg derivative src
    rw [derivative_mul, sq, mul_zero, add_zero, derivative_add, derivative_C_mul, sq, add_zero] at dst
    apply isUnit_of_mul_isUnit_right (x := C γ)
    rw [← dst]
    exact du.mul (eu.pow _)
  intro zero
  rw [derivative_mul] at zero
  have div : Y₁ ∣ J := by
    apply eu.dvd_mul_right.mp
    apply yu.dvd_mul_right.mp
    rw [eq_neg_of_add_eq_zero_right zero, dvd_neg]
    exact dvd_mul_left _ _
  obtain ⟨k, hk⟩ := div
  have kn : k ≠ 0 := by
    intro h
    rw [hk,h,mul_zero,natDegree_zero] at dj
    contradiction
  have dk : k.natDegree = 0 := by
    have yn : Y₁ ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at dy
      contradiction
    rw [hk, natDegree_mul yn kn,dy] at dj
    omega
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp dk
  have bn := C_ne_zero.mp (hb.symm ▸ kn : (C b : K[X]) ≠ 0)
  apply too_few_values Y₁ dy γ (b^2048) (pow_ne_zero _ bn)
  intro i
  have h := congrArg (eval (BinaryIRSProfile.domain i)) src
  rw [hk, ← hb, eval_mul, roots, zero_mul, eval_add, eval_mul, eval_C, eval_pow, eval_mul,
    eval_C, mul_pow, mul_comm _ (b^2048)] at h
  exact h.symm

theorem terminal_separable512_6422 (J e Y₁ : K[X]) (γ : K) (en : e ≠ 0) (gn : γ ≠ 0)
    (de : e.natDegree = 0) (dy : Y₁.natDegree = 1024)
    (src : Ndom * e^2048 = C γ * Y₁ + J^2048) : (J * e * Y₁).derivative ≠ 0 := by
  have du : IsUnit Ndom.derivative := by
    rw [locator_structure.1]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr locator_structure.2.1)
  exact source_not_square Ndom J e Y₁ γ en gn de dy locator_degree du locator_root src

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
