import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.ProjNoetherP27000
import ProximityPrize.SubmissionLower.P2CechCore7000
import ProximityPrize.SubmissionLower.P2CechSerre7000
import ProximityPrize.SubmissionLower.SurfaceAsympRR7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Hodge Index Theorem on Smooth Projective Surfaces (`P2CechHodge7000.lean`)

Completes Milestone `M5-3` by combining:
1. Projective Noether normalization `π : S → P²` (`ProjNoetherP27000`),
2. 3-chart Čech cohomology and direct Laurent-series `H²` duality
   `h²(O_S(E)) ≤ h⁰(O_S(M - E))` (`P2CechCore7000`, `P2CechSerre7000`),
3. Exact bilinear and quadratic surface Riemann-Roch (`SurfaceAsympRR7000`),

to prove:
- `inter_self_nonpos_of_inter_hyperplane_zero`: `D · H₀ = 0 → D · D ≤ 0`,
- `hodge_index`: **Hodge Index Theorem** (`H · H > 0 → D · H = 0 → D · D ≤ 0`),
- `inter_self_nonpos_of_perp_AB`: negative semidefiniteness of the intersection pairing on
  `{A, B}^⊥` (`A² = B² = 0, A · B > 0, D · A = D · B = 0 → D² ≤ 0`),
- `hodge_perp_AB_form_nonpos` and `inter_self_le_two_mul_AB_div`: rational quadratic form
  versions on `Div(S) ⊗ ℚ` ready for `IsolatedJet22J7000` (`M5-4`).
-/

namespace P2CechHodge7000

noncomputable section

open scoped BigOperators Classical
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000 P2CechSerre7000
open SurfaceAsympRR7000

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-! ## Section 1: Hyperplane Positivity and Vanishing of `H⁰(±nD)` -/

/-- Any effective divisor `E ≥ 0` satisfies `E · H₀ ≥ 0`, and `E · H₀ = 0` forces `E = 0`. -/
lemma effective_inter_hyperplane_nonneg {S : SmoothProjSurface C K} (π : P2Projection S)
    {E : S.Div} (hE : ∀ D', 0 ≤ E D') :
    0 ≤ inter S E (π.hyperplaneDiv 0) := by
  have hexp : inter S E (π.hyperplaneDiv 0) =
      ∑ D' ∈ E.support, E D' * inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1) := by
    rw [inter_comm]
    conv_lhs => arg 2; rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [show Finsupp.single D' (E D') = E D' • Finsupp.single D' (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  rw [hexp]
  exact Finset.sum_nonneg fun D' _ =>
    mul_nonneg (hE D') (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D'))

/-- An effective divisor `E ≥ 0` with `E · H₀ = 0` is identically zero. -/
lemma effective_eq_zero_of_inter_hyperplane_zero {S : SmoothProjSurface C K} (π : P2Projection S)
    {E : S.Div} (hE : ∀ D', 0 ≤ E D') (h0 : inter S E (π.hyperplaneDiv 0) = 0) :
    E = 0 := by
  ext D'
  by_contra hne
  have hne' : E D' ≠ 0 := by simpa using hne
  have hmem : D' ∈ E.support := Finsupp.mem_support_iff.mpr hne'
  have hpos_coeff : 1 ≤ E D' := by have := hE D'; omega
  have hpos_int : 1 ≤ inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1) :=
    Int.add_one_le_iff.mpr (π.inter_hyperplaneDiv_primeDiv_pos D')
  have hexp : inter S E (π.hyperplaneDiv 0) =
      ∑ D'' ∈ E.support, E D'' * inter S (π.hyperplaneDiv 0) (Finsupp.single D'' 1) := by
    rw [inter_comm]
    conv_lhs => arg 2; rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D'' _ => ?_
    rw [show Finsupp.single D'' (E D'') = E D'' • Finsupp.single D'' (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  have hnonneg : ∀ D'' ∈ E.support,
      0 ≤ E D'' * inter S (π.hyperplaneDiv 0) (Finsupp.single D'' 1) := fun D'' _ =>
    mul_nonneg (hE D'') (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D''))
  have hterm : 1 ≤ E D' * inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1) :=
    one_le_mul_of_one_le_of_one_le hpos_coeff hpos_int
  have hsum := Finset.single_le_sum hnonneg hmem
  linarith

/-- If `D · H₀ = 0` and `D · D ≠ 0`, then `L(k • D) = ⊥` (hence `h⁰(O_S(k • D)) = 0`)
for every nonzero integer `k : ℤ`. -/
lemma finrank_H0_eq_zero_of_inter_hyperplane_zero {S : SmoothProjSurface C K} (π : P2Projection S)
    {D : S.Div} (hDH : inter S D (π.hyperplaneDiv 0) = 0) (hDD : inter S D D ≠ 0)
    {k : ℤ} (hk : k ≠ 0) :
    Module.finrank C (P2Coh.H0 (OSheaf π (k • D))) = 0 := by
  rw [finrank_H0_OSheaf π (k • D)]
  have hbot : divSpace S (k • D) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    by_contra hf0
    have hE_eff : ∀ D', 0 ≤ (k • D + S.principalDiv f) D' := fun D' => by
      have hord := (mem_divSpace_iff.mp hf).resolve_left hf0 D'
      rw [Finsupp.add_apply, S.principalDiv_apply hf0]
      omega
    have hE_int : inter S (k • D + S.principalDiv f) (π.hyperplaneDiv 0) = 0 := by
      rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
        hDH, mul_zero, zero_add, inter_principalDiv_left S f]
    have hE_zero : k • D + S.principalDiv f = 0 :=
      effective_eq_zero_of_inter_hyperplane_zero π hE_eff hE_int
    have hkD : k • D = -S.principalDiv f := eq_neg_of_add_eq_zero_left hE_zero
    have hsq : inter S (k • D) (k • D) = 0 := by
      rw [hkD, map_neg, inter_principalDiv_right S _ f, neg_zero]
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hsq
    have hk2 : k * k ≠ 0 := mul_ne_zero hk hk
    exact hDD (mul_left_cancel₀ hk2 (by linarith))
  rw [hbot, finrank_bot]

/-- Multiplication by any nonzero section `g ∈ divSpace S E₁` embeds `divSpace S E₂` into
`divSpace S (E₁ + E₂)`, bounding `h⁰(E₂) ≤ h⁰(E₁ + E₂)`. -/
lemma finrank_divSpace_le_of_nonzero_section {S : SmoothProjSurface C K} (π : P2Projection S)
    {E₁ E₂ : S.Div} {g : K} (hg0 : g ≠ 0) (hg : g ∈ divSpace S E₁) :
    Module.finrank C (divSpace S E₂) ≤ Module.finrank C (divSpace S (E₁ + E₂)) := by
  have : FiniteDimensional C (divSpace S (E₁ + E₂)) := finiteDimensional_divSpace π (E₁ + E₂)
  let φ : divSpace S E₂ →ₗ[C] divSpace S (E₁ + E₂) :=
    { toFun := fun x => ⟨g * x.1, by
        by_cases hx0 : x.1 = 0
        · exact Or.inl (by rw [hx0, mul_zero])
        · right; intro D'
          rw [ordVal_mul S D' hg0 hx0, Finsupp.add_apply]
          have h1 := (mem_divSpace_iff.mp hg).resolve_left hg0 D'
          have h2 := (mem_divSpace_iff.mp x.2).resolve_left hx0 D'
          omega⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change g * (c • x).1 = (c • (⟨g * x.1, _⟩ : divSpace S (E₁ + E₂))).1
        rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]; ring) }
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (mul_left_cancel₀ hg0 (congr_arg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj

/-! ## Section 2: Hodge Index Theorem and `{A, B}^⊥` Negative Semidefiniteness -/

/-- Core hyperplane-orthogonal Hodge negativity: for any `π : P2Projection S`,
`D · H₀ = 0 → D · D ≤ 0`. -/
theorem inter_self_nonpos_of_inter_hyperplane_zero {S : SmoothProjSurface C K} (π : P2Projection S)
    (D : S.Div) (hDH : inter S D (π.hyperplaneDiv 0) = 0) :
    inter S D D ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hDD_ne : inter S D D ≠ 0 := ne_of_gt hgt
  obtain ⟨M, hM⟩ := exists_dual_bound_H2 π
  let c₀ : ℤ := P2Coh.chi (OSheaf π 0)
  let c₁ : ℤ := P2Coh.chi (OSheaf π D) - c₀
  let c₂ : ℤ := P2Coh.chi (OSheaf π (-D)) - c₀
  let q : ℤ := inter S D D
  let B : ℕ := Module.finrank C (divSpace S (M + M))
  let A : ℕ := (|c₁| + |c₂| + |c₀| + q + (B : ℤ) + 2).toNat
  let n : ℕ := 2 * A + 3
  have hn_pos : (n : ℤ) ≠ 0 := by positivity
  have hA_ge : |c₁| + |c₂| + |c₀| + q + (B : ℤ) + 2 ≤ (A : ℤ) := Int.self_le_toNat _
  have hn_ge : 2 * |c₁| + 2 * |c₂| + 2 * |c₀| + 2 * q + 2 * (B : ℤ) + 7 ≤ (n : ℤ) := by
    have : (n : ℤ) = 2 * (A : ℤ) + 3 := by push_cast [n]; ring
    linarith
  have hc1_abs : -|c₁| ≤ c₁ ∧ c₁ ≤ |c₁| := ⟨neg_abs_le c₁, le_abs_self c₁⟩
  have hc2_abs : -|c₂| ≤ c₂ ∧ c₂ ≤ |c₂| := ⟨neg_abs_le c₂, le_abs_self c₂⟩
  have hc0_abs : -|c₀| ≤ c₀ ∧ c₀ ≤ |c₀| := ⟨neg_abs_le c₀, le_abs_self c₀⟩
  -- Both `H⁰(n • D)` and `H⁰(n • (-D))` vanish:
  have hH0_pos : Module.finrank C (P2Coh.H0 (OSheaf π (n • D))) = 0 := by
    have hsmul : n • D = (n : ℤ) • D := (natCast_zsmul D n).symm
    rw [hsmul]
    exact finrank_H0_eq_zero_of_inter_hyperplane_zero π hDH hDD_ne hn_pos
  have hH0_neg : Module.finrank C (P2Coh.H0 (OSheaf π (n • (-D)))) = 0 := by
    have hsmul : n • (-D) = (-(n : ℤ)) • D := by rw [← natCast_zsmul, smul_neg, neg_smul]
    rw [hsmul]
    exact finrank_H0_eq_zero_of_inter_hyperplane_zero π hDH hDD_ne (neg_ne_zero.mpr hn_pos)
  -- Quadratic RR lower bounds on `χ(n • D)` and `χ(n • (-D))`:
  have hrr_pos : 2 * P2Coh.chi (OSheaf π (n • D)) = q * (n : ℤ) ^ 2 + (2 * c₁ - q) * (n : ℤ) + 2 * c₀ := by
    have h := chi_OSheaf_nsmul π D n
    dsimp only [q, c₁, c₀]; linarith
  have hrr_neg : 2 * P2Coh.chi (OSheaf π (n • (-D))) = q * (n : ℤ) ^ 2 + (2 * c₂ - q) * (n : ℤ) + 2 * c₀ := by
    have h := chi_OSheaf_neg_nsmul π D n
    dsimp only [q, c₂, c₀]; linarith
  have hchi_pos_gt : 0 < P2Coh.chi (OSheaf π (n • D)) := by
    have h1 : 2 * |c₀| + 2 ≤ q * (n : ℤ) + 2 * c₁ - q := by
      have hqn : (n : ℤ) ≤ q * (n : ℤ) := by nlinarith
      linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀, Nat.cast_nonneg (α := ℤ) B]
    have h2 : 0 < (n : ℤ) * (q * (n : ℤ) + 2 * c₁ - q) + 2 * c₀ := by nlinarith [abs_nonneg c₀]
    linarith
  have hchi_neg_gt : (B : ℤ) < P2Coh.chi (OSheaf π (n • (-D))) := by
    have h1 : 2 * |c₀| + 2 * (B : ℤ) + 2 ≤ q * (n : ℤ) + 2 * c₂ - q := by
      have hqn : (n : ℤ) ≤ q * (n : ℤ) := by nlinarith
      linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀, Nat.cast_nonneg (α := ℤ) B]
    have h2 : 2 * (B : ℤ) < (n : ℤ) * (q * (n : ℤ) + 2 * c₂ - q) + 2 * c₀ := by
      nlinarith [abs_nonneg c₀, Nat.cast_nonneg (α := ℤ) B]
    linarith
  -- Since `h⁰ = 0` and `h¹ ≥ 0`, `χ ≤ h² ≤ h⁰(M - E)`:
  have hchi_le_dual : ∀ E : S.Div, Module.finrank C (P2Coh.H0 (OSheaf π E)) = 0 →
      P2Coh.chi (OSheaf π E) ≤ (Module.finrank C (divSpace S (M - E)) : ℤ) := fun E h0 => by
    have hd : (Module.finrank C (P2Coh.H2 (OSheaf π E)) : ℤ) ≤ (Module.finrank C (divSpace S (M - E)) : ℤ) :=
      Int.ofNat_le.mpr (hM E)
    unfold P2Coh.chi
    rw [h0]
    omega
  have hpos_dual : 0 < Module.finrank C (divSpace S (M - n • D)) := by
    have h1 := hchi_le_dual (n • D) hH0_pos
    omega
  have hneg_dual : B < Module.finrank C (divSpace S (M - n • (-D))) := by
    have h1 := hchi_le_dual (n • (-D)) hH0_neg
    omega
  -- Pick a nonzero `g ∈ divSpace S (M - n • D)` and multiply into `divSpace S (M + M)`!
  have hne_bot : divSpace S (M - n • D) ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hpos_dual; exact Nat.lt_irrefl 0 hpos_dual
  obtain ⟨g, hg_mem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hle_B : Module.finrank C (divSpace S (M - n • (-D))) ≤ B := by
    have hsum_eq : (M - n • D) + (M - n • (-D)) = M + M := by
      rw [smul_neg, sub_neg_eq_add]; abel
    have hle := finrank_divSpace_le_of_nonzero_section π (E₁ := M - n • D) (E₂ := M - n • (-D)) hg0 hg_mem
    rwa [hsum_eq] at hle
  omega

/-- **Hodge Index Theorem** on any smooth projective surface `S` with `[K : K0Field C] < ∞`:
if `H · H > 0` and `D · H = 0`, then `D · D ≤ 0`! -/
theorem hodge_index
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (H D : S.Div)
    (hH : 0 < inter S H H) (hDH : inter S D H = 0) :
    inter S D D ≤ 0 := by
  obtain ⟨π, _⟩ := exists_p2Projection S ∅
  let H₀ : S.Div := π.hyperplaneDiv 0
  let a : ℤ := inter S D H₀
  let b : ℤ := inter S H H₀
  have hb_ne : b ≠ 0 := fun hb0 => by
    have hle := inter_self_nonpos_of_inter_hyperplane_zero π H hb0
    omega
  let E : S.Div := b • D - a • H
  have hEH₀ : inter S E H₀ = 0 := by
    dsimp only [E, a, b]
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply,
      map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hEE_le : inter S E E ≤ 0 := inter_self_nonpos_of_inter_hyperplane_zero π E hEH₀
  have hEE_eq : inter S E E = b * b * inter S D D + a * a * inter S H H := by
    have hHD : inter S H D = 0 := by rw [inter_comm]; exact hDH
    dsimp only [E]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hDH, hHD]
    ring
  have hb2_pos : 0 < b * b := mul_self_pos.mpr hb_ne
  have ha2H_nonneg : 0 ≤ a * a * inter S H H := mul_nonneg (mul_self_nonneg a) (le_of_lt hH)
  nlinarith

/-- **Negative semidefiniteness on `{A, B}^⊥`**: for ruling fibers `A, B` with `A² = B² = 0`
and `A · B > 0`, any divisor `D` orthogonal to both `A` and `B` satisfies `D · D ≤ 0`. -/
theorem inter_self_nonpos_of_perp_AB
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (A B D : S.Div)
    (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B)
    (hDA : inter S D A = 0) (hDB : inter S D B = 0) :
    inter S D D ≤ 0 := by
  have hH : 0 < inter S (A + B) (A + B) := by
    have hBA : inter S B A = inter S A B := inter_comm S B A
    simp only [map_add, LinearMap.add_apply, hAA, hBB, hBA]
    linarith
  have hDH : inter S D (A + B) = 0 := by
    simp only [map_add, hDA, hDB, add_zero]
  exact hodge_index S (A + B) D hH hDH

/-- Rational Hodge inequality for any divisor `D` relative to ruling fibers `A, B`
(`A² = B² = 0, A · B > 0`): `D² ≤ 2 (D · A) (D · B) / (A · B)`! -/
theorem inter_self_le_two_mul_AB_div
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (A B D : S.Div)
    (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B) :
    (inter S D D : ℚ) ≤ 2 * (inter S D A : ℚ) * (inter S D B : ℚ) / (inter S A B : ℚ) := by
  let d : ℤ := inter S A B
  let E : S.Div := d • D - (inter S D B) • A - (inter S D A) • B
  have hBA : inter S B A = d := inter_comm S B A
  have hAD : inter S A D = inter S D A := inter_comm S A D
  have hBD : inter S B D = inter S D B := inter_comm S B D
  have hEA : inter S E A = 0 := by
    dsimp only [E, d]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAA, hBA]
    ring
  have hEB : inter S E B = 0 := by
    dsimp only [E, d]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hBB]
    change d * inter S D B - inter S D B * d - inter S D A * 0 = 0
    ring
  have hEE : inter S E E ≤ 0 := inter_self_nonpos_of_perp_AB S A B E hAA hBB hAB hEA hEB
  have hEE_eq : inter S E E = d * d * inter S D D - 2 * d * inter S D A * inter S D B := by
    dsimp only [E]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hAA, hBB, hBA, hAD, hBD]
    have hd : inter S A B = d := rfl
    rw [hd]; ring
  have hd_pos_q : (0 : ℚ) < (d : ℚ) := Int.cast_pos.mpr hAB
  have hq : (d : ℚ) * (d : ℚ) * (inter S D D : ℚ) -
      2 * (d : ℚ) * (inter S D A : ℚ) * (inter S D B : ℚ) ≤ 0 := by
    have : (inter S E E : ℚ) ≤ 0 := Int.cast_nonpos.mpr hEE
    rw [hEE_eq] at this; push_cast at this; exact this
  rw [le_div_iff₀ hd_pos_q]
  nlinarith

/-- Rational quadratic form negative semidefiniteness on `{A, B}^⊥ ⊗ ℚ`:
for any finite family of divisors `D : ι → S.Div` and rational weights `c : ι → ℚ` with
`∑ i, c i * (D i · A) = 0` and `∑ i, c i * (D i · B) = 0`, we have
`∑ i, ∑ j, c i * c j * (D i · D j) ≤ 0`. -/
theorem hodge_perp_AB_form_nonpos
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (A B : S.Div)
    (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B)
    {ι : Type*} [Fintype ι] (c : ι → ℚ) (D : ι → S.Div)
    (hA : ∑ i : ι, c i * (inter S (D i) A : ℚ) = 0)
    (hB : ∑ i : ι, c i * (inter S (D i) B : ℚ) = 0) :
    ∑ i : ι, ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) ≤ 0 := by
  let N : ℕ := ∏ i : ι, (c i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (c i).den_pos
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
  let n : ι → ℤ := fun i => (c i).num * ((N / (c i).den : ℕ) : ℤ)
  have hn_eq : ∀ i : ι, (n i : ℚ) = (N : ℚ) * c i := fun i => by
    have hdvd : (c i).den ∣ N := Finset.dvd_prod_of_mem (fun j : ι => (c j).den) (Finset.mem_univ i)
    have hdiv : ((N / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    calc (n i : ℚ) = ((c i).num : ℚ) * ((N / (c i).den : ℕ) : ℚ) := by push_cast [n]; rfl
      _ = ((c i).num : ℚ) / ((c i).den : ℚ) * (((N / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) := by
            field_simp [hden0]
      _ = c i * (N : ℚ) := by rw [Rat.num_div_den, hdiv]
      _ = (N : ℚ) * c i := mul_comm _ _
  let E : S.Div := ∑ i : ι, n i • D i
  have hEA_q : (inter S E A : ℚ) = 0 := by
    dsimp only [E]
    rw [map_sum, LinearMap.sum_apply, Int.cast_sum]
    have hterm : ∀ i : ι, (inter S (n i • D i) A : ℚ) = (N : ℚ) * (c i * (inter S (D i) A : ℚ)) := fun i => by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hn_eq i]; ring
    simp_rw [hterm, ← Finset.mul_sum, hA, mul_zero]
  have hEB_q : (inter S E B : ℚ) = 0 := by
    dsimp only [E]
    rw [map_sum, LinearMap.sum_apply, Int.cast_sum]
    have hterm : ∀ i : ι, (inter S (n i • D i) B : ℚ) = (N : ℚ) * (c i * (inter S (D i) B : ℚ)) := fun i => by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hn_eq i]; ring
    simp_rw [hterm, ← Finset.mul_sum, hB, mul_zero]
  have hEA : inter S E A = 0 := Int.cast_eq_zero.mp hEA_q
  have hEB : inter S E B = 0 := Int.cast_eq_zero.mp hEB_q
  have hEE : inter S E E ≤ 0 := inter_self_nonpos_of_perp_AB S A B E hAA hBB hAB hEA hEB
  have hEE_q : (inter S E E : ℚ) =
      (N : ℚ) ^ 2 * ∑ i : ι, ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) := by
    have houter : inter S E E = ∑ i : ι, inter S (n i • D i) E := by
      have h1 : inter S (∑ i : ι, n i • D i) E = ∑ i : ι, inter S (n i • D i) E := by
        rw [map_sum (inter S), LinearMap.sum_apply]
      exact h1
    rw [houter, Int.cast_sum]
    have h1 : ∀ i : ι, (inter S (n i • D i) E : ℚ) =
        (N : ℚ) ^ 2 * ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) := fun i => by
      dsimp only [E]
      rw [map_zsmul, LinearMap.smul_apply, map_sum, smul_eq_mul, Int.cast_mul, Int.cast_sum, hn_eq i]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_eq_mul, Int.cast_mul, hn_eq j]; ring
    simp_rw [h1, ← Finset.mul_sum]
  have hle : (N : ℚ) ^ 2 * ∑ i : ι, ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) ≤ 0 := by
    rw [← hEE_q]; exact Int.cast_nonpos.mpr hEE
  have hN2 : (0 : ℚ) < (N : ℚ) ^ 2 := sq_pos_of_pos hN_pos_q
  nlinarith

end

end P2CechHodge7000
