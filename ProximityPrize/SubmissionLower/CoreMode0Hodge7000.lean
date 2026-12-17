import ProximityPrize.SubmissionLower.P2CechHodge7000
import ProximityPrize.SubmissionLower.BranchContact7000
import ProximityPrize.SubmissionLower.MobileSystem7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Core Mode 0 Surface Hodge-Index Bounds (`CoreMode0Hodge7000.lean`)

This module proves the complete Core Mode 0 surface counting inequality (`Theorem 22.J` /
`Proposition A.6` on a minimal tame Jung resolution `S → ℙ¹_X × ℙ¹_z` with nef effective
different `R = K_S + 2 A + 2 B` and `G = R · B > 0`), using 100% pure rational `ℚ` algebra
(zero `Real.sqrt`!):

1. **`hodge_perp_comb_nonpos`**: applies `P2CechHodge7000.hodge_perp_AB_form_nonpos` to
   `M^⊥ + ∑ i ∈ I, w i • (C_i - (1 / d) B)` for any divisor `M` and pairwise-disjoint rational
   lift graphs `C_i` (`i ∈ I`), yielding:
   `M² - 2 (M · A) (M · B) / d + 2 ∑ i ∈ I, w i (M · C_i - M · B / d) - ∑ i ∈ I, (w i)² ℓ_i ≤ 0`.
2. **`horiz_different_self_inter_bounds`**: proves `D² ≤ R²`, `R · D ≤ R²`, `D · A ≤ H - H_v`,
   `D · B ≤ G`, and `0 ≤ R²` for `D = redHorizDifferent S` on a minimal resolution (`R` nef).
3. **`core_mode0_case1_small_different`**: when `ringChar C = 0 ∨ 15 * G ≤ 4 * ringChar C * d`,
   combines `BranchContact7000.horizontal_contact_bound`,
   `BranchContactCore7000.sum_vertDifferent_inter_ratLiftGraph_le`,
   `BranchContactCore7000.ramified_shifts_card_le_Hv`, and a single Hodge projection (`L = 78 R + 20 D`)
   to prove `(I.card + c_missing : ℚ) ≤ (49 / 5) * (a : ℚ)`.
4. **`core_mode0_case2_large_different`**: when `0 < ringChar C ∧ 4 * ringChar C * d < 15 * G`,
   combines `MobileSystem7000.resolve_basepoints_mobile_system` with two Hodge projections (`R` and
   `D_S`) and pure rational quadratic elimination to prove
   `(I.card + c_missing : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`.
5. **`core_mode0_surface_bound`**: unified Core Mode 0 theorem returning
   `((I.card + c_missing : ℕ) : ℚ) ≤ max (49 / 5) (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`.
-/

namespace CoreMode0Hodge7000

open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 BranchContact7000 MobileSystem7000
open scoped BigOperators Classical Polynomial

noncomputable section

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-! ## Section 1: `{A, B}^⊥` Hodge Projection Wrapper & Nef Different Self-Intersections -/

section HodgeWrapper

/-- **Hodge Index Quadratic Bound on `{A, B}^⊥` for a Divisor `M` and Rational Lift Graphs `C_i`**:
For any divisor `M : S.Div`, any finite family of distinct rational lift graphs `(z i, C_i i)`
(`i ∈ I`), and any rational weights `w : ι → ℚ`, setting `A = poleDivX S`, `B = poleDivZ S`,
`d = A · B > 0`, and `ℓ_i = R · C_i = -C_i²`:
`M² - 2 (M · A) (M · B) / d + 2 ∑ i ∈ I, w i (M · C_i - M · B / d) - ∑ i ∈ I, (w i)² ℓ_i ≤ 0`. -/
theorem hodge_perp_comb_nonpos {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (M : S.Div)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (w : ι → ℚ) :
    let A := poleDivX S
    let B := poleDivZ S
    let d : ℚ := (inter S A B : ℚ)
    let x : ℚ := (inter S M B : ℚ) / d
    (inter S M M : ℚ) - 2 * (inter S M A : ℚ) * x +
      2 * ∑ i ∈ I, w i * ((inter S M (Finsupp.single (C_i i) 1) : ℚ) - x) -
      ∑ i ∈ I, (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 := by
  dsimp only
  let A := poleDivX S
  let B := poleDivZ S
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  have hd_ne0 : d ≠ 0 := ne_of_gt hd_pos
  let x : ℚ := (inter S M B : ℚ) / d
  let Wsum : ℚ := ∑ i : {j // j ∈ I}, w i.1
  let uA : ℚ := -x
  let uB : ℚ := -((inter S M A : ℚ) + Wsum) / d
  -- Build indexed family on `Fin 3 ⊕ {j // j ∈ I}`:
  let Idx := Fin 3 ⊕ {j // j ∈ I}
  let coeff : Idx → ℚ := fun t => match t with
    | Sum.inl 0 => 1
    | Sum.inl 1 => uA
    | Sum.inl 2 => uB
    | Sum.inr i => w i.1
  let divs : Idx → S.Div := fun t => match t with
    | Sum.inl 0 => M
    | Sum.inl 1 => A
    | Sum.inl 2 => B
    | Sum.inr i => Finsupp.single (C_i i.1) 1
  have hCA : ∀ i : {j // j ∈ I}, inter S (Finsupp.single (C_i i.1) 1) A = 1 := fun i => by
    rw [inter_comm]; exact (hG i.1 i.2).2
  have hCB : ∀ i : {j // j ∈ I}, inter S (Finsupp.single (C_i i.1) 1) B = 0 := fun i => by
    rw [inter_comm]; exact ratLiftGraph_inter_B_eq_zero hnoZ (hG i.1 i.2)
  have hCC : ∀ i j : {k // k ∈ I},
      inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1) =
        if i = j then -(inter S (differentDiv S) (Finsupp.single (C_i i.1) 1)) else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      have hadj := (ratLiftGraph_adjunction hnoX hnoZ (hG i.1 i.2)).2
      linarith
    · rw [ite_eq_right hij]
      have hne_z : z i.1 ≠ z j.1 := fun h => hij (Subtype.ext (hz_inj i.2 j.2 h))
      exact (ratLiftGraph_disjoint hnoZ hne_z (hG i.1 i.2) (hG j.1 j.2)).2.2
  have hAA' : inter S A A = 0 := hAA
  have hBB' : inter S B B = 0 := hBB
  have hBA' : inter S B A = inter S A B := inter_comm S B A
  have hd_eq : (inter S A B : ℚ) = d := rfl
  have hperpA : ∑ t : Idx, coeff t * (inter S (divs t) A : ℚ) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    dsimp only [coeff, divs]
    simp only [hAA', hBA', hCA, Int.cast_zero, Int.cast_one, mul_zero, mul_one, one_mul, add_zero]
    rw [hd_eq]
    have hW : ∑ x : {j // j ∈ I}, w x.1 = Wsum := rfl
    rw [hW]; dsimp only [uB]; field_simp [hd_ne0]; ring
  have hperpB : ∑ t : Idx, coeff t * (inter S (divs t) B : ℚ) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    dsimp only [coeff, divs]
    simp only [hBB', hCB, Int.cast_zero, mul_zero, one_mul, add_zero, Finset.sum_const_zero]
    rw [hd_eq]; dsimp only [uA, x]; field_simp [hd_ne0]; ring
  have hform := P2CechHodge7000.hodge_perp_AB_form_nonpos S A B hAA hBB hAB coeff divs hperpA hperpB
  -- Expand the double sum over `Idx = Fin 3 ⊕ {j // j ∈ I}`:
  have hexp : ∑ t : Idx, ∑ s : Idx, coeff t * coeff s * (inter S (divs t) (divs s) : ℚ) =
      (inter S M M : ℚ) - 2 * (inter S M A : ℚ) * x +
      2 * ∑ i ∈ I, w i * ((inter S M (Finsupp.single (C_i i) 1) : ℚ) - x) -
      ∑ i ∈ I, (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ) := by
    have hinner_gen : ∀ (c0 : ℚ) (D0 : S.Div),
        ∑ s : Idx, c0 * coeff s * (inter S D0 (divs s) : ℚ) =
        c0 * ((inter S D0 M : ℚ) +
          uA * (inter S D0 A : ℚ) +
          uB * (inter S D0 B : ℚ) +
          ∑ i : {j // j ∈ I}, w i.1 * (inter S D0 (Finsupp.single (C_i i.1) 1) : ℚ)) := fun c0 D0 => by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      dsimp only [coeff, divs]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    have hinner_inr : ∀ i : {j // j ∈ I},
        ∑ s : Idx, coeff (Sum.inr i) * coeff s * (inter S (divs (Sum.inr i)) (divs s) : ℚ) =
        w i.1 * ((inter S M (Finsupp.single (C_i i.1) 1) : ℚ) + uA) -
        (w i.1) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1) : ℚ) := fun i => by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      dsimp only [coeff, divs]
      simp only [hCA, hCB, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
        inter_comm S (Finsupp.single (C_i i.1) 1) M]
      have hdiag : ∑ j : {k // k ∈ I}, w i.1 * w j.1 *
          (inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1) : ℚ) =
          -(w i.1) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1) : ℚ) := by
        rw [Finset.sum_eq_single i]
        · rw [hCC i i, ite_eq_left rfl, Int.cast_neg]; ring
        · intro j _ hji; rw [hCC i j, ite_eq_right hji.symm, Int.cast_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hdiag]; ring
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp_rw [hinner_inr, hinner_gen]
    dsimp only [coeff, divs]
    simp only [hAA', hBB', hBA', inter_comm S A M, inter_comm S B M,
      inter_comm S A (Finsupp.single (C_i _) 1), inter_comm S B (Finsupp.single (C_i _) 1),
      hCA, hCB, Int.cast_zero, Int.cast_one, mul_zero, mul_one, one_mul, add_zero,
      Finset.sum_const_zero, Finset.sum_sub_distrib]
    have hsum_att1 : ∑ i : {j // j ∈ I}, w i.1 * (inter S M (Finsupp.single (C_i i.1) 1) : ℚ) =
        ∑ i ∈ I, w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [← Finset.sum_attach I fun i => w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ)]; rfl
    have hsum_att2 : ∑ i : {j // j ∈ I}, (w i.1) ^ 2 *
        (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1) : ℚ) =
        ∑ i ∈ I, (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [← Finset.sum_attach I fun i => (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ)]; rfl
    have hsum_att3 : ∑ i : {j // j ∈ I}, w i.1 * ((inter S M (Finsupp.single (C_i i.1) 1) : ℚ) + uA) =
        ∑ i ∈ I, w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ) + uA * Wsum := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_att1]
      dsimp only [Wsum]; ring
    have hsum_rhs : ∑ i ∈ I, w i * ((inter S M (Finsupp.single (C_i i) 1) : ℚ) - x) =
        ∑ i ∈ I, w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ) - x * Wsum := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hW : ∑ i ∈ I, w i = Wsum := by rw [← Finset.sum_attach I w]; rfl
      rw [hW]; ring
    rw [hsum_att1, hsum_att2, hsum_att3, hsum_rhs]
    have hMB : (inter S M B : ℚ) = x * d := by dsimp only [x]; field_simp [hd_ne0]
    have hd_eq : (inter S A B : ℚ) = d := rfl
    have huA_eq : uA = -x := rfl
    rw [hd_eq, hMB, huA_eq]; ring
  linarith

/-- Self-intersection and fiber-degree comparison between `D = redHorizDifferent S` and
`R = differentDiv S` on a minimal resolution (`R` nef, `0 ≤ R`). -/
lemma horiz_different_self_inter_bounds {S : SmoothProjSurface C K}
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1)) :
    let R := differentDiv S
    let D := redHorizDifferent S
    let E := vertDifferent S
    (0 ≤ inter S R R) ∧
    (inter S D D ≤ inter S R R) ∧
    (inter S R D ≤ inter S R R) ∧
    (inter S D (poleDivX S) ≤ inter S R (poleDivX S) - inter S E (poleDivX S)) ∧
    (inter S D (poleDivZ S) ≤ inter S R (poleDivZ S)) ∧
    (0 ≤ inter S D (poleDivZ S)) := by
  dsimp only
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  have hR_nn : 0 ≤ R := differentDiv_nonneg S
  have hE_nn : 0 ≤ E := vertDifferent_nonneg S
  have hD_nn : 0 ≤ D := redHorizDifferent_nonneg S
  have hRh_sub_D : 0 ≤ R_h - D := fun W => by
    change (0 : ℤ) ≤ R_h W - D W
    have hle : D W ≤ R_h W := redHorizDifferent_le_horizDifferent S W
    omega
  have hR_split : R = R_h + E := differentDiv_eq_horiz_add_vert S
  have hnef_eff : ∀ F : S.Div, 0 ≤ F → 0 ≤ inter S R F := fun F hF => by
    conv_rhs => rw [← Finsupp.sum_single F]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (F W) = (F W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hF W) (hnef W)
  have hRR_nn : 0 ≤ inter S R R := hnef_eff R hR_nn
  have hRE_nn : 0 ≤ inter S R E := hnef_eff E hE_nn
  have hR_Rh_sub_D : 0 ≤ inter S R (R_h - D) := hnef_eff (R_h - D) hRh_sub_D
  -- `E` and `D` have disjoint supports (`B · W = 0` on `E`, `B · W > 0` on `D`), so `0 ≤ E · D`:
  have hED_nn : 0 ≤ inter S E D := by
    refine inter_nonneg_of_effective_disjoint hE_nn hD_nn (Finset.disjoint_left.mpr fun W hWE hWD => ?_)
    have hneE := Finsupp.mem_support_iff.mp hWE
    rw [vertDifferent_apply] at hneE
    have hW_Rh : W ∈ R_h.support := redHorizDifferent_support S ▸ hWD
    have hneRh := Finsupp.mem_support_iff.mp hW_Rh
    rw [horizDifferent_apply] at hneRh
    have hBpos : 0 < inter S (poleDivZ S) (Finsupp.single W 1) := by
      by_contra hle; rw [ite_eq_right hle] at hneRh; exact hneRh rfl
    rw [ite_eq_right (not_not.mpr hBpos)] at hneE
    exact hneE rfl
  -- For every `D_j ∈ D.support`, `0 ≤ (R + D) · D_j`:
  have hRD_Dj_nn : ∀ D_j ∈ D.support, 0 ≤ inter S (R + D) (Finsupp.single D_j 1) := fun D_j hDj => by
    have hDj_Rh : D_j ∈ R_h.support := redHorizDifferent_support S ▸ hDj
    have hB_pos : 0 < inter S (poleDivZ S) (Finsupp.single D_j 1) := by
      have hne := Finsupp.mem_support_iff.mp hDj_Rh
      rw [horizDifferent_apply] at hne
      by_contra hle; rw [ite_eq_right hle] at hne; exact hne rfl
    have hA_nn : 0 ≤ inter S (poleDivX S) (Finsupp.single D_j 1) := by
      rw [← poleDiv_X0_eq S]
      exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
    -- Adjunction `(K_S + D_j) · D_j ≥ -2` via `SmoothAdjunction7000.exists_separating_curve_basis`:
    have hadj_ge : (-2 : ℤ) ≤ inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) := by
      obtain ⟨ψ, hfin, hsep⟩ := SmoothAdjunction7000.exists_separating_curve_basis S D_j
      let : Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1) := ψ.toRingHom.toAlgebra
      have : IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
      let : Algebra C[X] (IsLocalRing.ResidueField D_j.1) :=
        ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
      have : IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun c => by
          change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
            algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1) (algebraMap C[X] (RatFunc C) (Polynomial.C c))
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply C C[X] (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C)]
      let : Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) :=
        ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp
          (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
      have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun c => by
          change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
            algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)
              (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
          rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C)]
      have : FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hfin
      have : Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hsep
      have hdef := adjunctionDefect_nonneg S D_j
      unfold adjunctionDefect at hdef; omega
    -- `(D - Finsupp.single D_j 1) · D_j ≥ 0` (effective disjoint from `D_j`):
    have hDsub_nn : 0 ≤ D - Finsupp.single D_j 1 := fun W => by
      change (0 : ℤ) ≤ D W - Finsupp.single D_j 1 W
      by_cases hWD : W = D_j
      · subst hWD; rw [Finsupp.single_eq_same, redHorizDifferent_apply, ite_eq_left hDj_Rh, sub_self]
      · rw [Finsupp.single_eq_of_ne hWD, sub_zero]; exact div_nonneg_apply hD_nn W
    have hDsub_inter : 0 ≤ inter S (D - Finsupp.single D_j 1) (Finsupp.single D_j 1) := by
      refine inter_nonneg_of_effective_disjoint hDsub_nn (Finsupp.single_nonneg.mpr (by omega))
        (Finset.disjoint_right.mpr fun W hW => ?_)
      have hEq : W = D_j := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
      subst hEq
      rw [Finsupp.notMem_support_iff, Finsupp.sub_apply, redHorizDifferent_apply,
        ite_eq_left hDj_Rh, Finsupp.single_eq_same, sub_self]
    have hsplit : R + D = (canonicalDiv S + Finsupp.single D_j 1) +
        (2 : ℤ) • poleDivX S + (2 : ℤ) • poleDivZ S + (D - Finsupp.single D_j 1) := by
      dsimp only [R]; unfold differentDiv; abel
    rw [hsplit]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [map_add, LinearMap.add_apply] at hadj_ge
    linarith
  -- `(R + D) · (R_h - D) ≥ 0` (since `(R_h - D).support ⊆ D.support`):
  have hprod_nn : 0 ≤ inter S (R + D) (R_h - D) := by
    conv_rhs => rw [← Finsupp.sum_single (R_h - D)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W hW => ?_
    have hW_D : W ∈ D.support := by
      rw [redHorizDifferent_support S, Finsupp.mem_support_iff]
      intro h0
      have hne := Finsupp.mem_support_iff.mp hW
      rw [Finsupp.sub_apply, h0, redHorizDifferent_apply,
        ite_eq_right (Finsupp.notMem_support_iff.mpr h0), sub_zero] at hne
      exact hne rfl
    rw [show Finsupp.single W ((R_h - D) W) = ((R_h - D) W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hRh_sub_D W) (hRD_Dj_nn W hW_D)
  have hDD_le : inter S D D ≤ inter S R R := by
    have h1 : inter S (R + D) (R_h - D) = inter S R R - inter S R E - inter S E D - inter S D D := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]
      simp only [map_add, map_sub, LinearMap.add_apply, inter_comm S D R]
      rw [inter_comm S D E]
      ring
    linarith
  have hRD_le : inter S R D ≤ inter S R R := by
    have h1 : inter S R (R_h - D) = inter S R R - inter S R E - inter S R D := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]; simp only [map_sub]
    linarith
  -- Effective intersection with `A` and `B`:
  have hA_eff : ∀ F : S.Div, 0 ≤ F → 0 ≤ inter S F (poleDivX S) := fun F hF => by
    rw [inter_comm]; conv_rhs => rw [← Finsupp.sum_single F]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (F W) = (F W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    refine mul_nonneg (div_nonneg_apply hF W) ?_
    rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
  have hB_eff : ∀ F : S.Div, 0 ≤ F → 0 ≤ inter S F (poleDivZ S) := fun F hF => by
    rw [inter_comm]; conv_rhs => rw [← Finsupp.sum_single F]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (F W) = (F W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    refine mul_nonneg (div_nonneg_apply hF W) ?_
    rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W
  have hDA_le : inter S D (poleDivX S) ≤ inter S R (poleDivX S) - inter S E (poleDivX S) := by
    have hnn := hA_eff (R_h - D) hRh_sub_D
    have h1 : inter S (R_h - D) (poleDivX S) =
        inter S R (poleDivX S) - inter S E (poleDivX S) - inter S D (poleDivX S) := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]; simp only [map_sub, LinearMap.sub_apply]
    linarith
  have hDB_le : inter S D (poleDivZ S) ≤ inter S R (poleDivZ S) := by
    have hnn1 := hB_eff (R_h - D) hRh_sub_D
    have hnn2 := hB_eff E hE_nn
    have h1 : inter S R (poleDivZ S) = inter S (R_h - D) (poleDivZ S) +
        inter S D (poleDivZ S) + inter S E (poleDivZ S) := by
      have hsplit2 : R = (R_h - D) + D + E := by rw [hR_split]; abel
      rw [hsplit2]; simp only [map_add, LinearMap.add_apply]
    linarith
  exact ⟨hRR_nn, hDD_le, hRD_le, hDA_le, hDB_le, hB_eff D hD_nn⟩

end HodgeWrapper

/-! ## Section 2: Case 1 (`ringChar C = 0 ∨ 15 * G ≤ 4 * ringChar C * d`) — Constant Bound `(49 / 5) a` -/

section Case1SmallDifferent

/-- **Core Mode 0, Case 1 (`ringChar C = 0 ∨ 15 * G ≤ 4 * ringChar C * d`)**:
Using `L_div = 4 • R + D`, horizontal + vertical contact bounds on non-exceptional shifts,
direct quadratic domination on exceptional shifts (`(L_div · C_i - x)² ≥ 2 ℓ_i x`), and a single
`{A, B}^⊥` Hodge projection, proves `((I.card + c_missing : ℕ) : ℚ) ≤ (49 / 5) * (a : ℚ)`! -/
theorem core_mode0_case1_small_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hsmall : ringChar C = 0 ∨
      15 * inter S (differentDiv S) (poleDivZ S) ≤
        4 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (a c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    ((I.card + c_missing : ℕ) : ℚ) ≤ (49 / 5) * (a : ℚ) := by
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  let L_div : S.Div := (78 : ℤ) • R + (20 : ℤ) • D
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  obtain ⟨hRR_nn, hDD_le, hRD_le, hDA_le, hDB_le, hDB_nn⟩ := horiz_different_self_inter_bounds hnef
  have hR_split : R = R_h + E := differentDiv_eq_horiz_add_vert S
  have hE_nn : 0 ≤ E := vertDifferent_nonneg S
  have hRE_nn : 0 ≤ inter S R E := by
    conv_rhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (E W) = (E W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hE_nn W) (hnef W)
  have hLA_le : inter S L_div A ≤ 98 * inter S R A - 20 * inter S E A := by
    dsimp only [L_div]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hLB_pos : 0 < inter S L_div B := by
    dsimp only [L_div]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hLB_le : inter S L_div B ≤ 98 * inter S R B := by
    dsimp only [L_div]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    linarith
  let x : ℚ := (inter S L_div B : ℚ) / d
  have hx_pos : (0 : ℚ) < x := div_pos (Int.cast_pos.mpr hLB_pos) hd_pos
  -- Split `I = I_ram ∪ I_unr`, then `I_unr = I_0 ∪ I_exc`:
  let I_ram := I.filter fun i => ¬ IsUnramifiedShift S (z i)
  let I_unr := I.filter fun i => IsUnramifiedShift S (z i)
  have hI_card : I.card = I_ram.card + I_unr.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => IsUnramifiedShift S (z i))
    dsimp only [I_ram, I_unr]; omega
  have hram_le : (I_ram.card : ℤ) ≤ inter S E A :=
    ramified_shifts_card_le_Hv hnoX hnoZ I z hz_inj
  let isNonExc : ι → Prop := fun i =>
    ringChar C = 0 ∨
      inter S D (Finsupp.single (C_i i) 1) + inter S R (Finsupp.single (C_i i) 1) < (ringChar C : ℤ)
  let I_0 := I_unr.filter isNonExc
  let I_exc := I_unr.filter fun i => ¬ isNonExc i
  have hIunr_sub : I_unr ⊆ I := Finset.filter_subset _ _
  have hI0_sub : I_0 ⊆ I_unr := Finset.filter_subset _ _
  have hIexc_sub : I_exc ⊆ I_unr := Finset.filter_subset _ _
  -- Step 1: Bound `U_0 = ∑ i ∈ I_0, R · C_i` and `U_D0 = ∑ i ∈ I_0, D · C_i` via horizontal + vertical contact!
  have hI0_inj : Set.InjOn z I_0 := hz_inj.mono (Finset.coe_subset.mpr (hI0_sub.trans hIunr_sub))
  have hI0_G : ∀ i ∈ I_0, IsRatLiftGraph S (z i) (C_i i) := fun i hi => hG i (hIunr_sub (hI0_sub hi))
  have hI0_unr : ∀ i ∈ I_0, IsUnramifiedShift S (z i) := fun i hi => (Finset.mem_filter.mp (hI0_sub hi)).2
  have hI0_ne : ∀ i ∈ I_0, isNonExc i := fun i hi => (Finset.mem_filter.mp hi).2
  have hU_D0 : ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) ≤ inter S D (R + D) := by
    have hDsupp : D.support = R_h.support := redHorizDifferent_support S
    have hD_exp : ∀ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) =
        ∑ D_j ∈ R_h.support, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) := fun i _ => by
      conv_lhs => arg 1; arg 2; rw [← Finsupp.sum_single D]
      rw [Finsupp.sum, hDsupp, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j hDj => ?_
      rw [redHorizDifferent_apply, ite_eq_left hDj]
    rw [Finset.sum_congr rfl hD_exp, Finset.sum_comm]
    have hRHS_exp : inter S D (R + D) = ∑ D_j ∈ R_h.support, inter S (Finsupp.single D_j 1) (R + D) := by
      conv_lhs => arg 1; arg 2; rw [← Finsupp.sum_single D]
      rw [Finsupp.sum, hDsupp, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j hDj => ?_
      rw [redHorizDifferent_apply, ite_eq_left hDj]
    rw [hRHS_exp]
    exact Finset.sum_le_sum fun D_j hDj =>
      horizontal_contact_bound hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne
  have hU_Rh0 : ∑ i ∈ I_0, inter S R_h (Finsupp.single (C_i i) 1) ≤ inter S R_h (R + D) := by
    have hRh_exp : ∀ i ∈ I_0, inter S R_h (Finsupp.single (C_i i) 1) =
        ∑ D_j ∈ R_h.support, R_h D_j * inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) := fun i _ => by
      conv_lhs => rw [← Finsupp.sum_single R_h]
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j _ => ?_
      rw [show Finsupp.single D_j (R_h D_j) = (R_h D_j) • Finsupp.single D_j 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hRh_exp, Finset.sum_comm]
    have hRHS_exp : inter S R_h (R + D) =
        ∑ D_j ∈ R_h.support, R_h D_j * inter S (Finsupp.single D_j 1) (R + D) := by
      conv_lhs => rw [← Finsupp.sum_single R_h]
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j _ => ?_
      rw [show Finsupp.single D_j (R_h D_j) = (R_h D_j) • Finsupp.single D_j 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rw [hRHS_exp]
    refine Finset.sum_le_sum fun D_j hDj => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (horizontal_contact_bound hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne)
      (div_nonneg_apply (horizDifferent_nonneg S) D_j)
  have hU_E0 : ∑ i ∈ I_0, inter S E (Finsupp.single (C_i i) 1) ≤ inter S D E :=
    sum_vertDifferent_inter_ratLiftGraph_le hnoX hnoZ hAA hBB hAB hnef I_0 z C_i hI0_inj hI0_G hI0_unr
  have hU_0 : ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) ≤ inter S R R + inter S R D := by
    have hsum_eq : ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) =
        ∑ i ∈ I_0, inter S R_h (Finsupp.single (C_i i) 1) +
        ∑ i ∈ I_0, inter S E (Finsupp.single (C_i i) 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hR_split, map_add, LinearMap.add_apply]
    have hRHS : inter S R_h (R + D) + inter S D E = inter S R R - inter S R E + inter S R D := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]
      simp only [map_add, map_sub, LinearMap.sub_apply]
      rw [inter_comm S E R, inter_comm S D E]
      ring
    linarith
  have hU_D0' : ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) ≤ inter S R D + inter S D D := by
    rw [map_add, inter_comm S D R] at hU_D0; exact hU_D0
  -- With L = 69R + 20D the remainder is at least R².
  have hL_quad : 0 ≤ (inter S L_div L_div : ℚ) -
      40 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) -
      400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    have hL2 : inter S L_div L_div = 6084 * inter S R R + 3120 * inter S R D + 400 * inter S D D := by
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        inter_comm S D R]; ring
    have hUL : ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) =
        78 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) +
        20 * ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [L_div]; simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hint : 0 ≤ inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) := by
      linarith
    have hcast : (0 : ℚ) ≤ ((inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by exact_mod_cast hint
    push_cast at hcast; exact hcast
  -- Step 2: On `I_exc`, every `i ∈ I_exc` has `ℓ_i > 0` and `(L_div · C_i - x)² / ℓ_i ≥ 40 x`!
  have hexc_term : ∀ i ∈ I_exc,
      0 < (inter S R (Finsupp.single (C_i i) 1) : ℚ) ∧
      40 * x ≤ ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := fun i hi => by
    have hi_unr : i ∈ I_unr := hIexc_sub hi
    have hi_I : i ∈ I := hIunr_sub hi_unr
    have hunr_i : IsUnramifiedShift S (z i) := (Finset.mem_filter.mp hi_unr).2
    have hnot_ne : ¬ isNonExc i := (Finset.mem_filter.mp hi).2
    dsimp only [isNonExc] at hnot_ne; push Not at hnot_ne
    obtain ⟨hp_ne0, hge_p⟩ := hnot_ne
    have hp_pos_q : (0 : ℚ) < (ringChar C : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp_ne0)
    have h4G_le : 15 * inter S R B ≤ 4 * (ringChar C : ℤ) * inter S A B := hsmall.resolve_left hp_ne0
    have hx_le : x ≤ 392 * (ringChar C : ℚ) / 15 := by
      dsimp only [x]
      rw [div_le_iff₀ hd_pos]
      have h1 : (inter S L_div B : ℚ) ≤ 98 * (inter S R B : ℚ) := by exact_mod_cast hLB_le
      have h2 : 15 * (inter S R B : ℚ) ≤ 4 * (ringChar C : ℚ) * d := by
        dsimp only [d]; exact_mod_cast h4G_le
      nlinarith
    -- Since `i ∈ I_unr`, `R C_i = 0`, so `R - D ≥ 0` is disjoint from `C_i`, hence `D · C_i ≤ R · C_i`!
    have hDC_nn : 0 ≤ inter S D (Finsupp.single (C_i i) 1) := by
      have hRC0 : R (C_i i) = 0 := isUnramifiedShift_differentDiv_zero (hG i hi_I) hunr_i
      have hDC0 : D (C_i i) = 0 := by
        have hle : D (C_i i) ≤ R_h (C_i i) := redHorizDifferent_le_horizDifferent S (C_i i)
        have hRh0 : R_h (C_i i) = 0 := by
          have h1 : R (C_i i) = R_h (C_i i) + E (C_i i) := by rw [hR_split, Finsupp.add_apply]
          have h2 : 0 ≤ R_h (C_i i) := div_nonneg_apply (horizDifferent_nonneg S) (C_i i)
          have h3 : 0 ≤ E (C_i i) := div_nonneg_apply hE_nn (C_i i); omega
        have h4 : 0 ≤ D (C_i i) := div_nonneg_apply (redHorizDifferent_nonneg S) (C_i i); omega
      refine inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
        (Finsupp.single_nonneg.mpr (by omega)) (Finset.disjoint_right.mpr fun W hW => ?_)
      have hEq : W = C_i i := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
      subst hEq; exact Finsupp.notMem_support_iff.mpr hDC0
    have hDC_le_RC : inter S D (Finsupp.single (C_i i) 1) ≤ inter S R (Finsupp.single (C_i i) 1) := by
      have hRsubD_nn : 0 ≤ R - D := fun W => by
        change (0 : ℤ) ≤ R W - D W
        have h1 : R W = R_h W + E W := by rw [hR_split, Finsupp.add_apply]
        have h2 : D W ≤ R_h W := redHorizDifferent_le_horizDifferent S W
        have h3 : 0 ≤ E W := div_nonneg_apply hE_nn W; omega
      have hRC0 : R (C_i i) = 0 := isUnramifiedShift_differentDiv_zero (hG i hi_I) hunr_i
      have hRsubD_0 : (R - D) (C_i i) = 0 := by
        have h1 : 0 ≤ (R - D) (C_i i) := div_nonneg_apply hRsubD_nn (C_i i)
        have h2 : 0 ≤ D (C_i i) := div_nonneg_apply (redHorizDifferent_nonneg S) (C_i i)
        rw [Finsupp.sub_apply] at h1 ⊢; omega
      have hnn : 0 ≤ inter S (R - D) (Finsupp.single (C_i i) 1) := by
        refine inter_nonneg_of_effective_disjoint hRsubD_nn (Finsupp.single_nonneg.mpr (by omega))
          (Finset.disjoint_right.mpr fun W hW => ?_)
        have hEq : W = C_i i := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
        subst hEq; exact Finsupp.notMem_support_iff.mpr hRsubD_0
      rw [map_sub, LinearMap.sub_apply] at hnn; omega
    have hLC_eq : (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) =
        78 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
        20 * (inter S D (Finsupp.single (C_i i) 1) : ℚ) := by
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    set ℓ : ℚ := (inter S R (Finsupp.single (C_i i) 1) : ℚ)
    set δ : ℚ := (inter S D (Finsupp.single (C_i i) 1) : ℚ)
    set p_q : ℚ := (ringChar C : ℚ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; exact_mod_cast hDC_nn
    have hδ_le_ℓ : δ ≤ ℓ := by dsimp only [δ, ℓ]; exact_mod_cast hDC_le_RC
    have hp_le : p_q ≤ δ + ℓ := by
      have hcast : ((ringChar C : ℤ) : ℚ) ≤
          ((inter S D (Finsupp.single (C_i i) 1) + inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by
        exact_mod_cast hge_p
      push_cast at hcast; exact hcast
    have hℓ_pos : 0 < ℓ := by linarith
    refine ⟨hℓ_pos, ?_⟩
    rw [le_div_iff₀ hℓ_pos, hLC_eq]
    have hx' : x ≤ 784 * ℓ / 15 := by linarith
    have hdiff : 686 * ℓ / 15 ≤ 78 * ℓ + 20 * δ - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hx' hℓ_pos.le
    have hsq := pow_le_pow_left₀ (by linarith : (0 : ℚ) ≤ 686 * ℓ / 15) hdiff 2
    nlinarith [sq_nonneg ℓ]
  -- Step 3: Single Hodge projection on `I_unr` with weights `-20` on `I_0` and `(L_div · C_i - x) / ℓ_i` on `I_exc`!
  let w : ι → ℚ := fun i =>
    if isNonExc i then -20
    else ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) /
      (inter S R (Finsupp.single (C_i i) 1) : ℚ)
  have hIunr_inj : Set.InjOn z I_unr := hz_inj.mono (Finset.coe_subset.mpr hIunr_sub)
  have hIunr_G : ∀ i ∈ I_unr, IsRatLiftGraph S (z i) (C_i i) := fun i hi => hG i (hIunr_sub hi)
  have hHodge := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB L_div I_unr z C_i hIunr_inj hIunr_G w
  have hsplit_sum : ∀ f : ι → ℚ, ∑ i ∈ I_unr, f i = ∑ i ∈ I_0, f i + ∑ i ∈ I_exc, f i := fun f =>
    (Finset.sum_filter_add_sum_filter_not I_unr isNonExc f).symm
  have hlin_sum : 2 * ∑ i ∈ I_unr, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
      ∑ i ∈ I_unr, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) =
      (-40 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) -
        400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
        40 * (I_0.card : ℚ) * x) +
      ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    rw [hsplit_sum (fun i => w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x)),
      hsplit_sum (fun i => (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ))]
    have hI0_1 : ∑ i ∈ I_0, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) =
        -20 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) + 20 * (I_0.card : ℚ) * x := by
      have hterm : ∀ i ∈ I_0, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) =
          -20 * (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) + 20 * x := fun i hi => by
        dsimp only [w]; rw [ite_eq_left (hI0_ne i hi)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]; ring
    have hI0_2 : ∑ i ∈ I_0, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) =
        400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [w]; rw [ite_eq_left (hI0_ne i hi)]; ring
    have hIexc_comb : 2 * ∑ i ∈ I_exc, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
        ∑ i ∈ I_exc, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) =
        ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
          (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : ¬ isNonExc i := (Finset.mem_filter.mp hi).2
      have hℓ0 : (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≠ 0 := ne_of_gt (hexc_term i hi).1
      dsimp only [w]; rw [ite_eq_right hnot]; field_simp [hℓ0]; ring
    linarith
  have hexc_sum_ge : 40 * (I_exc.card : ℚ) * x ≤
      ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    calc 40 * (I_exc.card : ℚ) * x = ∑ _ ∈ I_exc, (40 * x) := by simp; ring
      _ ≤ ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
            (inter S R (Finsupp.single (C_i i) 1) : ℚ) :=
          Finset.sum_le_sum fun i hi => (hexc_term i hi).2
  have hIunr_card : (I_unr.card : ℚ) = (I_0.card : ℚ) + (I_exc.card : ℚ) := by
    have h := Finset.card_filter_add_card_filter_not (s := I_unr) (p := isNonExc)
    exact_mod_cast h.symm
  have hIunr_le_LA : 20 * (I_unr.card : ℚ) ≤ (inter S L_div A : ℚ) := by
    have h2x_le : 2 * x * (20 * (I_unr.card : ℚ) - (inter S L_div A : ℚ)) ≤ 0 := by
      have hHodge' : (inter S L_div L_div : ℚ) - 2 * (inter S L_div A : ℚ) * x +
          (2 * ∑ i ∈ I_unr, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
           ∑ i ∈ I_unr, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ)) ≤ 0 := by
        dsimp only [A, B, R, d, x] at hHodge ⊢; linarith
      rw [hlin_sum] at hHodge'
      have hcard_mul : 40 * (I_0.card : ℚ) * x + 40 * (I_exc.card : ℚ) * x = 40 * x * (I_unr.card : ℚ) := by
        rw [hIunr_card]; ring
      linarith
    nlinarith
  -- Combine the ramified and unramified counts before using the missing-shift bound.
  have hRA_nn : 0 ≤ inter S R A := by
    rw [inter_comm]
    conv_rhs => rw [← Finsupp.sum_single R]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (R W) = (R W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    refine mul_nonneg (div_nonneg_apply (differentDiv_nonneg S) W) ?_
    dsimp only [A]; rw [← poleDiv_X0_eq S]
    exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
  have hLA_le_q : (inter S L_div A : ℚ) ≤ 98 * (inter S R A : ℚ) - 20 * (inter S E A : ℚ) := by
    exact_mod_cast hLA_le
  have hram_le_q : (I_ram.card : ℚ) ≤ (inter S E A : ℚ) := by exact_mod_cast hram_le
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by exact_mod_cast hmiss
  have hRA_nn_q : (0 : ℚ) ≤ (inter S R A : ℚ) := by exact_mod_cast hRA_nn
  have hI_card_q : (I.card : ℚ) = (I_ram.card : ℚ) + (I_unr.card : ℚ) := by exact_mod_cast hI_card
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
  push_cast; linarith

end Case1SmallDifferent

/-! ## Section 3: Case 2 (`0 < ringChar C ∧ 4 * ringChar C * d < 15 * G`) — Pure Rational `ℚ` Bound -/

section Case2LargeDifferent

set_option maxHeartbeats 600000 in
/-- Pure rational elimination lemma for Core Mode 0 Case 2 (ZERO `Real.sqrt`!). -/
private lemma case2_rational_elimination (N a x y ε U B0 S_DC lam c : ℚ)
    (hN_pos : 0 < N) (ha_nn : 0 ≤ a) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (h2y_ge_x : x ≤ 2 * y) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hU_pos : 0 < U) (hB0_nn : 0 ≤ B0) (hB0_le_2ay : B0 ≤ 2 * a * y)
    (hlam_lt : lam ≤ (1 - ε) * y) (hS_DC_le : S_DC ≤ N * lam + B0)
    (hHodge1 : (U - N * x) ^ 2 ≤ 4 * (a-c) * x * U)
    (hHodge2 : (N * y - S_DC) ^ 2 ≤ (2 * a * y - B0) * U)
    (hc : 0 ≤ c) (hca : c ≤ a) :
    N + c ≤ (4 * (1 + ε) / ε ^ 2) * a := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  rw [show (4 * (1 + ε) / ε ^ 2) * a = 4 * a * (1 + ε) / ε ^ 2 by ring,
    le_div_iff₀ hε2_pos]
  have h4_ge (hN_le : N ≤ 4 * a / ε) : (N+c)*ε^2 ≤ 4*a*(1+ε) := by
    have hN := (le_div_iff₀ hε_pos).mp hN_le
    nlinarith [mul_le_mul_of_nonneg_right hN hε_pos.le, mul_le_mul_of_nonneg_left hε2_le hc]
  by_cases hB0_big : N * ε * y ≤ B0
  · have hN_le : N ≤ 4 * a / ε := by
      rw [le_div_iff₀ hε_pos]; nlinarith
    exact h4_ge hN_le
  · push Not at hB0_big
    have hgap : N * ε * y - B0 ≤ N * y - S_DC := by nlinarith
    have hquad : (N * ε * y - B0) ^ 2 ≤ (2 * a * y - B0) * U :=
      le_trans (by nlinarith) hHodge2
    by_cases hU_small : U ≤ 8 * a * y
    · have hNε_le : N * ε * y ≤ 4 * a * y := by
        by_contra hgt; push Not at hgt
        have hsq_gt : (4 * a * y - B0) ^ 2 < (N * ε * y - B0) ^ 2 := by nlinarith
        have h2ay_sub_nn : 0 ≤ 2 * a * y - B0 := by linarith
        have hmul_le : (2 * a * y - B0) * U ≤ (2 * a * y - B0) * (8 * a * y) :=
          mul_le_mul_of_nonneg_left hU_small h2ay_sub_nn
        nlinarith [sq_nonneg B0]
      have hN_le : N ≤ 4 * a / ε := by
        rw [le_div_iff₀ hε_pos]; nlinarith
      exact h4_ge hN_le
    · push Not at hU_small
      have hNε2_le : (N * ε * y) ^ 2 ≤ 2 * a * y * U := by
        by_cases hmid : 2 * N * ε * y ≤ U + B0
        · nlinarith
        · push Not at hmid
          have h1 : U - B0 < 2 * (N * ε * y - B0) := by linarith
          have h2 : 0 ≤ U - B0 := by linarith
          have hsq : (U - B0) ^ 2 < 4 * (N * ε * y - B0) ^ 2 := by nlinarith
          nlinarith [sq_nonneg B0]
      let u : ℚ := U / (N * x)
      have hNx_pos : 0 < N * x := mul_pos hN_pos hx_pos
      have hu_pos : 0 < u := div_pos hU_pos hNx_pos
      have hU_eq : U = N * x * u := by dsimp only [u]; field_simp [ne_of_gt hNx_pos]
      have hIneq1 : N * (u - 1) ^ 2 ≤ 4 * (a-c) * u := by
        have hNx2 : 0 < N * x ^ 2 := mul_pos hN_pos (sq_pos_of_pos hx_pos)
        rw [← mul_le_mul_iff_left₀ hNx2]
        calc (N * (u - 1) ^ 2) * (N * x ^ 2) = (U - N * x) ^ 2 := by rw [hU_eq]; ring
          _ ≤ 4 * (a-c) * x * U := hHodge1
          _ = (4 * (a-c) * u) * (N * x ^ 2) := by rw [hU_eq]; ring
      have hIneq2 : N * ε ^ 2 ≤ 4 * a * u := by
        have h1 : N ^ 2 * ε ^ 2 * y ≤ 2 * a * U := by
          rw [← mul_le_mul_iff_left₀ hy_pos]
          calc (N ^ 2 * ε ^ 2 * y) * y = (N * ε * y) ^ 2 := by ring
            _ ≤ 2 * a * y * U := hNε2_le
            _ = (2 * a * U) * y := by ring
        rw [← mul_le_mul_iff_left₀ hNx_pos]
        calc (N * ε ^ 2) * (N * x) = (N ^ 2 * ε ^ 2) * x := by ring
          _ ≤ (N ^ 2 * ε ^ 2) * (2 * y) := mul_le_mul_of_nonneg_left h2y_ge_x (by positivity)
          _ = 2 * (N ^ 2 * ε ^ 2 * y) := by ring
          _ ≤ 2 * (2 * a * U) := by linarith
          _ = (4 * a * u) * (N * x) := by rw [hU_eq]; ring
      by_cases hu_le : u ≤ 1 + ε
      · by_contra hgt
        push Not at hgt
        have hgap : 4 * a * (1 + ε - u) ≤ c * ε ^ 2 := by linarith
        have hu1 : 1 ≤ u := by
          by_contra h
          have hε2 : ε ^ 2 ≤ ε := by nlinarith
          have hNpos : 0 < N * ε ^ 2 := mul_pos hN_pos hε2_pos
          have hdelta := mul_le_mul_of_nonneg_left hε2 hc
          nlinarith [mul_le_mul_of_nonneg_right hca hε_pos.le,
            mul_le_mul_of_nonneg_left (le_of_not_ge h) ha_nn, mul_nonneg ha_nn hε_pos.le]
        have hprod : N * (1 + ε - u) ≤ c * u := by
          apply (mul_le_mul_iff_left₀ hε2_pos).mp
          nlinarith only [mul_le_mul_of_nonneg_right hIneq2 (sub_nonneg.mpr hu_le),
            mul_le_mul_of_nonneg_right hgap hu_pos.le]
        have hlin : N * ε ^ 2 ≤ N * (u-1)^2 + 2 * c * u := by
          nlinarith only [mul_nonneg hN_pos.le (sq_nonneg (1 + ε - u)),
            mul_le_mul_of_nonneg_left hprod hε_pos.le,
            mul_le_mul_of_nonneg_right hε_le_one (mul_nonneg hc hu_pos.le)]
        have hcu := mul_le_mul_of_nonneg_left (hε2_le.trans hu1) hc
        nlinarith only [hgt,hIneq1,hlin,hcu,mul_nonneg hc hu_pos.le,
          mul_le_mul_of_nonneg_left hu_le ha_nn]
      · push Not at hu_le
        have hpoly_pos : ε ^ 2 * u ≤ (u - 1) ^ 2 * (1 + ε) := by
          have hid : (u - 1) ^ 2 * (1 + ε) - ε ^ 2 * u =
              (u - (1 + ε)) * ((1 + ε) * u - 1) := by ring
          have hf1 : 0 < u - (1 + ε) := by linarith
          have hf2 : 0 < (1 + ε) * u - 1 := by nlinarith
          nlinarith
        have hN' : N * ε ^ 2 ≤ 4 * (a-c) * (1 + ε) := by
          rw [← mul_le_mul_iff_left₀ hu_pos]
          calc (N * ε ^ 2) * u = N * (ε ^ 2 * u) := by ring
            _ ≤ N * ((u - 1) ^ 2 * (1 + ε)) := mul_le_mul_of_nonneg_left hpoly_pos hN_pos.le
            _ = (N * (u - 1) ^ 2) * (1 + ε) := by ring
            _ ≤ (4 * (a-c) * u) * (1 + ε) := mul_le_mul_of_nonneg_right hIneq1 (by linarith)
            _ = (4 * (a-c) * (1 + ε)) * u := by ring
        nlinarith [mul_le_mul_of_nonneg_left hε2_le hc, mul_nonneg hc hε_pos.le]

/-- **Core Mode 0, Case 2 (`0 < ringChar C ∧ 4 * ringChar C * d < 15 * G`)**:
Combines `MobileSystem7000.resolve_basepoints_mobile_system` with two `{A, B}^⊥` Hodge projections
(for `R` and for `D_S`) and pure rational elimination (ZERO `Real.sqrt`!) to prove
`((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`! -/
theorem core_mode0_case2_large_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hlarge : 0 < ringChar C ∧
      4 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) <
        15 * inter S (differentDiv S) (poleDivZ S))
    (S_fin : Finset K) (h1 : (1 : K) ∈ S_fin) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (poleDivMobile S S_fin ⟨1, h1⟩) (poleDivX S) = (a : ℤ))
    (hDB : inter S (poleDivMobile S S_fin ⟨1, h1⟩) (poleDivZ S) = (b_0 : ℤ))
    (hH_le : inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 8 * lam < ringChar C)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hpoly : ∀ i ∈ I, ∀ m ∈ S_fin, ∃ (p : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
      p.natDegree ≤ lam ∧
      IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) p)
    (c_missing : ℕ) (hmiss : c_missing ≤ a)
    (hmissStrong : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let ε : ℚ := 1 - (15 / 2 : ℚ) * (lam : ℚ) / (ringChar C : ℚ)
    ((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  let p_q : ℚ := (ringChar C : ℚ)
  have hp_pos : (0 : ℚ) < p_q := Nat.cast_pos.mpr hlarge.1
  let ε : ℚ := 1 - (15 / 2 : ℚ) * (lam : ℚ) / p_q
  have hε_pos : (0 : ℚ) < ε := by
    dsimp only [ε]
    rw [sub_pos, div_lt_one hp_pos]
    have hlt : ((8 * lam : ℕ) : ℚ) < (ringChar C : ℚ) := Nat.cast_lt.mpr heps_pos
    push_cast at hlt; linarith [Nat.cast_nonneg (α := ℚ) lam]
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]
    have hnn : (0 : ℚ) ≤ (15 / 2 : ℚ) * (lam : ℚ) / p_q := by positivity
    linarith
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hcm_le : (c_missing : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr hmiss
  -- Trivial case `I.card = 0`:
  by_cases hI0 : I.card = 0
  · push_cast; rw [hI0, Nat.cast_zero, zero_add]
    have hfrac_nn : (1 : ℚ) ≤ 4 * (1 + ε) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε_pos)]
      nlinarith
    nlinarith
  have hN_pos : (0 : ℚ) < (I.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let D_S := poleDivMobile S S_fin ⟨1, h1⟩
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  let N : ℚ := (I.card : ℚ)
  let x : ℚ := (inter S R B : ℚ) / d
  let y : ℚ := (b_0 : ℚ) / d
  -- Positivity and comparison of `x`, `y`, `lam`, `ε`:
  have hx_gt : 4 * p_q / 15 < x := by
    dsimp only [x]
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    have hlt : 4 * p_q * d < 15 * (inter S R B : ℚ) := by
      dsimp only [p_q, d, A, B, R]
      have hcast : ((4 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) : ℤ) : ℚ) <
          ((15 * inter S (differentDiv S) (poleDivZ S) : ℤ) : ℚ) := Int.cast_lt.mpr hlarge.2
      push_cast at hcast; exact hcast
    linarith
  have hx_pos : (0 : ℚ) < x := lt_trans (by positivity) hx_gt
  have h2y_ge_x : x ≤ 2 * y := by
    dsimp only [x, y]
    rw [show 2 * ((b_0 : ℚ) / d) = (2 * (b_0 : ℚ)) / d by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
  have hy_gt : 2 * p_q / 15 < y := by linarith
  have hy_pos : (0 : ℚ) < y := lt_trans (by positivity) hy_gt
  have hlam_lt : (lam : ℚ) ≤ (1 - ε) * y := by
    have hlam_eq : (lam : ℚ) = (1 - ε) * (2 * p_q / 15) := by
      dsimp only [ε]; field_simp [ne_of_gt hp_pos] <;> ring
    rw [hlam_eq]
    have h1m_nn : 0 ≤ 1 - ε := by linarith
    nlinarith
  -- Every `i ∈ I` has `ℓ_i = R · C_i ≥ 1`, so `U = ∑ i ∈ I, ℓ_i ≥ N > 0`:
  have hℓ_pos : ∀ i ∈ I, (1 : ℚ) ≤ (inter S R (Finsupp.single (C_i i) 1) : ℚ) := fun i hi => by
    have hpos : (1 : ℤ) ≤ inter S R (Finsupp.single (C_i i) 1) :=
      ratLiftGraph_ell_pos_of_G_pos hnoX hnoZ hAA hBB (TameJung7000.inter_poleDivX_poleDivZ S hnoX)
        hnef hG_pos (hG i hi)
    exact_mod_cast hpos
  let U : ℚ := ∑ i ∈ I, (inter S R (Finsupp.single (C_i i) 1) : ℚ)
  have hU_ge_N : N ≤ U := by
    calc N = ∑ _ ∈ I, (1 : ℚ) := by simp [N]
      _ ≤ U := Finset.sum_le_sum hℓ_pos
  have hU_pos : (0 : ℚ) < U := lt_of_lt_of_le hN_pos hU_ge_N
  have hU_ne0 : U ≠ 0 := ne_of_gt hU_pos
  -- Resolve basepoints of `D_S`: `B_0 ≤ D_S²` and `∑ D_S · C_i ≤ N * lam + B_0`!
  obtain ⟨B_0_nat, hB0_le_DS2, hsum_DS_le⟩ :=
    resolve_basepoints_mobile_system hnoX hnoZ S_fin h1 h0 I z C_i hz_inj hG lam hpoly
  let B0 : ℚ := (B_0_nat : ℚ)
  have hB0_nn : (0 : ℚ) ≤ B0 := Nat.cast_nonneg B_0_nat
  have hB0_le_DS2_q : B0 ≤ (inter S D_S D_S : ℚ) := by
    dsimp only [B0, D_S]; exact_mod_cast hB0_le_DS2
  have hDS2_le_2ay : (inter S D_S D_S : ℚ) ≤ 2 * (a : ℚ) * y := by
    have h := P2CechHodge7000.inter_self_le_two_mul_AB_div S A B D_S hAA hBB hAB
    rw [hDA, hDB] at h
    dsimp only [y, d]; push_cast at h ⊢
    rw [← mul_div_assoc]; exact h
  have hB0_le_2ay : B0 ≤ 2 * (a : ℚ) * y := le_trans hB0_le_DS2_q hDS2_le_2ay
  have hRR_nn : (0 : ℚ) ≤ (inter S R R : ℚ) := by
    have h := (horiz_different_self_inter_bounds hnef).1
    exact_mod_cast h
  -- **Hodge Projection #1 (`M = R`, constant weight `w = (U - N * x) / U`)**:
  have hHodge1 : (U - N * x) ^ 2 ≤ 4 * ((a : ℚ) - c_missing) * x * U := by
    let w1 : ℚ := (U - N * x) / U
    have hH := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB R I z C_i hz_inj hG (fun _ => w1)
    have hsum1 : ∑ i ∈ I, w1 * ((inter S R (Finsupp.single (C_i i) 1) : ℚ) - x) = w1 * (U - N * x) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ I, w1 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) = w1 ^ 2 * U := by
      rw [← Finset.mul_sum]
    change (inter S R R : ℚ) - 2 * (inter S R A : ℚ) * x +
        2 * ∑ i ∈ I, w1 * ((inter S R (Finsupp.single (C_i i) 1) : ℚ) - x) -
        ∑ i ∈ I, w1 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 at hH
    rw [hsum1, hsum2] at hH
    have hcomb : 2 * (w1 * (U - N * x)) - w1 ^ 2 * U = (U - N * x) ^ 2 / U := by
      dsimp only [w1]; field_simp [hU_ne0]; ring
    have hdiv_le : (U - N * x) ^ 2 / U ≤ 2 * (inter S R A : ℚ) * x := by linarith
    have hH_le_q : (inter S R A : ℚ) ≤ 2 * ((a : ℚ) - c_missing) := by
      have ht : 2 * (c_missing : ℚ) + (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by
        exact_mod_cast hmissStrong
      linarith
    rw [div_le_iff₀ hU_pos] at hdiv_le
    have hxU : 0 ≤ x * U := mul_nonneg (le_of_lt hx_pos) (le_of_lt hU_pos)
    nlinarith
  -- **Hodge Projection #2 (`M = D_S`, constant weight `w = (∑ D_S · C_i - N * y) / U`)**:
  let S_DC : ℚ := ∑ i ∈ I, (inter S D_S (Finsupp.single (C_i i) 1) : ℚ)
  have hHodge2 : (N * y - S_DC) ^ 2 ≤ (2 * (a : ℚ) * y - B0) * U := by
    let w2 : ℚ := (S_DC - N * y) / U
    have hH := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB D_S I z C_i hz_inj hG (fun _ => w2)
    have hDB_q : (inter S D_S B : ℚ) / d = y := by rw [hDB]; rfl
    have hDA_q : (inter S D_S A : ℚ) = (a : ℚ) := by exact_mod_cast hDA
    have hsum1 : ∑ i ∈ I, w2 * ((inter S D_S (Finsupp.single (C_i i) 1) : ℚ) - y) = w2 * (S_DC - N * y) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ I, w2 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) = w2 ^ 2 * U := by
      rw [← Finset.mul_sum]
    change (inter S D_S D_S : ℚ) - 2 * (inter S D_S A : ℚ) * ((inter S D_S B : ℚ) / d) +
        2 * ∑ i ∈ I, w2 * ((inter S D_S (Finsupp.single (C_i i) 1) : ℚ) - (inter S D_S B : ℚ) / d) -
        ∑ i ∈ I, w2 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 at hH
    rw [hDB_q, hDA_q, hsum1, hsum2] at hH
    have hcomb : 2 * (w2 * (S_DC - N * y)) - w2 ^ 2 * U = (N * y - S_DC) ^ 2 / U := by
      dsimp only [w2]; field_simp [hU_ne0]; ring
    have hdiv_le : (N * y - S_DC) ^ 2 / U ≤ 2 * (a : ℚ) * y - B0 := by linarith
    rwa [div_le_iff₀ hU_pos] at hdiv_le
  have hS_DC_le : S_DC ≤ N * (lam : ℚ) + B0 := by
    dsimp only [S_DC, N, B0, D_S]
    have hcast : ((∑ i ∈ I, inter S (poleDivMobile S S_fin ⟨1, h1⟩) (Finsupp.single (C_i i) 1) : ℤ) : ℚ) ≤
        (((I.card : ℤ) * (lam : ℤ) + (B_0_nat : ℤ) : ℤ) : ℚ) := Int.cast_le.mpr hsum_DS_le
    push_cast at hcast; exact hcast
  push_cast
  exact case2_rational_elimination N (a : ℚ) x y ε U B0 S_DC (lam : ℚ) (c_missing : ℚ)
    hN_pos ha_nn hx_pos hy_pos h2y_ge_x hε_pos hε_le_one hU_pos hB0_nn hB0_le_2ay
    hlam_lt hS_DC_le hHodge1 hHodge2 (Nat.cast_nonneg _) hcm_le

end Case2LargeDifferent

/-! ## Section 4: Unified Core Mode 0 Surface Bound -/

section UnifiedCoreMode0

/-- **Unified Core Mode 0 Surface Counting Bound (`Theorem 22.J`, `G > 0` regime)**:
On a minimal tame Jung resolution `S` with `G = R · B > 0`, for ANY mobile linear system `S_fin`
(`1 ∈ S_fin`, `D_S · A = a`, `D_S · B = b_0`, `H ≤ 2 a`, `G ≤ 2 b_0`), ANY finite family of
distinct rational lift graphs `(z i, C_i i)` (`i ∈ I`) on which every `m ∈ S_fin` restricts to a
polynomial in `X` of degree `≤ lam`, and ANY `c_missing` with `2 * c_missing + H ≤ 2 * a`,
whenever `ringChar C > 0` and `8 * lam < ringChar C`:
`((I.card + c_missing : ℕ) : ℚ) ≤ max (49 / 5) (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`
where `ε = 1 - (15 / 2) * lam / ringChar C`! -/
theorem core_mode0_surface_bound {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hp_pos : 0 < ringChar C)
    (S_fin : Finset K) (h1 : (1 : K) ∈ S_fin) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (poleDivMobile S S_fin ⟨1, h1⟩) (poleDivX S) = (a : ℤ))
    (hDB : inter S (poleDivMobile S S_fin ⟨1, h1⟩) (poleDivZ S) = (b_0 : ℤ))
    (hH_le : inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 8 * lam < ringChar C)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hpoly : ∀ i ∈ I, ∀ m ∈ S_fin, ∃ (p : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
      p.natDegree ≤ lam ∧
      IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) p)
    (c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let ε : ℚ := 1 - (15 / 2 : ℚ) * (lam : ℚ) / (ringChar C : ℚ)
    ((I.card + c_missing : ℕ) : ℚ) ≤ max (49 / 5) (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  by_cases hsmall : 15 * inter S (differentDiv S) (poleDivZ S) ≤
      4 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S)
  · have hsmall_bound := core_mode0_case1_small_different hnoX hnoZ htame hnef hAA hBB hAB hG_pos
      (Or.inr hsmall) I z C_i hz_inj hG a c_missing hmiss
    exact le_trans hsmall_bound (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
  · push Not at hsmall
    have hRA_nn : 0 ≤ inter S (differentDiv S) (poleDivX S) := by
      rw [inter_comm]
      conv_rhs => rw [← Finsupp.sum_single (differentDiv S)]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_nonneg fun W _ => ?_
      rw [show Finsupp.single W (differentDiv S W) = (differentDiv S W) • Finsupp.single W 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, smul_eq_mul]
      refine mul_nonneg (div_nonneg_apply (differentDiv_nonneg S) W) ?_
      rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
    have hcm_le : c_missing ≤ a := by omega
    have h2 := core_mode0_case2_large_different hnoX hnoZ hnef hAA hBB hAB hG_pos
      ⟨hp_pos, hsmall⟩ S_fin h1 h0 a b_0 hDA hDB hH_le hG_le lam heps_pos I z C_i hz_inj hG
      hpoly c_missing hcm_le hmiss
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)

end UnifiedCoreMode0

end

end CoreMode0Hodge7000
