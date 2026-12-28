import ProximityPrize.SubmissionLower.LegacyPart058
import ProximityPrize.SubmissionLower.LegacyPart059
import Mathlib.RingTheory.Polynomial.Basic
import ProximityPrize.SubmissionLower.LegacyPart057

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart062
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace BranchContact7000
noncomputable section
open scoped BigOperators Classical Polynomial
open Polynomial
open IsLocalRing
open LocalSurface2D7000
open SurfaceAtlas7000
open SurfaceAtlas7000.ProjModel
open SurfaceInter7000
open SurfaceBlowup7000
open PointBlowup7000
open SurfaceCanonical7000
open CurveFiberDeg7000
open SmoothAdjunction7000
open TameJung7000
open BranchContactCore7000
open BranchContactHoriz7000
open InsepFiber7000
open BranchContactChain7000
section DominanceAndPlaces
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
omit [IsAlgClosed C] in
lemma noBasePt_of_dominates {S' S : SmoothProjSurface C K}
    (hdom : Dominates S'.toProjModel S.toProjModel) {f : K} (hno : NoBasePt S f) :
    NoBasePt S' f := fun Q => by
  rcases hno (mapClosedPt hdom Q) with hf | hfinv
  · exact Or.inl (mapClosedPt_le hdom Q hf)
  · exact Or.inr (mapClosedPt_le hdom Q hfinv)
lemma exists_primeDiv_eq_of_closedPt_le_dvr (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (W_O : Subalgebra C K)
    [IsDiscreteValuationRing W_O] [IsFractionRing W_O K]
    (hPW : P.1 ≤ W_O)
    {x_out : P.1} (hx_mP : x_out ∈ maximalIdeal P.1)
    (hx_not_mW : (⟨x_out.1, hPW x_out.2⟩ : W_O) ∉ maximalIdeal W_O) :
    ∃ W_S : S.toProjModel.PrimeDiv, W_S.1 = W_O := by
  rcases S.toProjModel.exists_unique_center_of_dvr W_O with ⟨P_W, hdom_PW⟩ | ⟨D, hdom_D⟩
  ·
    exfalso
    have hP_eq : P = P_W := by
      obtain ⟨j₁, m₁, hm₁, hP₁⟩ := P.2
      obtain ⟨j₂, m₂, hm₂, hP₂⟩ := P_W.2
      have hA1_le_P : S.toProjModel.affineChart j₁ ≤ P.1 :=
        hP₁.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₁) m₁ hm₁.isPrime
      have hA2_le_PW : S.toProjModel.affineChart j₂ ≤ P_W.1 :=
        hP₂.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₂) m₂ hm₂.isPrime
      let r : K := S.toProjModel.coords j₂ / S.toProjModel.coords j₁
      let rinv : K := S.toProjModel.coords j₁ / S.toProjModel.coords j₂
      have hr_P : r ∈ P.1 := hA1_le_P (S.toProjModel.ratio_mem_affineChart j₂ j₁)
      have hrinv_PW : rinv ∈ P_W.1 := hA2_le_PW (S.toProjModel.ratio_mem_affineChart j₁ j₂)
      have hr_mul : r * rinv = 1 := by
        dsimp only [r, rinv]
        field_simp [S.toProjModel.coords_ne_zero j₁, S.toProjModel.coords_ne_zero j₂]
      have hrinv_not_mPW : (⟨rinv, hrinv_PW⟩ : P_W.1) ∉ maximalIdeal P_W.1 := fun hmem => by
        have h1 : (⟨r, hPW hr_P⟩ : W_O) * ⟨rinv, hdom_PW.1 hrinv_PW⟩ = 1 := Subtype.ext hr_mul
        have hmu : (⟨rinv, hdom_PW.1 hrinv_PW⟩ : W_O) ∈ maximalIdeal W_O := hdom_PW.2 ⟨rinv, hrinv_PW⟩ hmem
        exact (IsLocalRing.maximalIdeal.isMaximal W_O).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal W_O).mul_mem_left _ hmu) isUnit_one)
      have hr_PW : r ∈ P_W.1 := by
        have hinv_u : IsUnit (⟨rinv, hrinv_PW⟩ : P_W.1) := by
          by_contra hnu; exact hrinv_not_mPW ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨u, hu⟩ := hinv_u.exists_left_inv
        have hu_eq : u.1 = r := by
          have h1 : u.1 * rinv = 1 := congr_arg Subtype.val hu
          have hrinv0 : rinv ≠ 0 := div_ne_zero (S.toProjModel.coords_ne_zero j₁) (S.toProjModel.coords_ne_zero j₂)
          exact mul_right_cancel₀ hrinv0 (h1.trans hr_mul.symm)
        exact hu_eq ▸ u.2
      have hA1_le_PW : S.toProjModel.affineChart j₁ ≤ P_W.1 := by
        show Algebra.adjoin C (Set.range fun i => S.toProjModel.coords i / S.toProjModel.coords j₁) ≤ P_W.1
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        dsimp only
        have hEq : S.toProjModel.coords i / S.toProjModel.coords j₁ =
            (S.toProjModel.coords i / S.toProjModel.coords j₂) * r := by
          dsimp only [r]; field_simp [S.toProjModel.coords_ne_zero j₁, S.toProjModel.coords_ne_zero j₂]
        rw [hEq]
        exact P_W.1.mul_mem (hA2_le_PW (S.toProjModel.ratio_mem_affineChart i j₂)) hr_PW
      obtain ⟨hm₁', hP₁_loc⟩ := P.eq_locSubalgebra_of_le j₁ hA1_le_P
      obtain ⟨hm₂', hP₂_loc⟩ := P_W.eq_locSubalgebra_of_le j₁ hA1_le_PW
      have hm_eq : (maximalIdeal P.1).comap (Subalgebra.inclusion hA1_le_P).toRingHom =
          (maximalIdeal P_W.1).comap (Subalgebra.inclusion hA1_le_PW).toRingHom := by
        refine (hm₂'.eq_of_le hm₁'.ne_top fun a ha => ?_).symm
        by_contra ha_not

        have ha_P_unit : IsUnit (⟨a.1, hA1_le_P a.2⟩ : P.1) := by
          by_contra hnu; exact ha_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        have ha_W_unit : IsUnit (⟨a.1, hPW (hA1_le_P a.2)⟩ : W_O) :=
          ha_P_unit.map (Subalgebra.inclusion hPW).toRingHom
        exact (IsLocalRing.mem_maximalIdeal _).mp (hdom_PW.2 ⟨a.1, hA1_le_PW a.2⟩ ha) ha_W_unit
      apply Subtype.ext
      rw [hP₁_loc, hP₂_loc]; congr 1
    exact hx_not_mW (hdom_PW.2 ⟨x_out.1, hP_eq ▸ x_out.2⟩ (by cases hP_eq; exact hx_mP))
  ·
    refine ⟨D, le_antisymm hdom_D.1 fun y hy => ?_⟩
    by_contra hy_not
    have hy0 : y ≠ 0 := fun h0 => hy_not (h0 ▸ D.1.zero_mem)
    have hyinv_D : y⁻¹ ∈ D.1 := (dvrValuationSubring D.1).mem_or_inv_mem y |>.resolve_left hy_not
    have hinv_mD : (⟨y⁻¹, hyinv_D⟩ : D.1) ∈ maximalIdeal D.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
      have h1 : y⁻¹ * u.1 = 1 := congr_arg Subtype.val hu_eq
      have hyu : y = u.1 := mul_left_cancel₀ (inv_ne_zero hy0) (by rw [inv_mul_cancel₀ hy0, h1])
      exact hy_not (hyu ▸ u.2)
    have hinv_mW := hdom_D.2 _ hinv_mD
    have h1 : (⟨y, hy⟩ : W_O) * ⟨y⁻¹, hdom_D.1 hyinv_D⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
    exact (IsLocalRing.maximalIdeal.isMaximal W_O).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal W_O).mul_mem_left _ hinv_mW) isUnit_one)
def DominatesClosedPt {S : SmoothProjSurface C K} (D_j : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hPD : P.onDiv D_j)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    (v : CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1)) : Prop :=
  (∀ a : P.1, CurveRR7000.Place.val C (IsLocalRing.ResidueField D_j.1) v
    (IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩) ≤ 1) ∧
  (∀ a : P.1, a ∈ maximalIdeal P.1 → CurveRR7000.Place.val C (IsLocalRing.ResidueField D_j.1) v
    (IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩) < 1)
lemma closedPt_eq_of_dominated_by_place {S : SmoothProjSurface C K} (D_j : S.toProjModel.PrimeDiv)
    {P₁ P₂ : S.toProjModel.ClosedPt} {hP₁D : P₁.onDiv D_j} {hP₂D : P₂.onDiv D_j}
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    {v : CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1)}
    (h1 : DominatesClosedPt D_j P₁ hP₁D v) (h2 : DominatesClosedPt D_j P₂ hP₂D v) :
    P₁ = P₂ := by
  let L := IsLocalRing.ResidueField D_j.1
  obtain ⟨j₁, m₁, hm₁, hP₁⟩ := P₁.2
  obtain ⟨j₂, m₂, hm₂, hP₂⟩ := P₂.2
  have hA1_le_P1 : S.toProjModel.affineChart j₁ ≤ P₁.1 :=
    hP₁.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₁) m₁ hm₁.isPrime
  have hA2_le_P2 : S.toProjModel.affineChart j₂ ≤ P₂.1 :=
    hP₂.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₂) m₂ hm₂.isPrime
  let r : K := S.toProjModel.coords j₂ / S.toProjModel.coords j₁
  let rinv : K := S.toProjModel.coords j₁ / S.toProjModel.coords j₂
  have hr_P1 : r ∈ P₁.1 := hA1_le_P1 (S.toProjModel.ratio_mem_affineChart j₂ j₁)
  have hrinv_P2 : rinv ∈ P₂.1 := hA2_le_P2 (S.toProjModel.ratio_mem_affineChart j₁ j₂)
  have hr_mul : r * rinv = 1 := by
    dsimp only [r, rinv]
    field_simp [S.toProjModel.coords_ne_zero j₁, S.toProjModel.coords_ne_zero j₂]
  have hres_mul : IsLocalRing.residue D_j.1 ⟨r, hP₁D hr_P1⟩ * IsLocalRing.residue D_j.1 ⟨rinv, hP₂D hrinv_P2⟩ = 1 := by
    rw [← map_mul]; exact (congr_arg (IsLocalRing.residue D_j.1) (Subtype.ext hr_mul)).trans (map_one _)
  have hval_r_le : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r, hP₁D hr_P1⟩) ≤ 1 := h1.1 ⟨r, hr_P1⟩
  have hval_rinv_le : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv, hP₂D hrinv_P2⟩) ≤ 1 := h2.1 ⟨rinv, hrinv_P2⟩
  have hval_prod : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r, hP₁D hr_P1⟩) *
      CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv, hP₂D hrinv_P2⟩) = 1 := by
    rw [← map_mul, hres_mul, map_one]
  have hrinv_not_mP2 : (⟨rinv, hrinv_P2⟩ : P₂.1) ∉ maximalIdeal P₂.1 := fun hmem => by
    have hlt : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv, hP₂D hrinv_P2⟩) < 1 :=
      h2.2 ⟨rinv, hrinv_P2⟩ hmem
    have hprod_lt : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r, hP₁D hr_P1⟩) *
        CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv, hP₂D hrinv_P2⟩) < 1 :=
      (mul_le_mul_of_nonneg_right hval_r_le zero_le).trans_lt (by simpa using hlt)
    exact lt_irrefl 1 (hval_prod ▸ hprod_lt)
  have hr_P2 : r ∈ P₂.1 := by
    have hinv_u : IsUnit (⟨rinv, hrinv_P2⟩ : P₂.1) := by
      by_contra hnu; exact hrinv_not_mP2 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hinv_u.exists_left_inv
    have hu_eq : u.1 = r := by
      have h1' : u.1 * rinv = 1 := congr_arg Subtype.val hu
      have hrinv0 : rinv ≠ 0 := div_ne_zero (S.toProjModel.coords_ne_zero j₁) (S.toProjModel.coords_ne_zero j₂)
      exact mul_right_cancel₀ hrinv0 (h1'.trans hr_mul.symm)
    exact hu_eq ▸ u.2
  have hA1_le_P2 : S.toProjModel.affineChart j₁ ≤ P₂.1 := by
    show Algebra.adjoin C (Set.range fun i => S.toProjModel.coords i / S.toProjModel.coords j₁) ≤ P₂.1
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hEq : S.toProjModel.coords i / S.toProjModel.coords j₁ =
        (S.toProjModel.coords i / S.toProjModel.coords j₂) * r := by
      dsimp only [r]; field_simp [S.toProjModel.coords_ne_zero j₁, S.toProjModel.coords_ne_zero j₂]
    rw [hEq]
    exact P₂.1.mul_mem (hA2_le_P2 (S.toProjModel.ratio_mem_affineChart i j₂)) hr_P2
  obtain ⟨hm₁', hP₁_loc⟩ := P₁.eq_locSubalgebra_of_le j₁ hA1_le_P1
  obtain ⟨hm₂', hP₂_loc⟩ := P₂.eq_locSubalgebra_of_le j₁ hA1_le_P2
  have hm_eq : (maximalIdeal P₁.1).comap (Subalgebra.inclusion hA1_le_P1).toRingHom =
      (maximalIdeal P₂.1).comap (Subalgebra.inclusion hA1_le_P2).toRingHom := by
    refine hm₁'.eq_of_le hm₂'.ne_top fun a ha => ?_


    have hlt1 : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨a.1, hP₁D (hA1_le_P1 a.2)⟩) < 1 :=
      h1.2 ⟨a.1, hA1_le_P1 a.2⟩ ha
    let c₂ : C := P₂.ev ⟨a.1, hA1_le_P2 a.2⟩
    have hsub_m2 : (⟨a.1, hA1_le_P2 a.2⟩ : P₂.1) - algebraMap C P₂.1 c₂ ∈ maximalIdeal P₂.1 :=
      P₂.sub_ev_mem_maximalIdeal ⟨a.1, hA1_le_P2 a.2⟩
    have hlt2 : CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨a.1, hP₁D (hA1_le_P1 a.2)⟩ -
        algebraMap C L c₂) < 1 := by
      have hres_sub : IsLocalRing.residue D_j.1
            ⟨(⟨a.1, hA1_le_P2 a.2⟩ - algebraMap C P₂.1 c₂ : P₂.1).1,
              hP₂D (P₂.1.sub_mem (hA1_le_P2 a.2) (P₂.1.algebraMap_mem c₂))⟩ =
          IsLocalRing.residue D_j.1 ⟨a.1, hP₁D (hA1_le_P1 a.2)⟩ - algebraMap C L c₂ := by
        change IsLocalRing.residue D_j.1 (⟨a.1, hP₁D (hA1_le_P1 a.2)⟩ - algebraMap C D_j.1 c₂) = _
        rw [map_sub]; rfl
      rw [← hres_sub]; exact h2.2 _ hsub_m2
    have hc2_zero : c₂ = 0 := by
      by_contra hc2
      have hrew : algebraMap C L c₂ =
          IsLocalRing.residue D_j.1 ⟨a.1, hP₁D (hA1_le_P1 a.2)⟩ -
            (IsLocalRing.residue D_j.1 ⟨a.1, hP₁D (hA1_le_P1 a.2)⟩ - algebraMap C L c₂) := by ring
      have hlt_c : CurveRR7000.Place.val C L v (algebraMap C L c₂) < 1 := by
        rw [hrew]; exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt1 hlt2)
      rw [CurveRR7000.Place.val_algebraMap_F C L v hc2] at hlt_c
      exact lt_irrefl 1 hlt_c
    exact (ProjModel.ClosedPt.ev_eq_zero_iff P₂ ⟨a.1, hA1_le_P2 a.2⟩).mp hc2_zero
  apply Subtype.ext
  rw [hP₁_loc, hP₂_loc]; congr 1
lemma place_of_smooth_pt_dominating [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    {S S₁ : SmoothProjSurface C K}
    (hdom : Dominates S₁.toProjModel S.toProjModel)
    (D_j : S.toProjModel.PrimeDiv) (hnoZ₁ : NoBasePt S₁ (zk C K))
    (P₁ : S₁.toProjModel.ClosedPt)
    (hP₁D : P₁.onDiv (strictTransform S₁ S hdom D_j))
    (hm1 : multAt P₁.1 (localEq S₁ P₁ (strictTransform S₁ S hdom D_j)) = 1)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)] :
    let D₁ := strictTransform S₁ S hdom D_j
    let hD₁_val : D₁.1 = D_j.1 := strictTransform_val S₁ S hdom D_j
    let hPD : (mapClosedPt hdom P₁).onDiv D_j :=
      (mapClosedPt_le hdom P₁).trans (hD₁_val ▸ hP₁D)
    ∃ v : CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1),
      DominatesClosedPt D_j (mapClosedPt hdom P₁) hPD v ∧
      (∀ a : P₁.1, a ≠ 0 → S₁.ordVal D₁ a.1 = 0 →
        CurveRR7000.Place.ord C (IsLocalRing.ResidueField D_j.1) v
          (IsLocalRing.residue D_j.1 ⟨a.1, hD₁_val ▸ hP₁D a.2⟩) =
        (LocalSurface2D7000.localInterLength P₁.1 a (localEq S₁ P₁ D₁) : ℤ)) := by
  dsimp only
  let L := IsLocalRing.ResidueField D_j.1
  let D₁ := strictTransform S₁ S hdom D_j
  have hD₁_val : D₁.1 = D_j.1 := strictTransform_val S₁ S hdom D_j
  have hPD : (mapClosedPt hdom P₁).onDiv D_j := (mapClosedPt_le hdom P₁).trans (hD₁_val ▸ hP₁D)

  obtain ⟨S_sm, hdom_sm, hsm, _, _, _, hover⟩ := exists_smooth_res_preserving_localInter S₁ D₁ hnoZ₁
  let D_sm := strictTransform S_sm S₁ hdom_sm D₁
  have hDsm_val : D_sm.1 = D_j.1 := (strictTransform_val S_sm S₁ hdom_sm D₁).trans hD₁_val

  have hplace_bij_aux : ∀ (D' : S_sm.toProjModel.PrimeDiv) (hD : D'.1 = D_j.1), IsSmoothCurve S_sm D' →
      ∃ e : {Q : S_sm.toProjModel.ClosedPt // Q.onDiv D'} ≃ CurveRR7000.Place C L,
        ∀ (Q : {Q : S_sm.toProjModel.ClosedPt // Q.onDiv D'}) (a : Q.1.1),
          a ≠ 0 → S_sm.ordVal D' a.1 = 0 →
          (LocalSurface2D7000.localInterLength Q.1.1 a (localEq S_sm Q.1 D') : ℤ) =
            CurveRR7000.Place.ord C L (e Q) (IsLocalRing.residue D_j.1 ⟨a.1, hD ▸ Q.2 a.2⟩) := by
    intro D' hD hsmD
    cases D' with
    | mk R' hR' =>
      dsimp only at hD; subst hD
      obtain ⟨e, _, hlen⟩ := SmoothAdjunction7000.smooth_place_bijection S_sm ⟨D_j.1, hR'⟩ hsmD
      exact ⟨e, hlen⟩
  obtain ⟨e, he_len⟩ := hplace_bij_aux D_sm hDsm_val hsm
  obtain ⟨overP, _, hsum_len⟩ := hover P₁ hP₁D

  obtain ⟨t, hmax_t⟩ := exists_regular_params_of_multAt_one hm1
  have ht_mP : t ∈ maximalIdeal P₁.1 := hmax_t.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have ht_ne0 : t ≠ 0 :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rwa [Set.pair_comm])).1
  have ht_ord : S₁.ordVal D₁ t.1 = 0 := by
    have hnn : 0 ≤ S₁.ordVal D₁ t.1 :=
      (dvrOrd_nonneg_iff D₁.1 (fun h => ht_ne0 (Subtype.ext h))).mpr (hP₁D t.2)
    by_contra hne0
    have hpos : 0 < S₁.ordVal D₁ t.1 := by omega
    have hm : t ∈ (maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁D).toRingHom :=
      ((dvrOrd_pos_iff D₁.1 (fun h => ht_ne0 (Subtype.ext h))).mp hpos).2
    rw [localEq_span_of_onDiv S₁ P₁ D₁ hP₁D] at hm
    exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_t).2.2.1 hm
  have ht_len1 : LocalSurface2D7000.localInterLength P₁.1 t (localEq S₁ P₁ D₁) = 1 := by
    rw [LocalSurface2D7000.localInterLength_comm]; exact LocalSurface2D7000.localInterLength_params hmax_t
  have hsum_t : ∑ Q ∈ overP,
      (LocalSurface2D7000.localInterLength Q.1.1
        ⟨t.1, (Q.2.2 ▸ mapClosedPt_le hdom_sm Q.1) t.2⟩ (localEq S_sm Q.1 D_sm) : ℤ) = 1 := by
    rw [hsum_len t ht_ne0 ht_ord, ht_len1]; rfl
  have hterm_pos : ∀ Q ∈ overP, (1 : ℤ) ≤
      (LocalSurface2D7000.localInterLength Q.1.1
        ⟨t.1, (Q.2.2 ▸ mapClosedPt_le hdom_sm Q.1) t.2⟩ (localEq S_sm Q.1 D_sm) : ℤ) := fun Q _ => by
    have hle_Q : P₁.1 ≤ Q.1.1 := by have h := mapClosedPt_le hdom_sm Q.1; rwa [Q.2.2] at h
    have hdom_Q := ProjModel.ClosedPt.isDominatedBy_of_closedPt P₁ Q.1 hle_Q
    let tQ : Q.1.1 := ⟨t.1, hle_Q t.2⟩
    have htQ_m : tQ ∈ maximalIdeal Q.1.1 := hdom_Q.2 t ht_mP
    have htQ_ne0 : tQ ≠ 0 := fun h => ht_ne0 (Subtype.ext (by simpa [tQ] using congr_arg Subtype.val h))
    have htQ_ord : S_sm.ordVal D_sm tQ.1 = 0 := by
      rw [ordVal_congr_subalg (strictTransform_val S_sm S₁ hdom_sm D₁)]; exact ht_ord
    have hcop := coprime_localEq_of_ordVal_zero S_sm D_sm Q.2.1 htQ_ne0 htQ_ord
    have hI_le : Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1) ≤ maximalIdeal Q.1.1 := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨htQ_m, IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S_sm Q.1 D_sm Q.2.1 ▸ (primeDiv_comap_height_one S_sm Q.1 D_sm Q.2.1).1).ne_top
        (Ideal.subset_span rfl)⟩
    have hne_top : Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1) ≠ ⊤ := fun htop =>
      (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
    have hlen_ne : Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1)) ≠ ⊤ :=
      LocalSurface2D7000.length_quotient_span_pair_ne_top htQ_ne0 hcop
    have hnt : Nontrivial (Q.1.1 ⧸ Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1)) :=
      Ideal.Quotient.nontrivial_iff.mpr hne_top
    have hne0 : Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1)) ≠ 0 :=
      ne_of_gt (Module.length_pos_iff.mpr hnt)
    have htoNat : (Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1))).toNat ≠ 0 :=
      fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
    change (1 : ℤ) ≤ ((Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ, localEq S_sm Q.1 D_sm} : Set Q.1.1))).toNat : ℤ)
    omega
  have hcard_eq_one : overP.card = 1 := by
    have hle1 : (overP.card : ℤ) ≤ 1 := by
      calc (overP.card : ℤ) = ∑ _ ∈ overP, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ overP, (LocalSurface2D7000.localInterLength Q.1.1
              ⟨t.1, (Q.2.2 ▸ mapClosedPt_le hdom_sm Q.1) t.2⟩ (localEq S_sm Q.1 D_sm) : ℤ) :=
            Finset.sum_le_sum hterm_pos
        _ = 1 := hsum_t
    have hne : overP.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_t
      exact zero_ne_one hsum_t
    have hge1 : 1 ≤ overP.card := Finset.one_le_card.mpr hne
    omega
  obtain ⟨Q₀, hover_eq⟩ := Finset.card_eq_one.mp hcard_eq_one
  let v : CurveRR7000.Place C L := e ⟨Q₀.1, Q₀.2.1⟩
  have hord_eq : ∀ a : P₁.1, a ≠ 0 → S₁.ordVal D₁ a.1 = 0 →
      CurveRR7000.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1, hD₁_val ▸ hP₁D a.2⟩) =
      (LocalSurface2D7000.localInterLength P₁.1 a (localEq S₁ P₁ D₁) : ℤ) := fun a ha0 ha_ord => by
    have hsum_a := hsum_len a ha0 ha_ord
    rw [hover_eq, Finset.sum_singleton] at hsum_a
    rw [← hsum_a]
    let aQ : Q₀.1.1 := ⟨a.1, (Q₀.2.2 ▸ mapClosedPt_le hdom_sm Q₀.1) a.2⟩
    have haQ_ne0 : aQ ≠ 0 := fun h => ha0 (Subtype.ext (by simpa [aQ] using congr_arg Subtype.val h))
    have haQ_ord : S_sm.ordVal D_sm aQ.1 = 0 := by
      rw [ordVal_congr_subalg (strictTransform_val S_sm S₁ hdom_sm D₁)]; exact ha_ord
    exact (he_len ⟨Q₀.1, Q₀.2.1⟩ aQ haQ_ne0 haQ_ord).symm
  refine ⟨v, ⟨?_, ?_⟩, hord_eq⟩
  · intro a
    let a₁ : P₁.1 := ⟨a.1, mapClosedPt_le hdom P₁ a.2⟩
    by_cases hres0 : IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩ = 0
    · rw [hres0, map_zero]; exact bot_le
    · have ha₁_ne0 : a₁ ≠ 0 := fun h0 => hres0 (by
        have h1 : a.1 = 0 := congr_arg Subtype.val h0
        change IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩ = 0
        rw [show (⟨a.1, hPD a.2⟩ : D_j.1) = 0 from Subtype.ext h1, map_zero])
      have ha₁_ord : S₁.ordVal D₁ a₁.1 = 0 := by
        have hnn : 0 ≤ S₁.ordVal D₁ a₁.1 := (dvrOrd_nonneg_iff D₁.1 (fun h => ha₁_ne0 (Subtype.ext h))).mpr (hP₁D a₁.2)
        by_contra hne0
        have hpos : 0 < S.ordVal D_j a.1 := by
          have : 0 < S₁.ordVal D₁ a₁.1 := by omega
          rwa [ordVal_congr_subalg hD₁_val] at this
        have hm := ((dvrOrd_pos_iff D_j.1 (fun h => ha₁_ne0 (Subtype.ext h))).mp hpos).2
        exact hres0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      have hord_nn : 0 ≤ CurveRR7000.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩) := by
        rw [hord_eq a₁ ha₁_ne0 ha₁_ord]; exact Nat.cast_nonneg _
      rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v hres0, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
  · intro a ha_m
    let a₁ : P₁.1 := ⟨a.1, mapClosedPt_le hdom P₁ a.2⟩
    have ha₁_m : a₁ ∈ maximalIdeal P₁.1 :=
      (ProjModel.ClosedPt.isDominatedBy_of_closedPt (mapClosedPt hdom P₁) P₁ (mapClosedPt_le hdom P₁)).2 a ha_m
    by_cases hres0 : IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩ = 0
    · rw [hres0, map_zero]; exact zero_lt_one
    · have ha₁_ne0 : a₁ ≠ 0 := fun h0 => hres0 (by
        have h1 : a.1 = 0 := congr_arg Subtype.val h0
        rw [show (⟨a.1, hPD a.2⟩ : D_j.1) = 0 from Subtype.ext h1, map_zero])
      have ha₁_ord : S₁.ordVal D₁ a₁.1 = 0 := by
        have hnn : 0 ≤ S₁.ordVal D₁ a₁.1 := (dvrOrd_nonneg_iff D₁.1 (fun h => ha₁_ne0 (Subtype.ext h))).mpr (hP₁D a₁.2)
        by_contra hne0
        have hpos : 0 < S.ordVal D_j a.1 := by
          have : 0 < S₁.ordVal D₁ a₁.1 := by omega
          rwa [ordVal_congr_subalg hD₁_val] at this
        have hm := ((dvrOrd_pos_iff D_j.1 (fun h => ha₁_ne0 (Subtype.ext h))).mp hpos).2
        exact hres0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      have hcop := coprime_localEq_of_ordVal_zero S₁ D₁ hP₁D ha₁_ne0 ha₁_ord
      have hI_le : Ideal.span ({a₁, localEq S₁ P₁ D₁} : Set P₁.1) ≤ maximalIdeal P₁.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨ha₁_m, IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S₁ P₁ D₁ hP₁D ▸ (primeDiv_comap_height_one S₁ P₁ D₁ hP₁D).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({a₁, localEq S₁ P₁ D₁} : Set P₁.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal P₁.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne : Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁, localEq S₁ P₁ D₁} : Set P₁.1)) ≠ ⊤ :=
        LocalSurface2D7000.length_quotient_span_pair_ne_top ha₁_ne0 hcop
      have hne0 : Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁, localEq S₁ P₁ D₁} : Set P₁.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁, localEq S₁ P₁ D₁} : Set P₁.1))).toNat ≠ 0 :=
        fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      have hord_pos : 1 ≤ CurveRR7000.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1, hPD a.2⟩) := by
        rw [hord_eq a₁ ha₁_ne0 ha₁_ord]; unfold LocalSurface2D7000.localInterLength; omega
      rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v hres0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
end DominanceAndPlaces
section InsepCases
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma blowupChart_ev_eq_eval {S : SmoothProjSurface C K}
    {P : S.toProjModel.ClosedPt} {x u : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({x, u} : Set P.1))
    (Q : (blowupPoint S P).toProjModel.ClosedPt)
    (c : C) (hPQ : P.1 ≤ Q.1) (htQ : u.1 / x.1 ∈ Q.1)
    (hmaxQ : maximalIdeal Q.1 =
      Ideal.span ({(⟨x.1, hPQ x.2⟩ : Q.1), ⟨u.1 / x.1, htQ⟩ - algebraMap C Q.1 c} : Set Q.1)) :
    ∃ hBQ : blowupChartSubalg P x u ≤ Q.1,
      ∀ b : blowupChartSubalg P x u,
        Q.ev ⟨b.1, hBQ b.2⟩ = (blowupChartQuotHom S P hmax b).eval c := by
  let B := blowupChartSubalg P x u
  have hBQ : B ≤ Q.1 := by
    have hpoly : ∀ F : P.1[X], (blowupChartPolyHom P x u F).1 ∈ Q.1 := fun F => by
      induction F using Polynomial.induction_on' with
      | add F₁ F₂ h₁ h₂ => rw [map_add, Subalgebra.coe_add]; exact Q.1.add_mem h₁ h₂
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        have h1 : (blowupChartPolyHom P x u (Polynomial.C a)).1 = a.1 := by simp [blowupChartPolyHom]
        have h2 : (blowupChartPolyHom P x u Polynomial.X).1 = u.1 / x.1 := by simp [blowupChartPolyHom]
        rw [h1, h2]; exact Q.1.mul_mem (hPQ a.2) (pow_mem htQ n)
    intro y hy
    obtain ⟨F, hF⟩ := blowupChartPolyHom_surjective P x u ⟨y, hy⟩
    have hyEq : y = (blowupChartPolyHom P x u F).1 := (congr_arg Subtype.val hF).symm
    rw [hyEq]; exact hpoly F
  refine ⟨hBQ, fun b => ?_⟩
  have hdomPQ := ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hPQ
  have hev_P : ∀ a : P.1, Q.ev ⟨a.1, hPQ a.2⟩ = P.ev a := fun a => by
    have hm : (⟨a.1, hPQ a.2⟩ : Q.1) - algebraMap C Q.1 (P.ev a) ∈ maximalIdeal Q.1 :=
      hdomPQ.2 (a - algebraMap C P.1 (P.ev a)) (P.sub_ev_mem_maximalIdeal a)
    have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff Q _).mpr hm
    rw [map_sub, ProjModel.ClosedPt.ev_algebraMap] at h0
    exact sub_eq_zero.mp h0
  have hev_t : Q.ev ⟨u.1 / x.1, htQ⟩ = c := by
    have hm : (⟨u.1 / x.1, htQ⟩ : Q.1) - algebraMap C Q.1 c ∈ maximalIdeal Q.1 :=
      hmaxQ.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff Q _).mpr hm
    rw [map_sub, ProjModel.ClosedPt.ev_algebraMap] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P x u b
  rw [blowupChartQuotHom_comp_polyHom S P hmax]
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ =>
    have hsum : (⟨(blowupChartPolyHom P x u (F₁ + F₂)).1, hBQ (blowupChartPolyHom P x u (F₁ + F₂)).2⟩ : Q.1) =
        ⟨(blowupChartPolyHom P x u F₁).1, hBQ (blowupChartPolyHom P x u F₁).2⟩ +
        ⟨(blowupChartPolyHom P x u F₂).1, hBQ (blowupChartPolyHom P x u F₂).2⟩ :=
      Subtype.ext (by rw [map_add]; rfl)
    rw [hsum, map_add, h₁, h₂, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a =>
    have h1 : (blowupChartPolyHom P x u (Polynomial.C a)).1 = a.1 := by simp [blowupChartPolyHom]
    have h2 : (blowupChartPolyHom P x u Polynomial.X).1 = u.1 / x.1 := by simp [blowupChartPolyHom]
    have hmon : (⟨(blowupChartPolyHom P x u (Polynomial.monomial n a)).1,
        hBQ (blowupChartPolyHom P x u (Polynomial.monomial n a)).2⟩ : Q.1) =
        ⟨a.1, hPQ a.2⟩ * ⟨u.1 / x.1, htQ⟩ ^ n := Subtype.ext (by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
        h1, h2]; rfl)
    rw [hmon, map_mul, map_pow, hev_P a, hev_t, Polynomial.map_monomial, Polynomial.eval_monomial]; rfl
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma localInter_congr_subalg {S₁ S₂ : SmoothProjSurface C K}
    {P₁ : S₁.toProjModel.ClosedPt} {P₂ : S₂.toProjModel.ClosedPt} (hP : P₁.1 = P₂.1)
    {D₁ E₁ : S₁.toProjModel.PrimeDiv} {D₂ E₂ : S₂.toProjModel.PrimeDiv}
    (hD : D₁.1 = D₂.1) (hE : E₁.1 = E₂.1) :
    localInter S₁ P₁ D₁ E₁ = localInter S₂ P₂ D₂ E₂ := by
  have hgen : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂]
      (hR : R₁ = R₂) (I₁ J₁ : Ideal R₁) (I₂ J₂ : Ideal R₂) (u₁ v₁ : R₁) (u₂ v₂ : R₂),
      (∀ x : K, (hx₁ : x ∈ R₁) → (hx₂ : x ∈ R₂) → (⟨x, hx₁⟩ ∈ I₁ ↔ ⟨x, hx₂⟩ ∈ I₂)) →
      (∀ x : K, (hx₁ : x ∈ R₁) → (hx₂ : x ∈ R₂) → (⟨x, hx₁⟩ ∈ J₁ ↔ ⟨x, hx₂⟩ ∈ J₂)) →
      I₁ = Ideal.span ({u₁} : Set R₁) → I₂ = Ideal.span ({u₂} : Set R₂) →
      J₁ = Ideal.span ({v₁} : Set R₁) → J₂ = Ideal.span ({v₂} : Set R₂) →
      LocalSurface2D7000.localInterLength R₁ u₁ v₁ = LocalSurface2D7000.localInterLength R₂ u₂ v₂ := by
    rintro R _ _ _ rfl I₁ J₁ I₂ J₂ u₁ v₁ u₂ v₂ hI hJ hu₁ hu₂ hv₁ hv₂
    have hIeq : I₁ = I₂ := Ideal.ext fun x => hI x.1 x.2 x.2
    have hJeq : J₁ = J₂ := Ideal.ext fun x => hJ x.1 x.2 x.2
    have hass_u : Associated u₁ u₂ := Ideal.span_singleton_eq_span_singleton.mp (hu₁.symm.trans (hIeq.trans hu₂))
    have hass_v : Associated v₁ v₂ := Ideal.span_singleton_eq_span_singleton.mp (hv₁.symm.trans (hJeq.trans hv₂))
    rw [localInterLength_of_associated v₁ hass_u, LocalSurface2D7000.localInterLength_comm,
      localInterLength_of_associated u₂ hass_v, LocalSurface2D7000.localInterLength_comm]
  by_cases hPD1 : P₁.onDiv D₁
  · have hPD2 : P₂.onDiv D₂ := by change P₂.1 ≤ D₂.1; rw [← hP, ← hD]; exact hPD1
    by_cases hPE1 : P₁.onDiv E₁
    · have hPE2 : P₂.onDiv E₂ := by change P₂.1 ≤ E₂.1; rw [← hP, ← hE]; exact hPE1
      unfold localInter
      refine hgen P₁.1 P₂.1 hP
        ((maximalIdeal D₁.1).comap (Subalgebra.inclusion hPD1).toRingHom)
        ((maximalIdeal E₁.1).comap (Subalgebra.inclusion hPE1).toRingHom)
        ((maximalIdeal D₂.1).comap (Subalgebra.inclusion hPD2).toRingHom)
        ((maximalIdeal E₂.1).comap (Subalgebra.inclusion hPE2).toRingHom)
        (localEq S₁ P₁ D₁) (localEq S₁ P₁ E₁) (localEq S₂ P₂ D₂) (localEq S₂ P₂ E₂)
        ?_ ?_
        (localEq_span_of_onDiv S₁ P₁ D₁ hPD1) (localEq_span_of_onDiv S₂ P₂ D₂ hPD2)
        (localEq_span_of_onDiv S₁ P₁ E₁ hPE1) (localEq_span_of_onDiv S₂ P₂ E₂ hPE2)
      · intro x hx₁ hx₂
        by_cases hx0 : x = 0
        · subst hx0; exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
        · constructor <;> intro hm
          · have hpos : 0 < S₁.ordVal D₁ x := (dvrOrd_pos_iff D₁.1 hx0).mpr ⟨hPD1 hx₁, hm⟩
            rw [ordVal_congr_subalg hD] at hpos
            exact ((dvrOrd_pos_iff D₂.1 hx0).mp hpos).2
          · have hpos : 0 < S₂.ordVal D₂ x := (dvrOrd_pos_iff D₂.1 hx0).mpr ⟨hPD2 hx₂, hm⟩
            rw [ordVal_congr_subalg hD.symm] at hpos
            exact ((dvrOrd_pos_iff D₁.1 hx0).mp hpos).2
      · intro x hx₁ hx₂
        by_cases hx0 : x = 0
        · subst hx0; exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
        · constructor <;> intro hm
          · have hpos : 0 < S₁.ordVal E₁ x := (dvrOrd_pos_iff E₁.1 hx0).mpr ⟨hPE1 hx₁, hm⟩
            rw [ordVal_congr_subalg hE] at hpos
            exact ((dvrOrd_pos_iff E₂.1 hx0).mp hpos).2
          · have hpos : 0 < S₂.ordVal E₂ x := (dvrOrd_pos_iff E₂.1 hx0).mpr ⟨hPE2 hx₂, hm⟩
            rw [ordVal_congr_subalg hE.symm] at hpos
            exact ((dvrOrd_pos_iff E₁.1 hx0).mp hpos).2
    · have hPE2 : ¬ P₂.onDiv E₂ := fun h => hPE1 (by change P₁.1 ≤ E₁.1; rw [hP, hE]; exact h)
      rw [localInter_eq_zero_of_not_onDiv_right S₁ P₁ D₁ hPE1, localInter_eq_zero_of_not_onDiv_right S₂ P₂ D₂ hPE2]
  · have hPD2 : ¬ P₂.onDiv D₂ := fun h => hPD1 (by change P₁.1 ≤ D₁.1; rw [hP, hD]; exact h)
    rw [localInter_eq_zero_of_not_onDiv_left S₁ P₁ hPD1 E₁, localInter_eq_zero_of_not_onDiv_left S₂ P₂ hPD2 E₂]
lemma insep_case2b_other_branch {S S0 : SmoothProjSurface C K}
    (hdom0 : Dominates S0.toProjModel S.toProjModel)
    (hnoZ : NoBasePt S (zk C K)) (hnoZ0 : NoBasePt S0 (zk C K))
    {D_j C_i : S.toProjModel.PrimeDiv}
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    (hDj_Xhoriz : S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0)
    {P : S.toProjModel.ClosedPt} {P0 : S0.toProjModel.ClosedPt}
    (hP0_eq : P0.1 = P.1)
    {z_i : C} {x0 u0 g0 : P0.1}
    (hx0_form : (∃ c : C, x0.1 = Xk C K - algebraMap C K c) ∨ x0.1 = (Xk C K)⁻¹)
    (hmax0 : maximalIdeal P0.1 = Ideal.span ({x0, u0} : Set P0.1))
    (hzk_eq : zk C K - algebraMap C K z_i = u0.1 * g0.1)
    (hderZ_u0 : derZ C K u0.1 ≠ 0)
    (hord_R : ∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W (derZ C K u0.1)⁻¹ = differentDiv S W)
    {p : ℕ} (hp : p.Prime) [CharP C p]
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    {y_z : IsLocalRing.ResidueField D_j.1}
    (hy_z : y_z ^ p = IsLocalRing.residue D_j.1
      ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩)
    (data : BlowupChainData S0 (strictTransform S0 S hdom0 D_j) (strictTransform S0 S hdom0 C_i) P0 z_i x0 u0 g0)
    (hn_r_lt_p : data.n_r < p)
    (Q₀ : (blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt)
    (hQ₀_E : Q₀.onDiv (excDiv data.S_prev data.P_prev))
    (hQ₀_D : Q₀.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
      (blowupPoint_dominates data.S_prev data.P_prev)
      (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))))
    (hQ₀_uniq_D : ∀ Q : (blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt,
      Q.onDiv (excDiv data.S_prev data.P_prev) →
      Q.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
        (blowupPoint_dominates data.S_prev data.P_prev)
        (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))) →
      Q = Q₀)
    (hQ₀_inter1 : localInter (blowupPoint data.S_prev data.P_prev) Q₀
      (excDiv data.S_prev data.P_prev)
      (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
        (blowupPoint_dominates data.S_prev data.P_prev)
        (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))) = 1)
    {w₀ : C} (hPQ₀ : data.P_prev.1 ≤ Q₀.1) (htQ₀ : data.u_prev.1 / data.x_prev.1 ∈ Q₀.1)
    (hmaxQ₀ : maximalIdeal Q₀.1 =
      Ideal.span ({(⟨data.x_prev.1, hPQ₀ data.x_prev.2⟩ : Q₀.1),
        ⟨data.u_prev.1 / data.x_prev.1, htQ₀⟩ - algebraMap C Q₀.1 w₀} : Set Q₀.1)) :
    ∃ W_S ∈ (horizDifferent S).support.erase D_j,
      localInter S P D_j C_i ≤ localInter S P W_S D_j := by
  let L := IsLocalRing.ResidueField D_j.1
  let D0 := strictTransform S0 S hdom0 D_j
  let C0 := strictTransform S0 S hdom0 C_i
  let S_prev := data.S_prev
  let P_prev := data.P_prev
  let S_end := blowupPoint S_prev P_prev
  let hdom_step := blowupPoint_dominates S_prev P_prev
  let hdom_end0 : Dominates S_end.toProjModel S0.toProjModel := hdom_step.trans data.hdom_prev
  let hdom_endS : Dominates S_end.toProjModel S.toProjModel := hdom_end0.trans hdom0
  let E_end := excDiv S_prev P_prev
  let D_prev := strictTransform S_prev S0 data.hdom_prev D0
  let D_end := strictTransform S_end S_prev hdom_step D_prev
  have hDend_trS : D_end = strictTransform S_end S hdom_endS D_j := by
    apply Subtype.ext
    rw [strictTransform_val S_end S_prev hdom_step, strictTransform_val S_prev S0 data.hdom_prev,
      strictTransform_val S0 S hdom0, strictTransform_val S_end S hdom_endS]
  let B := blowupChartSubalg P_prev data.x_prev data.u_prev
  let xB : B := ⟨data.x_prev.1, le_blowupChartSubalg P_prev data.x_prev data.u_prev data.x_prev.2⟩
  let wB : B := ⟨data.u_prev.1 / data.x_prev.1, div_mem_blowupChartSubalg P_prev data.x_prev data.u_prev⟩
  let φ : C[X] := blowupChartQuotHom S_prev P_prev data.hmax_prev data.Φ_r
  obtain ⟨hB_le_Q₀, hQ₀_ev⟩ := blowupChart_ev_eq_eval data.hmax_prev Q₀ w₀ hPQ₀ htQ₀ hmaxQ₀

  have hw₀_ne0 : w₀ ≠ 0 := by
    intro hw0
    subst hw0
    obtain ⟨hQ_end, hPend_loc⟩ := data.hP_end_loc
    have hPend_le_Q₀ : data.P_end.1 ≤ Q₀.1 := by
      rw [hPend_loc]
      rintro y ⟨a, s, hs, rfl⟩
      have hs_not_mQ : (⟨s.1, hB_le_Q₀ s.2⟩ : Q₀.1) ∉ maximalIdeal Q₀.1 := fun hsm => by
        apply hs
        have hq0 : (blowupChartQuotHom S_prev P_prev data.hmax_prev s).eval 0 = 0 := by
          rw [← hQ₀_ev s]; exact (ProjModel.ClosedPt.ev_eq_zero_iff Q₀ _).mpr hsm
        have hdvdX : Polynomial.X ∣ blowupChartQuotHom S_prev P_prev data.hmax_prev s := by
          rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]; exact hq0
        obtain ⟨q, hq⟩ := hdvdX
        obtain ⟨b, hb⟩ := blowupChartQuotHom_surjective S_prev P_prev data.hmax_prev q
        have hker : s - wB * b ∈ RingHom.ker (blowupChartQuotHom S_prev P_prev data.hmax_prev) := by
          rw [RingHom.mem_ker, map_sub, map_mul, blowupChartQuotHom_tB S_prev P_prev data.hmax_prev, hb, hq, sub_self]
        rw [blowupChartQuotHom_ker S_prev P_prev data.hmax_prev, Ideal.mem_span_singleton] at hker
        obtain ⟨c, hc⟩ := hker
        have hs_rew : s = xB * c + wB * b := eq_add_of_sub_eq hc
        rw [hs_rew]
        exact (Ideal.span ({xB, wB} : Set B)).add_mem
          ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
          ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      rw [div_eq_mul_inv]
      exact Q₀.1.mul_mem (hB_le_Q₀ a.2)
        (inv_mem_of_notMem_maximalIdeal_pt (x := (⟨s.1, hB_le_Q₀ s.2⟩ : Q₀.1)) hs_not_mQ)
    have hEq : data.P_end = Q₀ := mapClosedPt_unique hPend_le_Q₀ le_rfl
    exact data.hP_end_not_D (hEq ▸ hQ₀_D)

  have hx_prev0 : data.x_prev ≠ 0 :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair data.hmax_prev).1
  have hx01 : x0.1 ≠ 0 := fun h => hx_prev0 (Subtype.ext (data.hx_prev.trans h))
  let xQ₀ : Q₀.1 := ⟨data.x_prev.1, hPQ₀ data.x_prev.2⟩
  have hxQ₀_ne0 : xQ₀ ≠ 0 := fun h => hx01 (data.hx_prev.symm.trans (congr_arg Subtype.val h))
  have hE_eq_Q₀ : (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom =
      Ideal.span ({xQ₀} : Set Q₀.1) := by
    have hht := primeDiv_comap_height_one S_end Q₀ E_end hQ₀_E
    have hx_in : xQ₀ ∈ (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom := by
      have hord : 0 < S_end.ordVal E_end data.x_prev.1 := by
        rw [ordVal_excDiv_eq_multAt S_prev P_prev hx_prev0, (param_left_multAt_one data.hmax_prev).2]; omega
      exact ((dvrOrd_pos_iff E_end.1 (data.hx_prev.symm ▸ hx01)).mp hord).2
    have hle : Ideal.span ({xQ₀} : Set Q₀.1) ≤ (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hx_in
    have hprime : Prime xQ₀ := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxQ₀).2.1
    have hsp_prime : (Ideal.span ({xQ₀} : Set Q₀.1)).IsPrime := (Ideal.span_singleton_prime hxQ₀_ne0).mpr hprime
    have hsp_ne_bot : Ideal.span ({xQ₀} : Set Q₀.1) ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hxQ₀_ne0
    have := hht.1
    exact (LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
  have hlen_xQ₀ : LocalSurface2D7000.localInterLength Q₀.1 xQ₀ (localEq S_end Q₀ D_end) = 1 := by
    have hassE : Associated (localEq S_end Q₀ E_end) xQ₀ :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S_end Q₀ E_end hQ₀_E).symm.trans hE_eq_Q₀)
    have h1 : localInter S_end Q₀ E_end D_end = LocalSurface2D7000.localInterLength Q₀.1 xQ₀ (localEq S_end Q₀ D_end) := by
      unfold localInter; exact localInterLength_of_associated _ hassE
    exact h1.symm.trans hQ₀_inter1
  have hmQ₀ : multAt Q₀.1 (localEq S_end Q₀ D_end) = 1 := by
    have hge1 : 1 ≤ multAt Q₀.1 (localEq S_end Q₀ D_end) :=
      (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_end Q₀ D_end)).mpr
        (IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S_end Q₀ D_end hQ₀_D ▸ (primeDiv_comap_height_one S_end Q₀ D_end hQ₀_D).1).ne_top
          (Ideal.subset_span rfl))
    have hmultE : multAt Q₀.1 (localEq S_end Q₀ E_end) = 1 :=
      (strictTransform_param_meets_excDiv_unique S_end Q₀ hmaxQ₀ E_end hQ₀_E hE_eq_Q₀).1
    have hdrop := sum_localInter_strictTransform_over_pt S_end Q₀
      (strictTransform_ne_excDiv S_prev P_prev D_prev).symm
    dsimp only [S_end, E_end, D_end, hdom_step, S_prev, P_prev, D_prev, D0] at hdrop hmultE hQ₀_inter1 hge1 ⊢
    rw [hmultE, one_mul] at hdrop; omega
  have hnoZ_end : NoBasePt S_end (zk C K) := noBasePt_of_dominates hdom_end0 hnoZ0
  obtain ⟨v₀, _, hv₀_ord⟩ := place_of_smooth_pt_dominating hdom_endS D_j hnoZ_end Q₀
    (hDend_trS ▸ hQ₀_D) (by rwa [← hDend_trS])
  have hDend_val : D_end.1 = D_j.1 := by rw [hDend_trS]; exact strictTransform_val S_end S hdom_endS D_j
  have hx0_ordD : S_end.ordVal D_end xQ₀.1 = 0 := by
    rw [ordVal_congr_subalg hDend_val]
    change S.ordVal D_j data.x_prev.1 = 0
    rw [data.hx_prev]
    rcases hx0_form with ⟨c, hc⟩ | hinv
    · rw [hc]; exact hDj_Xhoriz.2 c
    · rw [hinv, ordVal_inv S D_j Xk_ne_zero, hDj_Xhoriz.1, neg_zero]
  let ΦQ₀ : Q₀.1 := ⟨data.Φ_r.1, hB_le_Q₀ data.Φ_r.2⟩
  have hΦQ₀_ne0 : ΦQ₀ ≠ 0 := fun h =>
    zk_sub_const_ne_zero z_i (by rw [data.hΦ_val, show data.Φ_r.1 = 0 from congr_arg Subtype.val h, mul_zero])
  have hΦQ₀_ordD : S_end.ordVal D_end ΦQ₀.1 = 0 := by
    rw [ordVal_congr_subalg hDend_val]
    have h1 := hDj_zhoriz z_i
    rw [data.hΦ_val, ordVal_mul S D_j (pow_ne_zero data.n_r hx01) (fun h => hΦQ₀_ne0 (Subtype.ext h)),
      ordVal_pow S D_j hx01] at h1
    have hxD : S.ordVal D_j x0.1 = 0 := by
      have := hx0_ordD; rw [ordVal_congr_subalg hDend_val] at this; exact data.hx_prev ▸ this
    rw [hxD, mul_zero, zero_add] at h1; exact h1
  have hφ_w₀ : φ.eval w₀ = 0 := by
    rw [← hQ₀_ev data.Φ_r, ProjModel.ClosedPt.ev_eq_zero_iff]

    by_contra hnot_m
    have hΦ_unit : IsUnit ΦQ₀ := by by_contra hnu; exact hnot_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hlen_Φ0 : LocalSurface2D7000.localInterLength Q₀.1 ΦQ₀ (localEq S_end Q₀ D_end) = 0 :=
      LocalSurface2D7000.localInterLength_unit_left Q₀.1 hΦ_unit _
    have hloc_Dend : localEq S_end Q₀ (strictTransform S_end S hdom_endS D_j) = localEq S_end Q₀ D_end := by
      rw [hDend_trS]
    have hord_x : CurveRR7000.Place.ord C L v₀ (IsLocalRing.residue D_j.1 ⟨xQ₀.1, hDend_val ▸ hQ₀_D xQ₀.2⟩) = 1 := by
      have h := hv₀_ord xQ₀ hxQ₀_ne0 (by rwa [← hDend_trS])
      rw [hloc_Dend] at h; rw [h, hlen_xQ₀]; rfl
    have hord_Φ : CurveRR7000.Place.ord C L v₀ (IsLocalRing.residue D_j.1 ⟨ΦQ₀.1, hDend_val ▸ hQ₀_D ΦQ₀.2⟩) = 0 := by
      have h := hv₀_ord ΦQ₀ hΦQ₀_ne0 (by rwa [← hDend_trS])
      rw [hloc_Dend] at h; rw [h, hlen_Φ0]; rfl
    have hres_x0 : IsLocalRing.residue D_j.1 ⟨xQ₀.1, hDend_val ▸ hQ₀_D xQ₀.2⟩ ≠ 0 := fun h0 => by
      have hpos : 0 < S.ordVal D_j xQ₀.1 :=
        (dvrOrd_pos_iff D_j.1 (data.hx_prev.symm ▸ hx01)).mpr ⟨_, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      rw [ordVal_congr_subalg hDend_val] at hx0_ordD; omega
    have hres_Φ0 : IsLocalRing.residue D_j.1 ⟨ΦQ₀.1, hDend_val ▸ hQ₀_D ΦQ₀.2⟩ ≠ 0 := fun h0 => by
      have hpos : 0 < S.ordVal D_j ΦQ₀.1 :=
        (dvrOrd_pos_iff D_j.1 (fun h => hΦQ₀_ne0 (Subtype.ext h))).mpr ⟨_, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      rw [ordVal_congr_subalg hDend_val] at hΦQ₀_ordD; omega

    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, c₀ ^ p = z_i := by
      have hdeg : (Polynomial.X ^ p - Polynomial.C z_i : C[X]).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C hp.pos z_i]; exact Nat.cast_ne_zero.mpr hp.ne_zero
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hr
      exact ⟨r, hr⟩
    have : Fact p.Prime := ⟨hp⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap C L).injective p
    have hzk_in : zk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
    have hres_z_pow : IsLocalRing.residue D_j.1 ⟨zk C K - algebraMap C K z_i,
        D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem z_i)⟩ = (y_z - algebraMap C L c₀) ^ p := by
      rw [sub_pow_char y_z (algebraMap C L c₀), hy_z, ← map_pow, hc₀]
      change IsLocalRing.residue D_j.1 (⟨zk C K, hzk_in⟩ - algebraMap C D_j.1 z_i) = _
      rw [map_sub]; rfl
    have hres_z_prod : IsLocalRing.residue D_j.1 ⟨zk C K - algebraMap C K z_i,
        D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem z_i)⟩ =
        (IsLocalRing.residue D_j.1 ⟨xQ₀.1, hDend_val ▸ hQ₀_D xQ₀.2⟩) ^ data.n_r *
        IsLocalRing.residue D_j.1 ⟨ΦQ₀.1, hDend_val ▸ hQ₀_D ΦQ₀.2⟩ := by
      rw [← map_pow, ← map_mul]; congr 1; apply Subtype.ext
      change zk C K - algebraMap C K z_i = data.x_prev.1 ^ data.n_r * data.Φ_r.1
      rw [data.hx_prev]; exact data.hΦ_val
    have hyc_ne0 : y_z - algebraMap C L c₀ ≠ 0 := fun h0 => by
      have h1 : (y_z - algebraMap C L c₀) ^ p = 0 := by rw [h0, zero_pow hp.ne_zero]
      rw [← hres_z_pow, hres_z_prod] at h1
      exact mul_ne_zero (pow_ne_zero data.n_r hres_x0) hres_Φ0 h1
    have hord_pow : ∀ (a : L), a ≠ 0 → ∀ n : ℕ,
        CurveRR7000.Place.ord C L v₀ (a ^ n) = (n : ℤ) * CurveRR7000.Place.ord C L v₀ a := fun a ha0 n => by
      induction n with
      | zero => simp [CurveRR7000.Place.ord_one]
      | succ n ih =>
        rw [pow_succ, CurveRR7000.Place.ord_mul C L v₀ (pow_ne_zero n ha0) ha0, ih, Nat.cast_succ]; ring
    have hord_lhs : CurveRR7000.Place.ord C L v₀ ((y_z - algebraMap C L c₀) ^ p) =
        (p : ℤ) * CurveRR7000.Place.ord C L v₀ (y_z - algebraMap C L c₀) :=
      hord_pow _ hyc_ne0 p
    have hord_rhs : CurveRR7000.Place.ord C L v₀ ((IsLocalRing.residue D_j.1 ⟨xQ₀.1, hDend_val ▸ hQ₀_D xQ₀.2⟩) ^ data.n_r *
        IsLocalRing.residue D_j.1 ⟨ΦQ₀.1, hDend_val ▸ hQ₀_D ΦQ₀.2⟩) = (data.n_r : ℤ) := by
      rw [CurveRR7000.Place.ord_mul C L v₀ (pow_ne_zero data.n_r hres_x0) hres_Φ0,
        hord_pow _ hres_x0 data.n_r, hord_x, hord_Φ, mul_one, add_zero]
    have heq_ord : (p : ℤ) * CurveRR7000.Place.ord C L v₀ (y_z - algebraMap C L c₀) = (data.n_r : ℤ) := by
      rw [← hord_lhs, ← hres_z_pow, hres_z_prod, hord_rhs]
    have hdvd : (p : ℤ) ∣ (data.n_r : ℤ) := ⟨_, heq_ord.symm⟩
    have hdvd_nat : p ∣ data.n_r := Int.ofNat_dvd.mp hdvd
    exact Nat.not_dvd_of_pos_of_lt data.hn_r_pos hn_r_lt_p hdvd_nat

  obtain ⟨w₁, hφ_w₁_ne0, hφ'_w₁_eq0⟩ :=
    poly_exists_deriv_root_not_root hp data.hφ_ne0 (data.hφ_deg.trans_lt hn_r_lt_p) hw₀_ne0 data.hφ_zero hφ_w₀

  obtain ⟨hQ₁_max, Q₁, hQ₁_loc, hP_le_Q₁⟩ := blowupChart_closedPt_exists S_prev P_prev data.hmax_prev w₁
  have hB_le_Q₁ : B ≤ Q₁.1 :=
    hQ₁_loc.symm ▸ @le_locSubalgebra C K _ _ _ B _ hQ₁_max.isPrime
  have hQ₁_E : Q₁.onDiv E_end := by
    change Q₁.1 ≤ E_end.1
    rw [excDiv_val_eq_excDVR S_prev P_prev data.hmax_prev, hQ₁_loc]
    rintro y ⟨a, s, hs, rfl⟩
    refine ⟨a, s, fun hmem => hs ?_, rfl⟩
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
  have hmaxQ₁ : maximalIdeal Q₁.1 =
      Ideal.span ({(⟨data.x_prev.1, hP_le_Q₁ data.x_prev.2⟩ : Q₁.1),
        ⟨data.u_prev.1 / data.x_prev.1, hB_le_Q₁ wB.2⟩ - algebraMap C Q₁.1 w₁} : Set Q₁.1) := by
    have : (Ideal.span ({xB, wB - algebraMap C B w₁} : Set B)).IsPrime := hQ₁_max.isPrime
    apply le_antisymm
    · intro f hf
      have hf_loc : f.1 ∈ @locSubalgebra C K _ _ _ B _ hQ₁_max.isPrime :=
        (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) f.1).mp f.2
      obtain ⟨a, s, hs, hf_eq⟩ := hf_loc
      have ha_in : a ∈ Ideal.span ({xB, wB - algebraMap C B w₁} : Set B) := by
        by_contra ha_not
        have hinv_mem : f.1⁻¹ ∈ Q₁.1 :=
          (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) f.1⁻¹).mpr (by rw [hf_eq, inv_div]; exact ⟨s, a, ha_not, rfl⟩)
        have hunit : IsUnit f := isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹, hinv_mem⟩, Subtype.ext (by
          change f.1 * f.1⁻¹ = 1; rw [hf_eq]
          have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
          exact mul_inv_cancel₀ (div_ne_zero ha0 hs0))⟩
        exact ((IsLocalRing.mem_maximalIdeal _).mp hf) hunit
      rw [Ideal.mem_span_pair] at ha_in
      obtain ⟨c₁, c₂, hc⟩ := ha_in
      have hc1 : c₁.1 / s.1 ∈ Q₁.1 := (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) _).mpr ⟨c₁, s, hs, rfl⟩
      have hc2 : c₂.1 / s.1 ∈ Q₁.1 := (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) _).mpr ⟨c₂, s, hs, rfl⟩
      rw [Ideal.mem_span_pair]
      refine ⟨⟨c₁.1 / s.1, hc1⟩, ⟨c₂.1 / s.1, hc2⟩, Subtype.ext ?_⟩
      have hcoe := congr_arg Subtype.val hc
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_sub] at hcoe
      change c₁.1 * data.x_prev.1 + c₂.1 * (data.u_prev.1 / data.x_prev.1 - algebraMap C K w₁) = a.1 at hcoe
      change (c₁.1 / s.1) * data.x_prev.1 + (c₂.1 / s.1) * (data.u_prev.1 / data.x_prev.1 - algebraMap C K w₁) = f.1
      rw [hf_eq, ← hcoe]; ring
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hnot_u : ∀ b : B, b ∈ Ideal.span ({xB, wB - algebraMap C B w₁} : Set B) →
          (⟨b.1, hB_le_Q₁ b.2⟩ : Q₁.1) ∈ maximalIdeal Q₁.1 := fun b hb => by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨inv, hinv⟩ := hu.exists_right_inv
        have hinv_loc := (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) inv.1).mp inv.2
        obtain ⟨a, s, hs, hinv_eq⟩ := hinv_loc
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
        have h1 : b.1 * (a.1 / s.1) = 1 := by
          have := congr_arg Subtype.val hinv; rwa [Subalgebra.coe_mul, hinv_eq] at this
        have hs_eq : s = b * a := Subtype.ext (by rw [Subalgebra.coe_mul]; field_simp [hs0] at h1; exact h1.symm)
        exact hs (hs_eq ▸ Ideal.mul_mem_right a _ hb)
      exact ⟨hnot_u xB (Ideal.subset_span (Set.mem_insert _ _)),
        hnot_u (wB - algebraMap C B w₁) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  obtain ⟨hB_le_Q₁', hQ₁_ev⟩ := blowupChart_ev_eq_eval data.hmax_prev Q₁ w₁ hP_le_Q₁ (hB_le_Q₁ wB.2) hmaxQ₁

  let ΦQ₁ : Q₁.1 := ⟨data.Φ_r.1, hB_le_Q₁' data.Φ_r.2⟩
  let ΨB : B := ⟨x0.1 ^ data.r * (derZ C K u0.1)⁻¹ / x0.1 ^ data.n_r, data.hDw_Φ_mem⟩
  let ΨQ₁ : Q₁.1 := ⟨ΨB.1, hB_le_Q₁' ΨB.2⟩
  have hΦQ₁_not_m : ΦQ₁ ∉ maximalIdeal Q₁.1 := fun hm =>
    hφ_w₁_ne0 ((hQ₁_ev data.Φ_r).symm.trans ((ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ΦQ₁).mpr hm))
  have hΨQ₁_m : ΨQ₁ ∈ maximalIdeal Q₁.1 :=
    (ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ΨQ₁).mp ((hQ₁_ev ΨB).trans (by rw [data.hDw_Φ_quot]; exact hφ'_w₁_eq0))
  have hΨQ₁_ne0 : ΨQ₁ ≠ 0 := fun h0 => by
    have h1 : x0.1 ^ data.r * (derZ C K u0.1)⁻¹ / x0.1 ^ data.n_r = 0 := congr_arg Subtype.val h0
    exact div_ne_zero (mul_ne_zero (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0))
      (pow_ne_zero data.n_r hx01) h1

  have hφ_der_ne0 : φ.derivative ≠ 0 := by
    have hφ_ne0' : φ ≠ 0 := data.hφ_ne0
    have hdeg_pos : 0 < φ.natDegree := by
      by_contra h0; push Not at h0
      have hdeg0 : φ.natDegree = 0 := Nat.eq_zero_of_le_zero h0
      have hconst : φ = Polynomial.C (φ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : φ.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact data.hφ_zero
      exact hφ_ne0' (by rw [hconst, hc0, map_zero])
    have hdeg_lt : φ.natDegree < p := data.hφ_deg.trans_lt hn_r_lt_p
    intro hder0
    have hcoef := congr_arg (fun q : C[X] => q.coeff (φ.natDegree - 1)) hder0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos,
      Polynomial.coeff_natDegree] at hcoef
    have hcast : ((φ.natDegree - 1 : ℕ) : C) + 1 = (φ.natDegree : C) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hdeg_pos]
    rw [hcast] at hcoef
    have hnat_ne0 : (φ.natDegree : C) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff C p φ.natDegree]
      exact Nat.not_dvd_of_pos_of_lt hdeg_pos hdeg_lt
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hφ_ne0') hnat_ne0 hcoef
  have hΨ_ord_E : S_end.ordVal E_end ΨQ₁.1 = 0 := by
    have hnn : 0 ≤ S_end.ordVal E_end ΨQ₁.1 :=
      (dvrOrd_nonneg_iff E_end.1 (fun h => hΨQ₁_ne0 (Subtype.ext h))).mpr (hQ₁_E ΨQ₁.2)
    by_contra hne0
    have hpos : 0 < S_end.ordVal E_end ΨQ₁.1 := by omega
    have hΨ_mE := ((dvrOrd_pos_iff E_end.1 (fun h => hΨQ₁_ne0 (Subtype.ext h))).mp hpos).2
    have hΨ_in_span : ΨB ∈ Ideal.span ({xB} : Set B) := by
      by_contra hnot
      have hinv_E : ΨB.1⁻¹ ∈ E_end.1 := by
        rw [excDiv_val_eq_excDVR S_prev P_prev data.hmax_prev]
        refine ⟨1, ΨB, hnot, by simp [one_div]⟩
      have hu : IsUnit (⟨ΨQ₁.1, hQ₁_E ΨQ₁.2⟩ : E_end.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨ΨB.1⁻¹, hinv_E⟩, Subtype.ext (mul_inv_cancel₀ fun h => hΨQ₁_ne0 (Subtype.ext h))⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hΨ_mE hu
    have h0 : blowupChartQuotHom S_prev P_prev data.hmax_prev ΨB = 0 :=
      RingHom.mem_ker.mp ((blowupChartQuotHom_ker S_prev P_prev data.hmax_prev).symm ▸ hΨ_in_span)
    rw [data.hDw_Φ_quot] at h0; exact hφ_der_ne0 h0

  obtain ⟨uΨ, huΨ⟩ := eq_unit_mul_prod_localEq S_end Q₁ hΨQ₁_ne0
  have hex_W : ∃ W : S_end.toProjModel.PrimeDiv, Q₁.onDiv W ∧ 1 ≤ S_end.ordVal W ΨQ₁.1 := by
    by_contra hnone; push Not at hnone
    rw [show (∏ D ∈ _, localEq S_end Q₁ D ^ (S_end.ordVal D ΨQ₁.1).toNat) = 1 from
      Finset.prod_eq_one fun W hW => by
        have hQW := (Finset.mem_filter.mp hW).2
        have hle0 := hnone W hQW
        have htoNat0 : (S_end.ordVal W ΨQ₁.1).toNat = 0 := by omega
        rw [htoNat0, pow_zero], mul_one] at huΨ
    exact (IsLocalRing.mem_maximalIdeal _).mp hΨQ₁_m (huΨ ▸ uΨ.isUnit)
  obtain ⟨W, hQ₁W, hW_Ψ_pos⟩ := hex_W
  have hW_ne_E : W ≠ E_end := fun hEq => by subst hEq; omega

  let xQ₁ : Q₁.1 := ⟨data.x_prev.1, hP_le_Q₁ data.x_prev.2⟩
  have hxQ₁_ne0 : xQ₁ ≠ 0 := fun h => hx01 (data.hx_prev.symm.trans (congr_arg Subtype.val h))
  have hW_x0 : S_end.ordVal W x0.1 = 0 := by
    rw [← data.hx_prev]
    have hnn : 0 ≤ S_end.ordVal W xQ₁.1 := (dvrOrd_nonneg_iff W.1 (data.hx_prev.symm ▸ hx01)).mpr (hQ₁W xQ₁.2)
    by_contra hne0
    have hpos : 0 < S_end.ordVal W xQ₁.1 := by dsimp only [xQ₁] at hnn ⊢; omega
    have hx_in_W : xQ₁ ∈ (maximalIdeal W.1).comap (Subalgebra.inclusion hQ₁W).toRingHom :=
      ((dvrOrd_pos_iff W.1 (data.hx_prev.symm ▸ hx01)).mp hpos).2
    have hhtW := primeDiv_comap_height_one S_end Q₁ W hQ₁W
    have hhtE := primeDiv_comap_height_one S_end Q₁ E_end hQ₁_E
    have hprime : Prime xQ₁ := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxQ₁).2.1
    have hsp_prime : (Ideal.span ({xQ₁} : Set Q₁.1)).IsPrime := (Ideal.span_singleton_prime hxQ₁_ne0).mpr hprime
    have hsp_ne_bot : Ideal.span ({xQ₁} : Set Q₁.1) ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hxQ₁_ne0
    have := hhtW.1; have := hhtE.1
    have hW_eq := LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hhtW.1.ne_top) hhtW.2.2.1)
      ((Ideal.span_singleton_le_iff_mem _).mpr hx_in_W)
    have hx_in_E : xQ₁ ∈ (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₁_E).toRingHom := by
      have hord : 0 < S_end.ordVal E_end data.x_prev.1 := by
        rw [ordVal_excDiv_eq_multAt S_prev P_prev hx_prev0, (param_left_multAt_one data.hmax_prev).2]; omega
      exact ((dvrOrd_pos_iff E_end.1 (data.hx_prev.symm ▸ hx01)).mp hord).2
    have hE_eq := LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hhtE.1.ne_top) hhtE.2.2.1)
      ((Ideal.span_singleton_le_iff_mem _).mpr hx_in_E)
    have hq_eq : (maximalIdeal W.1).comap (Subalgebra.inclusion hQ₁W).toRingHom =
        (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₁_E).toRingHom := hW_eq.symm.trans hE_eq
    have hWE_val : W.1 = E_end.1 := by rw [hhtW.2.2.2, hhtE.2.2.2]; congr 1
    exact hW_ne_E (Subtype.ext hWE_val)

  have hQ₁_map0 : mapClosedPt hdom_end0 Q₁ = P0 := by
    rw [mapClosedPt_trans hdom_step data.hdom_prev Q₁,
      mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q₁ hQ₁_E, data.hP_prev_map]
  have hP0_le_W : P0.1 ≤ W.1 := (hQ₁_map0 ▸ mapClosedPt_le hdom_end0 Q₁).trans hQ₁W
  have hP_le_W : P.1 ≤ W.1 := hP0_eq ▸ hP0_le_W
  have hx0_mP0 : x0 ∈ maximalIdeal P0.1 := hmax0.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hx0_not_mW : (⟨x0.1, hP0_le_W x0.2⟩ : W.1) ∉ maximalIdeal W.1 := fun hm => by
    have hpos : 0 < S_end.ordVal W x0.1 := (dvrOrd_pos_iff W.1 hx01).mpr ⟨hP0_le_W x0.2, hm⟩
    omega
  obtain ⟨W0, hW0_val⟩ := exists_primeDiv_eq_of_closedPt_le_dvr S0 P0 W.1 hP0_le_W hx0_mP0 hx0_not_mW
  have hP_x_m : (⟨x0.1, hP0_eq ▸ x0.2⟩ : P.1) ∈ maximalIdeal P.1 := by
    have hgen : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq : R₁ = R₂)
        (a : K) (ha1 : a ∈ R₁) (ha2 : a ∈ R₂), (⟨a, ha1⟩ : R₁) ∈ maximalIdeal R₁ →
        (⟨a, ha2⟩ : R₂) ∈ maximalIdeal R₂ := by rintro R _ _ _ rfl _ _ _ h; exact h
    exact hgen P0.1 P.1 hP0_eq x0.1 x0.2 (hP0_eq ▸ x0.2) hx0_mP0
  obtain ⟨W_S, hWS_val⟩ := exists_primeDiv_eq_of_closedPt_le_dvr S P W.1 hP_le_W hP_x_m hx0_not_mW
  have hP_WS : P.onDiv W_S := by change P.1 ≤ W_S.1; rw [hWS_val]; exact hP_le_W

  have hQ₁_ne_Q₀ : Q₁ ≠ Q₀ := fun hEq => by
    have hΦQ₀_m : ΦQ₀ ∈ maximalIdeal Q₀.1 := (ProjModel.ClosedPt.ev_eq_zero_iff Q₀ ΦQ₀).mp ((hQ₀_ev data.Φ_r).trans hφ_w₀)
    have hgen : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq : R₁ = R₂)
        (a : K) (ha1 : a ∈ R₁) (ha2 : a ∈ R₂), (⟨a, ha1⟩ : R₁) ∈ maximalIdeal R₁ →
        (⟨a, ha2⟩ : R₂) ∈ maximalIdeal R₂ := by rintro R _ _ _ rfl _ _ _ h; exact h
    exact hΦQ₁_not_m (hgen Q₀.1 Q₁.1 (congr_arg Subtype.val hEq.symm) data.Φ_r.1 ΦQ₀.2 ΦQ₁.2 hΦQ₀_m)
  have hWS_ne_Dj : W_S ≠ D_j := fun hEq => by
    have hQ₁_D : Q₁.onDiv D_end := by
      change Q₁.1 ≤ D_end.1; rw [hDend_val, ← hEq, hWS_val]; exact hQ₁W
    exact hQ₁_ne_Q₀ (hQ₀_uniq_D Q₁ hQ₁_E hQ₁_D)

  have hWS_R_pos : 1 ≤ differentDiv S W_S := by
    rw [← hord_R W_S hP_WS, ordVal_congr_subalg hWS_val]
    have h1 := hW_Ψ_pos
    change 1 ≤ S_end.ordVal W (x0.1 ^ data.r * (derZ C K u0.1)⁻¹ / x0.1 ^ data.n_r) at h1
    rw [ordVal_div S_end W (mul_ne_zero (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0)) (pow_ne_zero data.n_r hx01),
      ordVal_mul S_end W (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0),
      ordVal_pow S_end W hx01, ordVal_pow S_end W hx01, hW_x0] at h1
    omega
  have hWS_z_zi : S.ordVal W_S (zk C K - algebraMap C K z_i) = 0 := by
    rw [ordVal_congr_subalg hWS_val, data.hΦ_val,
      ordVal_mul S_end W (pow_ne_zero data.n_r hx01) (fun h => hΦQ₀_ne0 (Subtype.ext h)),
      ordVal_pow S_end W hx01, hW_x0, mul_zero, zero_add]
    have hΦQ₁_unit : IsUnit ΦQ₁ := by by_contra hnu; exact hΦQ₁_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hW_unit : IsUnit (⟨ΦQ₁.1, hQ₁W ΦQ₁.2⟩ : W.1) := hΦQ₁_unit.map (Subalgebra.inclusion hQ₁W).toRingHom
    have hnn : 0 ≤ S_end.ordVal W ΦQ₁.1 := (dvrOrd_nonneg_iff W.1 (fun h => hΦQ₀_ne0 (Subtype.ext h))).mpr (hQ₁W ΦQ₁.2)
    by_contra hne0
    have hpos : 0 < S_end.ordVal W ΦQ₁.1 := by dsimp only [ΦQ₁, ΦQ₀] at hnn hne0 ⊢; omega
    exact (IsLocalRing.mem_maximalIdeal _).mp ((dvrOrd_pos_iff W.1 (fun h => hΦQ₀_ne0 (Subtype.ext h))).mp hpos).2 hW_unit
  have hWS_B_pos : 0 < inter S (poleDivZ S) (Finsupp.single W_S 1) := by
    have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single W_S 1) := by
      rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W_S
    by_contra hle; push Not at hle
    have hB0 : inter S (poleDiv S (zk C K)) (Finsupp.single W_S 1) = 0 := by rw [poleDiv_z0_eq S]; omega
    have hzk_mP0 : (⟨zk C K - algebraMap C K z_i, hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩ : P0.1) ∈ maximalIdeal P0.1 := by
      have hu_m : u0 ∈ maximalIdeal P0.1 := hmax0.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have heq : (⟨zk C K - algebraMap C K z_i, hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩ : P0.1) = u0 * g0 := Subtype.ext hzk_eq
      rw [heq]; exact (maximalIdeal P0.1).mul_mem_right g0 hu_m
    rcases (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.zk_notMem_range hnoZ W_S).mpr hB0 with hneg | ⟨c, hc_pos⟩
    ·
      have hzk_in : zk C K ∈ W_S.1 := by
        have h1 : zk C K = (zk C K - algebraMap C K z_i) + algebraMap C K z_i := by ring
        rw [h1]; exact W_S.1.add_mem (hWS_val.symm ▸ hP0_le_W (hzk_eq ▸ P0.1.mul_mem u0.2 g0.2)) (W_S.1.algebraMap_mem z_i)
      have hzk_nn : 0 ≤ S.ordVal W_S (zk C K) := (dvrOrd_nonneg_iff W_S.1 zk_ne_zero).mpr hzk_in
      omega
    · by_cases hcz : c = z_i
      · subst hcz; omega
      ·
        have hzc_u : IsUnit (algebraMap C P0.1 (z_i - c)) := (IsUnit.mk0 _ (sub_ne_zero.mpr (Ne.symm hcz))).map _
        have hnot_m : (⟨zk C K - algebraMap C K z_i, hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩ : P0.1) +
            algebraMap C P0.1 (z_i - c) ∉ maximalIdeal P0.1 := fun hm => by
          have h1 := (maximalIdeal P0.1).sub_mem hm hzk_mP0
          rw [add_sub_cancel_left] at h1
          exact (IsLocalRing.mem_maximalIdeal _).mp h1 hzc_u
        have huP0 : IsUnit ((⟨zk C K - algebraMap C K z_i, hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩ : P0.1) +
            algebraMap C P0.1 (z_i - c)) := by
          by_contra hnu; exact hnot_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        have hmem_P0 : zk C K - algebraMap C K c ∈ P0.1 := by
          have heq : zk C K - algebraMap C K c = (zk C K - algebraMap C K z_i) + algebraMap C K (z_i - c) := by
            rw [map_sub]; ring
          rw [heq]
          exact P0.1.add_mem (hzk_eq ▸ P0.1.mul_mem u0.2 g0.2) (P0.1.algebraMap_mem (z_i - c))
        have huWS : IsUnit (⟨zk C K - algebraMap C K c, (hWS_val.symm ▸ hP0_le_W) hmem_P0⟩ : W_S.1) := by
          have h := huP0.map (Subalgebra.inclusion (hWS_val.symm ▸ hP0_le_W)).toRingHom
          convert h using 1; apply Subtype.ext
          change zk C K - algebraMap C K c = (zk C K - algebraMap C K z_i) + algebraMap C K (z_i - c)
          rw [map_sub]; ring
        exact (IsLocalRing.mem_maximalIdeal _).mp
          ((dvrOrd_pos_iff W_S.1 (zk_sub_const_ne_zero c)).mp hc_pos).2 huWS
  have hWS_mem : W_S ∈ (horizDifferent S).support.erase D_j :=
    Finset.mem_erase.mpr ⟨hWS_ne_Dj, Finsupp.mem_support_iff.mpr (by
      rw [horizDifferent_apply, ite_eq_left hWS_B_pos]; omega)⟩

  have hW0_ne_D0 : W0 ≠ D0 := fun hEq => hWS_ne_Dj (Subtype.ext (by
    rw [hWS_val, ← hW0_val, hEq]; exact strictTransform_val S0 S hdom0 D_j))
  have hW_tr : strictTransform S_end S0 hdom_end0 W0 = W :=
    Subtype.ext ((strictTransform_val S_end S0 hdom_end0 W0).trans hW0_val)
  have hge := data.hW_inter_ge W0 hW0_ne_D0 ⟨Q₁, hQ₁_E, hW_tr.symm ▸ hQ₁W⟩
  refine ⟨W_S, hWS_mem, ?_⟩
  have hL : localInter S0 P0 D0 C0 = localInter S P D_j C_i :=
    localInter_congr_subalg hP0_eq (strictTransform_val S0 S hdom0 D_j) (strictTransform_val S0 S hdom0 C_i)
  have hR : localInter S0 P0 W0 D0 = localInter S P W_S D_j :=
    localInter_congr_subalg hP0_eq (hW0_val.trans hWS_val.symm) (strictTransform_val S0 S hdom0 D_j)
  dsimp only [D0, C0] at hL hR; omega
lemma insep_case2a_tang_place {S S0 : SmoothProjSurface C K}
    (hdom0 : Dominates S0.toProjModel S.toProjModel)
    (hnoZ0 : NoBasePt S0 (zk C K))
    {D_j C_i : S.toProjModel.PrimeDiv}
    (hDj_Xhoriz : S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0)
    (hXbar_nc : IsLocalRing.residue D_j.1 ⟨Xk C K, (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
      have := hDj_Xhoriz.1; unfold SmoothProjSurface.ordVal at this; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
    (hsep_X : Algebra.IsSeparable (RatFunc C) (LxOf hXbar_nc))
    {P : S.toProjModel.ClosedPt} {P0 : S0.toProjModel.ClosedPt}
    (hP0_map : mapClosedPt hdom0 P0 = P)
    {z_i : C} {x0 u0 g0 : P0.1}
    (hx0_form : (∃ c : C, x0.1 = Xk C K - algebraMap C K c) ∨ x0.1 = (Xk C K)⁻¹)
    (data : BlowupChainData S0 (strictTransform S0 S hdom0 D_j) (strictTransform S0 S hdom0 C_i) P0 z_i x0 u0 g0)
    (hm1 : multAt data.P_prev.1 (localEq data.S_prev data.P_prev
      (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))) = 1)
    (Q₀ : (blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt)
    (hQ₀_E : Q₀.onDiv (excDiv data.S_prev data.P_prev))
    (hQ₀_D : Q₀.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
      (blowupPoint_dominates data.S_prev data.P_prev)
      (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))))
    (hQ₀_uniq_D : ∀ Q : (blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt,
      Q.onDiv (excDiv data.S_prev data.P_prev) →
      Q.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
        (blowupPoint_dominates data.S_prev data.P_prev)
        (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))) →
      Q = Q₀)
    (hPQ₀ : data.P_prev.1 ≤ Q₀.1) (htQ₀ : data.x_prev.1 / data.u_prev.1 ∈ Q₀.1)
    (hmaxQ₀ : maximalIdeal Q₀.1 =
      Ideal.span ({(⟨data.u_prev.1, hPQ₀ data.u_prev.2⟩ : Q₀.1),
        ⟨data.x_prev.1 / data.u_prev.1, htQ₀⟩} : Set Q₀.1)) :
    let D0 := strictTransform S0 S hdom0 D_j
    let D_prev := strictTransform data.S_prev S0 data.hdom_prev D0
    letI : Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1) := (ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
    letI : IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
      IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hXbar_nc).commutes c).symm
    letI : Algebra C[X] (IsLocalRing.ResidueField D_j.1) :=
      ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
    letI : IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1) := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap C _ c = algebraMap (RatFunc C) _ (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
      rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) _]
    letI : Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) :=
      ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
    letI : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap C _ c = algebraMap (RatFunc C) _ (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
      rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
        ← IsScalarTower.algebraMap_apply C (RatFunc C) _]
    letI : FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hfin_X
    letI : Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hsep_X
    2 ≤ LocalSurface2D7000.localInterLength data.P_prev.1 data.x_prev (localEq data.S_prev data.P_prev D_prev) ∧
    ∃ (hPD : P.onDiv D_j) (v : CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1)),
      DominatesClosedPt D_j P hPD v ∧
      1 ≤ CurveRR7000.diffDiv C (IsLocalRing.ResidueField D_j.1) v := by
  let L := IsLocalRing.ResidueField D_j.1
  let : Algebra (RatFunc C) L := (ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hXbar_nc).commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_X
  have : Algebra.IsSeparable (RatFunc C) L := hsep_X
  let D0 := strictTransform S0 S hdom0 D_j
  let S_prev := data.S_prev
  let P_prev := data.P_prev
  let S_end := blowupPoint S_prev P_prev
  let hdom_step := blowupPoint_dominates S_prev P_prev
  let hdom_prevS : Dominates S_prev.toProjModel S.toProjModel := data.hdom_prev.trans hdom0
  let D_prev := strictTransform S_prev S0 data.hdom_prev D0
  let D_end := strictTransform S_end S_prev hdom_step D_prev
  let E_end := excDiv S_prev P_prev
  have hDprev_trS : D_prev = strictTransform S_prev S hdom_prevS D_j :=
    strictTransform_trans S_prev S0 S data.hdom_prev hdom0 D_j
  have hDprev_val : D_prev.1 = D_j.1 := (strictTransform_val S_prev S0 data.hdom_prev D0).trans (strictTransform_val S0 S hdom0 D_j)
  have hx_ne0 : data.x_prev ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair data.hmax_prev).1
  have hx1 : data.x_prev.1 ≠ 0 := fun h => hx_ne0 (Subtype.ext h)
  have hu_ne0 : data.u_prev ≠ 0 :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rw [data.hmax_prev, Set.pair_comm])).1
  have hu1 : data.u_prev.1 ≠ 0 := fun h => hu_ne0 (Subtype.ext h)
  have hx_ordD : S_prev.ordVal D_prev data.x_prev.1 = 0 := by
    rw [ordVal_congr_subalg hDprev_val, data.hx_prev]
    rcases hx0_form with ⟨c, hc⟩ | hinv
    · rw [hc]; exact hDj_Xhoriz.2 c
    · rw [hinv, ordVal_inv S D_j Xk_ne_zero, hDj_Xhoriz.1, neg_zero]

  have htang : 2 ≤ LocalSurface2D7000.localInterLength P_prev.1 data.x_prev (localEq S_prev P_prev D_prev) := by
    have hblow := sum_localInterLength_blowupPoint S_prev P_prev D_prev data.hP_prev_D hx_ne0 hx_ordD
    dsimp only at hblow
    let overD := (finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).toFinset
    have hQ₀_mem : Q₀ ∈ overD :=
      (finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).mem_toFinset.mpr ⟨hQ₀_D, hQ₀_E⟩
    have hsum_one : ∑ Q ∈ overD.attach,
        (LocalSurface2D7000.localInterLength Q.1.1
          ⟨data.x_prev.1, (mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q.1
            ((finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).mem_toFinset.mp Q.2).2 ▸
              mapClosedPt_le hdom_step Q.1) data.x_prev.2⟩
          (localEq S_end Q.1 D_end) : ℤ) =
        (LocalSurface2D7000.localInterLength Q₀.1 ⟨data.x_prev.1, hPQ₀ data.x_prev.2⟩
          (localEq S_end Q₀ D_end) : ℤ) := by
      rw [Finset.sum_eq_single ⟨Q₀, hQ₀_mem⟩]
      · intro Q _ hQne
        exfalso; apply hQne; apply Subtype.ext
        have hmem := (finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).mem_toFinset.mp Q.2
        exact hQ₀_uniq_D Q.1 hmem.2 hmem.1
      · intro hnot; exact absurd (Finset.mem_attach overD ⟨Q₀, hQ₀_mem⟩) hnot
    rw [hsum_one] at hblow
    let uQ₀ : Q₀.1 := ⟨data.u_prev.1, hPQ₀ data.u_prev.2⟩
    let tQ₀ : Q₀.1 := ⟨data.x_prev.1 / data.u_prev.1, htQ₀⟩
    have hmul : (⟨data.x_prev.1, hPQ₀ data.x_prev.2⟩ : Q₀.1) = uQ₀ * tQ₀ :=
      Subtype.ext (by change data.x_prev.1 = data.u_prev.1 * (data.x_prev.1 / data.u_prev.1); rw [mul_div_cancel₀ _ hu1])
    have huQ₀_ne0 : uQ₀ ≠ 0 := fun h => hu1 (congr_arg Subtype.val h)
    have htQ₀_ne0 : tQ₀ ≠ 0 := fun h => div_ne_zero hx1 hu1 (congr_arg Subtype.val h)
    have hord_x_end : S_end.ordVal D_end data.x_prev.1 = 0 := by
      rw [ordVal_congr_subalg (strictTransform_val S_end S_prev hdom_step D_prev)]; exact hx_ordD
    have hord_sum : S_end.ordVal D_end uQ₀.1 + S_end.ordVal D_end tQ₀.1 = 0 := by
      rw [← ordVal_mul S_end D_end hu1 (div_ne_zero hx1 hu1), mul_div_cancel₀ _ hu1]; exact hord_x_end
    have hord_u_nn : 0 ≤ S_end.ordVal D_end uQ₀.1 := (dvrOrd_nonneg_iff D_end.1 hu1).mpr (hQ₀_D uQ₀.2)
    have hord_t_nn : 0 ≤ S_end.ordVal D_end tQ₀.1 := (dvrOrd_nonneg_iff D_end.1 (div_ne_zero hx1 hu1)).mpr (hQ₀_D tQ₀.2)
    have hord_u0 : S_end.ordVal D_end uQ₀.1 = 0 := by omega
    have hord_t0 : S_end.ordVal D_end tQ₀.1 = 0 := by omega
    have hcop_u := coprime_localEq_of_ordVal_zero S_end D_end hQ₀_D huQ₀_ne0 hord_u0
    have hcop_t := coprime_localEq_of_ordVal_zero S_end D_end hQ₀_D htQ₀_ne0 hord_t0
    have hlen_pos : ∀ a : Q₀.1, a ≠ 0 → a ∈ maximalIdeal Q₀.1 → S_end.ordVal D_end a.1 = 0 →
        1 ≤ LocalSurface2D7000.localInterLength Q₀.1 a (localEq S_end Q₀ D_end) := fun a ha0 ham haord => by
      have hcop := coprime_localEq_of_ordVal_zero S_end D_end hQ₀_D ha0 haord
      have hI_le : Ideal.span ({a, localEq S_end Q₀ D_end} : Set Q₀.1) ≤ maximalIdeal Q₀.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨ham, IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S_end Q₀ D_end hQ₀_D ▸ (primeDiv_comap_height_one S_end Q₀ D_end hQ₀_D).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({a, localEq S_end Q₀ D_end} : Set Q₀.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal Q₀.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne := LocalSurface2D7000.length_quotient_span_pair_ne_top ha0 hcop
      have hne0 : Module.length Q₀.1 (Q₀.1 ⧸ Ideal.span ({a, localEq S_end Q₀ D_end} : Set Q₀.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length Q₀.1 (Q₀.1 ⧸ Ideal.span ({a, localEq S_end Q₀ D_end} : Set Q₀.1))).toNat ≠ 0 :=
        fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      unfold LocalSurface2D7000.localInterLength; omega
    have hu_pos := hlen_pos uQ₀ huQ₀_ne0 (hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) hord_u0
    have ht_pos := hlen_pos tQ₀ htQ₀_ne0 (hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hord_t0
    have hmul_len : LocalSurface2D7000.localInterLength Q₀.1 ⟨data.x_prev.1, hPQ₀ data.x_prev.2⟩ (localEq S_end Q₀ D_end) =
        LocalSurface2D7000.localInterLength Q₀.1 uQ₀ (localEq S_end Q₀ D_end) +
        LocalSurface2D7000.localInterLength Q₀.1 tQ₀ (localEq S_end Q₀ D_end) := by
      rw [hmul]
      exact LocalSurface2D7000.localInterLength_mul_left huQ₀_ne0 htQ₀_ne0 (localEq_ne_zero S_end Q₀ D_end) hcop_u hcop_t
    rw [hmul_len] at hblow; omega

  have hnoZ_prev : NoBasePt S_prev (zk C K) := noBasePt_of_dominates data.hdom_prev hnoZ0
  obtain ⟨v, hv_dom, hv_ord⟩ := place_of_smooth_pt_dominating hdom_prevS D_j hnoZ_prev P_prev
    (hDprev_trS ▸ data.hP_prev_D) (by rwa [← hDprev_trS])
  have hmapP : mapClosedPt hdom_prevS P_prev = P := by
    rw [mapClosedPt_trans data.hdom_prev hdom0 P_prev, data.hP_prev_map, hP0_map]
  have hPD : P.onDiv D_j := hmapP ▸ ((mapClosedPt_le hdom_prevS P_prev).trans (hDprev_val ▸ data.hP_prev_D))
  have hv_dom_P : DominatesClosedPt D_j P hPD v := by cases hmapP; exact hv_dom
  have hord_x_ge2 : (2 : ℤ) ≤ CurveRR7000.Place.ord C L v
      (IsLocalRing.residue D_j.1 ⟨data.x_prev.1, hDprev_val ▸ data.hP_prev_D data.x_prev.2⟩) := by
    have hloc_Dprev : localEq S_prev P_prev (strictTransform S_prev S hdom_prevS D_j) = localEq S_prev P_prev D_prev := by
      rw [hDprev_trS]
    have h := hv_ord data.x_prev hx_ne0 (by rwa [← hDprev_trS])
    rw [hloc_Dprev] at h; rw [h]; exact_mod_cast htang
  have hX_in : Xk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
    have := hDj_Xhoriz.1; unfold SmoothProjSurface.ordVal at this; omega)
  have hdiff_ge1 : 1 ≤ CurveRR7000.diffDiv C L v := by
    rcases hx0_form with ⟨c, hc⟩ | hinv
    · have hres_eq : IsLocalRing.residue D_j.1 ⟨data.x_prev.1, hDprev_val ▸ data.hP_prev_D data.x_prev.2⟩ =
          algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c := by
        have h1 : algebraMap (RatFunc C) L RatFunc.X = IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩ :=
          ratFuncHomOfTrans_X hXbar_nc
        rw [h1]
        change IsLocalRing.residue D_j.1 ⟨data.x_prev.1, _⟩ = IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩ -
          IsLocalRing.residue D_j.1 (algebraMap C D_j.1 c)
        rw [← map_sub]; congr 1; apply Subtype.ext; exact data.hx_prev.trans hc
      rw [hres_eq] at hord_x_ge2
      have h1 := (diffDiv_ge_ord_sub_one (C := C) (L := L) v).1 c (by omega)
      omega
    · have hres_eq : IsLocalRing.residue D_j.1 ⟨data.x_prev.1, hDprev_val ▸ data.hP_prev_D data.x_prev.2⟩ =
          algebraMap (RatFunc C) L RatFunc.X⁻¹ := by
        rw [map_inv₀]
        have h1 : algebraMap (RatFunc C) L RatFunc.X = IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩ :=
          ratFuncHomOfTrans_X hXbar_nc
        rw [h1]
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul]; trans IsLocalRing.residue D_j.1 1
        · congr 1; apply Subtype.ext; change data.x_prev.1 * Xk C K = 1
          rw [data.hx_prev, hinv, inv_mul_cancel₀ Xk_ne_zero]
        · exact map_one _
      rw [hres_eq] at hord_x_ge2
      have h1 := (diffDiv_ge_ord_sub_one (C := C) (L := L) v).2 (by omega)
      omega
  exact ⟨htang, hPD, v, hv_dom_P, hdiff_ge1⟩
private lemma insep_step_at_pt {S S0 : SmoothProjSurface C K}
    (hdom0 : Dominates S0.toProjModel S.toProjModel)
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hnoZ0 : NoBasePt S0 (zk C K))
    {D_j : S.toProjModel.PrimeDiv}
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    (hDj_Xhoriz : S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0)
    (hXbar_nc : IsLocalRing.residue D_j.1 ⟨Xk C K, (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
      have := hDj_Xhoriz.1; unfold SmoothProjSurface.ordVal at this; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
    (hsep_X : Algebra.IsSeparable (RatFunc C) (LxOf hXbar_nc))
    {p : ℕ} (hp : p.Prime) [CharP C p]
    {y_z : IsLocalRing.ResidueField D_j.1}
    (hy_z : y_z ^ p = IsLocalRing.residue D_j.1
      ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩)
    {z_i : C} {C_i : S.toProjModel.PrimeDiv} (hDC : D_j ≠ C_i)
    (hG : IsRatLiftGraph S z_i C_i) (hunr : IsUnramifiedShift S z_i)
    (hnonexc : inter S (redHorizDifferent S) (Finsupp.single C_i 1) +
      inter S (differentDiv S) (Finsupp.single C_i 1) < (p : ℤ))
    (hDj_supp : D_j ∈ (horizDifferent S).support)
    {P : S.toProjModel.ClosedPt} (hPD : P.onDiv D_j) (hPC : P.onDiv C_i)
    {P0 : S0.toProjModel.ClosedPt} (hP0_eq : P0.1 = P.1) (hP0_map : mapClosedPt hdom0 P0 = P) :
    letI : Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1) := (ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
    letI : IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
      IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hXbar_nc).commutes c).symm
    letI : Algebra C[X] (IsLocalRing.ResidueField D_j.1) :=
      ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
    letI : IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1) := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap C _ c = algebraMap (RatFunc C) _ (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
      rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) _]
    letI : Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) :=
      ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
    letI : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap C _ c = algebraMap (RatFunc C) _ (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
      rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
        ← IsScalarTower.algebraMap_apply C (RatFunc C) _]
    letI : FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hfin_X
    letI : Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hsep_X
    ∃ (S1 : SmoothProjSurface C K) (hdom10 : Dominates S1.toProjModel S0.toProjModel),
      let D0 := strictTransform S0 S hdom0 D_j
      let D1 := strictTransform S1 S0 hdom10 D0
      (∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
        ∃ Q1 : S1.toProjModel.ClosedPt, Q1.1 = Q.1 ∧ mapClosedPt hdom10 Q1 = Q) ∧
      (inter S1 (canonicalDiv S1 + Finsupp.single D1 1) (Finsupp.single D1 1) ≤
        inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1)) ∧
      (((localInter S P D_j C_i : ℤ) ≤
          inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
          inter S1 (canonicalDiv S1 + Finsupp.single D1 1) (Finsupp.single D1 1) +
          ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ)) ∨
        ∃ v : CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1),
          DominatesClosedPt D_j P hPD v ∧
          (localInter S P D_j C_i : ℤ) ≤
            inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
            inter S1 (canonicalDiv S1 + Finsupp.single D1 1) (Finsupp.single D1 1) +
            CurveRR7000.diffDiv C (IsLocalRing.ResidueField D_j.1) v) := by
  let L := IsLocalRing.ResidueField D_j.1
  let : Algebra (RatFunc C) L := (ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hXbar_nc).commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_X
  have : Algebra.IsSeparable (RatFunc C) L := hsep_X
  let D0 := strictTransform S0 S hdom0 D_j
  let C0 := strictTransform S0 S hdom0 C_i
  have hDC0 : D0 ≠ C0 := fun h => hDC (strictTransform_injective S0 S hdom0 h)
  have hP0D : P0.onDiv D0 := by change P0.1 ≤ D0.1; rw [hP0_eq, strictTransform_val S0 S hdom0 D_j]; exact hPD
  have hP0C : P0.onDiv C0 := by change P0.1 ≤ C0.1; rw [hP0_eq, strictTransform_val S0 S hdom0 C_i]; exact hPC

  obtain ⟨xS, hxS_form, hmaxS⟩ := ratLiftGraph_local_x_param hnoX hG P hPC
  have hRC0 : differentDiv S C_i = 0 := isUnramifiedShift_differentDiv_zero hG hunr
  obtain ⟨_, hderZ_u_ne0, _, hord_R, gS, hzkS, _, _, hlen_g_le⟩ :=
    ratLiftGraph_unramified_local_eq hnoZ hG hRC0 P hPC hxS_form hmaxS
  let uS : P.1 := localEq S P C_i
  have hderZ_x : derZ C K xS.1 = 0 := by
    rcases hxS_form with ⟨c, hc⟩ | hinv
    · rw [hc, map_sub, derZ_X0, Derivation.map_algebraMap, sub_self]
    · rw [hinv, Derivation.leibniz_inv, derZ_X0, smul_zero]
  have hjac_S := jac_params_ne_zero_and_div_mem S P hmaxS
  have hderX_x_ne0 : derX C K xS.1 ≠ 0 := fun h0 => by
    have h1 : jac (C := C) uS.1 xS.1 = 0 := by unfold jac; rw [hderZ_x, h0]; ring
    exact hjac_S.1 h1
  have hDuS_mem : ∀ a : P.1, derZ C K a.1 / derZ C K uS.1 ∈ P.1 := fun a => by
    have heq : derZ C K a.1 / derZ C K uS.1 = jac (C := C) a.1 xS.1 / jac (C := C) uS.1 xS.1 := by
      unfold jac; rw [hderZ_x]; simp only [mul_zero, zero_sub]
      field_simp [hderZ_u_ne0, hderX_x_ne0]
    rw [heq]; exact hjac_S.2 a xS
  let x0 : P0.1 := ⟨xS.1, hP0_eq.symm ▸ xS.2⟩
  let u0 : P0.1 := ⟨uS.1, hP0_eq.symm ▸ uS.2⟩
  let g0 : P0.1 := ⟨gS.1, hP0_eq.symm ▸ gS.2⟩
  have hmax0 : maximalIdeal P0.1 = Ideal.span ({x0, u0} : Set P0.1) := by
    have hgen : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq : R₁ = R₂)
        (a b : K) (ha1 : a ∈ R₁) (hb1 : b ∈ R₁) (ha2 : a ∈ R₂) (hb2 : b ∈ R₂),
        maximalIdeal R₁ = Ideal.span ({(⟨b, hb1⟩ : R₁), ⟨a, ha1⟩} : Set R₁) →
        maximalIdeal R₂ = Ideal.span ({(⟨a, ha2⟩ : R₂), ⟨b, hb2⟩} : Set R₂) := by
      rintro R _ _ _ rfl _ _ _ _ _ _ h; rwa [Set.pair_comm] at h
    exact hgen P.1 P0.1 hP0_eq.symm xS.1 uS.1 xS.2 uS.2 x0.2 u0.2 hmaxS
  have hC0_eq : (maximalIdeal C0.1).comap (Subalgebra.inclusion hP0C).toRingHom = Ideal.span ({u0} : Set P0.1) := by
    have h1 := localEq_span_of_onDiv S P C_i hPC
    have hgen : ∀ (R₁ R₂ D₁ D₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] [IsLocalRing D₁] [IsLocalRing D₂]
        (hR : R₁ = R₂) (hD : D₁ = D₂) (h1 : R₁ ≤ D₁) (h2 : R₂ ≤ D₂) (u : K) (hu1 : u ∈ R₁) (hu2 : u ∈ R₂),
        (maximalIdeal D₁).comap (Subalgebra.inclusion h1).toRingHom = Ideal.span ({(⟨u, hu1⟩ : R₁)} : Set R₁) →
        (maximalIdeal D₂).comap (Subalgebra.inclusion h2).toRingHom = Ideal.span ({(⟨u, hu2⟩ : R₂)} : Set R₂) := by
      rintro R _ D _ _ _ _ _ rfl rfl _ _ _ _ _ h; exact h
    exact hgen P.1 P0.1 C_i.1 C0.1 hP0_eq.symm (strictTransform_val S0 S hdom0 C_i).symm hPC hP0C uS.1 uS.2 u0.2 h1
  have hg0_ord : S0.ordVal C0 g0.1 = 0 := by
    rw [ordVal_congr_subalg (strictTransform_val S0 S hdom0 C_i)]
    have hord_z1 : S.ordVal C_i (zk C K - algebraMap C K z_i) = 1 :=
      (ratLiftGraph_unramified_local_eq hnoZ hG hRC0 P hPC hxS_form hmaxS).1
    have hord_u1 : S.ordVal C_i uS.1 = 1 := ordVal_localEq_self S P C_i hPC
    have hu1 : uS.1 ≠ 0 := fun h => localEq_ne_zero S P C_i (Subtype.ext h)
    have hg1 : gS.1 ≠ 0 := fun h => zk_sub_const_ne_zero z_i (by rw [hzkS, h, mul_zero])
    have hmul := ordVal_mul S C_i hu1 hg1
    rw [← hzkS, hord_z1, hord_u1] at hmul; change S.ordVal C_i gS.1 = 0; omega
  have hDu0_mem : ∀ a : P0.1, derZ C K a.1 / derZ C K u0.1 ∈ P0.1 := fun a =>
    (Set.ext_iff.mp (congr_arg SetLike.coe hP0_eq) _).mpr
      (hDuS_mem ⟨a.1, (Set.ext_iff.mp (congr_arg SetLike.coe hP0_eq) a.1).mp a.2⟩)

  obtain ⟨data⟩ := exists_blowup_chain_along_ratLiftGraph S0 hDC0 P0 hP0D hP0C hmax0 hC0_eq hzkS hg0_ord
    hderZ_x hderZ_u_ne0 hDu0_mem
  let S_prev := data.S_prev
  let P_prev := data.P_prev
  let S_end := blowupPoint S_prev P_prev
  let hdom_step := blowupPoint_dominates S_prev P_prev
  let hdom_end0 : Dominates S_end.toProjModel S0.toProjModel := hdom_step.trans data.hdom_prev
  let D_prev := strictTransform S_prev S0 data.hdom_prev D0
  let D_end := strictTransform S_end S_prev hdom_step D_prev
  let E_end := excDiv S_prev P_prev
  have hDend_tr0 : D_end = strictTransform S_end S0 hdom_end0 D0 :=
    strictTransform_trans S_end S_prev S0 hdom_step data.hdom_prev D0
  have hloc_P_eq : localInter S0 P0 D0 C0 = localInter S P D_j C_i :=
    localInter_congr_subalg hP0_eq (strictTransform_val S0 S hdom0 D_j) (strictTransform_val S0 S hdom0 C_i)

  have hn_r_lt_p : data.n_r < p := by
    have hlen_g0 : LocalSurface2D7000.localInterLength P0.1 g0 u0 = LocalSurface2D7000.localInterLength P.1 gS uS := by
      have hgen : ∀ (R₁ R₂ : Subalgebra C K) (hEq : R₁ = R₂) (a b : K) (ha1 : a ∈ R₁) (hb1 : b ∈ R₁)
          (ha2 : a ∈ R₂) (hb2 : b ∈ R₂),
          LocalSurface2D7000.localInterLength R₁ ⟨a, ha1⟩ ⟨b, hb1⟩ =
          LocalSurface2D7000.localInterLength R₂ ⟨a, ha2⟩ ⟨b, hb2⟩ := by rintro R _ rfl _ _ _ _ _ _; rfl
      exact hgen P0.1 P.1 hP0_eq gS.1 uS.1 g0.2 u0.2 gS.2 uS.2
    have hDC_le_D : (localInter S P D_j C_i : ℤ) ≤ inter S (redHorizDifferent S) (Finsupp.single C_i 1) := by
      have hloc_le : (localInter S P D_j C_i : ℤ) ≤ inter S (Finsupp.single D_j 1) (Finsupp.single C_i 1) := by
        rw [inter_single_single, one_mul, one_mul, primeInter_of_ne S hDC]
        unfold primeInterDistinct; rw [dite_eq_right hDC, Nat.cast_sum]
        exact_mod_cast Finset.single_le_sum (f := fun Q => localInter S Q D_j C_i)
          (fun _ _ => Nat.zero_le _) ((finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD, hPC⟩)
      have hrem_nn : 0 ≤ redHorizDifferent S - Finsupp.single D_j 1 := fun W => by
        rw [Finsupp.zero_apply, Finsupp.sub_apply, redHorizDifferent_apply]
        by_cases hW : W = D_j
        · subst hW; rw [ite_eq_left hDj_supp, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hW]; split_ifs <;> omega
      have hdisj : Disjoint (redHorizDifferent S - Finsupp.single D_j 1).support (Finsupp.single C_i (1 : ℤ)).support := by
        rw [Finset.disjoint_right]; intro W hW hmem
        have hW_eq : W = C_i := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
        subst hW_eq
        have hne := Finsupp.mem_support_iff.mp hmem
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hDC.symm, sub_zero, redHorizDifferent_apply,
          ite_eq_right] at hne
        · exact hne rfl
        · intro hC_supp
          have hneC := Finsupp.mem_support_iff.mp hC_supp
          rw [horizDifferent_apply, ratLiftGraph_inter_B_eq_zero hnoZ hG, ite_eq_right (by omega)] at hneC
          exact hneC rfl
      have hrem_inter := inter_nonneg_of_effective_disjoint hrem_nn (Finsupp.single_nonneg.mpr (by omega)) hdisj
      rw [map_sub, LinearMap.sub_apply] at hrem_inter; omega
    have hnr_le := data.hn_r_le
    dsimp only [uS] at hlen_g0
    omega

  let m_prev := multAt P_prev.1 (localEq S_prev P_prev D_prev)
  have hm_pos : 1 ≤ m_prev :=
    (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_prev P_prev D_prev)).mpr
      (IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S_prev P_prev D_prev data.hP_prev_D ▸
          (primeDiv_comap_height_one S_prev P_prev D_prev data.hP_prev_D).1).ne_top
        (Ideal.subset_span rfl))
  by_cases hm2 : 2 ≤ m_prev
  ·
    have hdrop := data.hdrop_ge_all_of_m2 hm2
    have hsum_nn : (0 : ℤ) ≤ ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine ⟨S_end, hdom_end0, data.hiso_off_P0, ?_, Or.inl ?_⟩
    · rw [← hDend_tr0]; dsimp only [D0, D_prev, D_end, S_end, S_prev, P_prev, hdom_step] at hdrop ⊢; omega
    · rw [← hDend_tr0]; dsimp only [D0, D_prev, D_end, S_end, S_prev, P_prev, hdom_step] at hdrop hloc_P_eq ⊢; omega
  ·
    have hm1 : m_prev = 1 := by omega
    have hED_inter : inter S_end (Finsupp.single E_end 1) (Finsupp.single D_end 1) = 1 := by
      have hpb := blowupPoint_pullback_prime S_prev P_prev D_prev
      have hDeq : Finsupp.single D_end 1 = pullbackDiv S_end S_prev (Finsupp.single D_prev 1) -
          (m_prev : ℤ) • Finsupp.single E_end 1 := by rw [hpb]; abel
      rw [hDeq, map_sub, map_smul, inter_comm S_end (Finsupp.single E_end 1),
        inter_pullback_excDiv S_prev P_prev, inter_excDiv_self S_prev P_prev, hm1]
      simp
    have hED_ne : E_end ≠ D_end := (strictTransform_ne_excDiv S_prev P_prev D_prev).symm
    let comm := (finite_common_closedPt S_end hED_ne).toFinset
    have hsum_comm : (∑ Q ∈ comm, localInter S_end Q E_end D_end : ℤ) = 1 := by
      have h1 := hED_inter
      rw [inter_single_single, one_mul, one_mul, primeInter_of_ne S_end hED_ne] at h1
      unfold primeInterDistinct at h1; rw [dite_eq_right hED_ne, Nat.cast_sum] at h1; exact h1
    have hcomm_pos : ∀ Q ∈ comm, (1 : ℤ) ≤ (localInter S_end Q E_end D_end : ℤ) := fun Q hQ => by
      have h := (localInter_pos_iff S_end Q hED_ne).mpr ((finite_common_closedPt S_end hED_ne).mem_toFinset.mp hQ)
      omega
    have hcomm_card : comm.card = 1 := by
      have hle : (comm.card : ℤ) ≤ 1 := by
        calc (comm.card : ℤ) = ∑ _ ∈ comm, (1 : ℤ) := by simp
          _ ≤ ∑ Q ∈ comm, (localInter S_end Q E_end D_end : ℤ) := Finset.sum_le_sum hcomm_pos
          _ = 1 := hsum_comm
      have hne : comm.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_comm
        exact zero_ne_one hsum_comm
      have hge := Finset.one_le_card.mpr hne; omega
    obtain ⟨Q₀, hcomm_eq⟩ := Finset.card_eq_one.mp hcomm_card
    have hQ₀_mem : Q₀ ∈ comm := hcomm_eq.symm ▸ Finset.mem_singleton_self Q₀
    obtain ⟨hQ₀_E, hQ₀_D⟩ := (finite_common_closedPt S_end hED_ne).mem_toFinset.mp hQ₀_mem
    have hQ₀_uniq : ∀ Q : S_end.toProjModel.ClosedPt, Q.onDiv E_end → Q.onDiv D_end → Q = Q₀ := fun Q hQE hQD =>
      Finset.mem_singleton.mp (hcomm_eq ▸ (finite_common_closedPt S_end hED_ne).mem_toFinset.mpr ⟨hQE, hQD⟩)
    have hQ₀_inter1 : localInter S_end Q₀ E_end D_end = 1 := by
      rw [hcomm_eq, Finset.sum_singleton] at hsum_comm; omega

    have hQ₀_map : mapClosedPt hdom_step Q₀ = P_prev := mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q₀ hQ₀_E
    rcases blowupPoint_closedPt_over_params S_prev P_prev data.hmax_prev Q₀ hQ₀_map with
      ⟨w₀, hPQ₀, htQ₀, hmaxQ₀⟩ | ⟨c, hPQ₀, htQ₀, hmaxQ₀⟩
    ·
      obtain ⟨W_S, hWS_mem, hWS_ge⟩ :=
        insep_case2b_other_branch hdom0 hnoZ hnoZ0 hDj_z0 hDj_zhoriz hDj_Xhoriz hP0_eq hxS_form
          hmax0 hzkS hderZ_u_ne0 hord_R hp hy_z data hn_r_lt_p Q₀ hQ₀_E hQ₀_D hQ₀_uniq hQ₀_inter1
          hPQ₀ htQ₀ hmaxQ₀
      have hdom_r := Dominates.refl S0.toProjModel
      have hD0_st : strictTransform S0 S0 hdom_r D0 = D0 := Subtype.ext (strictTransform_val S0 S0 hdom_r D0)
      refine ⟨S0, hdom_r, fun Q _ => ⟨Q, rfl, mapClosedPt_unique (mapClosedPt_le hdom_r Q) le_rfl⟩,
        by rw [hD0_st], Or.inl ?_⟩
      rw [hD0_st, sub_self, zero_add]
      have hle_sum : (localInter S P W_S D_j : ℤ) ≤
          ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) :=
        Finset.single_le_sum (f := fun W => (localInter S P W D_j : ℤ)) (fun _ _ => Nat.cast_nonneg _) hWS_mem
      omega
    ·
      by_cases hc0 : c = 0
      ·
        subst hc0
        rw [map_zero, sub_zero] at hmaxQ₀
        obtain ⟨htang, _, v, hv_dom, hdiff_ge1⟩ :=
          insep_case2a_tang_place hdom0 hnoZ0 hDj_Xhoriz hXbar_nc hfin_X hsep_X hP0_map hxS_form
            data hm1 Q₀ hQ₀_E hQ₀_D hQ₀_uniq hPQ₀ htQ₀ hmaxQ₀
        have hdrop := data.hdrop_ge_sub_one_of_tang hm1 htang
        have hadj_le : inter S_end (canonicalDiv S_end + Finsupp.single D_end 1) (Finsupp.single D_end 1) ≤
            inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) := by
          have h1 : 1 ≤ localInter S0 P0 D0 C0 := (localInter_pos_iff S0 P0 hDC0).mpr ⟨hP0D, hP0C⟩
          dsimp only [D0, C0, D_prev, D_end, S_end, S_prev, P_prev, hdom_step] at hdrop h1 ⊢; omega
        refine ⟨S_end, hdom_end0, data.hiso_off_P0, by rwa [← hDend_tr0], Or.inr ⟨v, hv_dom, ?_⟩⟩
        rw [← hDend_tr0]
        dsimp only [D0, C0, D_prev, D_end, S_end, S_prev, P_prev, hdom_step] at hdrop hloc_P_eq ⊢
        omega
      ·
        let uQ : Q₀.1 := ⟨data.u_prev.1, hPQ₀ data.u_prev.2⟩
        let sQ : Q₀.1 := ⟨data.x_prev.1 / data.u_prev.1, htQ₀⟩
        have hsQ_not_m : sQ ∉ maximalIdeal Q₀.1 := fun hm => by
          have hsub : sQ - algebraMap C Q₀.1 c ∈ maximalIdeal Q₀.1 :=
            hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          have hc_m : algebraMap C Q₀.1 c ∈ maximalIdeal Q₀.1 := by
            have := (maximalIdeal Q₀.1).sub_mem hm hsub; rwa [sub_sub_cancel] at this
          exact (IsLocalRing.mem_maximalIdeal _).mp hc_m ((IsUnit.mk0 c hc0).map _)
        have hw_mem : data.u_prev.1 / data.x_prev.1 ∈ Q₀.1 := by
          have hinv := inv_mem_of_notMem_maximalIdeal_pt (x := sQ) hsQ_not_m
          rwa [inv_div] at hinv
        let xQ : Q₀.1 := ⟨data.x_prev.1, hPQ₀ data.x_prev.2⟩
        let wQ : Q₀.1 := ⟨data.u_prev.1 / data.x_prev.1, hw_mem⟩
        have hx1 : data.x_prev.1 ≠ 0 := fun h =>
          (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair data.hmax_prev).1 (Subtype.ext h)
        have hu1 : data.u_prev.1 ≠ 0 := fun h =>
          (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rw [data.hmax_prev, Set.pair_comm])).1 (Subtype.ext h)
        have hmaxQ₀' : maximalIdeal Q₀.1 = Ideal.span ({xQ, wQ - algebraMap C Q₀.1 c⁻¹} : Set Q₀.1) := by
          rw [hmaxQ₀]; apply le_antisymm
          · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
            refine ⟨?_, ?_⟩
            · have heq : uQ = wQ * xQ := Subtype.ext (by
                change data.u_prev.1 = (data.u_prev.1 / data.x_prev.1) * data.x_prev.1; rw [div_mul_cancel₀ _ hx1])
              change uQ ∈ Ideal.span ({xQ, wQ - algebraMap C Q₀.1 c⁻¹} : Set Q₀.1)
              rw [heq]; exact (Ideal.span _).mul_mem_left wQ (Ideal.subset_span (Set.mem_insert _ _))
            · have heq : sQ - algebraMap C Q₀.1 c = (- algebraMap C Q₀.1 c * sQ) * (wQ - algebraMap C Q₀.1 c⁻¹) :=
                Subtype.ext (by
                  change data.x_prev.1 / data.u_prev.1 - algebraMap C K c =
                    (-(algebraMap C K c) * (data.x_prev.1 / data.u_prev.1)) *
                    (data.u_prev.1 / data.x_prev.1 - algebraMap C K c⁻¹)
                  rw [map_inv₀]; field_simp [hx1, hu1, (map_ne_zero (algebraMap C K)).mpr hc0]; ring)
              change sQ - algebraMap C Q₀.1 c ∈ Ideal.span ({xQ, wQ - algebraMap C Q₀.1 c⁻¹} : Set Q₀.1)
              rw [heq]; exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
            refine ⟨?_, ?_⟩
            · have heq : xQ = sQ * uQ := Subtype.ext (by
                change data.x_prev.1 = (data.x_prev.1 / data.u_prev.1) * data.u_prev.1; rw [div_mul_cancel₀ _ hu1])
              change xQ ∈ Ideal.span ({uQ, sQ - algebraMap C Q₀.1 c} : Set Q₀.1)
              rw [heq]; exact (Ideal.span _).mul_mem_left sQ (Ideal.subset_span (Set.mem_insert _ _))
            · have heq : wQ - algebraMap C Q₀.1 c⁻¹ = (- algebraMap C Q₀.1 c⁻¹ * wQ) * (sQ - algebraMap C Q₀.1 c) :=
                Subtype.ext (by
                  change data.u_prev.1 / data.x_prev.1 - algebraMap C K c⁻¹ =
                    (-(algebraMap C K c⁻¹) * (data.u_prev.1 / data.x_prev.1)) *
                    (data.x_prev.1 / data.u_prev.1 - algebraMap C K c)
                  rw [map_inv₀]; field_simp [hx1, hu1, (map_ne_zero (algebraMap C K)).mpr hc0]; ring)
              change wQ - algebraMap C Q₀.1 c⁻¹ ∈ Ideal.span ({uQ, sQ - algebraMap C Q₀.1 c} : Set Q₀.1)
              rw [heq]; exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        obtain ⟨W_S, hWS_mem, hWS_ge⟩ :=
          insep_case2b_other_branch hdom0 hnoZ hnoZ0 hDj_z0 hDj_zhoriz hDj_Xhoriz hP0_eq hxS_form
            hmax0 hzkS hderZ_u_ne0 hord_R hp hy_z data hn_r_lt_p Q₀ hQ₀_E hQ₀_D hQ₀_uniq hQ₀_inter1
            hPQ₀ hw_mem hmaxQ₀'
        have hdom_r := Dominates.refl S0.toProjModel
        have hD0_st : strictTransform S0 S0 hdom_r D0 = D0 := Subtype.ext (strictTransform_val S0 S0 hdom_r D0)
        refine ⟨S0, hdom_r, fun Q _ => ⟨Q, rfl, mapClosedPt_unique (mapClosedPt_le hdom_r Q) le_rfl⟩,
          by rw [hD0_st], Or.inl ?_⟩
        rw [hD0_st, sub_self, zero_add]
        have hle_sum : (localInter S P W_S D_j : ℤ) ≤
            ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) :=
          Finset.single_le_sum (f := fun W => (localInter S P W D_j : ℤ)) (fun _ _ => Nat.cast_nonneg _) hWS_mem
        omega
end InsepCases
section UnifiedBound
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
theorem inseparable_horizontal_contact {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {D_j : S.toProjModel.PrimeDiv} (hDj_supp : D_j ∈ (horizDifferent S).support)
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    (hDj_Xhoriz : S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0)
    (hXbar_nc : IsLocalRing.residue D_j.1 ⟨Xk C K, (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
      have := hDj_Xhoriz.1; unfold SmoothProjSurface.ordVal at this; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
    (hsep_X : Algebra.IsSeparable (RatFunc C) (LxOf hXbar_nc))
    {p : ℕ} (hp : p.Prime) [CharP C p]
    {y_z : IsLocalRing.ResidueField D_j.1}
    (hy_z : y_z ^ p = IsLocalRing.residue D_j.1
      ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hunr : ∀ i ∈ I, IsUnramifiedShift S (z i))
    (hnonexc : ∀ i ∈ I,
      inter S (redHorizDifferent S) (Finsupp.single (C_i i) 1) +
      inter S (differentDiv S) (Finsupp.single (C_i i) 1) < (p : ℤ)) :
    ∑ i ∈ I, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
      inter S (Finsupp.single D_j 1) (differentDiv S + redHorizDifferent S) := by
  let L := IsLocalRing.ResidueField D_j.1
  let : Algebra (RatFunc C) L := (ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hXbar_nc).commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_X
  have : Algebra.IsSeparable (RatFunc C) L := hsep_X
  have hDj_ne_C : ∀ i ∈ I, D_j ≠ C_i i := fun i hi hEq => by
    subst hEq
    have hne := Finsupp.mem_support_iff.mp hDj_supp; rw [horizDifferent_apply] at hne
    rw [ratLiftGraph_inter_B_eq_zero hnoZ (hG i hi), ite_eq_right (by omega)] at hne; exact hne rfl

  let ptsOf : {i // i ∈ I} → Finset S.toProjModel.ClosedPt := fun i =>
    (finite_common_closedPt S (hDj_ne_C i.1 i.2)).toFinset
  have hdisj_pts : (I.attach : Set {i // i ∈ I}).PairwiseDisjoint ptsOf := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro P hPi hPj
    have hPCi := ((finite_common_closedPt S (hDj_ne_C i.1 i.2)).mem_toFinset.mp hPi).2
    have hPCj := ((finite_common_closedPt S (hDj_ne_C j.1 j.2)).mem_toFinset.mp hPj).2
    have hz_ne : z i.1 ≠ z j.1 := fun h => hne (Subtype.ext (hz_inj i.2 j.2 h))
    have hCi_pos : 0 < S.ordVal (C_i i.1) (zk C K - algebraMap C K (z i.1)) := (hG i.1 i.2).1
    have hCj_pos : 0 < S.ordVal (C_i j.1) (zk C K - algebraMap C K (z j.1)) := (hG j.1 j.2).1
    have hdisj := disjoint_of_distinct_fiber BranchContactCore7000.zk_notMem_range hnoZ hz_ne hCi_pos hCj_pos
    exact hdisj.2.1 P ⟨hPCi, hPCj⟩
  let S_pts : Finset S.toProjModel.ClosedPt := I.attach.biUnion ptsOf
  have hS_pts_spec : ∀ P ∈ S_pts, ∃ i ∈ I, P.onDiv D_j ∧ P.onDiv (C_i i) := fun P hP => by
    obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPD, hPC⟩ := (finite_common_closedPt S (hDj_ne_C i.1 i.2)).mem_toFinset.mp hPi
    exact ⟨i.1, i.2, hPD, hPC⟩

  let idx : S.toProjModel.ClosedPt → Option ι := fun P =>
    if h : P ∈ S_pts then some (hS_pts_spec P h).choose else none
  let localCost : S.toProjModel.ClosedPt → ℤ := fun P =>
    if h : P ∈ S_pts then (localInter S P D_j (C_i (hS_pts_spec P h).choose) : ℤ) else 0

  have hind : ∀ T : Finset S.toProjModel.ClosedPt, T ⊆ S_pts →
      ∃ (S_T : SmoothProjSurface C K) (hdom_T : Dominates S_T.toProjModel S.toProjModel)
        (V_T : Finset (CurveRR7000.Place C L)),
        (∀ Q ∈ S_pts \ T, ∃ Q_T : S_T.toProjModel.ClosedPt, Q_T.1 = Q.1 ∧ mapClosedPt hdom_T Q_T = Q) ∧
        (∀ v ∈ V_T, ∃ P ∈ T, ∃ hPD : P.onDiv D_j, DominatesClosedPt D_j P hPD v) ∧
        ∑ P ∈ T, localCost P ≤
          (inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) -
            inter S_T (canonicalDiv S_T + Finsupp.single (strictTransform S_T S hdom_T D_j) 1)
              (Finsupp.single (strictTransform S_T S hdom_T D_j) 1)) +
          ∑ v ∈ V_T, CurveRR7000.diffDiv C L v +
          ∑ P ∈ T, ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have hdom_r := Dominates.refl S.toProjModel
      have hD_st : strictTransform S S hdom_r D_j = D_j := Subtype.ext (strictTransform_val S S hdom_r D_j)
      refine ⟨S, hdom_r, ∅, fun Q _ => ⟨Q, rfl, mapClosedPt_unique (mapClosedPt_le hdom_r Q) le_rfl⟩,
        fun _ hv => (Finset.notMem_empty _ hv).elim, ?_⟩
      rw [hD_st]; simp
    | insert P T hPT ih =>
      intro hsub
      have hP_S : P ∈ S_pts := hsub (Finset.mem_insert_self P T)
      have hT_sub : T ⊆ S_pts := Finset.Subset.trans (Finset.subset_insert P T) hsub
      obtain ⟨S_T, hdom_T, V_T, hiso_T, hVT_dom, hbound_T⟩ := ih hT_sub
      obtain ⟨P_T, hPT_eq, hPT_map⟩ := hiso_T P (Finset.mem_sdiff.mpr ⟨hP_S, hPT⟩)
      set i := (hS_pts_spec P hP_S).choose
      have hi_mem : i ∈ I := (hS_pts_spec P hP_S).choose_spec.1
      have hPD : P.onDiv D_j := (hS_pts_spec P hP_S).choose_spec.2.1
      have hPC : P.onDiv (C_i i) := (hS_pts_spec P hP_S).choose_spec.2.2
      have hnoZ_T : NoBasePt S_T (zk C K) := noBasePt_of_dominates hdom_T hnoZ
      obtain ⟨S_next, hdom_step, hiso_step, _, hstep_bound⟩ :=
        insep_step_at_pt hdom_T hnoX hnoZ hnoZ_T hDj_z0 hDj_zhoriz hDj_Xhoriz hXbar_nc hfin_X hsep_X
          hp hy_z (hDj_ne_C i hi_mem) (hG i hi_mem) (hunr i hi_mem) (hnonexc i hi_mem) hDj_supp
          hPD hPC hPT_eq hPT_map
      let hdom_next : Dominates S_next.toProjModel S.toProjModel := hdom_step.trans hdom_T
      have hD_tr : strictTransform S_next S_T hdom_step (strictTransform S_T S hdom_T D_j) =
          strictTransform S_next S hdom_next D_j :=
        strictTransform_trans S_next S_T S hdom_step hdom_T D_j
      have hiso_next : ∀ Q ∈ S_pts \ insert P T,
          ∃ Q_n : S_next.toProjModel.ClosedPt, Q_n.1 = Q.1 ∧ mapClosedPt hdom_next Q_n = Q := by
        intro Q hQ
        obtain ⟨hQS, hQnot⟩ := Finset.mem_sdiff.mp hQ
        have hQneP : Q ≠ P := fun h => hQnot (h ▸ Finset.mem_insert_self P T)
        have hQnotT : Q ∉ T := fun h => hQnot (Finset.mem_insert_of_mem h)
        obtain ⟨Q_T, hQT_eq, hQT_map⟩ := hiso_T Q (Finset.mem_sdiff.mpr ⟨hQS, hQnotT⟩)
        have hQT_ne : Q_T ≠ P_T := fun h => hQneP (hQT_map.symm.trans (h ▸ hPT_map))
        obtain ⟨Q_n, hQn_eq, hQn_map⟩ := hiso_step Q_T hQT_ne
        exact ⟨Q_n, hQn_eq.trans hQT_eq, (mapClosedPt_trans hdom_step hdom_T Q_n).trans (by rw [hQn_map, hQT_map])⟩
      have hcost_P : localCost P = (localInter S P D_j (C_i i) : ℤ) := by
        dsimp only [localCost]; rw [dite_eq_left hP_S]
      rcases hstep_bound with hcase_other | ⟨v, hv_dom, hv_bound⟩
      · refine ⟨S_next, hdom_next, V_T, hiso_next,
          fun v hv => let ⟨P', hP'T, hP'D, hdom⟩ := hVT_dom v hv; ⟨P', Finset.mem_insert_of_mem hP'T, hP'D, hdom⟩, ?_⟩
        rw [Finset.sum_insert hPT, Finset.sum_insert hPT, hcost_P]
        rw [hD_tr] at hcase_other; linarith
      · have hv_not_VT : v ∉ V_T := fun hv_in => by
          obtain ⟨P', hP'T, hP'D, hdom'⟩ := hVT_dom v hv_in
          exact hPT ((closedPt_eq_of_dominated_by_place D_j hv_dom hdom') ▸ hP'T)
        have hW_nn : (0 : ℤ) ≤ ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        refine ⟨S_next, hdom_next, insert v V_T, hiso_next, fun w hw => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hwT
          · exact ⟨P, Finset.mem_insert_self P T, hPD, hv_dom⟩
          · obtain ⟨P', hP'T, hP'D, hdom'⟩ := hVT_dom w hwT
            exact ⟨P', Finset.mem_insert_of_mem hP'T, hP'D, hdom'⟩
        · rw [Finset.sum_insert hPT, Finset.sum_insert hv_not_VT, Finset.sum_insert hPT, hcost_P]
          rw [hD_tr] at hv_bound; linarith

  obtain ⟨S_fin, hdom_fin, V_fin, _, _, hbound_fin⟩ := hind S_pts (Finset.Subset.refl _)

  have hLHS : ∑ i ∈ I, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) = ∑ P ∈ S_pts, localCost P := by
    rw [show S_pts = I.attach.biUnion ptsOf from rfl, Finset.sum_biUnion hdisj_pts, ← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inter_single_single, one_mul, one_mul, primeInter_of_ne S (hDj_ne_C i.1 i.2)]
    unfold primeInterDistinct; rw [dite_eq_right (hDj_ne_C i.1 i.2), Nat.cast_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPS : P ∈ S_pts := Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach I i, hP⟩
    dsimp only [localCost]; rw [dite_eq_left hPS]
    have hi_eq : (hS_pts_spec P hPS).choose = i.1 := by
      by_contra hne
      let j : {x // x ∈ I} := ⟨(hS_pts_spec P hPS).choose, (hS_pts_spec P hPS).choose_spec.1⟩
      have hPj : P ∈ ptsOf j :=
        (finite_common_closedPt S (hDj_ne_C j.1 j.2)).mem_toFinset.mpr (hS_pts_spec P hPS).choose_spec.2
      exact Finset.disjoint_left.mp (hdisj_pts (Finset.mem_attach I j) (Finset.mem_attach I i)
        (fun h => hne (congr_arg Subtype.val h))) hPj hP
    rw [hi_eq]

  let D_fin := strictTransform S_fin S hdom_fin D_j
  have hDfin_val : D_fin.1 = D_j.1 := strictTransform_val S_fin S hdom_fin D_j
  let D_eq : S_fin.toProjModel.PrimeDiv := ⟨D_j.1, hDfin_val ▸ D_fin.2⟩
  have hDfin_eq : D_fin = D_eq := Subtype.ext hDfin_val
  have hadj_fin_ge : 2 * (CurveRR7000.genus C L : ℤ) - 2 ≤
      inter S_fin (canonicalDiv S_fin + Finsupp.single D_fin 1) (Finsupp.single D_fin 1) := by
    rw [hDfin_eq]
    have hdef := adjunctionDefect_nonneg S_fin D_eq
    unfold adjunctionDefect at hdef
    have hge_eq : CurveRR7000.genus C (IsLocalRing.ResidueField D_eq.1) = CurveRR7000.genus C L := rfl
    rw [hge_eq] at hdef
    omega

  have hAD_eq : inter S (poleDivX S) (Finsupp.single D_j 1) = (Module.finrank (RatFunc C) L : ℤ) := by
    obtain ⟨_, _, hdeg_x⟩ := inter_poleDiv_single_horiz_eq_finrank S (BranchContactCore7000.Xk_notMem_range (C := C) (K := K))
      hnoX hDj_Xhoriz.1 hDj_Xhoriz.2
    rwa [poleDiv_X0_eq S] at hdeg_x
  have hV_le_diff : ∑ v ∈ V_fin, CurveRR7000.diffDiv C L v ≤
      2 * (CurveRR7000.genus C L : ℤ) - 2 + 2 * inter S (poleDivX S) (Finsupp.single D_j 1) := by
    rw [hAD_eq, ← CurveRR7000.riemannHurwitz_different C L]
    calc ∑ v ∈ V_fin, CurveRR7000.diffDiv C L v
        ≤ ∑ v ∈ V_fin ∪ (CurveRR7000.diffDiv C L).support, CurveRR7000.diffDiv C L v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _ => CurveRR7000.diffDiv_nonneg C L v)
      _ = CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L) := by
          unfold CurveRR7000.Divisor.deg; rw [Finsupp.sum]
          rw [← Finset.sum_subset Finset.subset_union_right (fun v _ hnot => by
            rw [Finsupp.notMem_support_iff.mp hnot])]
          refine Finset.sum_congr rfl fun v _ => by
            rw [CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v, Nat.cast_one, mul_one]

  have hW_sum_le : ∑ P ∈ S_pts, ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) ≤
      inter S (Finsupp.single D_j 1) (redHorizDifferent S - Finsupp.single D_j 1) := by
    rw [Finset.sum_comm]
    have hDsub_eq : redHorizDifferent S - Finsupp.single D_j 1 =
        ∑ W ∈ (horizDifferent S).support.erase D_j, Finsupp.single W (1 : ℤ) := by
      ext W
      rw [Finsupp.sub_apply, redHorizDifferent_apply, div_finset_sum_apply]
      by_cases hW : W = D_j
      · subst hW
        rw [ite_eq_left hDj_supp, Finsupp.single_eq_same, sub_self,
          Finset.sum_eq_zero fun U hU => Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hU).symm]
      · rw [Finsupp.single_eq_of_ne hW, sub_zero]
        by_cases hWs : W ∈ (horizDifferent S).support
        · rw [ite_eq_left hWs, Finset.sum_eq_single W (fun _ _ hne => Finsupp.single_eq_of_ne hne.symm)
            (fun hnot => absurd (Finset.mem_erase.mpr ⟨hW, hWs⟩) hnot), Finsupp.single_eq_same]
        · rw [ite_eq_right hWs]
          symm
          exact Finset.sum_eq_zero fun U hU =>
            Finsupp.single_eq_of_ne (fun hWU : W = U => hWs (hWU.symm ▸ Finset.mem_of_mem_erase hU))
    rw [hDsub_eq, map_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have hWD : W ≠ D_j := Finset.ne_of_mem_erase hW
    rw [inter_comm, inter_single_single, one_mul, one_mul, primeInter_of_ne S hWD]
    unfold primeInterDistinct; rw [dite_eq_right hWD, Nat.cast_sum]
    let commW := (finite_common_closedPt S hWD).toFinset
    calc ∑ P ∈ S_pts, (localInter S P W D_j : ℤ)
        ≤ ∑ P ∈ S_pts ∪ commW, (localInter S P W D_j : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ P ∈ commW, (localInter S P W D_j : ℤ) := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          intro P _ hnot
          have hnot_and : ¬ (P.onDiv W ∧ P.onDiv D_j) := fun h =>
            hnot ((finite_common_closedPt S hWD).mem_toFinset.mpr h)
          by_cases hPW : P.onDiv W
          · rw [localInter_eq_zero_of_not_onDiv_right S P W (fun hPD => hnot_and ⟨hPW, hPD⟩)]; rfl
          · rw [localInter_eq_zero_of_not_onDiv_left S P hPW D_j]; rfl

  have hBD_nn : 0 ≤ inter S (poleDivZ S) (Finsupp.single D_j 1) := by
    rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range D_j
  have hRHS_eq : inter S (Finsupp.single D_j 1) (differentDiv S + redHorizDifferent S) =
      inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) +
      2 * inter S (poleDivZ S) (Finsupp.single D_j 1) +
      2 * inter S (poleDivX S) (Finsupp.single D_j 1) +
      inter S (Finsupp.single D_j 1) (redHorizDifferent S - Finsupp.single D_j 1) := by
    unfold differentDiv
    simp only [map_add, map_sub, map_zsmul, LinearMap.add_apply, smul_eq_mul,
      inter_comm S (Finsupp.single D_j 1) (canonicalDiv S),
      inter_comm S (Finsupp.single D_j 1) (poleDivX S),
      inter_comm S (Finsupp.single D_j 1) (poleDivZ S)]
    ring
  rw [hLHS, hRHS_eq]; linarith
theorem horizontal_contact_bound {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {D_j : S.toProjModel.PrimeDiv} (hDj_supp : D_j ∈ (horizDifferent S).support)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hunr : ∀ i ∈ I, IsUnramifiedShift S (z i))
    (hnonexc : ∀ i ∈ I, ringChar C = 0 ∨
      inter S (redHorizDifferent S) (Finsupp.single (C_i i) 1) +
      inter S (differentDiv S) (Finsupp.single (C_i i) 1) < (ringChar C : ℤ)) :
    ∑ i ∈ I, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
      inter S (Finsupp.single D_j 1) (differentDiv S + redHorizDifferent S) := by

  have hDj_B_pos : 0 < inter S (poleDivZ S) (Finsupp.single D_j 1) := by
    have hne := Finsupp.mem_support_iff.mp hDj_supp; rw [horizDifferent_apply] at hne
    by_contra hle; rw [ite_eq_right hle] at hne; exact hne rfl
  have hDj_z0 : S.ordVal D_j (zk C K) = 0 := by
    have hnot_vert := mt (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.zk_notMem_range hnoZ D_j).mp
      (by rw [poleDiv_z0_eq S]; omega)
    push Not at hnot_vert
    have hnn : 0 ≤ S.ordVal D_j (zk C K) := hnot_vert.1
    have hle0 : S.ordVal D_j (zk C K) ≤ 0 := by
      have h0 := hnot_vert.2 0; rwa [map_zero, sub_zero] at h0
    omega
  have hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0 := fun c => by
    have hnot_vert := mt (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.zk_notMem_range hnoZ D_j).mp
      (by rw [poleDiv_z0_eq S]; omega)
    push Not at hnot_vert
    have hzk_in : zk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
    have hnn : 0 ≤ S.ordVal D_j (zk C K - algebraMap C K c) :=
      (dvrOrd_nonneg_iff D_j.1 (zk_sub_const_ne_zero c)).mpr (D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem c))
    have hle0 := hnot_vert.2 c; omega
  have hz_in : zk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
  let L := IsLocalRing.ResidueField D_j.1
  let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩
  have hzbar_nc : zbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hm : (⟨zk C K - algebraMap C K c, D_j.1.sub_mem hz_in (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈ maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change zbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (zk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_, hm⟩
    have := hDj_zhoriz c; omega

  obtain ⟨ψ, hfin_ψ, hsep_ψ⟩ := SmoothAdjunction7000.exists_separating_curve_basis S D_j
  let : Algebra (RatFunc C) L := ψ.toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have : FiniteDimensional (RatFunc C) L := hfin_ψ
  have : Algebra.IsSeparable (RatFunc C) L := hsep_ψ

  by_cases hDz : extDerivation (L := L) (derRatFuncX C) zbar = 0
  ·
    obtain ⟨⟨p, hp, hCharP, y_z, hy_z⟩, hX_horiz, hDx_ne0⟩ :=
      inseparable_implies_X_separable hnoX hnoZ htame hDj_z0 hDj_zhoriz hDz
    have hX_in : Xk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
      have := hX_horiz.1; unfold SmoothProjSurface.ordVal at this; omega)
    let Xbar : L := IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩
    have hXbar_nc : Xbar ∉ Set.range (algebraMap C L) := by
      rintro ⟨c, hc⟩
      have hm : (⟨Xk C K - algebraMap C K c, D_j.1.sub_mem hX_in (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈ maximalIdeal D_j.1 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; change Xbar - algebraMap C L c = 0; rw [hc, sub_self]
      have hpos : 0 < S.ordVal D_j (Xk C K - algebraMap C K c) :=
        (dvrOrd_pos_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr ⟨_, hm⟩
      have := hX_horiz.2 c; omega
    obtain ⟨hfin_X, hsep_X⟩ := curve_finite_and_separable_of_der_ne_zero hXbar_nc (hDx_ne0 hX_in)
    have hringChar : ringChar C = p := ringChar.eq C p
    have hnonexc_p : ∀ i ∈ I,
        inter S (redHorizDifferent S) (Finsupp.single (C_i i) 1) +
        inter S (differentDiv S) (Finsupp.single (C_i i) 1) < (p : ℤ) := fun i hi => by
      rcases hnonexc i hi with h0 | hlt
      · rw [hringChar] at h0; exact absurd h0 hp.ne_zero
      · rwa [hringChar] at hlt
    exact inseparable_horizontal_contact hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hX_horiz hXbar_nc
      hfin_X hsep_X hp hy_z I z C_i hz_inj hG hunr hnonexc_p
  ·
    obtain ⟨hfin_z, hsep_z⟩ := curve_finite_and_separable_of_der_ne_zero hzbar_nc hDz
    exact separable_horizontal_contact hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hzbar_nc hfin_z hsep_z
      I z C_i hz_inj hG hunr
end UnifiedBound
end
end BranchContact7000
end
end UnitLegacyPart062

section UnitLegacyPart065
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace CoreMode1Hodge7014
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 BranchContact7000 MobileSystem7000
open CoreMode0Hodge7000 LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
section Case1SmallDifferent
lemma mode1_exc_control (t x : ℚ) (ht : 1 / 2 ≤ t) (hx0 : 0 ≤ x)
    (hx : x ≤ (89 / 20 : ℚ) * (129 / 500 : ℚ)) :
    2 * t * x ≤ ((69 / 20 : ℚ) * t + max 0 (1 - t) - x) ^ 2 := by
  let c1 : ℚ := (89 / 20 : ℚ) * (129 / 500 : ℚ)
  have hx_c1 : x ≤ c1 := hx
  by_cases ht1 : t ≤ 1
  · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t)]
    have hid : ((69 / 20 : ℚ) * t + (1 - t) - x) ^ 2 - 2 * t * x =
        (t - 1 / 2) * ((49 / 20 : ℚ) ^ 2 * t - 2 * (1 - x) ^ 2) +
        2 * t * ((89 / 40 - x) ^ 2 - x) := by ring
    have h1 : 0 ≤ (49 / 20 : ℚ) ^ 2 * t - 2 * (1 - x) ^ 2 := by
      have hB : (1 - x) ^ 2 ≤ 1 := by
        have hlo : -1 ≤ 1 - x := by dsimp only [c1] at hx_c1; linarith
        have hhi : 1 - x ≤ 1 := by linarith
        nlinarith
      nlinarith
    have h2 : 0 ≤ (89 / 40 - x) ^ 2 - x := by
      have hg : (89 / 40 - x) ^ 2 - x =
          ((89 / 40 - c1) ^ 2 - c1) + (c1 - x) * (109 / 20 - x - c1) := by ring
      have hc0 : (0 : ℚ) ≤ (89 / 40 - c1) ^ 2 - c1 := by dsimp only [c1]; norm_num
      have hlin : (0 : ℚ) ≤ 109 / 20 - x - c1 := by dsimp only [c1] at hx_c1 ⊢; linarith
      rw [hg]; nlinarith
    have hdiff : 0 ≤ ((69 / 20 : ℚ) * t + (1 - t) - x) ^ 2 - 2 * t * x := by
      rw [hid]; nlinarith
    linarith
  · push Not at ht1
    rw [max_eq_left (by linarith : 1 - t ≤ 0)]
    have hid : ((69 / 20 : ℚ) * t + 0 - x) ^ 2 - 2 * t * x =
        (t - 1) * ((69 / 20 : ℚ) ^ 2 * t - x ^ 2) +
        t * ((69 / 20 - x) ^ 2 - 2 * x) := by ring
    have h1 : 0 ≤ (69 / 20 : ℚ) ^ 2 * t - x ^ 2 := by
      have hx2 : x ^ 2 ≤ c1 ^ 2 := by nlinarith
      have hc2 : c1 ^ 2 ≤ (69 / 20 : ℚ) ^ 2 := by dsimp only [c1]; norm_num
      nlinarith
    have h2 : 0 ≤ (69 / 20 - x) ^ 2 - 2 * x := by
      have hg : (69 / 20 - x) ^ 2 - 2 * x =
          ((69 / 20 - c1) ^ 2 - 2 * c1) + (c1 - x) * (89 / 10 - x - c1) := by ring
      have hc0 : (0 : ℚ) ≤ (69 / 20 - c1) ^ 2 - 2 * c1 := by dsimp only [c1]; norm_num
      have hlin : (0 : ℚ) ≤ 89 / 10 - x - c1 := by dsimp only [c1] at hx_c1 ⊢; linarith
      rw [hg]; nlinarith
    have hdiff : 0 ≤ ((69 / 20 : ℚ) * t + 0 - x) ^ 2 - 2 * t * x := by
      rw [hid]; nlinarith
    linarith
theorem core_mode1_case1_small_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hsmall : ringChar C = 0 ∨
      500 * inter S (differentDiv S) (poleDivZ S) ≤
        129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (a c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    ((I.card + c_missing : ℕ) : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ) := by
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  let L_div : S.Div := (69 : ℤ) • R + (20 : ℤ) • D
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
  have hLA_le : inter S L_div A ≤ 89 * inter S R A - 20 * inter S E A := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_pos : 0 < inter S L_div B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_le : inter S L_div B ≤ 89 * inter S R B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  let x : ℚ := (inter S L_div B : ℚ) / d
  have hx_pos : (0 : ℚ) < x := div_pos (Int.cast_pos.mpr hLB_pos) hd_pos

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

  have hL_quad : 0 ≤ (inter S L_div L_div : ℚ) -
      40 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) -
      400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    have hL2 : inter S L_div L_div = 4761 * inter S R R + 2760 * inter S R D + 400 * inter S D D := by
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        inter_comm S D R]; ring
    have hUL : ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) =
        69 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) +
        20 * ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hint : 0 ≤ inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) := by
      linarith
    have hcast : (0 : ℚ) ≤ ((inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by exact_mod_cast hint
    push_cast at hcast; exact hcast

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
    have h500G_le : 500 * inter S R B ≤ 129 * (ringChar C : ℤ) * inter S A B :=
      hsmall.resolve_left hp_ne0
    have hx_le : x ≤ 89 * 129 * (ringChar C : ℚ) / 500 := by
      dsimp only [x]
      rw [div_le_iff₀ hd_pos]
      have h1 : (inter S L_div B : ℚ) ≤ 89 * (inter S R B : ℚ) := by exact_mod_cast hLB_le
      have h2 : 500 * (inter S R B : ℚ) ≤ 129 * (ringChar C : ℚ) * d := by
        dsimp only [d]; exact_mod_cast h500G_le
      nlinarith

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
        69 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
        20 * (inter S D (Finsupp.single (C_i i) 1) : ℚ) := by
      dsimp only [L_div]
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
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

    let t_q : ℚ := ℓ / p_q
    let X_q : ℚ := x / (20 * p_q)
    have ht_ge : 1 / 2 ≤ t_q := by
      dsimp only [t_q]; rw [le_div_iff₀ hp_pos_q]; linarith
    have hX_nn : 0 ≤ X_q := by dsimp only [X_q]; positivity
    have hX_le : X_q ≤ (89 / 20 : ℚ) * (129 / 500 : ℚ) := by
      dsimp only [X_q]
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < 20 * p_q)]
      linarith
    have hctrl := mode1_exc_control t_q X_q ht_ge hX_nn hX_le
    have hbase_nn : 0 ≤ (69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q := by
      by_cases ht1 : t_q ≤ 1
      · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t_q)]; linarith
      · rw [max_eq_left (by linarith : 1 - t_q ≤ 0)]; linarith
    have hbase_le : 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ≤
        69 * ℓ + 20 * δ - x := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      have hmax_le : p_q * max 0 (1 - t_q) ≤ δ := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hp_pos_q), mul_zero]
        refine max_le hδ_nn ?_
        have h1 : p_q * (1 - t_q) = p_q - ℓ := by dsimp only [t_q]; field_simp [hp_ne]
        linarith
      have heq : 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) =
          69 * ℓ + 20 * (p_q * max 0 (1 - t_q)) - x := by
        dsimp only [t_q, X_q]; field_simp [hp_ne]
      linarith
    have hsq_le : (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 ≤
        (69 * ℓ + 20 * δ - x) ^ 2 := by
      have h0 : 0 ≤ 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) :=
        mul_nonneg (by positivity) hbase_nn
      nlinarith
    have hmul_eq : (20 * p_q) ^ 2 * (2 * t_q * X_q) = 40 * x * ℓ := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      dsimp only [t_q, X_q]; field_simp [hp_ne]; ring
    have hmul_le : (20 * p_q) ^ 2 * (2 * t_q * X_q) ≤
        (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 := by
      calc (20 * p_q) ^ 2 * (2 * t_q * X_q)
          ≤ (20 * p_q) ^ 2 * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ^ 2 :=
            mul_le_mul_of_nonneg_left hctrl (sq_nonneg _)
        _ = (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 :=
            (mul_pow _ _ 2).symm
    linarith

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
      have hcard_mul : 40 * (I_0.card : ℚ) * x + 40 * (I_exc.card : ℚ) * x =
          2 * x * (20 * (I_unr.card : ℚ)) := by
        rw [hIunr_card]; ring
      linarith
    nlinarith

  have hLA_le_q : (inter S L_div A : ℚ) ≤ 89 * (inter S R A : ℚ) - 20 * (inter S E A : ℚ) := by
    exact_mod_cast hLA_le
  have hram_le_q : (I_ram.card : ℚ) ≤ (inter S E A : ℚ) := by exact_mod_cast hram_le
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by exact_mod_cast hmiss
  have hI_card_q : (I.card : ℚ) = (I_ram.card : ℚ) + (I_unr.card : ℚ) := by exact_mod_cast hI_card
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
  push_cast; linarith
end Case1SmallDifferent
section ScaledMobileSystem
def mobileDiv (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty) : S.Div :=
  Finsupp.onFinset (S_fin.biUnion fun m => (S.principalDiv m).support)
    (fun W => S_fin.sup' hne fun m => -S.ordVal W m)
    (fun W hW => by
      by_contra hnot
      apply hW
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m hm
        have hm_not : W ∉ (S.principalDiv m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : S.principalDiv m W = 0 := Finsupp.notMem_support_iff.mp hm_not
        by_cases hm0 : m = 0
        · subst hm0
          have : S.ordVal W 0 = 0 := by
            unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd; simp
          rw [this, neg_zero]
        · rw [S.principalDiv_apply hm0] at h0
          rw [h0, neg_zero]
      · obtain ⟨m, hm⟩ := hne
        have hm_not : W ∉ (S.principalDiv m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : S.principalDiv m W = 0 := Finsupp.notMem_support_iff.mp hm_not
        have hord0 : -S.ordVal W m = 0 := by
          by_cases hm0 : m = 0
          · subst hm0; unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd; simp
          · rw [S.principalDiv_apply hm0] at h0; omega
        rw [← hord0]
        exact Finset.le_sup' (fun m => -S.ordVal W m) hm)
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma mobileDiv_apply (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty)
    (W : S.toProjModel.PrimeDiv) :
    mobileDiv S S_fin hne W = S_fin.sup' hne fun m => -S.ordVal W m := rfl
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma mobileDiv_add_principalDiv (S : SmoothProjSurface C K) (S_fin : Finset K)
    (h0 : ∀ m ∈ S_fin, m ≠ 0) {m₀ : K} (hm₀ : m₀ ∈ S_fin) :
    let S_norm : Finset K := S_fin.image (· / m₀)
    have h1 : (1 : K) ∈ S_norm :=
      Finset.mem_image.mpr ⟨m₀, hm₀, div_self (h0 m₀ hm₀)⟩
    mobileDiv S S_fin ⟨m₀, hm₀⟩ + S.principalDiv m₀ = poleDivMobile S S_norm ⟨1, h1⟩ := by
  dsimp only
  have hm₀_ne : m₀ ≠ 0 := h0 m₀ hm₀
  have h1 : (1 : K) ∈ S_fin.image (· / m₀) :=
    Finset.mem_image.mpr ⟨m₀, hm₀, div_self hm₀_ne⟩
  ext W
  rw [Finsupp.add_apply, mobileDiv_apply S S_fin ⟨m₀, hm₀⟩ W, S.principalDiv_apply hm₀_ne,
    poleDivMobile_apply S (S_fin.image (· / m₀)) ⟨1, h1⟩ W]
  have hord_div : ∀ m ∈ S_fin, -S.ordVal W (m / m₀) = -S.ordVal W m + S.ordVal W m₀ := fun m hm => by
    unfold SmoothProjSurface.ordVal
    rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 (h0 m hm) (inv_ne_zero hm₀_ne),
      SurfaceAtlas7000.dvrOrd_inv W.1 m₀]; ring
  apply le_antisymm
  · rw [← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun m hm => ?_
    have hmem : m / m₀ ∈ S_fin.image (· / m₀) := Finset.mem_image_of_mem _ hm
    have hle := Finset.le_sup' (f := fun u => max 0 (-S.ordVal W u)) hmem
    have hmax := le_max_right (0 : ℤ) (-S.ordVal W (m / m₀))
    have hd := hord_div m hm
    omega
  · refine Finset.sup'_le _ _ fun u hu => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    rw [hord_div m hm]
    refine max_le ?_ ?_
    · have hle := Finset.le_sup' (f := fun x => -S.ordVal W x) hm₀
      omega
    · have hle := Finset.le_sup' (f := fun x => -S.ordVal W x) hm
      omega
def mobileDivCurve (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) : CurveRR7000.Divisor F L :=
  Finsupp.onFinset (S_fin.biUnion fun m => (CurveRR7000.principalDiv F L m).support)
    (fun v => S_fin.sup' hne fun m => -CurveRR7000.Place.ord F L v m)
    (fun v hv => by
      by_contra hnot
      apply hv
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m hm
        have hm_not : v ∉ (CurveRR7000.principalDiv F L m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : CurveRR7000.principalDiv F L m v = 0 := Finsupp.notMem_support_iff.mp hm_not
        by_cases hm0 : m = 0
        · subst hm0; simp [CurveRR7000.Place.ord]
        · rw [CurveRR7000.principalDiv_apply F L hm0] at h0; rw [h0, neg_zero]
      · obtain ⟨m, hm⟩ := hne
        have hm_not : v ∉ (CurveRR7000.principalDiv F L m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : CurveRR7000.principalDiv F L m v = 0 := Finsupp.notMem_support_iff.mp hm_not
        have hord0 : -CurveRR7000.Place.ord F L v m = 0 := by
          by_cases hm0 : m = 0
          · subst hm0; simp [CurveRR7000.Place.ord]
          · rw [CurveRR7000.principalDiv_apply F L hm0] at h0; omega
        rw [← hord0]
        exact Finset.le_sup' (fun m => -CurveRR7000.Place.ord F L v m) hm)
lemma mobileDivCurve_apply (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) (v : CurveRR7000.Place F L) :
    mobileDivCurve F L S_fin hne v =
      S_fin.sup' hne fun m => -CurveRR7000.Place.ord F L v m := rfl
theorem mobileDiv_inter_poleDivX (S : SmoothProjSurface C K)
    (hnoX : NoBasePt S (Xk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) :
    inter S (mobileDiv S S_fin hne) (poleDivX S) =
      CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
        (mobileDivCurve (RatFunc C) (FiberX C K)
          (S_fin.image (toFX C K)) (hne.image (toFX C K))) := by
  refine TameJung7000.inter_div_poleDivX_eq_curve_deg S hnoX _ _ fun D hD => ?_
  rw [mobileDiv_apply, mobileDivCurve_apply, Finset.sup'_image]
  refine Finset.sup'_congr hne rfl fun m _ => ?_
  rw [Function.comp_apply, horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ m]
theorem mobileDiv_inter_poleDivZ (S : SmoothProjSurface C K)
    (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) :
    let S_fin_sw : Finset (SwapK C K) := S_fin
    inter S (mobileDiv S S_fin hne) (poleDivZ S) =
      CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
        (mobileDivCurve (RatFunc C) (FiberZ C K)
          (S_fin_sw.image (toFX C (SwapK C K))) (hne.image (toFX C (SwapK C K)))) := by
  dsimp only
  have hnoX_sw : NoBasePt (SwapK.toSwap S) (Xk C (SwapK C K)) := fun P => by
    change algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C) ∈ P.1 ∨
      (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C))⁻¹ ∈ P.1
    rw [SwapK.algebraMap_X0 C K]
    exact hnoZ P
  have h := mobileDiv_inter_poleDivX (C := C) (K := SwapK C K) (SwapK.toSwap S) hnoX_sw S_fin hne
  have hpx : poleDivX (SwapK.toSwap S) = poleDivZ S := SwapK.poleDivX_eq C K S
  rw [hpx] at h
  exact h
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma isUnit_poly_rev_at_infty {R : Subalgebra C K} [IsLocalRing R]
    {x : K} (hx0 : x ≠ 0) (hxinv : x⁻¹ ∈ R)
    (hxinv_m : (⟨x⁻¹, hxinv⟩ : R) ∈ maximalIdeal R)
    {q : C[X]} (hq : q ≠ 0) :
    IsUnit (⟨(x⁻¹) ^ q.natDegree * Polynomial.aeval x q,
      poly_rev_mem_of_inv_mem hx0 hxinv q q.natDegree le_rfl⟩ : R) := by
  let d := q.natDegree
  let rev : R := ⟨(x⁻¹) ^ d * Polynomial.aeval x q,
    poly_rev_mem_of_inv_mem hx0 hxinv q d le_rfl⟩
  let xinvR : R := ⟨x⁻¹, hxinv⟩
  have hsum_eq : rev = algebraMap C R q.leadingCoeff +
      ∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k) := by
    apply Subtype.ext
    change (x⁻¹) ^ d * Polynomial.aeval x q =
      algebraMap C K q.leadingCoeff +
      R.val (∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k))
    rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum,
      Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Algebra.smul_def, Polynomial.leadingCoeff]
      calc (x⁻¹) ^ d * (algebraMap C K (q.coeff d) * x ^ d)
          = algebraMap C K (q.coeff d) * ((x⁻¹ * x) ^ d) := by rw [mul_pow]; ring
        _ = algebraMap C K (q.coeff d) := by rw [inv_mul_cancel₀ hx0, one_pow, mul_one]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
      rw [Algebra.smul_def]
      change (x⁻¹) ^ d * (algebraMap C K (q.coeff k) * x ^ k) =
        algebraMap C K (q.coeff k) * (x⁻¹) ^ (d - k)
      calc (x⁻¹) ^ d * (algebraMap C K (q.coeff k) * x ^ k)
          = algebraMap C K (q.coeff k) * ((x⁻¹) ^ d * x ^ k) := by ring
        _ = algebraMap C K (q.coeff k) * (x⁻¹) ^ (d - k) := by
            congr 1
            have hd : d - k + k = d := Nat.sub_add_cancel hkd
            conv_lhs => rw [← hd, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
  have htail_m : (∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k)) ∈
      maximalIdeal R := by
    refine (maximalIdeal R).sum_mem fun k hk => ?_
    have hpos : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
    exact (maximalIdeal R).mul_mem_left _
      ((maximalIdeal R).pow_mem_of_mem hxinv_m (d - k) (by omega))
  have hlc_u : IsUnit (algebraMap C R q.leadingCoeff) :=
    (IsUnit.mk0 q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)).map (algebraMap C R)
  have hrev_not_m : rev ∉ maximalIdeal R := fun hrev_m => by
    have hlc_m : algebraMap C R q.leadingCoeff ∈ maximalIdeal R := by
      have heq : algebraMap C R q.leadingCoeff =
          rev - ∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k) := by
        rw [hsum_eq]; ring
      rw [heq]; exact (maximalIdeal R).sub_mem hrev_m htail_m
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hlc_m hlc_u)
  by_contra hnu
  exact hrev_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
theorem inter_mobile_ratLiftGraph_le_of_basePtFree_scaled {S' : SmoothProjSurface C K}
    (hnoX : NoBasePt S' (Xk C K))
    {S_fin : Finset K} (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {m_star : K} (hm_star : m_star ∈ S_fin)
    {Dm' : S'.Div}
    (hmob : IsMobileSystem S' (S_fin.image (· / m_star)) Dm')
    (hbpf : IsBasePtFree S' (S_fin.image (· / m_star)) Dm')
    {z_i : C} {C_i' : S'.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S' z_i C_i')
    (lam : ℕ) (g : C[X])
    (hstar_ne : ∃ hmC : m_star ∈ C_i'.1, IsLocalRing.residue C_i'.1 ⟨m_star, hmC⟩ ≠ 0)
    (hpoly : ∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ C_i'.1) (hXC : Xk C K ∈ C_i'.1),
      q.natDegree ≤ lam ∧
      IsLocalRing.residue C_i'.1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q)) :
    inter S' Dm' (Finsupp.single C_i' 1) ≤ (lam : ℤ) := by
  let S_plus := S_fin.image (· / m_star)
  have hm_star_ne0 : m_star ≠ 0 := h0 m_star hm_star
  have hD_nn : 0 ≤ Dm' := hmob.nonneg
  obtain ⟨q_star, hm_star_C, hXC_star, hq_star_deg, hq_star_res⟩ := hpoly m_star hm_star
  obtain ⟨hm_star_C', hres_star_ne0'⟩ := hstar_ne
  have hres_star_ne0 : IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ ≠ 0 := hres_star_ne0'
  have hord_star : S'.ordVal C_i' m_star = 0 := by
    have hnn : 0 ≤ S'.ordVal C_i' m_star :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hm_star_ne0).mpr hm_star_C
    by_contra hne0
    have hpos : 0 < S'.ordVal C_i' m_star := by omega
    exact hres_star_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hm_star_ne0).mp hpos).2)
  have hres_aeval : ∀ (hXC : Xk C K ∈ C_i'.1) (p : C[X]),
      IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXC p⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) p := by
    intro hXC p
    induction p using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (f₁ + f₂), poly_aeval_mem_of_mem hXC (f₁ + f₂)⟩ : C_i'.1) =
          ⟨Polynomial.aeval (Xk C K) f₁, poly_aeval_mem_of_mem hXC f₁⟩ +
          ⟨Polynomial.aeval (Xk C K) f₂, poly_aeval_mem_of_mem hXC f₂⟩ := Subtype.ext (map_add _ f₁ f₂)
      rw [h1, map_add, map_add, hf₁, hf₂]
    | monomial n c =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (Polynomial.monomial n c),
            poly_aeval_mem_of_mem hXC _⟩ : C_i'.1) =
          algebraMap C C_i'.1 c * ⟨Xk C K, hXC⟩ ^ n := Subtype.ext (by
            change Polynomial.aeval (Xk C K) (Polynomial.monomial n c) =
              algebraMap C K c * (Xk C K) ^ n
            rw [Polynomial.aeval_monomial])
      rw [h1, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hq_star_res_ne0 : Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC_star⟩) q_star ≠ 0 := by
    intro h0_q
    apply hres_star_ne0
    rw [hq_star_res, map_mul, h0_q, mul_zero]
  have hq_star_ne0 : q_star ≠ 0 := fun h0_q => hq_star_res_ne0 (by rw [h0_q, map_zero])
  let d_star : ℕ := q_star.natDegree
  let qK : K := Polynomial.aeval (Xk C K) q_star
  have hqK_in_C : qK ∈ C_i'.1 := poly_aeval_mem_of_mem hXC_star q_star
  have hqK_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ ≠ 0 := by
    rw [hres_aeval hXC_star q_star]; exact hq_star_res_ne0
  have hqK_ne0 : qK ≠ 0 := fun h0_q => hqK_res_ne0 (by
    rw [show (⟨qK, hqK_in_C⟩ : C_i'.1) = 0 from Subtype.ext h0_q, map_zero])
  have hqK_ordC : S'.ordVal C_i' qK = 0 := by
    have hnn : 0 ≤ S'.ordVal C_i' qK :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hqK_ne0).mpr hqK_in_C
    by_contra hne0
    have hpos : 0 < S'.ordVal C_i' qK := by omega
    exact hqK_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hqK_ne0).mp hpos).2)

  have hDC_zero : Dm' C_i' = 0 := by
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmob.2.2 C_i'
    obtain ⟨m₀, hm₀_mem, rfl⟩ := Finset.mem_image.mp hu₀_mem
    obtain ⟨_, hm₀_C, _, _, _⟩ := hpoly m₀ hm₀_mem
    have hu₀_ne0 : m₀ / m_star ≠ 0 := div_ne_zero (h0 m₀ hm₀_mem) hm_star_ne0
    have hord_m₀ : 0 ≤ S'.ordVal C_i' m₀ :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 (h0 m₀ hm₀_mem)).mpr hm₀_C
    have hord_u₀ : 0 ≤ S'.ordVal C_i' (m₀ / m_star) := by
      unfold SmoothProjSurface.ordVal
      rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul C_i'.1 (h0 m₀ hm₀_mem) (inv_ne_zero hm_star_ne0),
        SurfaceAtlas7000.dvrOrd_inv C_i'.1 m_star]
      change 0 ≤ S'.ordVal C_i' m₀ + -S'.ordVal C_i' m_star
      omega
    rw [Finsupp.add_apply, S'.principalDiv_apply hu₀_ne0] at hu₀_eq
    have hnn := div_nonneg_apply hD_nn C_i'
    omega
  have hCi_not_supp : C_i' ∉ Dm'.support := Finsupp.notMem_support_iff.mpr hDC_zero

  let D_q : S'.Div := (d_star : ℤ) • poleDivX S' + S'.principalDiv qK
  have hDq_nn : 0 ≤ D_q := fun W => by
    change (0 : ℤ) ≤ (d_star : ℤ) * poleDivX S' W + S'.principalDiv qK W
    rw [S'.principalDiv_apply hqK_ne0, poleDivX_apply]
    by_cases hXW : Xk C K ∈ W.1
    · have hqW : qK ∈ W.1 := poly_aeval_mem_of_mem hXW q_star
      have hord : 0 ≤ S'.ordVal W qK := (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 hqK_ne0).mpr hqW
      have hmax : 0 ≤ max 0 (-S'.ordVal W (Xk C K)) := le_max_left 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      nlinarith
    · have hXinvW : (Xk C K)⁻¹ ∈ W.1 := by
        have hlt : S'.ordVal W (Xk C K) < 0 := by
          by_contra hge; push Not at hge
          exact hXW ((SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mp hge)
        have hinv_nn : 0 ≤ S'.ordVal W (Xk C K)⁻¹ := by
          unfold SmoothProjSurface.ordVal at hlt ⊢
          rw [SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)]; omega
        exact (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mp hinv_nn
      have hrevW : (Xk C K)⁻¹ ^ d_star * qK ∈ W.1 :=
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvW q_star d_star le_rfl
      have hord_rev : 0 ≤ S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) :=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1
          (mul_ne_zero (pow_ne_zero d_star (inv_ne_zero Xk_ne_zero)) hqK_ne0)).mpr hrevW
      have hord_pow : ∀ n : ℕ, S'.ordVal W ((Xk C K)⁻¹ ^ n) = -(n : ℤ) * S'.ordVal W (Xk C K) := by
        intro n; induction n with
        | zero =>
          rw [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
          exact SurfaceAtlas7000.dvrOrd_one W.1
        | succ k ih =>
          rw [pow_succ]
          unfold SmoothProjSurface.ordVal at ih ⊢
          rw [SurfaceAtlas7000.dvrOrd_mul W.1 (pow_ne_zero k (inv_ne_zero Xk_ne_zero))
            (inv_ne_zero Xk_ne_zero), SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K), ih]
          push_cast; ring
      have hord_exp : S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) =
          -(d_star : ℤ) * S'.ordVal W (Xk C K) + S'.ordVal W qK := by
        have h1 : S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) =
            S'.ordVal W ((Xk C K)⁻¹ ^ d_star) + S'.ordVal W qK :=
          SurfaceAtlas7000.dvrOrd_mul W.1 (pow_ne_zero d_star (inv_ne_zero Xk_ne_zero)) hqK_ne0
        rw [h1, hord_pow d_star]
      have hmax : -S'.ordVal W (Xk C K) ≤ max 0 (-S'.ordVal W (Xk C K)) := le_max_right 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      dsimp only [Xk] at hord_exp hmax
      nlinarith
  have hAC_not_supp : C_i' ∉ (poleDivX S').support := by
    have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
        poleDiv_X0_eq S', hG.2]; omega
    push Not at hnv
    have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
    dsimp only [Xk] at hnv h0'
    rw [Finsupp.notMem_support_iff, poleDivX_apply]; omega
  have hDq_C_not_supp : C_i' ∉ D_q.support := by
    rw [Finsupp.notMem_support_iff]
    dsimp only [D_q]
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hAC_not_supp,
      smul_eq_mul, mul_zero, zero_add, S'.principalDiv_apply hqK_ne0, hqK_ordC]
  have hDq_inter : inter S' D_q (Finsupp.single C_i' 1) = (d_star : ℤ) := by
    dsimp only [D_q]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_principalDiv_left S' qK, hG.2, mul_one, add_zero]

  have hW_ne_C : ∀ W ∈ Dm'.support, W ≠ C_i' := fun W hW hEq => hCi_not_supp (hEq ▸ hW)
  let pts : Finset S'.toProjModel.ClosedPt :=
    Dm'.support.attach.biUnion fun W => (finite_common_closedPt S' (hW_ne_C W.1 W.2)).toFinset
  have hpts_onC : ∀ Q ∈ pts, Q.onDiv C_i' := fun Q hQ => by
    obtain ⟨W, _, hQW⟩ := Finset.mem_biUnion.mp hQ
    exact ((finite_common_closedPt S' (hW_ne_C W.1 W.2)).mem_toFinset.mp hQW).2
  let localCost : S'.toProjModel.ClosedPt → ℤ := fun Q =>
    ∑ W ∈ Dm'.support, Dm' W * (localInter S' Q W C_i' : ℤ)
  have hinter_eq : inter S' Dm' (Finsupp.single C_i' 1) = ∑ Q ∈ pts, localCost Q := by
    rw [inter_single_one_right, Finsupp.sum]
    have h1 : ∀ W ∈ Dm'.support,
        Dm' W * primeInter S' W C_i' = ∑ Q ∈ pts, Dm' W * (localInter S' Q W C_i' : ℤ) := fun W hW => by
      have hne := hW_ne_C W hW
      rw [primeInter_of_ne S' hne, ← Finset.mul_sum]
      congr 1
      have hsub : (finite_common_closedPt S' hne).toFinset ⊆ pts := fun Q hQ =>
        Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hQ⟩
      rw [primeInterDistinct_eq_sum_of_subset S' hne pts (fun Q hQW hQC =>
        hsub ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]

  have hcost_bound : ∀ Q ∈ pts,
      (Xk C K ∈ Q.1 → localCost Q ≤ ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ)) ∧
      (Xk C K ∉ Q.1 → localCost Q + (d_star : ℤ) ≤ (lam : ℤ)) := fun Q hQ => by
    have hQC : Q.onDiv C_i' := hpts_onC Q hQ
    obtain ⟨uQ, huQ_mem, huQ_mult0⟩ := hbpf Q
    obtain ⟨mQ, hmQ_mem, rfl⟩ := Finset.mem_image.mp huQ_mem
    have hmQ_ne0 : mQ ≠ 0 := h0 mQ hmQ_mem
    have huQ_ne0 : mQ / m_star ≠ 0 := div_ne_zero hmQ_ne0 hm_star_ne0
    have huQ_zero : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → (Dm' + S'.principalDiv (mQ / m_star)) W = 0 :=
      (divMultAt_eq_zero_iff S' Q (hmob.2.1 (mQ / m_star) huQ_mem).2).mp huQ_mult0
    have hord_inv : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W (mQ / m_star)⁻¹ = Dm' W := fun W hQW => by
      have h0' := huQ_zero W hQW
      rw [Finsupp.add_apply, S'.principalDiv_apply huQ_ne0] at h0'
      have hinv : S'.ordVal W (mQ / m_star)⁻¹ = -S'.ordVal W (mQ / m_star) :=
        SurfaceAtlas7000.dvrOrd_inv W.1 (mQ / m_star)
      omega
    have huQinv_in : (mQ / m_star)⁻¹ ∈ Q.1 := by
      obtain ⟨j, m, hm, hO⟩ := Q.2
      have : m.IsPrime := hm.isPrime
      have hAf : IsFractionRing (S'.toProjModel.affineChart j) K := S'.toProjModel.affineChart_isFractionRing j
      have hleA : S'.toProjModel.affineChart j ≤ Q.1 := hO.symm ▸ fun x hx => le_locSubalgebra _ m hx
      obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := S'.toProjModel.affineChart j) (mQ / m_star)⁻¹
      rw [← hrs]
      by_cases hr0 : r.1 = 0
      · change r.1 / s.1 ∈ Q.1; rw [hr0, zero_div]; exact Q.1.zero_mem
      · have hs0 : s.1 ≠ 0 := fun h0' => nonZeroDivisors.ne_zero hs (Subtype.ext h0')
        have hsn : (⟨s.1, hleA s.2⟩ : Q.1) ≠ 0 := fun h0' => hs0 (congr_arg Subtype.val h0')
        refine div_mem_closedPt_of_ordVal_le S' Q (x := ⟨r.1, hleA r.2⟩) (y := ⟨s.1, hleA s.2⟩) hsn ?_
        intro W hQW
        have hnn : 0 ≤ S'.ordVal W (mQ / m_star)⁻¹ := by rw [hord_inv W hQW]; exact div_nonneg_apply hD_nn W
        rw [← hrs] at hnn
        change 0 ≤ S'.ordVal W (r.1 / s.1) at hnn
        unfold SmoothProjSurface.ordVal at hnn ⊢
        rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hr0 (inv_ne_zero hs0),
          SurfaceAtlas7000.dvrOrd_inv W.1 s.1] at hnn
        dsimp only; omega
    let uinv : Q.1 := ⟨(mQ / m_star)⁻¹, huQinv_in⟩
    have huinv0 : uinv ≠ 0 := fun h => inv_ne_zero huQ_ne0 (congr_arg Subtype.val h)
    have huinv_ordC : S'.ordVal C_i' uinv.1 = 0 := by rw [hord_inv C_i' hQC, hDC_zero]
    have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W uinv.1 ≠ 0 → W ∈ Dm'.support :=
      fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [← hord_inv W hQW]; exact hne0)
    have hlen_eq : (localInterLength Q.1 uinv (localEq S' Q C_i') : ℤ) = localCost Q := by
      rw [localInterLength_eq_sum_ordVal S' Q C_i' hQC huinv0 huinv_ordC Dm'.support hT]
      refine Finset.sum_congr rfl fun W hW => ?_
      by_cases hQW : Q.onDiv W
      · rw [hord_inv W hQW]
      · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
    obtain ⟨qQ, hmQ_C, hXC, hqQ_deg, hqQ_res⟩ := hpoly mQ hmQ_mem
    have hord_mQ : S'.ordVal C_i' mQ = 0 := by
      have h1 : S'.ordVal C_i' (mQ / m_star)⁻¹ = -(S'.ordVal C_i' mQ - S'.ordVal C_i' m_star) := by
        unfold SmoothProjSurface.ordVal
        rw [SurfaceAtlas7000.dvrOrd_inv C_i'.1 (mQ / m_star), div_eq_mul_inv,
          SurfaceAtlas7000.dvrOrd_mul C_i'.1 hmQ_ne0 (inv_ne_zero hm_star_ne0),
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 m_star]; ring
      have h2 := huinv_ordC
      change S'.ordVal C_i' (mQ / m_star)⁻¹ = 0 at h2
      omega
    have hres_mQ_ne0 : IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ ≠ 0 := fun h0' => by
      have hpos : 0 < S'.ordVal C_i' mQ :=
        (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hmQ_ne0).mpr ⟨hmQ_C, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
      omega
    have hqQ_res_ne0 : Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ ≠ 0 := by
      intro h0'
      apply hres_mQ_ne0
      rw [hqQ_res, map_mul, h0', mul_zero]
    have hres_uinv_mul_mQ : IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
        IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ := by
      have heq : (⟨uinv.1, hQC uinv.2⟩ : C_i'.1) * ⟨mQ, hmQ_C⟩ = ⟨m_star, hm_star_C⟩ := Subtype.ext (by
        change (mQ / m_star)⁻¹ * mQ = m_star
        field_simp [hmQ_ne0, hm_star_ne0])
      rw [← map_mul, heq]
    have hres_qQ_eq : IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := hres_aeval hXC qQ
    have hres_qstar_eq : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := hres_aeval hXC q_star
    have hcop_uinv := coprime_localEq_of_ordVal_zero S' C_i' hQC huinv0 huinv_ordC
    constructor
    ·
      intro hXQ
      let qQQ : Q.1 := ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXQ qQ⟩
      let qSQ : Q.1 := ⟨qK, poly_aeval_mem_of_mem hXQ q_star⟩
      have hqQQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ ≠ 0 := by
        have heq : (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ := rfl
        rw [heq, hres_qQ_eq]; exact hqQ_res_ne0
      have hqQQ_ne0_K : qQQ.1 ≠ 0 := fun h0' => hqQQ_res_ne0 (by
        rw [show (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hqQQ0 : qQQ ≠ 0 := fun h => hqQQ_ne0_K (congr_arg Subtype.val h)
      have hqQQ_ordC : S'.ordVal C_i' qQQ.1 = 0 := by
        have hnn : 0 ≤ S'.ordVal C_i' qQQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hqQQ_ne0_K).mpr (hQC qQQ.2)
        by_contra hne0
        have hpos : 0 < S'.ordVal C_i' qQQ.1 := by omega
        exact hqQQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hqQQ_ne0_K).mp hpos).2)
      have hdiff_in : uinv * qQQ - qSQ ∈ Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : (Subalgebra.inclusion hQC).toRingHom (uinv * qQQ - qSQ) =
            ⟨uinv.1, hQC uinv.2⟩ * ⟨qQQ.1, hQC qQQ.2⟩ - ⟨qK, hqK_in_C⟩ := Subtype.ext rfl
        rw [h1, map_sub, map_mul]
        change IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ -
            IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ = 0
        rw [sub_eq_zero]
        apply mul_right_cancel₀ hres_mQ_ne0
        calc IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩
            = (IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
                IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩) *
              IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ := by ring
          _ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
                rw [hres_uinv_mul_mQ]; exact congr_arg _ hres_qQ_eq
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q_star) *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
                rw [hq_star_res]
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * qQ) := by
                rw [map_mul, map_mul]; ring
          _ = IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
                rw [← hres_qstar_eq, ← hqQ_res]
      have hcop_qQQ := coprime_localEq_of_ordVal_zero S' C_i' hQC hqQQ0 hqQQ_ordC
      have hle_len : localInterLength Q.1 uinv (localEq S' Q C_i') ≤
          localInterLength Q.1 qSQ (localEq S' Q C_i') := by
        calc localInterLength Q.1 uinv (localEq S' Q C_i')
            ≤ localInterLength Q.1 uinv (localEq S' Q C_i') +
                localInterLength Q.1 qQQ (localEq S' Q C_i') := Nat.le_add_right _ _
          _ = localInterLength Q.1 (uinv * qQQ) (localEq S' Q C_i') :=
                (localInterLength_mul_left huinv0 hqQQ0 (localEq_ne_zero S' Q C_i') hcop_uinv hcop_qQQ).symm
          _ = localInterLength Q.1 qSQ (localEq S' Q C_i') := localInterLength_congr_mod hdiff_in

      have hqSQ0 : qSQ ≠ 0 := fun h => hqK_ne0 (congr_arg Subtype.val h)
      have hDq_eq_ord : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → D_q W = S'.ordVal W qK := fun W hQW => by
        dsimp only [D_q]
        have hXW : Xk C K ∈ W.1 := hQW hXQ
        have hordX_nn : 0 ≤ S'.ordVal W (Xk C K) :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr hXW
        rw [Finsupp.add_apply, Finsupp.smul_apply, poleDivX_apply, S'.principalDiv_apply hqK_ne0]
        dsimp only [Xk] at hordX_nn
        rw [max_eq_left (by omega), smul_eq_mul, mul_zero, zero_add]
      have hT_q : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W qSQ.1 ≠ 0 → W ∈ D_q.support :=
        fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [hDq_eq_ord W hQW]; exact hne0)
      have hq_len_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hqSQ0 hqK_ordC D_q.support hT_q
      have hsum_eq : ∑ W ∈ D_q.support, S'.ordVal W qSQ.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.onDiv W
        · rw [hDq_eq_ord W hQW]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hlen_eq, ← hsum_eq, ← hq_len_sum]
      exact_mod_cast hle_len
    ·
      intro hXnotQ
      obtain ⟨x, hx_form, hmax⟩ := ratLiftGraph_local_x_param hnoX hG Q hQC
      have hx_inv : x.1 = (Xk C K)⁻¹ := by
        rcases hx_form with ⟨x₀, hx₀⟩ | hinv
        · exfalso; apply hXnotQ
          have h1 : Xk C K = x.1 + algebraMap C K x₀ := by rw [hx₀]; ring
          rw [h1]; exact Q.1.add_mem x.2 (Q.1.algebraMap_mem x₀)
        · exact hinv
      have hx0 : x ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (hx_inv ▸ congr_arg Subtype.val h)
      have hx_ordC : S'.ordVal C_i' x.1 = 0 := by
        have h1 : S'.ordVal C_i' (Xk C K) = 0 := by
          have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
            rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
              poleDiv_X0_eq S', hG.2]; omega
          push Not at hnv
          have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'; omega
        unfold SmoothProjSurface.ordVal at h1 ⊢
        rw [hx_inv, SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), h1, neg_zero]
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := hx_inv ▸ x.2
      have hxinv_m : (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1) ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1).1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      let d := qQ.natDegree
      let revQ : Q.1 := ⟨(Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ qQ d le_rfl⟩
      let revS : Q.1 := ⟨(Xk C K)⁻¹ ^ d_star * qK,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ q_star d_star le_rfl⟩
      have hrevS_u : IsUnit revS := isUnit_poly_rev_at_infty Xk_ne_zero hXinvQ hxinv_m hq_star_ne0
      have hx_res_ne0 : IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ≠ 0 := fun h0' => by
        have hpos : 0 < S'.ordVal C_i' x.1 :=
          (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 (fun h => hx0 (Subtype.ext h))).mpr
            ⟨hQC x.2, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
        omega
      have hrevQ_res : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
        have heq : (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d * ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ =
            x.1 ^ d * Polynomial.aeval (Xk C K) qQ; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_qQ_eq]
      have hrevS_res : IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := by
        have heq : (⟨revS.1, hQC revS.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d_star * ⟨qK, hqK_in_C⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d_star * qK = x.1 ^ d_star * qK; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_qstar_eq]
      have hrevQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ ≠ 0 := by
        rw [hrevQ_res]; exact mul_ne_zero (pow_ne_zero d hx_res_ne0) hqQ_res_ne0
      have hrevQ_ne0_K : revQ.1 ≠ 0 := fun h0' => hrevQ_res_ne0 (by
        rw [show (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hrevQ0 : revQ ≠ 0 := fun h => hrevQ_ne0_K (congr_arg Subtype.val h)
      have hrevQ_ordC : S'.ordVal C_i' revQ.1 = 0 := by
        have hnn : 0 ≤ S'.ordVal C_i' revQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hrevQ_ne0_K).mpr (hQC revQ.2)
        by_contra hne0
        have hpos : 0 < S'.ordVal C_i' revQ.1 := by omega
        exact hrevQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hrevQ_ne0_K).mp hpos).2)

      have hdiff_in : uinv * revQ * x ^ d_star - x ^ d * revS ∈
          Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : (Subalgebra.inclusion hQC).toRingHom (uinv * revQ * x ^ d_star - x ^ d * revS) =
            ⟨uinv.1, hQC uinv.2⟩ * ⟨revQ.1, hQC revQ.2⟩ * ⟨x.1, hQC x.2⟩ ^ d_star -
            ⟨x.1, hQC x.2⟩ ^ d * ⟨revS.1, hQC revS.2⟩ := Subtype.ext rfl
        rw [h1, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow]
        change IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star -
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
            IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ = 0
        rw [sub_eq_zero]
        apply mul_right_cancel₀ hres_mQ_ne0
        calc IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩
            = (IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
                IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩) *
              IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by ring
          _ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ) *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by
                rw [hres_uinv_mul_mQ, hrevQ_res]
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q_star) *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ) *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by
                rw [hq_star_res]
          _ = IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star) *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * qQ) := by
                rw [map_mul, map_mul]; ring
          _ = IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
              IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
                rw [← hrevS_res, ← hqQ_res]
      have hcop_revQ := coprime_localEq_of_ordVal_zero S' C_i' hQC hrevQ0 hrevQ_ordC
      have hcop_x := coprime_localEq_of_ordVal_zero S' C_i' hQC hx0 hx_ordC
      have hcop_pow : ∀ n : ℕ, ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (x ^ n ∈ q ∧ localEq S' Q C_i' ∈ q) := fun n q hqp hqh ⟨hpow, hloc⟩ =>
        hcop_x q hqh ⟨hqp.mem_of_pow_mem n hpow, hloc⟩
      have hcop_uinv_revQ : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (uinv * revQ ∈ q ∧ localEq S' Q C_i' ∈ q) := fun q hqp hqh ⟨hmul, hloc⟩ => by
        rcases hqp.mem_or_mem hmul with hu | hr
        · exact hcop_uinv q hqh ⟨hu, hloc⟩
        · exact hcop_revQ q hqh ⟨hr, hloc⟩
      have hcop_revS : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (revS ∈ q ∧ localEq S' Q C_i' ∈ q) := fun q hqp _ ⟨hmem, _⟩ =>
        hqp.ne_top (Ideal.eq_top_of_isUnit_mem q hmem hrevS_u)
      have hlen_x : localInterLength Q.1 x (localEq S' Q C_i') = 1 := by
        rw [localInterLength_comm]; exact localInterLength_params hmax
      have hlen_revS : localInterLength Q.1 revS (localEq S' Q C_i') = 0 := by
        unfold localInterLength
        have htop : Ideal.span ({revS, localEq S' Q C_i'} : Set Q.1) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hrevS_u
        rw [htop]
        have : Subsingleton (Q.1 ⧸ (⊤ : Ideal Q.1)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        rw [Module.length_eq_zero_iff.mpr inferInstance]; rfl
      have hle_d : localInterLength Q.1 uinv (localEq S' Q C_i') + d_star ≤ d := by
        calc localInterLength Q.1 uinv (localEq S' Q C_i') + d_star
            ≤ (localInterLength Q.1 uinv (localEq S' Q C_i') +
                localInterLength Q.1 revQ (localEq S' Q C_i')) +
                d_star * localInterLength Q.1 x (localEq S' Q C_i') := by
                rw [hlen_x, mul_one]; omega
          _ = localInterLength Q.1 (uinv * revQ) (localEq S' Q C_i') +
                localInterLength Q.1 (x ^ d_star) (localEq S' Q C_i') := by
                rw [localInterLength_mul_left huinv0 hrevQ0 (localEq_ne_zero S' Q C_i') hcop_uinv hcop_revQ,
                  localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d_star]
          _ = localInterLength Q.1 (uinv * revQ * x ^ d_star) (localEq S' Q C_i') :=
                (localInterLength_mul_left (mul_ne_zero huinv0 hrevQ0) (pow_ne_zero d_star hx0)
                  (localEq_ne_zero S' Q C_i') hcop_uinv_revQ (hcop_pow d_star)).symm
          _ = localInterLength Q.1 (x ^ d * revS) (localEq S' Q C_i') :=
                localInterLength_congr_mod hdiff_in
          _ = localInterLength Q.1 (x ^ d) (localEq S' Q C_i') +
                localInterLength Q.1 revS (localEq S' Q C_i') :=
                localInterLength_mul_left (pow_ne_zero d hx0) hrevS_u.ne_zero
                  (localEq_ne_zero S' Q C_i') (hcop_pow d) hcop_revS
          _ = d := by
                rw [localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d,
                  hlen_x, mul_one, hlen_revS, add_zero]
      rw [← hlen_eq]
      exact_mod_cast le_trans hle_d hqQ_deg

  let finPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∈ Q.1
  let infPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∉ Q.1
  have hfin_sum_le : ∑ Q ∈ finPts, localCost Q ≤ (d_star : ℤ) := by
    calc ∑ Q ∈ finPts, localCost Q
        ≤ ∑ Q ∈ finPts, ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ) :=
          Finset.sum_le_sum fun Q hQ => (hcost_bound Q (Finset.mem_filter.mp hQ).1).1
            (Finset.mem_filter.mp hQ).2
      _ = ∑ W ∈ D_q.support, D_q W * ∑ Q ∈ finPts, (localInter S' Q W C_i' : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ W ∈ D_q.support, D_q W * primeInter S' W C_i' := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hW_nn : 0 ≤ D_q W := div_nonneg_apply hDq_nn W
          have hne : W ≠ C_i' := fun hEq => hDq_C_not_supp (hEq ▸ hW)
          rw [primeInter_of_ne S' hne]
          refine mul_le_mul_of_nonneg_left ?_ hW_nn
          let comm := (finite_common_closedPt S' hne).toFinset
          rw [primeInterDistinct_eq_sum_of_subset S' hne (finPts ∪ comm)
            (fun Q hQW hQC => Finset.mem_union_right _
              ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = inter S' D_q (Finsupp.single C_i' 1) := by rw [inter_single_one_right, Finsupp.sum]
      _ = (d_star : ℤ) := hDq_inter
  have hinf_card_le : infPts.card ≤ 1 := by
    have hA_ge : ∀ Q ∈ infPts, (1 : ℤ) ≤ ∑ W ∈ (poleDivX S').support,
        poleDivX S' W * (localInter S' Q W C_i' : ℤ) := fun Q hQ => by
      have hQ_pts : Q ∈ pts := (Finset.mem_filter.mp hQ).1
      have hQC : Q.onDiv C_i' := hpts_onC Q hQ_pts
      have hXnotQ : Xk C K ∉ Q.1 := (Finset.mem_filter.mp hQ).2
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := (hnoX Q).resolve_left hXnotQ
      let xinv : Q.1 := ⟨(Xk C K)⁻¹, hXinvQ⟩
      have hxinv0 : xinv ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (congr_arg Subtype.val h)
      have hxinv_m : xinv ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show xinv.1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      have hxinv_ordC : S'.ordVal C_i' xinv.1 = 0 := by
        have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
          rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
            poleDiv_X0_eq S', hG.2]; omega
        push Not at hnv
        have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
        have hordX : S'.ordVal C_i' (Xk C K) = 0 := by omega
        rw [show S'.ordVal C_i' xinv.1 = -S'.ordVal C_i' (Xk C K) from
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), hordX, neg_zero]
      have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W xinv.1 ≠ 0 →
          W ∈ (poleDivX S').support := fun W hQW hne0 => by
        have hnn : 0 ≤ S'.ordVal W xinv.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
        have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
          SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
        dsimp only [Xk] at hord
        exact Finsupp.mem_support_iff.mpr (by rw [poleDivX_apply]; omega)
      have hlen_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hxinv0 hxinv_ordC (poleDivX S').support hT
      have hsum_eq : ∑ W ∈ (poleDivX S').support, S'.ordVal W xinv.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ (poleDivX S').support, poleDivX S' W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.onDiv W
        · have hnn : 0 ≤ S'.ordVal W xinv.1 :=
            (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
          have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
            SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
          dsimp only [Xk] at hord
          rw [poleDivX_apply, ← hord, max_eq_right hnn]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hsum_eq, ← hlen_sum]
      have hcop := coprime_localEq_of_ordVal_zero S' C_i' hQC hxinv0 hxinv_ordC
      have hI_le : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≤ maximalIdeal Q.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hxinv_m, IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S' Q C_i' hQC ▸ (primeDiv_comap_height_one S' Q C_i' hQC).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne := LocalSurface2D7000.length_quotient_span_pair_ne_top hxinv0 hcop
      have hne0 : Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1))).toNat ≠ 0 :=
        fun h0' => hne0 ((ENat.toNat_eq_zero.mp h0').resolve_right hlen_ne)
      unfold localInterLength; omega
    have hsum_le_1 : (infPts.card : ℤ) ≤ inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
      calc (infPts.card : ℤ) = ∑ _ ∈ infPts, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ infPts, ∑ W ∈ (poleDivX S').support,
              poleDivX S' W * (localInter S' Q W C_i' : ℤ) := Finset.sum_le_sum hA_ge
        _ = ∑ W ∈ (poleDivX S').support, poleDivX S' W *
              ∑ Q ∈ infPts, (localInter S' Q W C_i' : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ W ∈ (poleDivX S').support, poleDivX S' W * primeInter S' W C_i' := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hW_nn : 0 ≤ poleDivX S' W := by rw [poleDivX_apply]; exact le_max_left 0 _
            have hne : W ≠ C_i' := fun hEq => hAC_not_supp (hEq ▸ hW)
            rw [primeInter_of_ne S' hne]
            refine mul_le_mul_of_nonneg_left ?_ hW_nn
            let comm := (finite_common_closedPt S' hne).toFinset
            rw [primeInterDistinct_eq_sum_of_subset S' hne (infPts ∪ comm)
              (fun Q hQW hQC => Finset.mem_union_right _
                ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
            rw [inter_single_one_right, Finsupp.sum]
    rw [hG.2] at hsum_le_1; omega

  rw [hinter_eq, ← Finset.sum_filter_add_sum_filter_not pts (fun Q => Xk C K ∈ Q.1) localCost]
  change ∑ Q ∈ finPts, localCost Q + ∑ Q ∈ infPts, localCost Q ≤ (lam : ℤ)
  have hd_star_le : (d_star : ℤ) ≤ (lam : ℤ) := by exact_mod_cast hq_star_deg
  by_cases hinf0 : infPts = ∅
  · rw [hinf0, Finset.sum_empty, add_zero]; linarith
  · obtain ⟨Q_inf, hQ_inf⟩ := Finset.nonempty_iff_ne_empty.mpr hinf0
    have hinf_eq : infPts = {Q_inf} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ_inf, fun Q hQ =>
        Finset.card_le_one.mp hinf_card_le Q hQ Q_inf hQ_inf⟩
    rw [hinf_eq, Finset.sum_singleton]
    have hinf_le := (hcost_bound Q_inf (Finset.mem_filter.mp hQ_inf).1).2
      (Finset.mem_filter.mp hQ_inf).2
    linarith
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
theorem resolve_basepoints_mobile_system_scaled {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (lam : ℕ)
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q))) :
    let D_S := mobileDiv S S_fin hne
    ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S D_S D_S ∧
      ∑ i ∈ I, inter S D_S (Finsupp.single (C_i i) 1) ≤ (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
  dsimp only
  have ⟨m_base, hm_base⟩ := hne
  have hm_base_ne : m_base ≠ 0 := h0 m_base hm_base
  let S_0 : Finset K := S_fin.image (· / m_base)
  have h1_0 : (1 : K) ∈ S_0 := Finset.mem_image.mpr ⟨m_base, hm_base, div_self hm_base_ne⟩
  have h0_0 : ∀ u ∈ S_0, u ≠ 0 := fun u hu => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    exact div_ne_zero (h0 m hm) hm_base_ne

  have hind : ∀ (n : ℕ) (S_cur : SmoothProjSurface C K) (Dm : S_cur.Div)
      (C_cur : ι → S_cur.toProjModel.PrimeDiv),
      NoBasePt S_cur (Xk C K) →
      NoBasePt S_cur (zk C K) →
      IsMobileSystem S_cur S_0 Dm →
      (inter S_cur Dm Dm).toNat ≤ n →
      (∀ i ∈ I, IsRatLiftGraph S_cur (z i) (C_cur i)) →
      (∀ i ∈ I, ∃ g : C[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_cur i).1, IsLocalRing.residue (C_cur i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_cur i).1) (hXC : Xk C K ∈ (C_cur i).1),
          q.natDegree ≤ lam ∧
          IsLocalRing.residue (C_cur i).1 ⟨m, hmC⟩ =
            Polynomial.aeval (IsLocalRing.residue (C_cur i).1 ⟨Xk C K, hXC⟩) (g * q))) →
      ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S_cur Dm Dm ∧
        ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) ≤
          (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S_cur Dm C_cur hnoX_c hnoZ_c hmob_c hle_n hG_c hpoly_c
      have hself_nn : 0 ≤ inter S_cur Dm Dm := isMobileSystem_self_inter_nonneg S_cur hmob_c
      by_cases hbpf : IsBasePtFree S_cur S_0 Dm
      · refine ⟨0, by simpa using hself_nn, ?_⟩
        rw [Nat.cast_zero, add_zero]
        calc ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1)
            ≤ ∑ _ ∈ I, (lam : ℤ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨g, ⟨m_star, hm_star, hm_star_C, hres_star⟩, hpoly_i⟩ := hpoly_c i hi
              have hm_star_ne : m_star ≠ 0 := h0 m_star hm_star
              let u_star : K := m_star / m_base
              have hu_star_ne : u_star ≠ 0 := div_ne_zero hm_star_ne hm_base_ne
              let D_plus : S_cur.Div := Dm + S_cur.principalDiv u_star
              have hdiv_shift : ∀ m ∈ S_fin,
                  D_plus + S_cur.principalDiv (m / m_star) = Dm + S_cur.principalDiv (m / m_base) := fun m hm => by
                dsimp only [D_plus, u_star]
                have hm_ne : m ≠ 0 := h0 m hm
                have hmul : (m_star / m_base) * (m / m_star) = m / m_base := by
                  field_simp [hm_star_ne, hm_base_ne]
                have hp : S_cur.principalDiv (m_star / m_base) + S_cur.principalDiv (m / m_star) =
                    S_cur.principalDiv (m / m_base) := by
                  ext W
                  rw [Finsupp.add_apply, S_cur.principalDiv_apply hu_star_ne,
                    S_cur.principalDiv_apply (div_ne_zero hm_ne hm_star_ne),
                    S_cur.principalDiv_apply (div_ne_zero hm_ne hm_base_ne), ← hmul]
                  exact (SurfaceAtlas7000.dvrOrd_mul W.1 hu_star_ne (div_ne_zero hm_ne hm_star_ne)).symm
                rw [add_assoc, hp]
              have hmob_plus : IsMobileSystem S_cur (S_fin.image (· / m_star)) D_plus := by
                refine ⟨Finset.mem_image.mpr ⟨m_star, hm_star, div_self hm_star_ne⟩, ?_, ?_⟩
                · intro u hu
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
                  rw [hdiv_shift m hm]
                  exact ⟨div_ne_zero (h0 m hm) hm_star_ne,
                    (hmob_c.2.1 (m / m_base) (Finset.mem_image_of_mem _ hm)).2⟩
                · intro W
                  obtain ⟨v, hv_mem, hv0⟩ := hmob_c.2.2 W
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                  refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                  rw [hdiv_shift m hm]; exact hv0
              have hbpf_plus : IsBasePtFree S_cur (S_fin.image (· / m_star)) D_plus := fun Q => by
                obtain ⟨v, hv_mem, hv0⟩ := hbpf Q
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                rw [hdiv_shift m hm]; exact hv0
              have hinter_eq : inter S_cur Dm (Finsupp.single (C_cur i) 1) =
                  inter S_cur D_plus (Finsupp.single (C_cur i) 1) := by
                dsimp only [D_plus]
                rw [map_add, LinearMap.add_apply, inter_principalDiv_left S_cur u_star, add_zero]
              rw [hinter_eq]
              exact inter_mobile_ratLiftGraph_le_of_basePtFree_scaled hnoX_c h0 hm_star
                hmob_plus hbpf_plus (hG_c i hi) lam g ⟨hm_star_C, hres_star⟩ hpoly_i
          _ = (I.card : ℤ) * (lam : ℤ) := by simp
      · unfold IsBasePtFree at hbpf; push Not at hbpf
        obtain ⟨Q, hQ⟩ := hbpf
        have hbase : ∀ u ∈ S_0, 1 ≤ divMultAt S_cur Q (Dm + S_cur.principalDiv u) := fun u hu => by
          have := hQ u hu; omega
        obtain ⟨hbQ_ge1, hmob', hself', hcurve⟩ := mobile_blowup_step S_cur S_0 Dm hmob_c Q hbase
        let S' := blowupPoint S_cur Q
        let hdom := blowupPoint_dominates S_cur Q
        let bQ : ℕ := S_0.inf' ⟨1, hmob_c.1⟩ fun u => divMultAt S_cur Q (Dm + S_cur.principalDiv u)
        let Dm' : S'.Div := pullbackDiv S' S_cur Dm - (bQ : ℤ) • Finsupp.single (excDiv S_cur Q) 1
        let C_next : ι → S'.toProjModel.PrimeDiv := fun i => strictTransform S' S_cur hdom (C_cur i)
        have hself'_nn : 0 ≤ inter S' Dm' Dm' := isMobileSystem_self_inter_nonneg S' hmob'
        have hbQ_sq_ge : (1 : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
        have hlt_n : (inter S' Dm' Dm').toNat < n := by
          have hlt_z : inter S' Dm' Dm' < inter S_cur Dm Dm := by linarith
          omega
        have hnoX' : NoBasePt S' (Xk C K) := noBasePt_blowupPoint hnoX_c Q
        have hnoZ' : NoBasePt S' (zk C K) := noBasePt_blowupPoint hnoZ_c Q
        have hG' : ∀ i ∈ I, IsRatLiftGraph S' (z i) (C_next i) := fun i hi =>
          isRatLiftGraph_strictTransform_blowupPoint hnoX_c Q (hG_c i hi)
        have hpoly' : ∀ i ∈ I, ∃ g : C[X],
            (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_next i).1, IsLocalRing.residue (C_next i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
            (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_next i).1) (hXC : Xk C K ∈ (C_next i).1),
              q.natDegree ≤ lam ∧
              IsLocalRing.residue (C_next i).1 ⟨m, hmC⟩ =
                Polynomial.aeval (IsLocalRing.residue (C_next i).1 ⟨Xk C K, hXC⟩) (g * q)) := fun i hi => by
          obtain ⟨g, hstar_i, hpoly_i⟩ := hpoly_c i hi
          have hval : (C_next i).1 = (C_cur i).1 := strictTransform_val S' S_cur hdom (C_cur i)
          have htrans_all : ∀ (R₁ R₂ : Subalgebra C K) (_ : R₁ = R₂)
              [IsLocalRing R₁] [IsLocalRing R₂],
              ((∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ R₂, IsLocalRing.residue R₂ ⟨m₀, hm₀⟩ ≠ 0) ∧
               (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ R₂) (hXC : Xk C K ∈ R₂),
                 q.natDegree ≤ lam ∧
                 IsLocalRing.residue R₂ ⟨m, hmC⟩ =
                   Polynomial.aeval (IsLocalRing.residue R₂ ⟨Xk C K, hXC⟩) (g * q))) →
              ((∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ R₁, IsLocalRing.residue R₁ ⟨m₀, hm₀⟩ ≠ 0) ∧
               (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ R₁) (hXC : Xk C K ∈ R₁),
                 q.natDegree ≤ lam ∧
                 IsLocalRing.residue R₁ ⟨m, hmC⟩ =
                   Polynomial.aeval (IsLocalRing.residue R₁ ⟨Xk C K, hXC⟩) (g * q))) := by
            rintro R₁ R₂ rfl _ _ h; exact h
          exact ⟨g, htrans_all (C_next i).1 (C_cur i).1 hval ⟨hstar_i, hpoly_i⟩⟩
        obtain ⟨B', hB'_le, hsum'⟩ := ih (inter S' Dm' Dm').toNat hlt_n S' Dm' C_next
          hnoX' hnoZ' hmob' le_rfl hG' hpoly'
        have hmult_le_one : ∀ i ∈ I, multAt Q.1 (localEq S_cur Q (C_cur i)) ≤ 1 := fun i hi => by
          by_cases hQC : Q.onDiv (C_cur i)
          · have hsm := ratLiftGraph_isSmoothCurve hnoX_c (hG_c i hi) Q hQC
            omega
          · rw [localEq_of_not_onDiv S_cur Q (C_cur i) hQC,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]; omega
        have hsum_mult_le : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ 1 := by
          let onQ := I.filter fun i => Q.onDiv (C_cur i)
          have hcard : onQ.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne'
            have hzi_ne : z i ≠ z j := fun h => hne' (hz_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)
            exact (ratLiftGraph_disjoint hnoZ_c hzi_ne (hG_c i (Finset.mem_filter.mp hi).1)
              (hG_c j (Finset.mem_filter.mp hj).1)).2.1 Q
              ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
          have hfilt : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) =
              ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
            have hnotQ : ¬ Q.onDiv (C_cur i) := fun hQ' => hnot (Finset.mem_filter.mpr ⟨hi, hQ'⟩)
            rw [localEq_of_not_onDiv S_cur Q (C_cur i) hnotQ,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one, Nat.cast_zero]
          rw [hfilt]
          calc ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ)
              ≤ ∑ _ ∈ onQ, (1 : ℤ) := Finset.sum_le_sum fun i hi => by
                exact_mod_cast hmult_le_one i (Finset.mem_filter.mp hi).1
            _ = (onQ.card : ℤ) := by simp
            _ ≤ 1 := by omega
        refine ⟨B' + bQ ^ 2, ?_, ?_⟩
        · push_cast; linarith
        · have hsum_step : ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) =
              ∑ i ∈ I, inter S' Dm' (Finsupp.single (C_next i) 1) +
              (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => hcurve (C_cur i)
          have hbQ_le_sq : (bQ : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
          have hmul_le : (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ (bQ : ℤ) := by
            nlinarith
          push_cast; linarith
  let D_0 := poleDivMobile S S_0 ⟨1, h1_0⟩
  have hD0_eq : mobileDiv S S_fin hne + S.principalDiv m_base = D_0 :=
    mobileDiv_add_principalDiv S S_fin h0 hm_base
  obtain ⟨B_0, hB0_le, hsum_le⟩ := hind (inter S D_0 D_0).toNat S D_0 C_i hnoX hnoZ
    (poleDivMobile_isMobile S S_0 h1_0 h0_0) le_rfl hG hpoly
  have hself_eq : inter S D_0 D_0 = inter S (mobileDiv S S_fin hne) (mobileDiv S S_fin hne) := by
    rw [← hD0_eq]
    simp only [map_add, LinearMap.add_apply, inter_principalDiv_right, inter_principalDiv_left]
    ring
  have hcurve_eq : ∀ i ∈ I, inter S D_0 (Finsupp.single (C_i i) 1) =
      inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1) := fun i _ => by
    rw [← hD0_eq, map_add, LinearMap.add_apply, inter_principalDiv_left S, add_zero]
  refine ⟨B_0, ?_, ?_⟩
  · rwa [← hself_eq]
  · rw [← Finset.sum_congr rfl hcurve_eq]; exact hsum_le
end ScaledMobileSystem
section Case2LargeDifferent
private lemma case2_u_elimination_mode1 (N a H_q c_m ε u : ℚ)
    (ha_nn : 0 ≤ a) (hHq_nn : 0 ≤ H_q) (hHq_le1 : H_q ≤ 1)
    (hcm_le_a : c_m ≤ a) (hcm_le_Hq : c_m ≤ a * (1 - H_q))
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hIneq1 : N * (u - 1) ^ 2 ≤ 4 * a * H_q * u)
    (hIneq2 : N * ε ^ 2 ≤ 4 * a * u) :
    (N + c_m) * ε ^ 2 ≤ 4 * (1 + ε) * a := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_leε : ε ^ 2 ≤ ε := by nlinarith
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  by_cases hu_le1 : u ≤ 1
  · have hNε2 : N * ε ^ 2 ≤ 4 * a := by nlinarith
    have hcmε2 : c_m * ε ^ 2 ≤ 4 * ε * a := by nlinarith
    linarith
  · push Not at hu_le1
    let t : ℚ := (u - 1) / ε
    have ht_pos : 0 < t := div_pos (by linarith) hε_pos
    have hu_eq : u = 1 + ε * t := by dsimp only [t]; field_simp [ne_of_gt hε_pos]; ring
    have hu_sub1 : u - 1 = ε * t := by rw [hu_eq]; ring
    by_cases ht2_le : t ^ 2 ≤ H_q
    · have ht_le1 : t ≤ 1 := by
        by_contra hgt; push Not at hgt
        have : (1 : ℚ) < t ^ 2 := by nlinarith
        linarith
      have hNε2 : N * ε ^ 2 ≤ 4 * a * (1 + ε * t) := by rw [← hu_eq]; exact hIneq2
      have hcm_t : c_m ≤ a * (1 - t ^ 2) := by
        have : a * (1 - H_q) ≤ a * (1 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ha_nn
        exact le_trans hcm_le_Hq this
      have hpoly : 4 * (1 + ε * t) + ε ^ 2 * (1 - t ^ 2) ≤ 4 * (1 + ε) := by
        have hid : 4 * (1 + ε) - (4 * (1 + ε * t) + ε ^ 2 * (1 - t ^ 2)) =
            (1 - t) * (4 * ε - ε ^ 2 * (1 + t)) := by ring
        have hfac1 : 0 ≤ 1 - t := by linarith
        have hfac2 : 0 ≤ 4 * ε - ε ^ 2 * (1 + t) := by nlinarith
        nlinarith
      have hcmε2 : c_m * ε ^ 2 ≤ a * (ε ^ 2 * (1 - t ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_right hcm_t (le_of_lt hε2_pos)
        linarith
      have hmul_poly := mul_le_mul_of_nonneg_left hpoly ha_nn
      linarith
    · push Not at ht2_le
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      let r : ℚ := H_q / t ^ 2
      have hr_nn : 0 ≤ r := div_nonneg hHq_nn (le_of_lt ht2_pos)
      have hr_lt1 : r < 1 := (div_lt_one ht2_pos).mpr ht2_le
      have hHq_eq : H_q = r * t ^ 2 := by dsimp only [r]; field_simp [ne_of_gt ht2_pos]
      have hNε2 : N * ε ^ 2 ≤ 4 * a * r * (1 + ε * t) := by
        rw [← mul_le_mul_iff_left₀ ht2_pos]
        calc (N * ε ^ 2) * t ^ 2 = N * (u - 1) ^ 2 := by rw [hu_sub1]; ring
          _ ≤ 4 * a * H_q * u := hIneq1
          _ = (4 * a * r * (1 + ε * t)) * t ^ 2 := by rw [hHq_eq, hu_eq]; ring
      have hrt_le1 : r * t ≤ 1 := by
        have hsq_nn : 0 ≤ r * (t - 1) ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
        have ham : 2 * r * t ≤ r + r * t ^ 2 := by linarith
        rw [← hHq_eq] at ham
        linarith
      have hpoly : 4 * r * (1 + ε * t) + ε ^ 2 * (1 - r * t ^ 2) ≤ 4 * (1 + ε) := by
        have h1 : 4 * ε ^ 2 * (1 - r) ≤ 4 * (1 - r) := by nlinarith
        have h2 : 4 * ε ^ 2 * (1 - r * t) ≤ 4 * ε * (1 - r * t) := by nlinarith
        have hid : 4 * (1 - r) + 4 * (1 - r * t) - (1 - r * t ^ 2) =
            6 * (1 - r) + (1 - r * t ^ 2) + 2 * r * (t - 1) ^ 2 := by ring
        have hinner : 0 ≤ 4 * (1 - r) + 4 * (1 - r * t) - (1 - r * t ^ 2) := by
          rw [hid]
          have hrt2_le : r * t ^ 2 ≤ 1 := by rw [← hHq_eq]; exact hHq_le1
          have hsq : 0 ≤ 2 * r * (t - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          linarith
        have hmul := mul_nonneg (le_of_lt hε2_pos) hinner
        linarith
      have hcmε2 : c_m * ε ^ 2 ≤ a * (ε ^ 2 * (1 - r * t ^ 2)) := by
        rw [hHq_eq] at hcm_le_Hq
        have h1 := mul_le_mul_of_nonneg_right hcm_le_Hq (le_of_lt hε2_pos)
        linarith
      have hmul_poly := mul_le_mul_of_nonneg_left hpoly ha_nn
      linarith
private lemma case2_rational_elimination_mode1 (N a H c_m x y ε U B0 S_DC lam : ℚ)
    (hN_pos : 0 < N) (ha_nn : 0 ≤ a) (hH_nn : 0 ≤ H) (hcm_nn : 0 ≤ c_m)
    (hmiss : 2 * c_m + H ≤ 2 * a)
    (hx_pos : 0 < x) (hy_pos : 0 < y)
    (h2y_ge_x : x ≤ 2 * y) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hU_pos : 0 < U) (hB0_nn : 0 ≤ B0) (hB0_le_2ay : B0 ≤ 2 * a * y)
    (hlam_lt : lam ≤ (1 - ε) * y) (hS_DC_le : S_DC ≤ N * lam + B0)
    (hHodge1 : (U - N * x) ^ 2 ≤ 2 * H * x * U)
    (hHodge2 : (N * y - S_DC) ^ 2 ≤ (2 * a * y - B0) * U) :
    N + c_m ≤ (4 * (1 + ε) / ε ^ 2) * a := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have ha_pos : 0 < a := by
    by_contra ha_le
    have ha0 : a = 0 := le_antisymm (not_lt.mp ha_le) ha_nn
    have hB0_0 : B0 = 0 := le_antisymm (by rw [ha0] at hB0_le_2ay; linarith) hB0_nn
    rw [ha0, hB0_0] at hHodge2
    rw [hB0_0] at hS_DC_le
    have hsq0 : (N * y - S_DC) ^ 2 ≤ 0 := by linarith
    have heq0 : N * y - S_DC = 0 := by nlinarith [sq_nonneg (N * y - S_DC)]
    have hNεy_pos : 0 < N * ε * y := by positivity
    nlinarith
  have hcm_le_a : c_m ≤ a := by linarith
  have h4_ge : 4 * a / ε + a ≤ (4 * (1 + ε) / ε ^ 2) * a := by
    have h1 : 4 / ε + 1 ≤ 4 * (1 + ε) / ε ^ 2 := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
      rw [show 4 / ε + 1 = (4 * ε + ε ^ 2) / ε ^ 2 by field_simp [hε_ne],
        div_le_div_iff_of_pos_right hε2_pos]
      nlinarith
    calc 4 * a / ε + a = (4 / ε + 1) * a := by ring
      _ ≤ (4 * (1 + ε) / ε ^ 2) * a := mul_le_mul_of_nonneg_right h1 ha_nn
  by_cases hB0_big : N * ε * y ≤ B0
  · have hN_le : N ≤ 4 * a / ε := by
      rw [le_div_iff₀ hε_pos]; nlinarith
    linarith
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
      linarith
    · push Not at hU_small
      have hNε2_le : (N * ε * y) ^ 2 ≤ 2 * a * y * U := by
        by_cases hmid : 2 * N * ε * y ≤ U + B0
        · nlinarith
        · push Not at hmid
          have h1 : U - B0 < 2 * (N * ε * y - B0) := by linarith
          have h2 : 0 ≤ U - B0 := by linarith
          have hsq : (U - B0) ^ 2 < 4 * (N * ε * y - B0) ^ 2 := by nlinarith
          nlinarith [sq_nonneg B0]
      let H_q : ℚ := H / (2 * a)
      have hHq_nn : 0 ≤ H_q := div_nonneg hH_nn (by positivity)
      have hHq_le1 : H_q ≤ 1 := by
        dsimp only [H_q]; rw [div_le_one (by positivity : (0 : ℚ) < 2 * a)]; linarith
      have hH_eq : H = 2 * a * H_q := by
        dsimp only [H_q]; field_simp [ne_of_gt ha_pos]
      have hcm_le_Hq : c_m ≤ a * (1 - H_q) := by
        rw [hH_eq] at hmiss; linarith
      let u : ℚ := U / (N * x)
      have hNx_pos : 0 < N * x := mul_pos hN_pos hx_pos
      have hu_pos : 0 < u := div_pos hU_pos hNx_pos
      have hU_eq : U = N * x * u := by dsimp only [u]; field_simp [ne_of_gt hNx_pos]
      have hIneq1 : N * (u - 1) ^ 2 ≤ 4 * a * H_q * u := by
        have hNx2 : 0 < N * x ^ 2 := mul_pos hN_pos (sq_pos_of_pos hx_pos)
        rw [← mul_le_mul_iff_left₀ hNx2]
        calc (N * (u - 1) ^ 2) * (N * x ^ 2) = (U - N * x) ^ 2 := by rw [hU_eq]; ring
          _ ≤ 2 * H * x * U := hHodge1
          _ = (4 * a * H_q * u) * (N * x ^ 2) := by rw [hU_eq, hH_eq]; ring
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

      rw [show (4 * (1 + ε) / ε ^ 2) * a = 4 * (1 + ε) * a / ε ^ 2 by ring,
        le_div_iff₀ hε2_pos]
      exact case2_u_elimination_mode1 N a H_q c_m ε u ha_nn hHq_nn hHq_le1 hcm_le_a
        hcm_le_Hq hε_pos hε_le_one hIneq1 hIneq2
theorem core_mode1_case2_large_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hlarge : 0 < ringChar C ∧
      129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) <
        500 * inter S (differentDiv S) (poleDivZ S))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (mobileDiv S S_fin hne) (poleDivX S) ≤ (a : ℤ))
    (hDB : inter S (mobileDiv S S_fin hne) (poleDivZ S) = (b_0 : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 1000 * lam < 129 * ringChar C)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q)))
    (c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (129 * (ringChar C : ℚ))
    ((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  let p_q : ℚ := (ringChar C : ℚ)
  have hp_pos : (0 : ℚ) < p_q := Nat.cast_pos.mpr hlarge.1
  let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (129 * p_q)
  have hε_pos : (0 : ℚ) < ε := by
    dsimp only [ε]
    rw [sub_pos, div_lt_one (by positivity : (0 : ℚ) < 129 * p_q)]
    have hlt : ((1000 * lam : ℕ) : ℚ) < ((129 * ringChar C : ℕ) : ℚ) := Nat.cast_lt.mpr heps_pos
    push_cast at hlt; exact hlt
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]
    have hnn : (0 : ℚ) ≤ (1000 * (lam : ℚ)) / (129 * p_q) := by positivity
    linarith
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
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
  have hRA_nn_q : (0 : ℚ) ≤ (inter S (differentDiv S) (poleDivX S) : ℚ) := by exact_mod_cast hRA_nn
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S (differentDiv S) (poleDivX S) : ℚ) ≤ 2 * (a : ℚ) := by
    exact_mod_cast hmiss

  by_cases hI0 : I.card = 0
  · push_cast; rw [hI0, Nat.cast_zero, zero_add]
    have hcm_le_a : (c_missing : ℚ) ≤ (a : ℚ) := by linarith
    have h1_le : (1 : ℚ) ≤ 4 * (1 + ε) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε_pos)]; nlinarith
    calc (c_missing : ℚ) ≤ 1 * (a : ℚ) := by linarith
      _ ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := mul_le_mul_of_nonneg_right h1_le ha_nn
  have hN_pos : (0 : ℚ) < (I.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let D_S := mobileDiv S S_fin hne
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  let N : ℚ := (I.card : ℚ)
  let x : ℚ := (inter S R B : ℚ) / d
  let y : ℚ := (b_0 : ℚ) / d
  have hx_gt : 129 * p_q / 500 < x := by
    dsimp only [x]
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    have hlt : 129 * p_q * d < 500 * (inter S R B : ℚ) := by
      dsimp only [p_q, d, A, B, R]
      have hcast : ((129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) : ℤ) : ℚ) <
          ((500 * inter S (differentDiv S) (poleDivZ S) : ℤ) : ℚ) := Int.cast_lt.mpr hlarge.2
      push_cast at hcast; exact hcast
    linarith
  have hx_pos : (0 : ℚ) < x := lt_trans (by positivity) hx_gt
  have h2y_ge_x : x ≤ 2 * y := by
    dsimp only [x, y]
    rw [show 2 * ((b_0 : ℚ) / d) = (2 * (b_0 : ℚ)) / d by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
  have hy_gt : 129 * p_q / 1000 < y := by linarith
  have hy_pos : (0 : ℚ) < y := lt_trans (by positivity) hy_gt
  have hlam_lt : (lam : ℚ) ≤ (1 - ε) * y := by
    have hlam_eq : (lam : ℚ) = (1 - ε) * (129 * p_q / 1000) := by
      dsimp only [ε]; field_simp [ne_of_gt hp_pos]; ring
    rw [hlam_eq]
    have h1m_nn : 0 ≤ 1 - ε := by linarith
    nlinarith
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

  obtain ⟨B_0_nat, hB0_le_DS2, hsum_DS_le⟩ :=
    resolve_basepoints_mobile_system_scaled hnoX hnoZ S_fin hne h0 I z C_i hz_inj hG lam hpoly
  let B0 : ℚ := (B_0_nat : ℚ)
  have hB0_nn : (0 : ℚ) ≤ B0 := Nat.cast_nonneg B_0_nat
  have hB0_le_DS2_q : B0 ≤ (inter S D_S D_S : ℚ) := by
    dsimp only [B0, D_S]; exact_mod_cast hB0_le_DS2
  have hDA_q : (inter S D_S A : ℚ) ≤ (a : ℚ) := by exact_mod_cast hDA
  have hDS2_le_2ay : (inter S D_S D_S : ℚ) ≤ 2 * (a : ℚ) * y := by
    have h := P2CechHodge7000.inter_self_le_two_mul_AB_div S A B D_S hAA hBB hAB
    rw [hDB] at h
    dsimp only [y, d]
    have h2 : 2 * (inter S D_S A : ℚ) * ((b_0 : ℚ) / (inter S A B : ℚ)) ≤
        2 * (a : ℚ) * ((b_0 : ℚ) / (inter S A B : ℚ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg b_0) (le_of_lt hd_pos))
    have hcast : (inter S D_S D_S : ℚ) ≤ 2 * (inter S D_S A : ℚ) * ((b_0 : ℚ) / (inter S A B : ℚ)) := by
      push_cast at h ⊢; rw [← mul_div_assoc]; exact h
    exact le_trans hcast h2
  have hB0_le_2ay : B0 ≤ 2 * (a : ℚ) * y := le_trans hB0_le_DS2_q hDS2_le_2ay
  have hRR_nn : (0 : ℚ) ≤ (inter S R R : ℚ) := by
    have h := (horiz_different_self_inter_bounds hnef).1
    exact_mod_cast h

  have hHodge1 : (U - N * x) ^ 2 ≤ 2 * (inter S R A : ℚ) * x * U := by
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
    rwa [div_le_iff₀ hU_pos] at hdiv_le

  let S_DC : ℚ := ∑ i ∈ I, (inter S D_S (Finsupp.single (C_i i) 1) : ℚ)
  have hHodge2 : (N * y - S_DC) ^ 2 ≤ (2 * (a : ℚ) * y - B0) * U := by
    let w2 : ℚ := (S_DC - N * y) / U
    have hH := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB D_S I z C_i hz_inj hG (fun _ => w2)
    have hDB_q : (inter S D_S B : ℚ) / d = y := by rw [hDB]; rfl
    have hsum1 : ∑ i ∈ I, w2 * ((inter S D_S (Finsupp.single (C_i i) 1) : ℚ) - y) = w2 * (S_DC - N * y) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ I, w2 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) = w2 ^ 2 * U := by
      rw [← Finset.mul_sum]
    change (inter S D_S D_S : ℚ) - 2 * (inter S D_S A : ℚ) * ((inter S D_S B : ℚ) / d) +
        2 * ∑ i ∈ I, w2 * ((inter S D_S (Finsupp.single (C_i i) 1) : ℚ) - (inter S D_S B : ℚ) / d) -
        ∑ i ∈ I, w2 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 at hH
    rw [hDB_q, hsum1, hsum2] at hH
    have hcomb : 2 * (w2 * (S_DC - N * y)) - w2 ^ 2 * U = (N * y - S_DC) ^ 2 / U := by
      dsimp only [w2]; field_simp [hU_ne0]; ring
    have h2DA_le : 2 * (inter S D_S A : ℚ) * y ≤ 2 * (a : ℚ) * y :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hy_pos)
    have hdiv_le : (N * y - S_DC) ^ 2 / U ≤ 2 * (a : ℚ) * y - B0 := by linarith
    rwa [div_le_iff₀ hU_pos] at hdiv_le
  have hS_DC_le : S_DC ≤ N * (lam : ℚ) + B0 := by
    dsimp only [S_DC, N, B0, D_S]
    have hcast : ((∑ i ∈ I, inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1) : ℤ) : ℚ) ≤
        (((I.card : ℤ) * (lam : ℤ) + (B_0_nat : ℤ) : ℤ) : ℚ) := Int.cast_le.mpr hsum_DS_le
    push_cast at hcast; exact hcast
  push_cast
  exact case2_rational_elimination_mode1 N (a : ℚ) (inter S R A : ℚ) (c_missing : ℚ) x y ε U B0 S_DC (lam : ℚ)
    hN_pos ha_nn hRA_nn_q hcm_nn hmiss_q hx_pos hy_pos h2y_ge_x hε_pos hε_le_one hU_pos
    hB0_nn hB0_le_2ay hlam_lt hS_DC_le hHodge1 hHodge2
end Case2LargeDifferent
section UnifiedCoreMode1
theorem core_mode1_surface_bound {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hp_pos : 0 < ringChar C)
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (mobileDiv S S_fin hne) (poleDivX S) ≤ (a : ℤ))
    (hDB : inter S (mobileDiv S S_fin hne) (poleDivZ S) = (b_0 : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 1000 * lam < 129 * ringChar C)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q)))
    (c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (129 * (ringChar C : ℚ))
    ((I.card + c_missing : ℕ) : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  by_cases hsmall : 500 * inter S (differentDiv S) (poleDivZ S) ≤
      129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S)
  · have h1 := core_mode1_case1_small_different hnoX hnoZ htame hnef hAA hBB hAB hG_pos
      (Or.inr hsmall) I z C_i hz_inj hG a c_missing hmiss
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
  · push Not at hsmall
    have h2 := core_mode1_case2_large_different hnoX hnoZ hnef hAA hBB hAB hG_pos
      ⟨hp_pos, hsmall⟩ S_fin hne h0 a b_0 hDA hDB hG_le lam heps_pos I z C_i hz_inj hG
      hpoly c_missing hmiss
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)
end UnifiedCoreMode1
end
end CoreMode1Hodge7014
end
end UnitLegacyPart065
