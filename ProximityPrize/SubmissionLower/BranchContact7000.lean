import Mathlib.RingTheory.Polynomial.Basic
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.TameJung7000
import ProximityPrize.SubmissionLower.BranchContactCore7000
import ProximityPrize.SubmissionLower.BranchContactHoriz7000
import ProximityPrize.SubmissionLower.InsepFiber7000
import ProximityPrize.SubmissionLower.BranchContactChain7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Unified Horizontal Branch-Contact Bound (`BranchContact7000`)

Completes the horizontal branch-contact inequality
`∑ i ∈ I, D_j · C_i ≤ D_j · (R + D)` for every horizontal component
`D_j ∈ (horizDifferent S).support` of the branch different `R = differentDiv S`,
covering BOTH the separable case (`L / C(zbar)` separable, via
`BranchContactHoriz7000.separable_horizontal_contact`) AND the inseparable case
(`char C = p > 0`, `L / C(zbar)` inseparable, via `InsepFiber7000.inseparable_implies_X_separable`
and `BranchContactChain7000.exists_blowup_chain_along_ratLiftGraph`).

## Main Results
1. `noBasePt_of_dominates` and `exists_primeDiv_eq_of_closedPt_le_dvr`:
   basic birational dominance transport for base-point-free functions and non-contracted DVRs.
2. `DominatesClosedPt`, `closedPt_eq_of_dominated_by_place`, and `place_of_smooth_pt_dominating`:
   places of `L = ResidueField D_j.1` centered at smooth points of strict transforms of `D_j`
   recover unique centers on `S` and match `localInterLength` with `Place.ord`.
3. `insep_case2b_other_branch`: in the inseparable case when `D_end ∩ E_end` meets the
   `(x_prev, u_prev / x_prev)` chart at `w_0 ≠ 0`, `poly_exists_deriv_root_not_root` produces
   `w_1` with `φ(w_1) ≠ 0` and `φ'(w_1) = 0`, yielding another branch `W_S ∈ (horizDifferent S).support.erase D_j`
   with `localInter S P D_j (C_i i) ≤ localInter S P W_S D_j`.
4. `insep_case2a_tang_place`: when `D_end ∩ E_end` meets only the swapped origin `Q_∞`,
   `2 ≤ localInterLength P_prev.1 x_prev (localEq S_prev P_prev D_prev)` yields a place `v_P`
   centered at `P` with `1 ≤ diffDiv C (LxOf hXbar_nc) v_P`.
5. `inseparable_horizontal_contact` and `horizontal_contact_bound`:
   unified horizontal contact bound `∑ i ∈ I, D_j · C_i ≤ D_j · (R + D)` for all
   non-exceptional unramified rational lift families.
-/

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
/-- `NoBasePt` is inherited by any dominating smooth projective surface. -/
lemma noBasePt_of_dominates {S' S : SmoothProjSurface C K}
    (hdom : Dominates S'.toProjModel S.toProjModel) {f : K} (hno : NoBasePt S f) :
    NoBasePt S' f := fun Q => by
  rcases hno (mapClosedPt hdom Q) with hf | hfinv
  · exact Or.inl (mapClosedPt_le hdom Q hf)
  · exact Or.inr (mapClosedPt_le hdom Q hfinv)

/-- If a DVR subalgebra `W_O ⊆ K` (`IsFractionRing W_O K`) contains `P.1` for a closed point
`P` of `S` and there is `x ∈ maximalIdeal P.1` which is NOT in `maximalIdeal W_O`, then `W_O`
is the local ring of a `PrimeDiv` of `S` (it cannot be contracted to a closed point of `S`). -/
lemma exists_primeDiv_eq_of_closedPt_le_dvr (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (W_O : Subalgebra C K)
    [IsDiscreteValuationRing W_O] [IsFractionRing W_O K]
    (hPW : P.1 ≤ W_O)
    {x_out : P.1} (hx_mP : x_out ∈ maximalIdeal P.1)
    (hx_not_mW : (⟨x_out.1, hPW x_out.2⟩ : W_O) ∉ maximalIdeal W_O) :
    ∃ W_S : S.toProjModel.PrimeDiv, W_S.1 = W_O := by
  rcases S.toProjModel.exists_unique_center_of_dvr W_O with ⟨P_W, hdom_PW⟩ | ⟨D, hdom_D⟩
  · -- Impossible: `P.1 ≤ W_O` and `IsDominatedBy P_W.1 W_O` force `P_W = P`, contradicting `hx_not_mW`!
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
        -- `a ∉ comap(m_P)` means `a` is a unit in `P.1 ≤ W_O`, contradicting `a ∈ m_{P_W} ≤ m_{W_O}`!
        have ha_P_unit : IsUnit (⟨a.1, hA1_le_P a.2⟩ : P.1) := by
          by_contra hnu; exact ha_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        have ha_W_unit : IsUnit (⟨a.1, hPW (hA1_le_P a.2)⟩ : W_O) :=
          ha_P_unit.map (Subalgebra.inclusion hPW).toRingHom
        exact (IsLocalRing.mem_maximalIdeal _).mp (hdom_PW.2 ⟨a.1, hA1_le_PW a.2⟩ ha) ha_W_unit
      apply Subtype.ext
      rw [hP₁_loc, hP₂_loc]; congr 1
    exact hx_not_mW (hdom_PW.2 ⟨x_out.1, hP_eq ▸ x_out.2⟩ (by cases hP_eq; exact hx_mP))
  · -- Both `D.1` and `W_O` are DVRs of `K` with `IsDominatedBy D.1 W_O`, hence `D.1 = W_O`!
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

/-- A place `v` of `L = IsLocalRing.ResidueField D_j.1` dominates a closed point `P` on `D_j`
when `val_v(res_{D_j} a) ≤ 1` for all `a ∈ P.1` and `< 1` for all `a ∈ maximalIdeal P.1`. -/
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

/-- Separatedness of `S` for places of `L = ResidueField D_j.1`: a place `v` of `L` can
dominate at most ONE closed point `P` on `D_j`. -/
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
    -- `a ∈ m₁'` means `P₁.ev a = 0`, so `val_v(res a) < 1`; since `a - P₂.ev a ∈ m_{P₂}`,
    -- `val_v(res a - P₂.ev a) < 1`, hence `val_v(P₂.ev a) < 1`, hence `P₂.ev a = 0`, so `a ∈ m₂'`!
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

/-- Given a smooth point `P₁ ∈ D₁ = strictTransform S₁ S hdom D_j` on a dominating surface `S₁`
(`NoBasePt S₁ zk`), produces the unique place `v` of `L = IsLocalRing.ResidueField D_j.1` centered at `P₁`:
it dominates `mapClosedPt hdom P₁` on `S` AND satisfies
`Place.ord C L v (res_{D_j} a) = localInterLength P₁.1 a (localEq S₁ P₁ D₁)` for all nonzero
`a ∈ P₁.1` with `S₁.ordVal D₁ a = 0`. -/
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
  -- Resolve `D₁` smoothly via `exists_smooth_res_preserving_localInter`:
  obtain ⟨S_sm, hdom_sm, hsm, _, _, _, hover⟩ := exists_smooth_res_preserving_localInter S₁ D₁ hnoZ₁
  let D_sm := strictTransform S_sm S₁ hdom_sm D₁
  have hDsm_val : D_sm.1 = D_j.1 := (strictTransform_val S_sm S₁ hdom_sm D₁).trans hD₁_val
  -- Transport `smooth_place_bijection` along `D_sm.1 = D_j.1`:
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
  -- Pick regular parameter `t` complementary to `localEq S₁ P₁ D₁`; since `localInterLength = 1`, `overP` is a singleton!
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
/-- Helper: on a blowup chart `B = blowupChartSubalg P x u` with `Q : (blowupPoint S P).ClosedPt`
such that `P.1 ≤ Q.1`, `u / x ∈ Q.1`, and `maximalIdeal Q.1 = Ideal.span {x, u / x - c}`,
we have `B ≤ Q.1` and `Q.ev b = (blowupChartQuotHom S P hmax b).eval c` for every `b : B`. -/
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
/-- Helper: `localInter` is invariant under replacing the surface/point/prime divisors by ones
with identical local subalgebras inside `K`. -/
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

/-- **Inseparable Subcase 2b (Other Branch of `horizDifferent S`)**:
Suppose `m_prev = 1` and the unique point `Q_0 ∈ D_end ∩ E_end` lies in the `(x_prev, u_prev / x_prev - w_0)`
chart. Then `w_0 ≠ 0`, `φ(w_0) = 0`, and `poly_exists_deriv_root_not_root` gives `w_1 ∈ C` with
`φ(w_1) ≠ 0` and `φ'(w_1) = 0`, producing a prime divisor `W_S ∈ (horizDifferent S).support.erase D_j`
with `localInter S P D_j C_i ≤ localInter S P W_S D_j`! -/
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
  -- Step 1: `w₀ ≠ 0` (otherwise `data.P_end.1 ≤ Q₀.1`, forcing `Q₀ = data.P_end`, contradicting `data.hP_end_not_D`).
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
  -- Step 2: Prove `φ.eval w₀ = 0` via `place_of_smooth_pt_dominating` at `Q₀ ∈ D_end`!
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
    -- Show `ΦQ₀ ∈ maximalIdeal Q₀.1` because `p ∣ ord_{v₀}(zbar - z_i) = n_r + ord_{v₀}(ΦQ₀)` and `1 ≤ n_r < p`!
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
    -- Compute `res(zk - z_i) = (y_z - c₀)^p` where `c₀^p = z_i`:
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
  -- Step 3: Apply `poly_exists_deriv_root_not_root` to find `w₁ : C` with `φ(w₁) ≠ 0` and `φ'(w₁) = 0`!
  obtain ⟨w₁, hφ_w₁_ne0, hφ'_w₁_eq0⟩ :=
    poly_exists_deriv_root_not_root hp data.hφ_ne0 (data.hφ_deg.trans_lt hn_r_lt_p) hw₀_ne0 data.hφ_zero hφ_w₀
  -- Step 4: Construct `Q₁ = (x = 0, w = w₁) ∈ E_end` via `blowupChart_closedPt_exists`!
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
  -- Step 5: At `Q₁`, `Φ_r` is a unit, `Ψ := x0^r * (derZ u0)⁻¹ / x0^n_r ∈ maximalIdeal Q₁.1`, and `ord_{E_end}(Ψ) = 0`!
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
  -- Show `φ.derivative ≠ 0` (since `2 ≤ φ.natDegree < p`), hence `S_end.ordVal E_end ΨQ₁.1 = 0`!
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
  -- Step 6: Factor `ΨQ₁` in `Q₁.1` via `eq_unit_mul_prod_localEq` to get `W ≠ E_end` through `Q₁` with `1 ≤ ord_W ΨQ₁`!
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
  -- Show `S_end.ordVal W x0.1 = 0` (since `xQ₁` generates `m_{E_end} ∩ Q₁.1` and `W ≠ E_end`)!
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
  -- Step 7: Pull `W` down to `W_S : S.PrimeDiv` and `W0 : S0.PrimeDiv` via `exists_primeDiv_eq_of_closedPt_le_dvr`!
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
  -- Verify `W_S ≠ D_j` (since `Q₁ ≠ Q₀` because `Φ_r` is a unit at `Q₁` and in `m_{Q₀}`, so `¬ Q₁.onDiv D_end`)!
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
  -- Verify `W_S ∈ (horizDifferent S).support`: `1 ≤ differentDiv S W_S` and `0 < B · W_S`!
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
    · -- `zk = (zk - z_i) + z_i ∈ P0.1 ≤ W_S.1`, so `ordVal W_S zk ≥ 0`!
      have hzk_in : zk C K ∈ W_S.1 := by
        have h1 : zk C K = (zk C K - algebraMap C K z_i) + algebraMap C K z_i := by ring
        rw [h1]; exact W_S.1.add_mem (hWS_val.symm ▸ hP0_le_W (hzk_eq ▸ P0.1.mul_mem u0.2 g0.2)) (W_S.1.algebraMap_mem z_i)
      have hzk_nn : 0 ≤ S.ordVal W_S (zk C K) := (dvrOrd_nonneg_iff W_S.1 zk_ne_zero).mpr hzk_in
      omega
    · by_cases hcz : c = z_i
      · subst hcz; omega
      · -- `zk - c = (zk - z_i) + (z_i - c)` is a unit in `P0.1 ≤ W_S.1`!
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
  -- Step 8: Apply `data.hW_inter_ge W0`!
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

/-- **Inseparable Subcase 2a (Swapped Origin `Q_∞`, Tangency to `x = 0`)**:
When `m_prev = 1` and the unique point `Q_0 ∈ D_end ∩ E_end` lies at the swapped origin
`maximalIdeal Q_0.1 = Ideal.span {u_prev, x_prev / u_prev}`, we have
`2 ≤ localInterLength P_prev.1 x_prev (localEq S_prev P_prev D_prev)` AND a place `v_P`
of `L = LxOf hXbar_nc` dominating `P` on `S` with `1 ≤ diffDiv C L v_P`! -/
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
  -- Step 1: Prove `2 ≤ localInterLength P_prev.1 x_prev (localEq S_prev P_prev D_prev)` via `sum_localInterLength_blowupPoint`!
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
  -- Step 2: Apply `place_of_smooth_pt_dominating` at `P_prev ∈ D_prev` on `S_prev`!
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

/-- **Single-Point Step for the Inseparable Case**:
Processes one point `P ∈ D_j ∩ C_i` (`P0.1 = P.1` on `S0` dominating `S`), returning an updated
dominating surface `S1` (isomorphic to `S0` off `P0`), an optional new place `v_opt` centered at `P`,
and the per-point bound combining `adjunction` drop, `diffDiv`, and `W_S ∈ (horizDifferent S).support.erase D_j`! -/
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
  -- Pull regular parameters `(x, u)` and `g` from `S` at `P` to `S0` at `P0` (`P0.1 = P.1`)!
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
  -- Run the blowup chain along `C0` starting at `P0`:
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
  -- Check `data.n_r < p` from `hnonexc`!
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
  -- Split on `m_prev := multAt P_prev.1 (localEq S_prev P_prev D_prev)`:
  let m_prev := multAt P_prev.1 (localEq S_prev P_prev D_prev)
  have hm_pos : 1 ≤ m_prev :=
    (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_prev P_prev D_prev)).mpr
      (IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S_prev P_prev D_prev data.hP_prev_D ▸
          (primeDiv_comap_height_one S_prev P_prev D_prev data.hP_prev_D).1).ne_top
        (Ideal.subset_span rfl))
  by_cases hm2 : 2 ≤ m_prev
  · -- **Case 1 (`m_prev ≥ 2`)**: `S1 = S_end`, entire contact absorbed by adjunction drop!
    have hdrop := data.hdrop_ge_all_of_m2 hm2
    have hsum_nn : (0 : ℤ) ≤ ∑ W ∈ (horizDifferent S).support.erase D_j, (localInter S P W D_j : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine ⟨S_end, hdom_end0, data.hiso_off_P0, ?_, Or.inl ?_⟩
    · rw [← hDend_tr0]; dsimp only [D0, D_prev, D_end, S_end, S_prev, P_prev, hdom_step] at hdrop ⊢; omega
    · rw [← hDend_tr0]; dsimp only [D0, D_prev, D_end, S_end, S_prev, P_prev, hdom_step] at hdrop hloc_P_eq ⊢; omega
  · -- **Case 2 (`m_prev = 1`)**: find the unique `Q₀ ∈ E_end ∩ D_end` (`localInter S_end Q₀ E_end D_end = 1`)!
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
    -- Classify `Q₀` on the two blowup charts via `blowupPoint_closedPt_over_params`!
    have hQ₀_map : mapClosedPt hdom_step Q₀ = P_prev := mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q₀ hQ₀_E
    rcases blowupPoint_closedPt_over_params S_prev P_prev data.hmax_prev Q₀ hQ₀_map with
      ⟨w₀, hPQ₀, htQ₀, hmaxQ₀⟩ | ⟨c, hPQ₀, htQ₀, hmaxQ₀⟩
    · -- **Subcase 2b**: keep `S1 = S0` (`Dominates.refl`), and get `W_S ∈ (horizDifferent S).support.erase D_j`!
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
    · -- Swapped chart `(u_prev, x_prev / u_prev - c)`: if `c ≠ 0` reduce to Subcase 2b; if `c = 0` use Subcase 2a!
      by_cases hc0 : c = 0
      · -- **Subcase 2a**: `c = 0`, `S1 = S_end`, tangency + place `v`!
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
      · -- `c ≠ 0`: convert `(u_prev, x_prev / u_prev - c)` to `(x_prev, u_prev / x_prev - c⁻¹)` and apply Subcase 2b!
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

/-- **Inseparable Horizontal Contact Theorem (`char C = p > 0`, `L / C(zbar)` inseparable,
`L / C(Xbar)` separable)**:
For every non-exceptional family of distinct unramified rational lifts (`D · C_i + R · C_i < p`),
`∑ i ∈ I, D_j · C_i ≤ D_j · (R + D)`! -/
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
  -- Disjointness of `C_i i ∩ D_j` across distinct `i ∈ I`:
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
  -- For each `P ∈ S_pts`, let `idx P` be the unique `i ∈ I` with `P.onDiv (C_i i)`:
  let idx : S.toProjModel.ClosedPt → Option ι := fun P =>
    if h : P ∈ S_pts then some (hS_pts_spec P h).choose else none
  let localCost : S.toProjModel.ClosedPt → ℤ := fun P =>
    if h : P ∈ S_pts then (localInter S P D_j (C_i (hS_pts_spec P h).choose) : ℤ) else 0
  -- Inductive pass over `T ⊆ S_pts`:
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
  -- Evaluate at `T = S_pts`!
  obtain ⟨S_fin, hdom_fin, V_fin, _, _, hbound_fin⟩ := hind S_pts (Finset.Subset.refl _)
  -- Rewrite LHS = `∑ i ∈ I, D_j · C_i`:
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
  -- Term 1: `adj(S_fin, D_fin) ≥ 2 g(L) - 2` via `adjunctionDefect_nonneg S_fin D_fin`:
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
  -- Term 2: `∑ v ∈ V_fin, diffDiv C L v ≤ deg(diffDiv C L) = 2 g(L) - 2 + 2 (A · D_j)`!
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
  -- Term 3: `∑ P ∈ S_pts, ∑ W ∈ D.support.erase D_j, localInter S P W D_j ≤ (D - D_j) · D_j`!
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
  -- Combine Terms 1 + 2 + 3 + `2 * (B · D_j) ≥ 0`!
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

/-- **Unified Horizontal Branch-Contact Theorem (Proposition A.6 / Theorem 22.J Core)**:
Under tame degree (`ringChar C = 0 ∨ d < ringChar C`), for ANY horizontal component
`D_j ∈ (horizDifferent S).support` of the branch different `R` and ANY finite family of distinct
unramified rational lifts `(z i, C_i i)` (`i ∈ I`) that are non-exceptional
(`ringChar C = 0 ∨ D · C_i + R · C_i < ringChar C`), we have
`∑ i ∈ I, D_j · C_i ≤ D_j · (R + D)`! -/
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
  -- Step 1: Since `D_j ∈ (horizDifferent S).support`, `0 < B · D_j`, so `D_j` is horizontal over `z`!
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
  -- Step 2: Obtain a separating transcendence basis `ψ : RatFunc C →ₐ[C] L` of `L / C`!
  obtain ⟨ψ, hfin_ψ, hsep_ψ⟩ := SmoothAdjunction7000.exists_separating_curve_basis S D_j
  let : Algebra (RatFunc C) L := ψ.toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have : FiniteDimensional (RatFunc C) L := hfin_ψ
  have : Algebra.IsSeparable (RatFunc C) L := hsep_ψ
  -- Step 3: Dispatch on `extDerivation (derRatFuncX C) zbar ≠ 0` vs `= 0`!
  by_cases hDz : extDerivation (L := L) (derRatFuncX C) zbar = 0
  · -- **Inseparable case**: `inseparable_implies_X_separable` proves `L / C(Xbar)` is separable!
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
  · -- **Separable case**: `L / C(zbar)` is finite separable -> `separable_horizontal_contact`!
    obtain ⟨hfin_z, hsep_z⟩ := curve_finite_and_separable_of_der_ne_zero hzbar_nc hDz
    exact separable_horizontal_contact hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hzbar_nc hfin_z hsep_z
      I z C_i hz_inj hG hunr

end UnifiedBound

end
end BranchContact7000
