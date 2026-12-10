import ProximityPrize.SubmissionLower.Band74M_HelperForbid

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6974.Band74M.HelperForbid2
noncomputable section

open K1 (K I p)
open K1_14 (L FX Jet Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74M.Helper5
  (helperBank helperReserve helperU helperCutoff bankAt bankAt_ok
   auxBank1At aux1U aux1Reserve auxBank1
   aux1Cutoff auxBank1At_ok)
open Koala6974.Band74M.HelperForbid
open scoped Classical

def hvyU : Fin 5 → ℕ := ![5783, 6880, 9171, 16705, 49238]
def dpU : Fin 5 → ℕ := ![4943, 5885, 7833, 14302, 42224]

def IsHeavy (G : Jet) : Prop :=
  (jetDegree G = 2 ∧ 15 ≤ seedDegree G) ∨
  (jetDegree G = 3 ∧ 11 ≤ seedDegree G) ∨
  (jetDegree G = 4 ∧ 10 ≤ seedDegree G) ∨
  (jetDegree G = 5 ∧ 8 ≤ seedDegree G) ∨
  (jetDegree G = 6 ∧ 7 ≤ seedDegree G) ∨
  7 ≤ jetDegree G

def IsDeep (G : Jet) : Prop :=
  (jetDegree G = 2 ∧ 25 ≤ seedDegree G) ∨
  (jetDegree G = 3 ∧ 20 ≤ seedDegree G) ∨
  (jetDegree G = 4 ∧ 16 ≤ seedDegree G) ∨
  (jetDegree G = 5 ∧ 10 ≤ seedDegree G) ∨
  (jetDegree G = 6 ∧ 9 ≤ seedDegree G) ∨
  7 ≤ jetDegree G

theorem IsDeep.isHeavy {G : Jet} (h : IsDeep G) : IsHeavy G := by
  rcases h with ⟨a, s⟩ | ⟨a, s⟩ | ⟨a, s⟩ | ⟨a, s⟩ | ⟨a, s⟩ | a
  · exact Or.inl ⟨a, by omega⟩
  · exact Or.inr (Or.inl ⟨a, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr a))))

private theorem sd_pos_of_uses {G : Jet} (u : UsesSeed G) : 1 ≤ seedDegree G := by
  by_contra h0
  obtain ⟨j, i, hpos⟩ := u
  have hle := (K1_14_2_2_2_1.seedDegree_le G 0).mp (by omega) j i
  omega

private theorem wt_of_phys {h : ℕ} (hi : h ≤ 2290) {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (irr : Irreducible G)
    (sl : G.natDegree = 1) (deg : ℕ) (hd : deg ≤ jetDegree G) :
    deg * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
  have hraw := HelperWeightCap.weight_lower phys irr.ne_zero (131071 - h) (by omega)
  have h1 : deg * 128781 ≤ (131071 - h) * jetDegree G := by
    have hstep : 128781 ≤ 131071 - h := by omega
    rw [Nat.mul_comm (131071 - h)]
    exact Nat.mul_le_mul hd hstep
  omega

private def hvyCov_2 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2277, 2280, 2290]
  | 1 => [2277, 2280, 2290]
  | 2 => [2277, 2280, 2290]
  | 3 => [2277, 2280, 2290]
  | 4 => [2277, 2280, 2289, 2290]
  | _ => [2290]
private def hvyCov_3 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def hvyCov_4 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def hvyCov_5 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def hvyCov_6 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def hvyCov_7 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private theorem tri_hvy_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 3, 2, 257561 + 128780, 16⟩) 2290 2277 (hvyCov_2 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 4, 2, 386342 + 128780, 12⟩) 2290 2277 (hvyCov_3 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 5, 2, 515123 + 128780, 11⟩) 2290 2277 (hvyCov_4 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 6, 2, 643904 + 128780, 9⟩) 2290 2277 (hvyCov_5 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 7, 2, 772685 + 128780, 8⟩) 2290 2277 (hvyCov_6 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 8, 2, 901466 + 128780, 2⟩) 2290 2277 (hvyCov_7 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (sl1 : G.natDegree = 1) (hvy : IsHeavy G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | h7
  · exact shrink_core k (hvyU k) 2 257561 15 (hvyCov_2 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_hvy_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (hvyU k) 3 386342 11 (hvyCov_3 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_hvy_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (hvyU k) 4 515123 10 (hvyCov_4 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_hvy_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (hvyU k) 5 643904 8 (hvyCov_5 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_hvy_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (hvyU k) 6 772685 7 (hvyCov_6 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_hvy_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (hvyU k) 7 901466 1 (hvyCov_7 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_hvy_7 k) lo hi Crt word phys com h7 (wt_of_phys hi phys com.1 sl1 7 h7) (sd_pos_of_uses com.2.2.1)

private def dpCov_2 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2277, 2281, 2290]
  | 1 => [2277, 2280, 2290]
  | 2 => [2277, 2280, 2290]
  | 3 => [2277, 2280, 2290]
  | 4 => [2277, 2280, 2289, 2290]
  | _ => [2290]
private def dpCov_3 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2286, 2290]
  | 1 => [2287, 2290]
  | 2 => [2287, 2290]
  | 3 => [2285, 2290]
  | 4 => [2284, 2290]
  | _ => [2290]
private def dpCov_4 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def dpCov_5 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def dpCov_6 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private def dpCov_7 (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2290]
  | 1 => [2290]
  | 2 => [2290]
  | 3 => [2290]
  | 4 => [2290]
  | _ => [2290]
private theorem tri_dp_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 3, 2, 257561 + 128780, 26⟩) 2290 2277 (dpCov_2 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 4, 2, 386342 + 128780, 21⟩) 2290 2277 (dpCov_3 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 5, 2, 515123 + 128780, 17⟩) 2290 2277 (dpCov_4 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 6, 2, 643904 + 128780, 11⟩) 2290 2277 (dpCov_5 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 7, 2, 772685 + 128780, 10⟩) 2290 2277 (dpCov_6 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 8, 2, 901466 + 128780, 2⟩) 2290 2277 (dpCov_7 k) := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (sl1 : G.natDegree = 1) (dp : IsDeep G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | h7
  · exact shrink_core k (dpU k) 2 257561 25 (dpCov_2 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_dp_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (dpU k) 3 386342 20 (dpCov_3 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_dp_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (dpU k) 4 515123 16 (dpCov_4 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_dp_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (dpU k) 5 643904 10 (dpCov_5 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_dp_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (dpU k) 6 772685 9 (dpCov_6 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_dp_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (dpU k) 7 901466 1 (dpCov_7 k)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
      (tri_dp_7 k) lo hi Crt word phys com h7 (wt_of_phys hi phys com.1 sl1 7 h7) (sd_pos_of_uses com.2.2.1)

theorem shr_aux1_hvy {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (hvy : IsHeavy G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 7528).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 7528).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 7528).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 7528).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount auxBank1.shape 179691 h aux1Reserve - 1 = aux1Cutoff h := rfl
  rw [← hcut]
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | h7
  · exact shrink_bank_core auxBank1 (auxBank1At 7528) aux1Reserve 2 257561 15 [2277, 2280, 2290]
      (auxBank1At_ok 7528) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7528) aux1Reserve 3 386342 11 [2290]
      (auxBank1At_ok 7528) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7528) aux1Reserve 4 515123 10 [2290]
      (auxBank1At_ok 7528) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7528) aux1Reserve 5 643904 8 [2290]
      (auxBank1At_ok 7528) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7528) aux1Reserve 6 772685 7 [2290]
      (auxBank1At_ok 7528) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7528) aux1Reserve 7 901466 1 [2290]
      (auxBank1At_ok 7528) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      h7 (wt_of_phys hi phys com.1 sl1 7 h7) (sd_pos_of_uses com.2.2.1)

theorem shr_aux1_dp {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (dp : IsDeep G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 6543).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 6543).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 6543).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 6543).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount auxBank1.shape 179691 h aux1Reserve - 1 = aux1Cutoff h := rfl
  rw [← hcut]
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | h7
  · exact shrink_bank_core auxBank1 (auxBank1At 6543) aux1Reserve 2 257561 25 [2277, 2280, 2290]
      (auxBank1At_ok 6543) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6543) aux1Reserve 3 386342 20 [2287, 2290]
      (auxBank1At_ok 6543) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6543) aux1Reserve 4 515123 16 [2290]
      (auxBank1At_ok 6543) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6543) aux1Reserve 5 643904 10 [2290]
      (auxBank1At_ok 6543) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6543) aux1Reserve 6 772685 9 [2290]
      (auxBank1At_ok 6543) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6543) aux1Reserve 7 901466 1 [2290]
      (auxBank1At_ok 6543) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
      (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys (by simpa only [hcut] using com)
      h7 (wt_of_phys hi phys com.1 sl1 7 h7) (sd_pos_of_uses com.2.2.1)

end
end Koala6974.Band74M.HelperForbid2

end Band74M
