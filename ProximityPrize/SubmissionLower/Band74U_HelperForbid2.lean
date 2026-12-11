import ProximityPrize.SubmissionLower.Band74U_HelperForbid

namespace Band74U

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Heavy & Deep Helper Shrinking + Aux1/Aux4 Shrinking (`Band2283_HelperForbid2`)

Proves:
- `IsHeavy G`: `(a=2 ∧ 15≤s) ∨ (a=3 ∧ 11≤s) ∨ (a=4 ∧ 10≤s) ∨ (a=5 ∧ 8≤s) ∨ (a=6 ∧ 7≤s) ∨ 7≤a`
- `IsDeep G`:  `(a=2 ∧ 25≤s) ∨ (a=3 ∧ 20≤s) ∨ (a=4 ∧ 16≤s) ∨ (a=5 ∧ 10≤s) ∨ (a=6 ∧ 9≤s) ∨ 7≤a`
- `shr_heavy (k : Fin 5)`: shrinks `H_k` to `hvyU k = ![4966, 5906, 7705, 14760, 33049] k`.
- `shr_deep (k : Fin 5)`:  shrinks `H_k` to `dpU k = ![4314, 5073, 6617, 12967, 28511] k`.
- `shr_aux1_hvy` (`bank133 7133 @ 3`), `shr_aux1_dp` (`bank133 6207 @ 3`), `shr_aux4_dp` (`bank258 32529 @ 70`).
-/

namespace Koala6974.Band74U.HelperForbid2
noncomputable section

open K1 (K I p)
open K1_14 (L FX Jet Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74U.Helper5
  (helperBank helperReserve helperU helperCutoff bankAt bankAt_ok
   auxBank1At aux1U aux1Reserve auxBank1
   aux1Cutoff auxBank1At_ok)
open Koala6974.Band74U.HelperForbid
open scoped Classical

def hvyU : Fin 5 → ℕ := ![5594, 6621, 8713, 15943, 36773]
def dpU : Fin 5 → ℕ := ![4774, 5656, 7448, 13653, 31503]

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

private theorem wt_of_phys {h : ℕ} (hi : h ≤ 2645) {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (irr : Irreducible G)
    (sl : G.natDegree = 1) (deg : ℕ) (hd : deg ≤ jetDegree G) :
    deg * 128426 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
  have hraw := HelperWeightCap.weight_lower phys irr.ne_zero (131071 - h) (by omega)
  have h1 : deg * 128426 ≤ (131071 - h) * jetDegree G := by
    have hstep : 128426 ≤ 131071 - h := by omega
    rw [Nat.mul_comm (131071 - h)]
    exact Nat.mul_le_mul hd hstep
  omega

private theorem tri_hvy_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 3, 2, 256851 + 128425, 16⟩) 2645 2291 [2292, 2298, 2316, 2371, 2540, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 4, 2, 385277 + 128425, 12⟩) 2645 2291 [2317, 2401, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 5, 2, 513703 + 128425, 11⟩) 2645 2291 [2367, 2612, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 6, 2, 642129 + 128425, 9⟩) 2645 2291 [2413, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 7, 2, 770555 + 128425, 8⟩) 2645 2291 [2471, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 8, 2, 898981 + 128425, 2⟩) 2645 2291 [2503, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645)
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
  have hu : hvyU k ≤ helperU k := by fin_cases k <;> decide
  have hJ : (bankAt k (hvyU k)).shape.J < 131071 - 2645 := by fin_cases k <;> decide
  have hU : (bankAt k (hvyU k)).shape.U < K1.p := by fin_cases k <;> decide
  have hres : 2 * helperReserve k ≤ (bankAt k (hvyU k)).shape.B := by fin_cases k <;> decide
  have hwg : Lower6960.HelperSource.WidthGuard (bankAt k (hvyU k)) 179691 2291 (helperReserve k) := by
    fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_core k (hvyU k) 2 256851 15 [2292, 2298, 2316, 2371, 2540, 2645] hu hJ hU hres hwg (tri_hvy_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (hvyU k) 3 385277 11 [2317, 2401, 2645] hu hJ hU hres hwg (tri_hvy_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (hvyU k) 4 513703 10 [2367, 2612, 2645] hu hJ hU hres hwg (tri_hvy_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (hvyU k) 5 642129 8 [2413, 2645] hu hJ hU hres hwg (tri_hvy_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (hvyU k) 6 770555 7 [2471, 2645] hu hJ hU hres hwg (tri_hvy_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (hvyU k) 7 898981 1 [2503, 2645] hu hJ hU hres hwg (tri_hvy_7 k) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

private theorem tri_dp_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 3, 2, 256851 + 128425, 26⟩) 2645 2291 [2292, 2298, 2316, 2372, 2544, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 4, 2, 385277 + 128425, 21⟩) 2645 2291 [2300, 2331, 2426, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 5, 2, 513703 + 128425, 17⟩) 2645 2291 [2320, 2414, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 6, 2, 642129 + 128425, 11⟩) 2645 2291 [2331, 2460, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 7, 2, 770555 + 128425, 10⟩) 2645 2291 [2381, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 8, 2, 898981 + 128425, 2⟩) 2645 2291 [2392, 2645] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645)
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
  have hu : dpU k ≤ helperU k := by fin_cases k <;> decide
  have hJ : (bankAt k (dpU k)).shape.J < 131071 - 2645 := by fin_cases k <;> decide
  have hU : (bankAt k (dpU k)).shape.U < K1.p := by fin_cases k <;> decide
  have hres : 2 * helperReserve k ≤ (bankAt k (dpU k)).shape.B := by fin_cases k <;> decide
  have hwg : Lower6960.HelperSource.WidthGuard (bankAt k (dpU k)) 179691 2291 (helperReserve k) := by
    fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_core k (dpU k) 2 256851 25 [2292, 2298, 2316, 2372, 2544, 2645] hu hJ hU hres hwg (tri_dp_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (dpU k) 3 385277 20 [2300, 2331, 2426, 2645] hu hJ hU hres hwg (tri_dp_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (dpU k) 4 513703 16 [2320, 2414, 2645] hu hJ hU hres hwg (tri_dp_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (dpU k) 5 642129 10 [2331, 2460, 2645] hu hJ hU hres hwg (tri_dp_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (dpU k) 6 770555 9 [2381, 2645] hu hJ hU hres hwg (tri_dp_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (dpU k) 7 898981 1 [2392, 2645] hu hJ hU hres hwg (tri_dp_7 k) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

/-! ### Standalone Auxiliary Bank Shrinking (`Aux1 = bank133 @ 3`, `Aux4 = bank258 @ 70`) -/

theorem shr_aux1_hvy {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (hvy : IsHeavy G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 7133).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 7133).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 7133).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 7133).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwg : Lower6960.HelperSource.WidthGuard (auxBank1At 7133) 179691 2291 aux1Reserve := by
    unfold Lower6960.HelperSource.WidthGuard; decide +kernel
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_core auxBank1 (auxBank1At 7133) aux1Reserve 2 256851 15 [2296, 2319, 2404, 2645] (auxBank1At_ok 7133) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7133) aux1Reserve 3 385277 11 [2323, 2448, 2645] (auxBank1At_ok 7133) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7133) aux1Reserve 4 513703 10 [2378, 2645] (auxBank1At_ok 7133) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7133) aux1Reserve 5 642129 8 [2430, 2645] (auxBank1At_ok 7133) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7133) aux1Reserve 6 770555 7 [2495, 2645] (auxBank1At_ok 7133) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 7133) aux1Reserve 7 898981 1 [2529, 2645] (auxBank1At_ok 7133) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

theorem shr_aux1_dp {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (dp : IsDeep G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 6207).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 6207).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 6207).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 6207).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwg : Lower6960.HelperSource.WidthGuard (auxBank1At 6207) 179691 2291 aux1Reserve := by
    unfold Lower6960.HelperSource.WidthGuard; decide +kernel
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_core auxBank1 (auxBank1At 6207) aux1Reserve 2 256851 25 [2296, 2319, 2405, 2645] (auxBank1At_ok 6207) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6207) aux1Reserve 3 385277 20 [2304, 2357, 2556, 2645] (auxBank1At_ok 6207) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6207) aux1Reserve 4 513703 16 [2326, 2462, 2645] (auxBank1At_ok 6207) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6207) aux1Reserve 5 642129 10 [2336, 2511, 2645] (auxBank1At_ok 6207) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6207) aux1Reserve 6 770555 9 [2392, 2645] (auxBank1At_ok 6207) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6207) aux1Reserve 7 898981 1 [2401, 2645] (auxBank1At_ok 6207) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)


end
end Koala6974.Band74U.HelperForbid2

end Band74U
