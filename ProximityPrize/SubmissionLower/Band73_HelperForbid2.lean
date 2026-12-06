import ProximityPrize.SubmissionLower.Band73_HelperForbid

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
- `shr_aux1_hvy` (`bank133 6508 @ 3`), `shr_aux1_dp` (`bank133 5653 @ 3`), `shr_aux4_dp` (`bank258 32529 @ 70`).
-/

namespace Koala6972.Band2283.HelperForbid2
noncomputable section

open K1 (K I p)
open K1_14 (L FX Jet Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6972.Band2283.Helper5
  (helperBank helperReserve helperU helperCutoff bankAt bankAt_ok
   auxBank1At aux1U aux1Reserve auxBank1
   aux1Cutoff auxBank1At_ok)
open Koala6972.Band2283.HelperForbid
open scoped Classical

def hvyU : Fin 5 → ℕ := ![5202, 6113, 8116, 14822, 34257]
def dpU : Fin 5 → ℕ := ![4434, 5225, 6942, 12692, 29343]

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

private theorem wt_of_phys {h : ℕ} (hi : h ≤ 2371) {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (irr : Irreducible G)
    (sl : G.natDegree = 1) (deg : ℕ) (hd : deg ≤ jetDegree G) :
    deg * 128700 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
  have hraw := HelperWeightCap.weight_lower phys irr.ne_zero (131071 - h) (by omega)
  have h1 : deg * 128700 ≤ (131071 - h) * jetDegree G := by
    have hstep : 128700 ≤ 131071 - h := by omega
    rw [Nat.mul_comm (131071 - h)]
    exact Nat.mul_le_mul hd hstep
  omega

private theorem tri_hvy_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 3, 2, 257399 + 128699, 16⟩) 2371 2292 [2292, 2295, 2304, 2331, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 4, 2, 386099 + 128699, 12⟩) 2371 2292 [2316, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 5, 2, 514799 + 128699, 11⟩) 2371 2292 [2365, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 6, 2, 643499 + 128699, 9⟩) 2371 2292 [2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 7, 2, 772199 + 128699, 8⟩) 2371 2292 [2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_hvy_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 8, 2, 900899 + 128699, 2⟩) 2371 2292 [2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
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
  have hJ : (bankAt k (hvyU k)).shape.J < 131071 - 2371 := by fin_cases k <;> decide
  have hU : (bankAt k (hvyU k)).shape.U < K1.p := by fin_cases k <;> decide
  have hres : 2 * helperReserve k ≤ (bankAt k (hvyU k)).shape.B := by fin_cases k <;> decide
  have hwg : Lower6960.HelperSource.WidthGuard (bankAt k (hvyU k)) 179701 2292 (helperReserve k) := by
    fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_core k (hvyU k) 2 257399 15 [2292, 2295, 2304, 2331, 2371] hu hJ hU hres hwg (tri_hvy_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (hvyU k) 3 386099 11 [2316, 2371] hu hJ hU hres hwg (tri_hvy_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (hvyU k) 4 514799 10 [2365, 2371] hu hJ hU hres hwg (tri_hvy_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (hvyU k) 5 643499 8 [2371] hu hJ hU hres hwg (tri_hvy_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (hvyU k) 6 772199 7 [2371] hu hJ hU hres hwg (tri_hvy_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (hvyU k) 7 900899 1 [2371] hu hJ hU hres hwg (tri_hvy_7 k) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

private theorem tri_dp_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 3, 2, 257399 + 128699, 26⟩) 2371 2292 [2292, 2295, 2304, 2331, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 4, 2, 386099 + 128699, 21⟩) 2371 2292 [2300, 2327, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 5, 2, 514799 + 128699, 17⟩) 2371 2292 [2320, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 6, 2, 643499 + 128699, 11⟩) 2371 2292 [2331, 2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 7, 2, 772199 + 128699, 10⟩) 2371 2292 [2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)
private theorem tri_dp_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 8, 2, 900899 + 128699, 2⟩) 2371 2292 [2371] := by fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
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
  have hJ : (bankAt k (dpU k)).shape.J < 131071 - 2371 := by fin_cases k <;> decide
  have hU : (bankAt k (dpU k)).shape.U < K1.p := by fin_cases k <;> decide
  have hres : 2 * helperReserve k ≤ (bankAt k (dpU k)).shape.B := by fin_cases k <;> decide
  have hwg : Lower6960.HelperSource.WidthGuard (bankAt k (dpU k)) 179701 2292 (helperReserve k) := by
    fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_core k (dpU k) 2 257399 25 [2292, 2295, 2304, 2331, 2371] hu hJ hU hres hwg (tri_dp_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (dpU k) 3 386099 20 [2300, 2327, 2371] hu hJ hU hres hwg (tri_dp_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (dpU k) 4 514799 16 [2320, 2371] hu hJ hU hres hwg (tri_dp_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (dpU k) 5 643499 10 [2331, 2371] hu hJ hU hres hwg (tri_dp_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (dpU k) 6 772199 9 [2371] hu hJ hU hres hwg (tri_dp_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (dpU k) 7 900899 1 [2371] hu hJ hU hres hwg (tri_dp_7 k) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

/-! ### Standalone Auxiliary Bank Shrinking (`Aux1 = bank133 @ 3`, `Aux4 = bank258 @ 70`) -/

theorem shr_aux1_hvy {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (hvy : IsHeavy G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 6508).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 6508).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 6508).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 6508).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwg : Lower6960.HelperSource.WidthGuard (auxBank1At 6508) 179701 2292 aux1Reserve := by
    unfold Lower6960.HelperSource.WidthGuard; decide +kernel
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_core auxBank1 (auxBank1At 6508) aux1Reserve 2 257399 15 [2292, 2295, 2306, 2347, 2371] (auxBank1At_ok 6508) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6508) aux1Reserve 3 386099 11 [2318, 2371] (auxBank1At_ok 6508) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6508) aux1Reserve 4 514799 10 [2371] (auxBank1At_ok 6508) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6508) aux1Reserve 5 643499 8 [2371] (auxBank1At_ok 6508) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6508) aux1Reserve 6 772199 7 [2371] (auxBank1At_ok 6508) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6508) aux1Reserve 7 900899 1 [2371] (auxBank1At_ok 6508) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

theorem shr_aux1_dp {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (dp : IsDeep G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 5653).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 5653).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 5653).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 5653).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwg : Lower6960.HelperSource.WidthGuard (auxBank1At 5653) 179701 2292 aux1Reserve := by
    unfold Lower6960.HelperSource.WidthGuard; decide +kernel
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_core auxBank1 (auxBank1At 5653) aux1Reserve 2 257399 25 [2292, 2295, 2306, 2347, 2371] (auxBank1At_ok 5653) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5653) aux1Reserve 3 386099 20 [2299, 2328, 2371] (auxBank1At_ok 5653) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5653) aux1Reserve 4 514799 16 [2320, 2371] (auxBank1At_ok 5653) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5653) aux1Reserve 5 643499 10 [2329, 2371] (auxBank1At_ok 5653) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5653) aux1Reserve 6 772199 9 [2371] (auxBank1At_ok 5653) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5653) aux1Reserve 7 900899 1 [2371] (auxBank1At_ok 5653) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)


end
end Koala6972.Band2283.HelperForbid2
