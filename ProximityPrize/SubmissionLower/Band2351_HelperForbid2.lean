import ProximityPrize.SubmissionLower.Band2351_HelperForbid

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Heavy & Deep Helper Shrinking + `auxBank1` (`bank133 8579 @ r=3`) (`Band2351_HelperForbid2`)

Proves:
- `IsHeavy G`: `(a=2 ∧ 15≤s) ∨ (a=3 ∧ 11≤s) ∨ (a=4 ∧ 10≤s) ∨ (a=5 ∧ 8≤s) ∨ (a=6 ∧ 7≤s) ∨ 7≤a`
- `IsDeep G`:  `(a=2 ∧ 25≤s) ∨ (a=3 ∧ 20≤s) ∨ (a=4 ∧ 14≤s) ∨ (a=5 ∧ 10≤s) ∨ (a=6 ∧ 9≤s) ∨ 7≤a`
- `shr_heavy (k : Fin 5)`: shrinks `H_k` to `hvyU k = ![4801, 5812, 7682, 14402, 33643] k`.
- `shr_deep (k : Fin 5)`:  shrinks `H_k` to `dpU k = ![4138, 4995, 6606, 12376, 29071] k`.
- Standalone `auxBank1 = bank133 8579 @ r=3` (`aux1_nonzero`, `aux1_not_two`, `aux1_cutoff_fit`,
  `shr_aux1_hvy` to `6501`, `shr_aux1_dp` to `5603`).
-/

namespace Koala6976.Band2351.HelperForbid2
noncomputable section

open K1 (K I p)
open K1_14 (L FX Jet Shape)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966 B2351
open Lower6960.HelperSource (crt_supply nonzero_of_supply cutoffCount WidthGuard width_at_height surplus surplus_positive gain)
open Research6969.TransitionArithmetic (value value_eq)
open PhysicalWindow
open Koala6976.Band2351.Helper5 (helperBank helperReserve helperU helperCutoff bankAt bankAt_ok)
open Koala6976.Band2351.HelperForbid
open scoped Classical

def hvyU : Fin 5 → ℕ := ![4888, 5918, 7804, 14601, 34056]
def dpU  : Fin 5 → ℕ := ![4210, 5084, 6708, 12543, 29420]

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
  (jetDegree G = 4 ∧ 14 ≤ seedDegree G) ∨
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

private theorem wt_of_phys {h : ℕ} (hi : h ≤ 2428) {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (irr : Irreducible G)
    (sl : G.natDegree = 1) (deg : ℕ) (hd : deg ≤ jetDegree G) :
    deg * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
  have hraw := HelperWeightCap.weight_lower phys irr.ne_zero (131071 - h) (by omega)
  have h1 : deg * 128643 ≤ (131071 - h) * jetDegree G := by
    have hstep : 128643 ≤ 131071 - h := by omega
    rw [Nat.mul_comm (131071 - h)]
    exact Nat.mul_le_mul hd hstep
  omega

private theorem tri_hvy_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 3, 2, 257285 + 128642, 16⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_hvy_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 4, 2, 385928 + 128642, 12⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_hvy_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 5, 2, 514571 + 128642, 11⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_hvy_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 6, 2, 643214 + 128642, 9⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_hvy_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 7, 2, 771857 + 128642, 8⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_hvy_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (hvyU k), helperReserve k, 8, 2, 900500 + 128642, 2⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)

theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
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
  have hJ : (bankAt k (hvyU k)).shape.J < 131071 - 2428 := by fin_cases k <;> decide
  have hU : (bankAt k (hvyU k)).shape.U < K1.p := by fin_cases k <;> decide
  have hres : 2 * helperReserve k ≤ (bankAt k (hvyU k)).shape.B := by fin_cases k <;> decide
  have hwg : WidthGuard (bankAt k (hvyU k)) 179662 2371 (helperReserve k) := by
    fin_cases k <;> (unfold WidthGuard; decide +kernel)
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_core k (hvyU k) 2 257285 15 [2382, 2402, 2428] hu hJ hU hres hwg (tri_hvy_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (hvyU k) 3 385928 11 [2382, 2402, 2428] hu hJ hU hres hwg (tri_hvy_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (hvyU k) 4 514571 10 [2382, 2402, 2428] hu hJ hU hres hwg (tri_hvy_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (hvyU k) 5 643214 8 [2382, 2402, 2428] hu hJ hU hres hwg (tri_hvy_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (hvyU k) 6 771857 7 [2382, 2402, 2428] hu hJ hU hres hwg (tri_hvy_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (hvyU k) 7 900500 1 [2382, 2402, 2428] hu hJ hU hres hwg (tri_hvy_7 k) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

private theorem tri_dp_2 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 3, 2, 257285 + 128642, 26⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_dp_3 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 4, 2, 385928 + 128642, 21⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_dp_4 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 5, 2, 514571 + 128642, 15⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_dp_5 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 6, 2, 643214 + 128642, 11⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_dp_6 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 7, 2, 771857 + 128642, 10⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)
private theorem tri_dp_7 (k : Fin 5) : Cover (Triangular ⟨bankAt k (dpU k), helperReserve k, 8, 2, 900500 + 128642, 2⟩) 2428 2371 [2382, 2402, 2428] := by fin_cases k <;> exact B2351.Opt6972FastCover.triangleCover (by decide +kernel)

theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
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
  have hJ : (bankAt k (dpU k)).shape.J < 131071 - 2428 := by fin_cases k <;> decide
  have hU : (bankAt k (dpU k)).shape.U < K1.p := by fin_cases k <;> decide
  have hres : 2 * helperReserve k ≤ (bankAt k (dpU k)).shape.B := by fin_cases k <;> decide
  have hwg : WidthGuard (bankAt k (dpU k)) 179662 2371 (helperReserve k) := by
    fin_cases k <;> (unfold WidthGuard; decide +kernel)
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_core k (dpU k) 2 257285 25 [2382, 2402, 2428] hu hJ hU hres hwg (tri_dp_2 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_core k (dpU k) 3 385928 20 [2382, 2402, 2428] hu hJ hU hres hwg (tri_dp_3 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_core k (dpU k) 4 514571 14 [2382, 2402, 2428] hu hJ hU hres hwg (tri_dp_4 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_core k (dpU k) 5 643214 10 [2382, 2402, 2428] hu hJ hU hres hwg (tri_dp_5 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_core k (dpU k) 6 771857 9 [2382, 2402, 2428] hu hJ hU hres hwg (tri_dp_6 k) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_core k (dpU k) 7 900500 1 [2382, 2402, 2428] hu hJ hU hres hwg (tri_dp_7 k) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

/-! ### Standalone Auxiliary Helper `auxBank1` (`bank133 8579 @ r=3`) -/

private theorem bank_ok_fast (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

def auxBank1At (u : ℕ) : P1_7.Bank := ⟨⟨370, 515, 113, u⟩, 1554144034816, 1979257329⟩
def aux1U : ℕ := 8855
def aux1Reserve : ℕ := 3
def auxBank1 : P1_7.Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179662 h aux1Reserve - 1

theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bank_ok_fast 370 515 113 u 1554144034816 1979257329 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem aux1_bank_ok : P3_7_1.BankOK auxBank1 := auxBank1At_ok aux1U

private def reqAux1Two : Research6966.FarSourceArithmetic.Request := ⟨auxBank1, aux1Reserve, 2, 0, 1⟩

private theorem v_aux1_two_88 : value reqAux1Two 2371 = 946484159661138 :=
  B2351.ZVol.value_ofFast reqAux1Two 179662 2371 946484159661138 (by decide +kernel)

private theorem v_aux1_two_89 : value reqAux1Two 2372 = 1373409826072170 :=
  B2351.ZVol.value_ofFast reqAux1Two 179662 2372 1373409826072170 (by decide +kernel)

theorem aux1_surplus {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    P1_7.debit h auxBank1 < gain auxBank1.shape 179662 h aux1Reserve 2 0 1 := by
  have h88 : 0 < value reqAux1Two 2371 := by rw [v_aux1_two_88]; decide
  have hmono : value reqAux1Two 2371 ≤ value reqAux1Two 2372 := by rw [v_aux1_two_88, v_aux1_two_89]; decide
  rw [value_eq reqAux1Two 2371 (by decide) (by decide)] at h88 hmono
  rw [value_eq reqAux1Two 2372 (by decide) (by decide)] at hmono
  exact surplus_positive _ 179662 2371 _ aux1Reserve 2 0 1 lo (by omega) h88 hmono

theorem aux1_width {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    WidthGuard auxBank1 179662 h aux1Reserve :=
  width_at_height _ _ 2371 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem aux1_cutoff_fit {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179662 :=
  Lower6960.FreeSource.buffered_fit auxBank1 179662 h aux1Reserve (aux1_width lo hi)

theorem aux1_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    ∃ P ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), P ≠ 0 := by
  have sup := crt_supply Crt word auxBank1 179662 aux1Reserve 2 0 1
    (by omega) (by omega) (by decide) aux1_bank_ok.nodes aux1_bank_ok.moment.1
    aux1_bank_ok.moment.2 (aux1_width lo hi) (aux1_surplus lo hi)
  exact nonzero_of_supply Crt word auxBank1.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

theorem aux1_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2371 ≤ h) (hi : h ≤ 33911) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), H ∣ Q) : False := by
  have supply := crt_supply Crt word auxBank1 179662 aux1Reserve 2 0 1
    (by omega) (by omega) (by decide) aux1_bank_ok.nodes aux1_bank_ok.moment.1
    aux1_bank_ok.moment.2 (aux1_width lo hi) (aux1_surplus lo hi)
  obtain ⟨P, hP, np⟩ := aux1_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ auxBank1.shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  have hUsmall : auxBank1.shape.U < K1.p := by decide
  exact HelperPrefix.not_two_common auxBank1.shape h
    (cutoffCount auxBank1.shape 179662 h aux1Reserve)
    (by omega) (evaluated Crt word auxBank1.shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word auxBank1.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

theorem shr_aux1_hvy {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (hvy : IsHeavy G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 6501).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 6501).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 6501).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 6501).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwg : WidthGuard (auxBank1At 6501) 179662 2371 aux1Reserve := by
    unfold WidthGuard; decide +kernel
  rcases hvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_core auxBank1 (auxBank1At 6501) aux1Reserve 2 257285 15 [2382, 2402, 2428] (auxBank1At_ok 6501) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6501) aux1Reserve 3 385928 11 [2382, 2402, 2428] (auxBank1At_ok 6501) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6501) aux1Reserve 4 514571 10 [2382, 2402, 2428] (auxBank1At_ok 6501) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6501) aux1Reserve 5 643214 8 [2382, 2402, 2428] (auxBank1At_ok 6501) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6501) aux1Reserve 6 771857 7 [2382, 2402, 2428] (auxBank1At_ok 6501) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 6501) aux1Reserve 7 900500 1 [2382, 2402, 2428] (auxBank1At_ok 6501) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

theorem shr_aux1_dp {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word auxBank1.shape (aux1Cutoff h)) G)
    (sl1 : G.natDegree = 1) (dp : IsDeep G) :
    PrefixRows.Common (evaluated Crt word (auxBank1At 5603).shape (aux1Cutoff h)) G ∧
    (∃ H ∈ evaluated Crt word (auxBank1At 5603).shape (aux1Cutoff h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (auxBank1At 5603).shape (aux1Cutoff h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (auxBank1At 5603).shape (aux1Cutoff h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwg : WidthGuard (auxBank1At 5603) 179662 2371 aux1Reserve := by
    unfold WidthGuard; decide +kernel
  rcases dp with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_core auxBank1 (auxBank1At 5603) aux1Reserve 2 257285 25 [2382, 2402, 2428] (auxBank1At_ok 5603) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 2 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5603) aux1Reserve 3 385928 20 [2382, 2402, 2428] (auxBank1At_ok 5603) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 3 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5603) aux1Reserve 4 514571 14 [2382, 2402, 2428] (auxBank1At_ok 5603) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 4 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5603) aux1Reserve 5 643214 10 [2382, 2402, 2428] (auxBank1At_ok 5603) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 5 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5603) aux1Reserve 6 771857 9 [2382, 2402, 2428] (auxBank1At_ok 5603) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com (by omega) (wt_of_phys hi phys com.1 sl1 6 (by omega)) hs
  · exact shrink_bank_core auxBank1 (auxBank1At 5603) aux1Reserve 7 900500 1 [2382, 2402, 2428] (auxBank1At_ok 5603) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hwg (B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com ha (wt_of_phys hi phys com.1 sl1 7 ha) (sd_pos_of_uses com.2.2.1)

end
end Koala6976.Band2351.HelperForbid2
