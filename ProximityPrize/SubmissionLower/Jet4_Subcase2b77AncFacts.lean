import ProximityPrize.SubmissionLower.Jet4_Subcase2bBoxUb
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncSupply
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Subcase2b77AncFacts

noncomputable section

open K1 (K)
open K1_13 (Row shape)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open scoped Classical

open Koala6978.Jet4.Subcase2b77AncSupply (layerSupply77)
private theorem k24_1_j10_kill :
    checkFactorFailBox4 32160 13920 4320 4 10 1 symCount24000 layerSupply77 1 = true := by decide +kernel

private theorem k24_1_maxB_ok :
    (List.range 7).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320
        (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j + 1) j 1 symCount24000 layerSupply77 1) = true := by
  decide +kernel

theorem isPers24B_of_kept_24K1 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 B_24K60 : Bank4Data Γ s)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerSupply77) (h1_sh : B_24K1.shift = 1)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K1.U r)
    (h_same_max : B_24K60.maxOrder = B_24K1.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept1 : IsKeptFactor B_24K1 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hj3 : 3 ≤ (shape F).j := by omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj9 : (shape F).j ≤ 9 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K1 (toGen F) hF.ne_zero (b := 4) (j := 10) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h1_box, h1_sym, h1_need, h1_sh]; exact k24_1_j10_kill) hkept1
  have hb_le : (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_1_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K1 (toGen F) hF.ne_zero
      (b := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h1_box, h1_sym, h1_need, h1_sh]; exact hchk) hkept1
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, by omega⟩, hb_le⟩
  · intro r hr P hPU
    have hr1 : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept1 r hr1 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K1.shift)).trans hd

theorem k24_22_j11_kill :
    checkFactorFailBox4 32160 13920 4320 1 11 1 symCount24000 layerSupply77 22 = true := by decide +kernel

theorem k24_22_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320
        (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j + 1) j 1 symCount24000 layerSupply77 22) = true := by
  decide +kernel

theorem isPers24B_of_kept_24K22 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K60 : Bank4Data Γ s)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sym : B_24K22.symCount = symCount24000)
    (h22_need : B_24K22.layerNeed = layerSupply77) (h22_sh : B_24K22.shift = 22)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K22.U r)
    (h_same_max : B_24K60.maxOrder = B_24K22.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept22 : IsKeptFactor B_24K22 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hj3 : 3 ≤ (shape F).j := by omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj10 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K22 (toGen F) hF.ne_zero
      (b := 1) (j := 11) (t := 1)
      (by rw [hsh]; exact hb1) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h22_box, h22_sym, h22_need, h22_sh]; exact k24_22_j11_kill) hkept22
  have hb_le : (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_22_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K22 (toGen F) hF.ne_zero
      (b := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h22_box, h22_sym, h22_need, h22_sh]; exact hchk) hkept22
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, hj10⟩, hb_le⟩
  · intro r hr P hPU
    have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept22 r hr22 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K22.shift)).trans hd


private theorem k24_28_j11_kill :
    checkFactorFailBox4 32160 13920 4320 1 11 1 symCount24000 layerSupply77 28 = true := by decide +kernel

private theorem k24_28_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320 (maxPersistentB24B j + 1) j 1 symCount24000
        layerSupply77 28) = true := by decide +kernel

theorem isPers24B_of_kept_24K28 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K28 B_24K60 : Bank4Data Γ s)
    (h28_box : B_24K28.box = ⟨32160, 13920, 4320⟩) (h28_sym : B_24K28.symCount = symCount24000)
    (h28_need : B_24K28.layerNeed = layerSupply77) (h28_sh : B_24K28.shift = 28)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K28.U r)
    (h_same_max : B_24K60.maxOrder = B_24K28.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept28 : IsKeptFactor B_24K28 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj10 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K28 (toGen F) hF.ne_zero (b := 1) (j := 11) (t := 1)
      (by rw [hsh]; exact hb1) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h28_box, h28_sym, h28_need, h28_sh]; exact k24_28_j11_kill) hkept28
  have hb_le : (shape F).b ≤ maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_28_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K28 (toGen F) hF.ne_zero
      (b := maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h28_box, h28_sym, h28_need, h28_sh]; exact hchk) hkept28
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, hj10⟩, hb_le⟩
  · intro r hr P hPU
    have hr28 : r ∈ Finset.Icc (B_24K28.shift + 1) B_24K28.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept28 r hr28 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K28.shift)).trans hd


end
end Koala6978.Jet4.Subcase2b77AncFacts
