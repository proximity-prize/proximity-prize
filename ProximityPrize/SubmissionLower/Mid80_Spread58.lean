import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread58
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 400000⟩
def box : Fin 2 → ℕ := ![200000, 200000]

theorem excluded_of_bound {s : Shape} {U : Fin 2 → ℕ} {A nodes moment lo hi bound e a n h : ℕ}
    (lp : 0 < lo) (lower : lo ≤ h) (upper : h ≤ hi) (hiD : hi < 131071) (narrow : s.J < 131071 - hi)
    (ep : 0 < e) (ap : 0 < a)
    (wide : s.B * (131071 - lo) ≤ s.m * A)
    (full : 2 * 131071 * SpreadInterval.maxOrder s e < s.m * A)
    (cost : Nat.ble (ZSpreadFast.costSumF s.m s.B s.J A e a n lo hi) bound = true)
    (hlo : KoalaRect.rectDebit lo nodes moment U + KoalaRect.area U * (2 * lo) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - lo))
    (hhi : KoalaRect.rectDebit hi nodes moment U + KoalaRect.area U * (2 * hi) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - hi)) :
    PadeCutoff.excluded A h e a n s U nodes moment := by
  have hcost : SpreadInterval.costSum s A e a n lo hi ≤ bound := ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded lp lower upper hiD narrow ap ep wide full
  unfold SpreadInterval.Positive; dsimp only
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hlo,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hhi⟩

def spShape_0 : Shape := ⟨2668, 3722, 806, 400000⟩
def nodes_0 : ℕ := 571592090583040
def moment_0 : ℕ := 5270646682993

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 3722 806 5270646682993 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2332 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2332) * 795026136
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179633) spShape_0.B spShape_0.J (131071 - 2332) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2340 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2340) * 795026136
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179633) spShape_0.B spShape_0.J (131071 - 2340) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2340) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179633)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179633 e a n 2332 2340) 795026136) = true) :
    PadeCutoff.excluded 179633 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem pos_1_lo1 : KoalaRect.rectDebit 2341 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2341) * 796709392
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179633) spShape_0.B spShape_0.J (131071 - 2341) := by decide +kernel
private theorem pos_1_hi1 : KoalaRect.rectDebit 2467 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2467) * 796709392
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179633) spShape_0.B spShape_0.J (131071 - 2467) := by decide +kernel

private theorem from_fee_1 {h : ℕ} (lower : 2341 ≤ h) (upper : h ≤ 2467) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179633)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179633 e a n 2341 2467) 796709392) = true) :
    PadeCutoff.excluded 179633 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_1_lo1 pos_1_hi1

theorem classify_band_0 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) (e c amax : ℕ)
    (large : 2 ≤ e) (gap : 2 * c < e)
    (left : ∀ a, amax < a → a ≤ c → PadeCutoff.excluded 179633 h e a (e - c + a) spShape_0 box nodes_0 moment_0)
    (right : ∀ a, e + 1 - (e + 1) / 2 ≤ a → a ≤ e - c → PadeCutoff.excluded 179633 h e a e spShape_0 box nodes_0 moment_0)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179633 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179633 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179633) (e:=e) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass large gap left right
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem case58_6_44 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 6 44 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_7_45 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 7 45 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_8_46 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 8 46 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_9_47 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 9 47 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_10_48 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 10 48 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_11_49 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 11 49 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_12_50 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 12 50 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_13_51 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 13 51 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_14_52 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 14 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_15_53 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 15 53 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_16_54 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 16 54 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_17_55 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 17 55 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_18_56 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 18 56 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_19_57 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 19 57 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_20_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 20 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_29_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 29 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_30_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 30 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_31_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 31 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_32_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 32 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_33_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 33 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_34_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 34 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_35_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 35 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_36_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 36 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_37_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 37 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_38_58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467) :
    PadeCutoff.excluded 179633 h 58 38 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2340
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify58 {h : ℕ} (lower : 2332 ≤ h) (upper : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179633 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 58 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 20 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179633 h 58 a (58 - 20 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case58_6_44 lower upper
    · exact case58_7_45 lower upper
    · exact case58_8_46 lower upper
    · exact case58_9_47 lower upper
    · exact case58_10_48 lower upper
    · exact case58_11_49 lower upper
    · exact case58_12_50 lower upper
    · exact case58_13_51 lower upper
    · exact case58_14_52 lower upper
    · exact case58_15_53 lower upper
    · exact case58_16_54 lower upper
    · exact case58_17_55 lower upper
    · exact case58_18_56 lower upper
    · exact case58_19_57 lower upper
    · exact case58_20_58 lower upper
  have right (a : ℕ) (lo : 29 ≤ a) (hi : a ≤ 38) :
      PadeCutoff.excluded 179633 h 58 a 58 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case58_29_58 lower upper
    · exact case58_30_58 lower upper
    · exact case58_31_58 lower upper
    · exact case58_32_58 lower upper
    · exact case58_33_58 lower upper
    · exact case58_34_58 lower upper
    · exact case58_35_58 lower upper
    · exact case58_36_58 lower upper
    · exact case58_37_58 lower upper
    · exact case58_38_58 lower upper
  exact classify_band_0 lower upper 58 20 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

end Koala6978.Mid80.Spread58
