import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread52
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

def spShape_0 : Shape := ⟨2660, 3711, 804, 400000⟩
def nodes_0 : ℕ := 566692381982720
def moment_0 : ℕ := 5210580333567

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 3711 804 5210580333567 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2370 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2370) * 799602560
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179613) spShape_0.B spShape_0.J (131071 - 2370) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2397 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2397) * 799602560
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179613) spShape_0.B spShape_0.J (131071 - 2397) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2397) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179613)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179613 e a n 2370 2397) 799602560) = true) :
    PadeCutoff.excluded 179613 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem pos_1_lo1 : KoalaRect.rectDebit 2398 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2398) * 821826250
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179613) spShape_0.B spShape_0.J (131071 - 2398) := by decide +kernel
private theorem pos_1_hi1 : KoalaRect.rectDebit 2426 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2426) * 821826250
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179613) spShape_0.B spShape_0.J (131071 - 2426) := by decide +kernel

private theorem from_fee_1 {h : ℕ} (lower : 2398 ≤ h) (upper : h ≤ 2426) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179613)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179613 e a n 2398 2426) 821826250) = true) :
    PadeCutoff.excluded 179613 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_1_lo1 pos_1_hi1

theorem classify_band_0 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) (e c amax : ℕ)
    (large : 2 ≤ e) (gap : 2 * c < e)
    (left : ∀ a, amax < a → a ≤ c → PadeCutoff.excluded 179613 h e a (e - c + a) spShape_0 box nodes_0 moment_0)
    (right : ∀ a, e + 1 - (e + 1) / 2 ≤ a → a ≤ e - c → PadeCutoff.excluded 179613 h e a e spShape_0 box nodes_0 moment_0)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179613 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179613 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179613) (e:=e) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass large gap left right
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem case52_6_39 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 6 39 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_7_40 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 7 40 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_8_41 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 8 41 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_9_42 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 9 42 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_10_43 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 10 43 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_11_44 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 11 44 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_12_45 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 12 45 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_13_46 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 13 46 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_14_47 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 14 47 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_15_48 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 15 48 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_16_49 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 16 49 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_17_50 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 17 50 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_18_51 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 18 51 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_19_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 19 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_26_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 26 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_27_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 27 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_28_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 28 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_29_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 29 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_30_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 30 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_31_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 31 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_32_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 32 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_33_52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426) :
    PadeCutoff.excluded 179613 h 52 33 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2397
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify52 {h : ℕ} (lower : 2370 ≤ h) (upper : h ≤ 2426)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179613 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 19 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179613 h 52 a (52 - 19 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_6_39 lower upper
    · exact case52_7_40 lower upper
    · exact case52_8_41 lower upper
    · exact case52_9_42 lower upper
    · exact case52_10_43 lower upper
    · exact case52_11_44 lower upper
    · exact case52_12_45 lower upper
    · exact case52_13_46 lower upper
    · exact case52_14_47 lower upper
    · exact case52_15_48 lower upper
    · exact case52_16_49 lower upper
    · exact case52_17_50 lower upper
    · exact case52_18_51 lower upper
    · exact case52_19_52 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 33) :
      PadeCutoff.excluded 179613 h 52 a 52 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_26_52 lower upper
    · exact case52_27_52 lower upper
    · exact case52_28_52 lower upper
    · exact case52_29_52 lower upper
    · exact case52_30_52 lower upper
    · exact case52_31_52 lower upper
    · exact case52_32_52 lower upper
    · exact case52_33_52 lower upper
  exact classify_band_0 lower upper 52 19 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

end Koala6978.Mid80.Spread52
