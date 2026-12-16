import ProximityPrize.SubmissionLower.Mix86Refine
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread45
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 491000⟩
def box : Fin 2 → ℕ := ![245500, 245500]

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

def spShape_0 : Shape := ⟨2952, 4104, 900, 491000⟩
def nodes_0 : ℕ := 779522035679232
def moment_0 : ℕ := 7866172868362

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2394 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2394) * 941307912
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179516) spShape_0.B spShape_0.J (131071 - 2394) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2619 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2619) * 941307912
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179516) spShape_0.B spShape_0.J (131071 - 2619) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179516)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179516 e a n 2394 2619) 941307912) = true) :
    PadeCutoff.excluded 179516 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem case55_12_40 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 12 40 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_13_41 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 13 41 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_14_42 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 14 42 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_15_43 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 15 43 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_16_44 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 16 44 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_17_45 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 17 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_18_46 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 18 46 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_19_47 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 19 47 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_20_48 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 20 48 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_21_49 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 21 49 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_22_50 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 22 50 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_23_51 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 23 51 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_24_52 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 24 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_25_53 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 25 53 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_26_54 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 26 54 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_27_55 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 27 55 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_28_55 {h : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179516 h 55 28 55 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem classify45_aux {h c amax : ℕ} (lower : 2394 ≤ h) (upper : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 55 ≤ f.natDegree)
    (cases:∀ {f:Equation},ProjectedProduct S f → 55≤f.natDegree →
      ∀ a z:ℕ,1≤a → a≤11 → a≤z → z≤27 → (amax<a ∨ c<z) → Mix86.Blocked S 55 a z) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have left (a : ℕ) (lo : 11 < a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179516 h 55 a (55 - 27 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case55_12_40 lower upper
    · exact case55_13_41 lower upper
    · exact case55_14_42 lower upper
    · exact case55_15_43 lower upper
    · exact case55_16_44 lower upper
    · exact case55_17_45 lower upper
    · exact case55_18_46 lower upper
    · exact case55_19_47 lower upper
    · exact case55_20_48 lower upper
    · exact case55_21_49 lower upper
    · exact case55_22_50 lower upper
    · exact case55_23_51 lower upper
    · exact case55_24_52 lower upper
    · exact case55_25_53 lower upper
    · exact case55_26_54 lower upper
    · exact case55_27_55 lower upper
  have right (a : ℕ) (lo : 28 ≤ a) (hi : a ≤ 28) :
      PadeCutoff.excluded 179516 h 55 a 55 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case55_28_55 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179516 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    Mix86.counted_packet (A:=179516) (e:=55) (c':=27) (amax':=11) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass (by decide) (by decide) left
      (fun a h1 h2 => right a (by omega) (by omega)) cases
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

end Koala6978.Mid80.Spread45
