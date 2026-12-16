import ProximityPrize.SubmissionLower.R6966ProofPadeCutoff
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Koala6978.Mid80.Coarse52_6990
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 504000⟩
def box : Fin 2 → ℕ := ![252000, 252000]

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

def spShape_0 : Shape := ⟨2953, 4104, 900, 504000⟩
def nodes_0 : ℕ := 780113223614464
def moment_0 : ℕ := 7866172868362

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)

private theorem early_pos_0_lo1 : KoalaRect.rectDebit 2390 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2390) * 957789388
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179526) spShape_0.B spShape_0.J (131071 - 2390) := by decide +kernel
private theorem early_pos_0_hi1 : KoalaRect.rectDebit 2392 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2392) * 957789388
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179526) spShape_0.B spShape_0.J (131071 - 2392) := by decide +kernel

private theorem early_from_fee_0 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179526)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179526 e a n 2390 2392) 957789388) = true) :
    PadeCutoff.excluded 179526 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost early_pos_0_lo1 early_pos_0_hi1

/- Adapted from gunjoh001 8991a39f Apache-2.0 with new price checks for degree 52. -/
private theorem early_case52_10 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 10 37 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_11 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 11 38 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_12 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 12 39 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_13 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 13 40 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_14 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 14 41 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_15 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 15 42 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_16 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 16 43 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_17 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 17 44 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_18 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 18 45 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_19 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 19 46 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_20 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 20 47 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_21 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 21 48 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_22 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 22 49 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_23 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 23 50 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_24 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 24 51 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_25 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 25 52 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_26 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 26 52 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem early_case52_27 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392) :
    PadeCutoff.excluded 179526 h 52 27 52 spShape_0 box nodes_0 moment_0 := by
  exact early_from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem early_classify52 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2392)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179526 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree)
    : ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 9 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 25 := by
  have left (a : ℕ) (lo : 9 < a) (hi : a ≤ 25) :
      PadeCutoff.excluded 179526 h 52 a (52 - 25 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact early_case52_10 lower upper
    · exact early_case52_11 lower upper
    · exact early_case52_12 lower upper
    · exact early_case52_13 lower upper
    · exact early_case52_14 lower upper
    · exact early_case52_15 lower upper
    · exact early_case52_16 lower upper
    · exact early_case52_17 lower upper
    · exact early_case52_18 lower upper
    · exact early_case52_19 lower upper
    · exact early_case52_20 lower upper
    · exact early_case52_21 lower upper
    · exact early_case52_22 lower upper
    · exact early_case52_23 lower upper
    · exact early_case52_24 lower upper
    · exact early_case52_25 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179526 h 52 a 52 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact early_case52_26 lower upper
    · exact early_case52_27 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179526 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179526) (e:=52) (c:=25) (amax:=9)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass (by decide) (by decide) left
      (fun a h1 h2 => right a (by omega) (by omega))
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem pos_0_lo1 : KoalaRect.rectDebit 2393 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2393) * 960165674
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179526) spShape_0.B spShape_0.J (131071 - 2393) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2619 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2619) * 960165674
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179526) spShape_0.B spShape_0.J (131071 - 2619) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179526)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179526 e a n 2393 2619) 960165674) = true) :
    PadeCutoff.excluded 179526 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

/- Adapted from gunjoh001 8991a39f Apache-2.0 with new price checks for degree 52. -/
private theorem case52_10 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 10 37 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_11 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 11 38 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_12 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 12 39 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_13 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 13 40 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_14 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 14 41 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_15 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 15 42 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_16 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 16 43 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_17 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 17 44 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_18 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 18 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_19 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 19 46 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_20 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 20 47 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_21 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 21 48 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_22 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 22 49 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_23 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 23 50 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_24 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 24 51 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_25 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 25 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_26 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 26 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_27 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619) :
    PadeCutoff.excluded 179526 h 52 27 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem late_classify52 {h : ℕ} (lower : 2393 ≤ h) (upper : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179526 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree)
    : ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 9 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 25 := by
  have left (a : ℕ) (lo : 9 < a) (hi : a ≤ 25) :
      PadeCutoff.excluded 179526 h 52 a (52 - 25 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_10 lower upper
    · exact case52_11 lower upper
    · exact case52_12 lower upper
    · exact case52_13 lower upper
    · exact case52_14 lower upper
    · exact case52_15 lower upper
    · exact case52_16 lower upper
    · exact case52_17 lower upper
    · exact case52_18 lower upper
    · exact case52_19 lower upper
    · exact case52_20 lower upper
    · exact case52_21 lower upper
    · exact case52_22 lower upper
    · exact case52_23 lower upper
    · exact case52_24 lower upper
    · exact case52_25 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179526 h 52 a 52 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_26 lower upper
    · exact case52_27 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179526 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179526) (e:=52) (c:=25) (amax:=9)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass (by decide) (by decide) left
      (fun a h1 h2 => right a (by omega) (by omega))
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify52 {h : ℕ} (lower : 2390 ≤ h) (upper : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179526 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree)
    : ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 9 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 25 := by
  by_cases top : h ≤ 2392
  · exact early_classify52 lower top Crt word S live geo pass whole deg
  exact late_classify52 (by omega) upper Crt word S live geo pass whole deg

#print axioms classify52
end Koala6978.Mid80.Coarse52_6990
