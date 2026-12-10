import ProximityPrize.SubmissionLower.Z6969Pack0589_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts_74
import ProximityPrize.SubmissionLower.Z6969Pack0632_74

namespace Band74U

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-!
# Low band [2291, 2645]: terminal classification with a 29-grade table (C21; design C17, audit C19)

Terminal bank `(2978, 4145, 900, 391000)`, box `(195500, 195500)`, one cost literal `1195800076` on `[2291, 2645]`
(`research/c21/spread21.py`, exact ports of `ZSpreadFast.costSumF` and `SpreadInterval.Positive`).
-/

namespace Koala6974.Band74U.SpreadWide
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 391000⟩
def box : Fin 2 → ℕ := ![195500, 195500]
def nodes : ℕ := 794969684312064
def moment : ℕ := 8121946626507

private theorem node_cap : P1_7_1.nodeRows shape ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows shape (by decide) (by decide)
  have closed : 262144*P1_7_1_2.sixPerNode (shape.m-2*shape.J) shape.J = 6*nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_cap : P1_7_1.groupedPoleMoment shape.B shape.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4145 900 8121946626507 (by decide) (by decide +kernel)

/-- Generic `from_fee` (C19): agreement, shape, box, interval and cost literal are parameters. -/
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
  have hcost : SpreadInterval.costSum s A e a n lo hi ≤ bound :=
    ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded lp lower upper hiD narrow ap ep wide full
  unfold SpreadInterval.Positive
  dsimp only
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hlo,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hhi⟩

private theorem positive_lo1 : KoalaRect.rectDebit 2291 nodes moment box + KoalaRect.area box * (2 * 2291) * 1196875775
    < KoalaRect.area box * HelperWindowPrefix.volume (shape.m * 179691) shape.B shape.J (131071 - 2291) := by
  decide +kernel

private theorem positive_hi1 : KoalaRect.rectDebit 2387 nodes moment box + KoalaRect.area box * (2 * 2387) * 1196875775
    < KoalaRect.area box * HelperWindowPrefix.volume (shape.m * 179691) shape.B shape.J (131071 - 2387) := by
  decide +kernel

private theorem positive_lo2 : KoalaRect.rectDebit 2388 nodes moment box + KoalaRect.area box * (2 * 2388) * 1198699150
    < KoalaRect.area box * HelperWindowPrefix.volume (shape.m * 179691) shape.B shape.J (131071 - 2388) := by
  decide +kernel

private theorem positive_hi2 : KoalaRect.rectDebit 2645 nodes moment box + KoalaRect.area box * (2 * 2645) * 1198699150
    < KoalaRect.area box * HelperWindowPrefix.volume (shape.m * 179691) shape.B shape.J (131071 - 2645) := by
  decide +kernel

private theorem from_fee {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179691)
    (cost : (Nat.ble (ZSpreadFast.costSumF shape.m shape.B shape.J 179691 e a n 2291 2387) 1196875775 &&
             Nat.ble (ZSpreadFast.costSumF shape.m shape.B shape.J 179691 e a n 2388 2645) 1198699150) = true) :
    PadeCutoff.excluded 179691 h e a n shape box nodes moment := by
  rw [Bool.and_eq_true] at cost
  by_cases hsplit : h ≤ 2387
  · exact excluded_of_bound (by decide) lower hsplit (by decide) (by decide) ep ap (by decide) full cost.1
      positive_lo1 positive_hi1
  · exact excluded_of_bound (by decide) (by omega) upper (by decide) (by decide) ep ap (by decide) full cost.2
      positive_lo2 positive_hi2

/-- Generic `classify25` (C19) on the band's terminal bank: any (grade, content, maxGraph) whose
`counted_packet` cases are excluded at height `h`. -/
theorem classify_band {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) (e c amax : ℕ)
    (large : 2 ≤ e) (gap : 2 * c < e)
    (left : ∀ a, amax < a → a ≤ c → PadeCutoff.excluded 179691 h e a (e - c + a) shape box nodes moment)
    (right : ∀ a, e + 1 - (e + 1) / 2 ≤ a → a ≤ e - c → PadeCutoff.excluded 179691 h e a e shape box nodes moment)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179691 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179691) (e:=e) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass large gap left right
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem case28_8_24 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 8 24 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case28_9_25 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 9 25 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case28_10_26 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 10 26 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case28_11_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 11 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case28_12_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 12 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case28_15_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 15 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case28_16_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 28 16 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_8_24 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 8 24 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_9_25 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 9 25 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_10_26 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 10 26 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_11_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 11 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_12_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 12 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_13_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 13 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_15_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 15 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case29_16_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 29 16 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_7_24 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 7 24 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_8_25 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 8 25 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_9_26 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 9 26 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_10_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 10 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_11_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 11 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_12_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 12 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_13_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 13 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_16_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 16 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case30_17_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 30 17 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_7_25 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 7 25 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_8_26 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 8 26 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_9_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 9 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_10_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 10 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_11_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 11 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_12_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 12 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_13_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 13 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_16_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 16 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_17_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 17 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case31_18_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 31 18 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_7_26 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 7 26 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_8_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 8 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_9_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 9 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_10_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 10 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_11_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 11 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_12_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 12 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_13_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 13 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_17_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 17 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_18_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 18 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case32_19_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 32 19 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_7_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 7 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_8_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 8 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_9_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 9 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_10_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 10 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_11_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 11 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_12_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 12 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_13_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 13 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_17_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 17 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_18_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 18 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_19_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 19 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case33_20_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 33 20 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_6_27 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 6 27 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_7_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 7 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_8_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 8 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_9_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 9 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_10_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 10 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_11_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 11 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_12_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 12 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_13_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 13 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_18_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 18 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_19_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 19 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_20_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 20 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case34_21_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 34 21 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_6_28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 6 28 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_7_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 7 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_8_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 8 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_9_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 9 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_10_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 10 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_11_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 11 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_12_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 12 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_13_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 13 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_18_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 18 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_19_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 19 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_20_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 20 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_21_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 21 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case35_22_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 35 22 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_6_29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 6 29 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_7_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 7 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_8_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 8 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_9_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 9 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_10_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 10 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_11_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 11 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_12_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 12 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_13_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 13 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_19_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 19 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_20_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 20 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_21_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 21 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_22_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 22 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case36_23_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 36 23 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_6_30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 6 30 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_7_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 7 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_8_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 8 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_9_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 9 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_10_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 10 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_11_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 11 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_12_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 12 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_13_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 13 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_19_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 19 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_20_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 20 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_21_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 21 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_22_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 22 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_23_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 23 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case37_24_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 37 24 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_6_31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 6 31 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_7_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 7 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_8_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 8 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_9_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 9 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_10_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 10 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_11_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 11 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_12_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 12 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_13_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 13 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_20_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 20 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_21_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 21 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_22_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 22 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_23_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 23 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_24_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 24 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case38_25_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 38 25 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_6_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 6 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_7_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 7 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_8_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 8 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_9_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 9 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_10_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 10 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_11_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 11 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_12_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 12 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_13_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 13 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_20_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 20 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_21_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 21 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_22_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 22 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_23_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 23 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_24_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 24 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_25_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 25 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case39_26_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 39 26 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_6_32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 6 32 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_7_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 7 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_8_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 8 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_9_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 9 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_10_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 10 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_11_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 11 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_12_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 12 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_13_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 13 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_14_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 14 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_21_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 21 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_22_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 22 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_23_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 23 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_24_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 24 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_25_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 25 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case40_26_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 40 26 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_6_33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 6 33 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_7_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 7 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_8_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 8 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_9_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 9 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_10_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 10 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_11_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 11 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_12_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 12 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_13_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 13 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_14_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 14 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_21_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 21 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_22_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 22 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_23_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 23 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_24_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 24 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_25_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 25 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_26_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 26 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case41_27_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 41 27 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_6_34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 6 34 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_7_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 7 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_8_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 8 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_9_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 9 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_10_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 10 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_11_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 11 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_12_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 12 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_13_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 13 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_14_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 14 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_22_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 22 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_23_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 23 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_24_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 24 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_25_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 25 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_26_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 26 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_27_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 27 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case42_28_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 42 28 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_6_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 6 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_7_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 7 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_8_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 8 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_9_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 9 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_10_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 10 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_11_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 11 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_12_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 12 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_13_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 13 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_14_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 14 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_22_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 22 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_23_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 23 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_24_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 24 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_25_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 25 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_26_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 26 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_27_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 27 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_28_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 28 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case43_29_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 43 29 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_5_35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 5 35 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_6_36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 6 36 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_7_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 7 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_8_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 8 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_9_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 9 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_10_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 10 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_11_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 11 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_12_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 12 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_13_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 13 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_14_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 14 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_23_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 23 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_24_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 24 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_25_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 25 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_26_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 26 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_27_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 27 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_28_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 28 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_29_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 29 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case44_30_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 44 30 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_5_37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 5 37 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_6_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 6 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_7_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 7 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_8_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 8 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_9_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 9 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_10_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 10 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_11_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 11 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_12_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 12 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_13_45 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 13 45 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_14_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 14 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_24_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 24 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_25_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 25 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_26_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 26 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_27_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 27 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_28_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 28 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_29_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 29 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_30_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 30 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_31_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 31 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case46_32_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 46 32 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_5_38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 5 38 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_6_39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 6 39 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_7_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 7 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_8_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 8 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_9_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 9 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_10_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 10 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_11_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 11 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_12_45 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 12 45 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_13_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 13 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_14_47 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 14 47 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_15_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 15 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_25_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 25 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_26_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 26 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_27_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 27 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_28_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 28 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_29_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 29 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_30_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 30 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_31_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 31 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_32_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 32 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case48_33_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 48 33 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_5_40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 5 40 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_6_41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 6 41 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_7_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 7 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_8_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 8 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_9_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 9 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_10_45 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 10 45 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_11_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 11 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_12_47 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 12 47 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_13_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 13 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_14_49 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 14 49 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_15_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 15 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_26_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 26 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_27_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 27 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_28_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 28 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_29_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 29 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_30_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 30 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_31_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 31 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_32_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 32 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_33_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 33 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_34_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 34 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case50_35_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 50 35 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_5_42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 5 42 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_6_43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 6 43 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_7_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 7 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_8_45 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 8 45 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_9_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 9 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_10_47 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 10 47 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_11_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 11 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_12_49 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 12 49 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_13_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 13 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_14_51 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 14 51 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_15_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 15 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_27_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 27 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_28_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 28 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_29_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 29 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_30_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 30 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_31_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 31 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_32_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 32 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_33_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 33 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_34_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 34 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_35_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 35 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_36_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 36 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_37_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 52 37 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_5_44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 5 44 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_6_45 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 6 45 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_7_46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 7 46 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_8_47 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 8 47 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_9_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 9 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_10_49 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 10 49 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_11_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 11 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_12_51 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 12 51 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_13_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 13 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_14_53 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 14 53 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_15_54 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 15 54 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_16_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 16 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_28_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 28 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_29_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 29 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_30_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 30 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_31_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 31 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_32_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 32 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_33_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 33 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_34_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 34 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_35_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 35 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_36_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 36 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_37_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 37 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_38_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 38 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case55_39_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 55 39 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_5_47 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 5 47 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_6_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 6 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_7_49 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 7 49 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_8_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 8 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_9_51 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 9 51 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_10_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 10 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_11_53 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 11 53 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_12_54 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 12 54 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_13_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 13 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_14_56 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 14 56 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_15_57 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 15 57 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_16_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 16 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_30_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 30 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_31_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 31 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_32_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 32 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_33_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 33 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_34_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 34 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_35_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 35 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_36_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 36 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_37_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 37 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_38_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 38 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_39_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 39 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_40_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 40 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_41_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 41 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case58_42_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 58 42 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_5_48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 5 48 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_6_49 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 6 49 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_7_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 7 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_8_51 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 8 51 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_9_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 9 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_10_53 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 10 53 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_11_54 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 11 54 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_12_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 12 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_13_56 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 13 56 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_14_57 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 14 57 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_15_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 15 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_16_59 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 16 59 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_17_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 17 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_31_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 31 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_32_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 32 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_33_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 33 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_34_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 34 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_35_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 35 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_36_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 36 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_37_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 37 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_38_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 38 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_39_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 39 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_40_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 40 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_41_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 41 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_42_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 42 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case60_43_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 60 43 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_5_50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 5 50 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_6_51 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 6 51 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_7_52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 7 52 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_8_53 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 8 53 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_9_54 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 9 54 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_10_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 10 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_11_56 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 11 56 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_12_57 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 12 57 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_13_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 13 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_14_59 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 14 59 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_15_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 15 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_16_61 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 16 61 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_17_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 17 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_32_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 32 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_33_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 33 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_34_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 34 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_35_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 35 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_36_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 36 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_37_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 37 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_38_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 38 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_39_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 39 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_40_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 40 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_41_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 41 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_42_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 42 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_43_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 43 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_44_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 44 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_45_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 62 45 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_5_53 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 5 53 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_6_54 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 6 54 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_7_55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 7 55 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_8_56 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 8 56 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_9_57 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 9 57 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_10_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 10 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_11_59 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 11 59 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_12_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 12 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_13_61 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 13 61 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_14_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 14 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_15_63 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 15 63 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_16_64 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 16 64 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_17_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 17 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_33_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 33 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_34_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 34 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_35_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 35 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_36_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 36 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_37_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 37 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_38_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 38 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_39_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 39 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_40_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 40 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_41_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 41 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_42_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 42 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_43_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 43 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_44_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 44 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_45_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 45 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_46_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 46 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_47_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 47 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case65_48_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 65 48 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_5_57 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 5 57 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_6_58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 6 58 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_7_59 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 7 59 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_8_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 8 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_9_61 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 9 61 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_10_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 10 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_11_63 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 11 63 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_12_64 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 12 64 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_13_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 13 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_14_66 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 14 66 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_15_67 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 15 67 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_16_68 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 16 68 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_17_69 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 17 69 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_18_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 18 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_36_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 36 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_37_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 37 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_38_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 38 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_39_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 39 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_40_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 40 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_41_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 41 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_42_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 42 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_43_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 43 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_44_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 44 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_45_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 45 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_46_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 46 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_47_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 47 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_48_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 48 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_49_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 49 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_50_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 50 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_51_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 51 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case70_52_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 70 52 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_4_60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 4 60 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_5_61 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 5 61 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_6_62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 6 62 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_7_63 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 7 63 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_8_64 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 8 64 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_9_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 9 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_10_66 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 10 66 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_11_67 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 11 67 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_12_68 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 12 68 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_13_69 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 13 69 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_14_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 14 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_15_71 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 15 71 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_16_72 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 16 72 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_17_74 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 17 73 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_18_74 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 18 74 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_19_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 19 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_38_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 38 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_39_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 39 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_40_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 40 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_41_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 41 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_42_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 42 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_43_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 43 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_44_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 44 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_45_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 45 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_46_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 46 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_47_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 47 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_48_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 48 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_49_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 49 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_50_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 50 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_51_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 51 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_52_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 52 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_53_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 53 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_54_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 54 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_55_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 55 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case75_56_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 75 56 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_4_64 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 4 64 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_5_65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 5 65 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_6_66 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 6 66 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_7_67 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 7 67 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_8_68 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 8 68 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_9_69 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 9 69 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_10_70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 10 70 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_11_71 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 11 71 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_12_72 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 12 72 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_13_74 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 13 73 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_14_74 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 14 74 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_15_75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 15 75 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_16_76 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 16 76 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_17_77 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 17 77 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_18_78 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 18 78 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_19_79 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 19 79 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_20_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 20 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_41_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 41 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_42_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 42 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_43_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 43 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_44_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 44 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_45_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 45 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_46_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 46 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_47_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 47 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_48_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 48 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_49_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 49 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_50_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 50 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_51_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 51 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_52_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 52 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_53_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 53 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_54_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 54 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_55_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 55 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_56_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 56 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_57_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 57 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_58_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 58 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_59_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 59 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case80_60_80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) :
    PadeCutoff.excluded 179691 h 80 60 80 shape box nodes moment :=
  from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem classify28 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 28 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 12 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 12) :
      PadeCutoff.excluded 179691 h 28 a (28-12+a) shape box nodes moment := by
    interval_cases a
    · exact case28_8_24 lower upper
    · exact case28_9_25 lower upper
    · exact case28_10_26 lower upper
    · exact case28_11_27 lower upper
    · exact case28_12_28 lower upper
  have right (a : ℕ) (lo : 15 ≤ a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179691 h 28 a 28 shape box nodes moment := by
    interval_cases a
    · exact case28_15_28 lower upper
    · exact case28_16_28 lower upper
  exact classify_band lower upper 28 12 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify29 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 29 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 29 a (29-13+a) shape box nodes moment := by
    interval_cases a
    · exact case29_8_24 lower upper
    · exact case29_9_25 lower upper
    · exact case29_10_26 lower upper
    · exact case29_11_27 lower upper
    · exact case29_12_28 lower upper
    · exact case29_13_29 lower upper
  have right (a : ℕ) (lo : 15 ≤ a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179691 h 29 a 29 shape box nodes moment := by
    interval_cases a
    · exact case29_15_29 lower upper
    · exact case29_16_29 lower upper
  exact classify_band lower upper 29 13 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify30 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 30 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 30 a (30-13+a) shape box nodes moment := by
    interval_cases a
    · exact case30_7_24 lower upper
    · exact case30_8_25 lower upper
    · exact case30_9_26 lower upper
    · exact case30_10_27 lower upper
    · exact case30_11_28 lower upper
    · exact case30_12_29 lower upper
    · exact case30_13_30 lower upper
  have right (a : ℕ) (lo : 16 ≤ a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179691 h 30 a 30 shape box nodes moment := by
    interval_cases a
    · exact case30_16_30 lower upper
    · exact case30_17_30 lower upper
  exact classify_band lower upper 30 13 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify31 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 31 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 31 a (31-13+a) shape box nodes moment := by
    interval_cases a
    · exact case31_7_25 lower upper
    · exact case31_8_26 lower upper
    · exact case31_9_27 lower upper
    · exact case31_10_28 lower upper
    · exact case31_11_29 lower upper
    · exact case31_12_30 lower upper
    · exact case31_13_31 lower upper
  have right (a : ℕ) (lo : 16 ≤ a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179691 h 31 a 31 shape box nodes moment := by
    interval_cases a
    · exact case31_16_31 lower upper
    · exact case31_17_31 lower upper
    · exact case31_18_31 lower upper
  exact classify_band lower upper 31 13 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify32 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 32 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 32 a (32-13+a) shape box nodes moment := by
    interval_cases a
    · exact case32_7_26 lower upper
    · exact case32_8_27 lower upper
    · exact case32_9_28 lower upper
    · exact case32_10_29 lower upper
    · exact case32_11_30 lower upper
    · exact case32_12_31 lower upper
    · exact case32_13_32 lower upper
  have right (a : ℕ) (lo : 17 ≤ a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179691 h 32 a 32 shape box nodes moment := by
    interval_cases a
    · exact case32_17_32 lower upper
    · exact case32_18_32 lower upper
    · exact case32_19_32 lower upper
  exact classify_band lower upper 32 13 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify33 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 33 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 33 a (33-13+a) shape box nodes moment := by
    interval_cases a
    · exact case33_7_27 lower upper
    · exact case33_8_28 lower upper
    · exact case33_9_29 lower upper
    · exact case33_10_30 lower upper
    · exact case33_11_31 lower upper
    · exact case33_12_32 lower upper
    · exact case33_13_33 lower upper
  have right (a : ℕ) (lo : 17 ≤ a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179691 h 33 a 33 shape box nodes moment := by
    interval_cases a
    · exact case33_17_33 lower upper
    · exact case33_18_33 lower upper
    · exact case33_19_33 lower upper
    · exact case33_20_33 lower upper
  exact classify_band lower upper 33 13 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify34 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 34 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 34 a (34-13+a) shape box nodes moment := by
    interval_cases a
    · exact case34_6_27 lower upper
    · exact case34_7_28 lower upper
    · exact case34_8_29 lower upper
    · exact case34_9_30 lower upper
    · exact case34_10_31 lower upper
    · exact case34_11_32 lower upper
    · exact case34_12_33 lower upper
    · exact case34_13_34 lower upper
  have right (a : ℕ) (lo : 18 ≤ a) (hi : a ≤ 21) :
      PadeCutoff.excluded 179691 h 34 a 34 shape box nodes moment := by
    interval_cases a
    · exact case34_18_34 lower upper
    · exact case34_19_34 lower upper
    · exact case34_20_34 lower upper
    · exact case34_21_34 lower upper
  exact classify_band lower upper 34 13 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify35 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 35 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 35 a (35-13+a) shape box nodes moment := by
    interval_cases a
    · exact case35_6_28 lower upper
    · exact case35_7_29 lower upper
    · exact case35_8_30 lower upper
    · exact case35_9_31 lower upper
    · exact case35_10_32 lower upper
    · exact case35_11_33 lower upper
    · exact case35_12_34 lower upper
    · exact case35_13_35 lower upper
  have right (a : ℕ) (lo : 18 ≤ a) (hi : a ≤ 22) :
      PadeCutoff.excluded 179691 h 35 a 35 shape box nodes moment := by
    interval_cases a
    · exact case35_18_35 lower upper
    · exact case35_19_35 lower upper
    · exact case35_20_35 lower upper
    · exact case35_21_35 lower upper
    · exact case35_22_35 lower upper
  exact classify_band lower upper 35 13 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify36 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 36 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 36 a (36-13+a) shape box nodes moment := by
    interval_cases a
    · exact case36_6_29 lower upper
    · exact case36_7_30 lower upper
    · exact case36_8_31 lower upper
    · exact case36_9_32 lower upper
    · exact case36_10_33 lower upper
    · exact case36_11_34 lower upper
    · exact case36_12_35 lower upper
    · exact case36_13_36 lower upper
  have right (a : ℕ) (lo : 19 ≤ a) (hi : a ≤ 23) :
      PadeCutoff.excluded 179691 h 36 a 36 shape box nodes moment := by
    interval_cases a
    · exact case36_19_36 lower upper
    · exact case36_20_36 lower upper
    · exact case36_21_36 lower upper
    · exact case36_22_36 lower upper
    · exact case36_23_36 lower upper
  exact classify_band lower upper 36 13 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify37 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 37 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 37 a (37-13+a) shape box nodes moment := by
    interval_cases a
    · exact case37_6_30 lower upper
    · exact case37_7_31 lower upper
    · exact case37_8_32 lower upper
    · exact case37_9_33 lower upper
    · exact case37_10_34 lower upper
    · exact case37_11_35 lower upper
    · exact case37_12_36 lower upper
    · exact case37_13_37 lower upper
  have right (a : ℕ) (lo : 19 ≤ a) (hi : a ≤ 24) :
      PadeCutoff.excluded 179691 h 37 a 37 shape box nodes moment := by
    interval_cases a
    · exact case37_19_37 lower upper
    · exact case37_20_37 lower upper
    · exact case37_21_37 lower upper
    · exact case37_22_37 lower upper
    · exact case37_23_37 lower upper
    · exact case37_24_37 lower upper
  exact classify_band lower upper 37 13 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify38 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 38 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 38 a (38-13+a) shape box nodes moment := by
    interval_cases a
    · exact case38_6_31 lower upper
    · exact case38_7_32 lower upper
    · exact case38_8_33 lower upper
    · exact case38_9_34 lower upper
    · exact case38_10_35 lower upper
    · exact case38_11_36 lower upper
    · exact case38_12_37 lower upper
    · exact case38_13_38 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 25) :
      PadeCutoff.excluded 179691 h 38 a 38 shape box nodes moment := by
    interval_cases a
    · exact case38_20_38 lower upper
    · exact case38_21_38 lower upper
    · exact case38_22_38 lower upper
    · exact case38_23_38 lower upper
    · exact case38_24_38 lower upper
    · exact case38_25_38 lower upper
  exact classify_band lower upper 38 13 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify39 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 39 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 13 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179691 h 39 a (39-13+a) shape box nodes moment := by
    interval_cases a
    · exact case39_6_32 lower upper
    · exact case39_7_33 lower upper
    · exact case39_8_34 lower upper
    · exact case39_9_35 lower upper
    · exact case39_10_36 lower upper
    · exact case39_11_37 lower upper
    · exact case39_12_38 lower upper
    · exact case39_13_39 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 26) :
      PadeCutoff.excluded 179691 h 39 a 39 shape box nodes moment := by
    interval_cases a
    · exact case39_20_39 lower upper
    · exact case39_21_39 lower upper
    · exact case39_22_39 lower upper
    · exact case39_23_39 lower upper
    · exact case39_24_39 lower upper
    · exact case39_25_39 lower upper
    · exact case39_26_39 lower upper
  exact classify_band lower upper 39 13 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify40 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 40 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179691 h 40 a (40-14+a) shape box nodes moment := by
    interval_cases a
    · exact case40_6_32 lower upper
    · exact case40_7_33 lower upper
    · exact case40_8_34 lower upper
    · exact case40_9_35 lower upper
    · exact case40_10_36 lower upper
    · exact case40_11_37 lower upper
    · exact case40_12_38 lower upper
    · exact case40_13_39 lower upper
    · exact case40_14_40 lower upper
  have right (a : ℕ) (lo : 21 ≤ a) (hi : a ≤ 26) :
      PadeCutoff.excluded 179691 h 40 a 40 shape box nodes moment := by
    interval_cases a
    · exact case40_21_40 lower upper
    · exact case40_22_40 lower upper
    · exact case40_23_40 lower upper
    · exact case40_24_40 lower upper
    · exact case40_25_40 lower upper
    · exact case40_26_40 lower upper
  exact classify_band lower upper 40 14 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify41 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 41 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179691 h 41 a (41-14+a) shape box nodes moment := by
    interval_cases a
    · exact case41_6_33 lower upper
    · exact case41_7_34 lower upper
    · exact case41_8_35 lower upper
    · exact case41_9_36 lower upper
    · exact case41_10_37 lower upper
    · exact case41_11_38 lower upper
    · exact case41_12_39 lower upper
    · exact case41_13_40 lower upper
    · exact case41_14_41 lower upper
  have right (a : ℕ) (lo : 21 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179691 h 41 a 41 shape box nodes moment := by
    interval_cases a
    · exact case41_21_41 lower upper
    · exact case41_22_41 lower upper
    · exact case41_23_41 lower upper
    · exact case41_24_41 lower upper
    · exact case41_25_41 lower upper
    · exact case41_26_41 lower upper
    · exact case41_27_41 lower upper
  exact classify_band lower upper 41 14 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify42 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 42 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179691 h 42 a (42-14+a) shape box nodes moment := by
    interval_cases a
    · exact case42_6_34 lower upper
    · exact case42_7_35 lower upper
    · exact case42_8_36 lower upper
    · exact case42_9_37 lower upper
    · exact case42_10_38 lower upper
    · exact case42_11_39 lower upper
    · exact case42_12_40 lower upper
    · exact case42_13_41 lower upper
    · exact case42_14_42 lower upper
  have right (a : ℕ) (lo : 22 ≤ a) (hi : a ≤ 28) :
      PadeCutoff.excluded 179691 h 42 a 42 shape box nodes moment := by
    interval_cases a
    · exact case42_22_42 lower upper
    · exact case42_23_42 lower upper
    · exact case42_24_42 lower upper
    · exact case42_25_42 lower upper
    · exact case42_26_42 lower upper
    · exact case42_27_42 lower upper
    · exact case42_28_42 lower upper
  exact classify_band lower upper 42 14 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify43 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 43 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179691 h 43 a (43-14+a) shape box nodes moment := by
    interval_cases a
    · exact case43_6_35 lower upper
    · exact case43_7_36 lower upper
    · exact case43_8_37 lower upper
    · exact case43_9_38 lower upper
    · exact case43_10_39 lower upper
    · exact case43_11_40 lower upper
    · exact case43_12_41 lower upper
    · exact case43_13_42 lower upper
    · exact case43_14_43 lower upper
  have right (a : ℕ) (lo : 22 ≤ a) (hi : a ≤ 29) :
      PadeCutoff.excluded 179691 h 43 a 43 shape box nodes moment := by
    interval_cases a
    · exact case43_22_43 lower upper
    · exact case43_23_43 lower upper
    · exact case43_24_43 lower upper
    · exact case43_25_43 lower upper
    · exact case43_26_43 lower upper
    · exact case43_27_43 lower upper
    · exact case43_28_43 lower upper
    · exact case43_29_43 lower upper
  exact classify_band lower upper 43 14 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify44 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 44 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179691 h 44 a (44-14+a) shape box nodes moment := by
    interval_cases a
    · exact case44_5_35 lower upper
    · exact case44_6_36 lower upper
    · exact case44_7_37 lower upper
    · exact case44_8_38 lower upper
    · exact case44_9_39 lower upper
    · exact case44_10_40 lower upper
    · exact case44_11_41 lower upper
    · exact case44_12_42 lower upper
    · exact case44_13_43 lower upper
    · exact case44_14_44 lower upper
  have right (a : ℕ) (lo : 23 ≤ a) (hi : a ≤ 30) :
      PadeCutoff.excluded 179691 h 44 a 44 shape box nodes moment := by
    interval_cases a
    · exact case44_23_44 lower upper
    · exact case44_24_44 lower upper
    · exact case44_25_44 lower upper
    · exact case44_26_44 lower upper
    · exact case44_27_44 lower upper
    · exact case44_28_44 lower upper
    · exact case44_29_44 lower upper
    · exact case44_30_44 lower upper
  exact classify_band lower upper 44 14 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify46 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 46 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179691 h 46 a (46-14+a) shape box nodes moment := by
    interval_cases a
    · exact case46_5_37 lower upper
    · exact case46_6_38 lower upper
    · exact case46_7_39 lower upper
    · exact case46_8_40 lower upper
    · exact case46_9_41 lower upper
    · exact case46_10_42 lower upper
    · exact case46_11_43 lower upper
    · exact case46_12_44 lower upper
    · exact case46_13_45 lower upper
    · exact case46_14_46 lower upper
  have right (a : ℕ) (lo : 24 ≤ a) (hi : a ≤ 32) :
      PadeCutoff.excluded 179691 h 46 a 46 shape box nodes moment := by
    interval_cases a
    · exact case46_24_46 lower upper
    · exact case46_25_46 lower upper
    · exact case46_26_46 lower upper
    · exact case46_27_46 lower upper
    · exact case46_28_46 lower upper
    · exact case46_29_46 lower upper
    · exact case46_30_46 lower upper
    · exact case46_31_46 lower upper
    · exact case46_32_46 lower upper
  exact classify_band lower upper 46 14 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify48 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 48 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179691 h 48 a (48-15+a) shape box nodes moment := by
    interval_cases a
    · exact case48_5_38 lower upper
    · exact case48_6_39 lower upper
    · exact case48_7_40 lower upper
    · exact case48_8_41 lower upper
    · exact case48_9_42 lower upper
    · exact case48_10_43 lower upper
    · exact case48_11_44 lower upper
    · exact case48_12_45 lower upper
    · exact case48_13_46 lower upper
    · exact case48_14_47 lower upper
    · exact case48_15_48 lower upper
  have right (a : ℕ) (lo : 25 ≤ a) (hi : a ≤ 33) :
      PadeCutoff.excluded 179691 h 48 a 48 shape box nodes moment := by
    interval_cases a
    · exact case48_25_48 lower upper
    · exact case48_26_48 lower upper
    · exact case48_27_48 lower upper
    · exact case48_28_48 lower upper
    · exact case48_29_48 lower upper
    · exact case48_30_48 lower upper
    · exact case48_31_48 lower upper
    · exact case48_32_48 lower upper
    · exact case48_33_48 lower upper
  exact classify_band lower upper 48 15 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify50 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 50 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179691 h 50 a (50-15+a) shape box nodes moment := by
    interval_cases a
    · exact case50_5_40 lower upper
    · exact case50_6_41 lower upper
    · exact case50_7_42 lower upper
    · exact case50_8_43 lower upper
    · exact case50_9_44 lower upper
    · exact case50_10_45 lower upper
    · exact case50_11_46 lower upper
    · exact case50_12_47 lower upper
    · exact case50_13_48 lower upper
    · exact case50_14_49 lower upper
    · exact case50_15_50 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 35) :
      PadeCutoff.excluded 179691 h 50 a 50 shape box nodes moment := by
    interval_cases a
    · exact case50_26_50 lower upper
    · exact case50_27_50 lower upper
    · exact case50_28_50 lower upper
    · exact case50_29_50 lower upper
    · exact case50_30_50 lower upper
    · exact case50_31_50 lower upper
    · exact case50_32_50 lower upper
    · exact case50_33_50 lower upper
    · exact case50_34_50 lower upper
    · exact case50_35_50 lower upper
  exact classify_band lower upper 50 15 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify52 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 52 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179691 h 52 a (52-15+a) shape box nodes moment := by
    interval_cases a
    · exact case52_5_42 lower upper
    · exact case52_6_43 lower upper
    · exact case52_7_44 lower upper
    · exact case52_8_45 lower upper
    · exact case52_9_46 lower upper
    · exact case52_10_47 lower upper
    · exact case52_11_48 lower upper
    · exact case52_12_49 lower upper
    · exact case52_13_50 lower upper
    · exact case52_14_51 lower upper
    · exact case52_15_52 lower upper
  have right (a : ℕ) (lo : 27 ≤ a) (hi : a ≤ 37) :
      PadeCutoff.excluded 179691 h 52 a 52 shape box nodes moment := by
    interval_cases a
    · exact case52_27_52 lower upper
    · exact case52_28_52 lower upper
    · exact case52_29_52 lower upper
    · exact case52_30_52 lower upper
    · exact case52_31_52 lower upper
    · exact case52_32_52 lower upper
    · exact case52_33_52 lower upper
    · exact case52_34_52 lower upper
    · exact case52_35_52 lower upper
    · exact case52_36_52 lower upper
    · exact case52_37_52 lower upper
  exact classify_band lower upper 52 15 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify55 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 55 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179691 h 55 a (55-16+a) shape box nodes moment := by
    interval_cases a
    · exact case55_5_44 lower upper
    · exact case55_6_45 lower upper
    · exact case55_7_46 lower upper
    · exact case55_8_47 lower upper
    · exact case55_9_48 lower upper
    · exact case55_10_49 lower upper
    · exact case55_11_50 lower upper
    · exact case55_12_51 lower upper
    · exact case55_13_52 lower upper
    · exact case55_14_53 lower upper
    · exact case55_15_54 lower upper
    · exact case55_16_55 lower upper
  have right (a : ℕ) (lo : 28 ≤ a) (hi : a ≤ 39) :
      PadeCutoff.excluded 179691 h 55 a 55 shape box nodes moment := by
    interval_cases a
    · exact case55_28_55 lower upper
    · exact case55_29_55 lower upper
    · exact case55_30_55 lower upper
    · exact case55_31_55 lower upper
    · exact case55_32_55 lower upper
    · exact case55_33_55 lower upper
    · exact case55_34_55 lower upper
    · exact case55_35_55 lower upper
    · exact case55_36_55 lower upper
    · exact case55_37_55 lower upper
    · exact case55_38_55 lower upper
    · exact case55_39_55 lower upper
  exact classify_band lower upper 55 16 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify58 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 58 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179691 h 58 a (58-16+a) shape box nodes moment := by
    interval_cases a
    · exact case58_5_47 lower upper
    · exact case58_6_48 lower upper
    · exact case58_7_49 lower upper
    · exact case58_8_50 lower upper
    · exact case58_9_51 lower upper
    · exact case58_10_52 lower upper
    · exact case58_11_53 lower upper
    · exact case58_12_54 lower upper
    · exact case58_13_55 lower upper
    · exact case58_14_56 lower upper
    · exact case58_15_57 lower upper
    · exact case58_16_58 lower upper
  have right (a : ℕ) (lo : 30 ≤ a) (hi : a ≤ 42) :
      PadeCutoff.excluded 179691 h 58 a 58 shape box nodes moment := by
    interval_cases a
    · exact case58_30_58 lower upper
    · exact case58_31_58 lower upper
    · exact case58_32_58 lower upper
    · exact case58_33_58 lower upper
    · exact case58_34_58 lower upper
    · exact case58_35_58 lower upper
    · exact case58_36_58 lower upper
    · exact case58_37_58 lower upper
    · exact case58_38_58 lower upper
    · exact case58_39_58 lower upper
    · exact case58_40_58 lower upper
    · exact case58_41_58 lower upper
    · exact case58_42_58 lower upper
  exact classify_band lower upper 58 16 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify60 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 60 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179691 h 60 a (60-17+a) shape box nodes moment := by
    interval_cases a
    · exact case60_5_48 lower upper
    · exact case60_6_49 lower upper
    · exact case60_7_50 lower upper
    · exact case60_8_51 lower upper
    · exact case60_9_52 lower upper
    · exact case60_10_53 lower upper
    · exact case60_11_54 lower upper
    · exact case60_12_55 lower upper
    · exact case60_13_56 lower upper
    · exact case60_14_57 lower upper
    · exact case60_15_58 lower upper
    · exact case60_16_59 lower upper
    · exact case60_17_60 lower upper
  have right (a : ℕ) (lo : 31 ≤ a) (hi : a ≤ 43) :
      PadeCutoff.excluded 179691 h 60 a 60 shape box nodes moment := by
    interval_cases a
    · exact case60_31_60 lower upper
    · exact case60_32_60 lower upper
    · exact case60_33_60 lower upper
    · exact case60_34_60 lower upper
    · exact case60_35_60 lower upper
    · exact case60_36_60 lower upper
    · exact case60_37_60 lower upper
    · exact case60_38_60 lower upper
    · exact case60_39_60 lower upper
    · exact case60_40_60 lower upper
    · exact case60_41_60 lower upper
    · exact case60_42_60 lower upper
    · exact case60_43_60 lower upper
  exact classify_band lower upper 60 17 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify62 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 62 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179691 h 62 a (62-17+a) shape box nodes moment := by
    interval_cases a
    · exact case62_5_50 lower upper
    · exact case62_6_51 lower upper
    · exact case62_7_52 lower upper
    · exact case62_8_53 lower upper
    · exact case62_9_54 lower upper
    · exact case62_10_55 lower upper
    · exact case62_11_56 lower upper
    · exact case62_12_57 lower upper
    · exact case62_13_58 lower upper
    · exact case62_14_59 lower upper
    · exact case62_15_60 lower upper
    · exact case62_16_61 lower upper
    · exact case62_17_62 lower upper
  have right (a : ℕ) (lo : 32 ≤ a) (hi : a ≤ 45) :
      PadeCutoff.excluded 179691 h 62 a 62 shape box nodes moment := by
    interval_cases a
    · exact case62_32_62 lower upper
    · exact case62_33_62 lower upper
    · exact case62_34_62 lower upper
    · exact case62_35_62 lower upper
    · exact case62_36_62 lower upper
    · exact case62_37_62 lower upper
    · exact case62_38_62 lower upper
    · exact case62_39_62 lower upper
    · exact case62_40_62 lower upper
    · exact case62_41_62 lower upper
    · exact case62_42_62 lower upper
    · exact case62_43_62 lower upper
    · exact case62_44_62 lower upper
    · exact case62_45_62 lower upper
  exact classify_band lower upper 62 17 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify65 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 65 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179691 h 65 a (65-17+a) shape box nodes moment := by
    interval_cases a
    · exact case65_5_53 lower upper
    · exact case65_6_54 lower upper
    · exact case65_7_55 lower upper
    · exact case65_8_56 lower upper
    · exact case65_9_57 lower upper
    · exact case65_10_58 lower upper
    · exact case65_11_59 lower upper
    · exact case65_12_60 lower upper
    · exact case65_13_61 lower upper
    · exact case65_14_62 lower upper
    · exact case65_15_63 lower upper
    · exact case65_16_64 lower upper
    · exact case65_17_65 lower upper
  have right (a : ℕ) (lo : 33 ≤ a) (hi : a ≤ 48) :
      PadeCutoff.excluded 179691 h 65 a 65 shape box nodes moment := by
    interval_cases a
    · exact case65_33_65 lower upper
    · exact case65_34_65 lower upper
    · exact case65_35_65 lower upper
    · exact case65_36_65 lower upper
    · exact case65_37_65 lower upper
    · exact case65_38_65 lower upper
    · exact case65_39_65 lower upper
    · exact case65_40_65 lower upper
    · exact case65_41_65 lower upper
    · exact case65_42_65 lower upper
    · exact case65_43_65 lower upper
    · exact case65_44_65 lower upper
    · exact case65_45_65 lower upper
    · exact case65_46_65 lower upper
    · exact case65_47_65 lower upper
    · exact case65_48_65 lower upper
  exact classify_band lower upper 65 17 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify70 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 70 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 18 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179691 h 70 a (70-18+a) shape box nodes moment := by
    interval_cases a
    · exact case70_5_57 lower upper
    · exact case70_6_58 lower upper
    · exact case70_7_59 lower upper
    · exact case70_8_60 lower upper
    · exact case70_9_61 lower upper
    · exact case70_10_62 lower upper
    · exact case70_11_63 lower upper
    · exact case70_12_64 lower upper
    · exact case70_13_65 lower upper
    · exact case70_14_66 lower upper
    · exact case70_15_67 lower upper
    · exact case70_16_68 lower upper
    · exact case70_17_69 lower upper
    · exact case70_18_70 lower upper
  have right (a : ℕ) (lo : 36 ≤ a) (hi : a ≤ 52) :
      PadeCutoff.excluded 179691 h 70 a 70 shape box nodes moment := by
    interval_cases a
    · exact case70_36_70 lower upper
    · exact case70_37_70 lower upper
    · exact case70_38_70 lower upper
    · exact case70_39_70 lower upper
    · exact case70_40_70 lower upper
    · exact case70_41_70 lower upper
    · exact case70_42_70 lower upper
    · exact case70_43_70 lower upper
    · exact case70_44_70 lower upper
    · exact case70_45_70 lower upper
    · exact case70_46_70 lower upper
    · exact case70_47_70 lower upper
    · exact case70_48_70 lower upper
    · exact case70_49_70 lower upper
    · exact case70_50_70 lower upper
    · exact case70_51_70 lower upper
    · exact case70_52_70 lower upper
  exact classify_band lower upper 70 18 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify75 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 75 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 3 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 19 := by
  have left (a : ℕ) (lo : 3 < a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179691 h 75 a (75-19+a) shape box nodes moment := by
    interval_cases a
    · exact case75_4_60 lower upper
    · exact case75_5_61 lower upper
    · exact case75_6_62 lower upper
    · exact case75_7_63 lower upper
    · exact case75_8_64 lower upper
    · exact case75_9_65 lower upper
    · exact case75_10_66 lower upper
    · exact case75_11_67 lower upper
    · exact case75_12_68 lower upper
    · exact case75_13_69 lower upper
    · exact case75_14_70 lower upper
    · exact case75_15_71 lower upper
    · exact case75_16_72 lower upper
    · exact case75_17_74 lower upper
    · exact case75_18_74 lower upper
    · exact case75_19_75 lower upper
  have right (a : ℕ) (lo : 38 ≤ a) (hi : a ≤ 56) :
      PadeCutoff.excluded 179691 h 75 a 75 shape box nodes moment := by
    interval_cases a
    · exact case75_38_75 lower upper
    · exact case75_39_75 lower upper
    · exact case75_40_75 lower upper
    · exact case75_41_75 lower upper
    · exact case75_42_75 lower upper
    · exact case75_43_75 lower upper
    · exact case75_44_75 lower upper
    · exact case75_45_75 lower upper
    · exact case75_46_75 lower upper
    · exact case75_47_75 lower upper
    · exact case75_48_75 lower upper
    · exact case75_49_75 lower upper
    · exact case75_50_75 lower upper
    · exact case75_51_75 lower upper
    · exact case75_52_75 lower upper
    · exact case75_53_75 lower upper
    · exact case75_54_75 lower upper
    · exact case75_55_75 lower upper
    · exact case75_56_75 lower upper
  exact classify_band lower upper 75 19 3 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

theorem classify80 {h : ℕ} (lower : 2291 ≤ h) (upper : h ≤ 2645) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 80 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 3 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 20 := by
  have left (a : ℕ) (lo : 3 < a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179691 h 80 a (80-20+a) shape box nodes moment := by
    interval_cases a
    · exact case80_4_64 lower upper
    · exact case80_5_65 lower upper
    · exact case80_6_66 lower upper
    · exact case80_7_67 lower upper
    · exact case80_8_68 lower upper
    · exact case80_9_69 lower upper
    · exact case80_10_70 lower upper
    · exact case80_11_71 lower upper
    · exact case80_12_72 lower upper
    · exact case80_13_74 lower upper
    · exact case80_14_74 lower upper
    · exact case80_15_75 lower upper
    · exact case80_16_76 lower upper
    · exact case80_17_77 lower upper
    · exact case80_18_78 lower upper
    · exact case80_19_79 lower upper
    · exact case80_20_80 lower upper
  have right (a : ℕ) (lo : 41 ≤ a) (hi : a ≤ 60) :
      PadeCutoff.excluded 179691 h 80 a 80 shape box nodes moment := by
    interval_cases a
    · exact case80_41_80 lower upper
    · exact case80_42_80 lower upper
    · exact case80_43_80 lower upper
    · exact case80_44_80 lower upper
    · exact case80_45_80 lower upper
    · exact case80_46_80 lower upper
    · exact case80_47_80 lower upper
    · exact case80_48_80 lower upper
    · exact case80_49_80 lower upper
    · exact case80_50_80 lower upper
    · exact case80_51_80 lower upper
    · exact case80_52_80 lower upper
    · exact case80_53_80 lower upper
    · exact case80_54_80 lower upper
    · exact case80_55_80 lower upper
    · exact case80_56_80 lower upper
    · exact case80_57_80 lower upper
    · exact case80_58_80 lower upper
    · exact case80_59_80 lower upper
    · exact case80_60_80 lower upper
  exact classify_band lower upper 80 20 3 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole large

end Koala6974.Band74U.SpreadWide

namespace Koala6974.Band74U.Packet391k
noncomputable section
open Finset
open K1 (K)
open K1_14 (Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family OnSurface word)

/-- Prefix packet with terminal pass on `SpreadWide.shape = ⟨2978, 4145, 900, 391000⟩`. -/
structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (fee ord seed e v : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, TerminalBanks.Pass Crt (word M) 179691 SpreadWide.shape q
  degree_cap : projected.natDegree ≤ e
  seed_cap : K1_14_4.seedDegree projected ≤ v
  bill : paid.card + ord * projected.natDegree + seed * K1_14_4.seedDegree projected ≤ fee
  cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ q ∈ parents, OnSurface F q z

end
end Koala6974.Band74U.Packet391k

namespace Koala6974.Band74U.Classification
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open Research6969.TransitionClassification (agreement)

/-- Low-band classification table on `e ≥ 28` (29 bands, interval `[2291, 2645]`, `U = 391000`):
  `b = 0`: `e ≥ 28` → `graphDegree ≤ 7`, `content = 12`
  `b = 1`: `e ≥ 29` → `graphDegree ≤ 7`, `content = 13`
  `b = 2`: `e ≥ 30` → `graphDegree ≤ 6`, `content = 13`
  `b = 3`: `e ≥ 31` → `graphDegree ≤ 6`, `content = 13`
  `b = 4`: `e ≥ 32` → `graphDegree ≤ 6`, `content = 13`
  `b = 5`: `e ≥ 33` → `graphDegree ≤ 6`, `content = 13`
  `b = 6`: `e ≥ 34` → `graphDegree ≤ 5`, `content = 13`
  `b = 7`: `e ≥ 35` → `graphDegree ≤ 5`, `content = 13`
  `b = 8`: `e ≥ 36` → `graphDegree ≤ 5`, `content = 13`
  `b = 9`: `e ≥ 37` → `graphDegree ≤ 5`, `content = 13`
  `b = 10`: `e ≥ 38` → `graphDegree ≤ 5`, `content = 13`
  `b = 11`: `e ≥ 39` → `graphDegree ≤ 5`, `content = 13`
  `b = 12`: `e ≥ 40` → `graphDegree ≤ 5`, `content = 14`
  `b = 13`: `e ≥ 41` → `graphDegree ≤ 5`, `content = 14`
  `b = 14`: `e ≥ 42` → `graphDegree ≤ 5`, `content = 14`
  `b = 15`: `e ≥ 43` → `graphDegree ≤ 5`, `content = 14`
  `b = 16`: `e ≥ 44` → `graphDegree ≤ 4`, `content = 14`
  `b = 17`: `e ≥ 46` → `graphDegree ≤ 4`, `content = 14`
  `b = 18`: `e ≥ 48` → `graphDegree ≤ 4`, `content = 15`
  `b = 19`: `e ≥ 50` → `graphDegree ≤ 4`, `content = 15`
  `b = 20`: `e ≥ 52` → `graphDegree ≤ 4`, `content = 15`
  `b = 21`: `e ≥ 55` → `graphDegree ≤ 4`, `content = 16`
  `b = 22`: `e ≥ 58` → `graphDegree ≤ 4`, `content = 16`
  `b = 23`: `e ≥ 60` → `graphDegree ≤ 4`, `content = 17`
  `b = 24`: `e ≥ 62` → `graphDegree ≤ 4`, `content = 17`
  `b = 25`: `e ≥ 65` → `graphDegree ≤ 4`, `content = 17`
  `b = 26`: `e ≥ 70` → `graphDegree ≤ 4`, `content = 18`
  `b = 27`: `e ≥ 75` → `graphDegree ≤ 3`, `content = 19`
  `b = 28`: `e ≥ 80` → `graphDegree ≤ 3`, `content = 20`
-/
def NB : ℕ := 29

def gradeN : ℕ → ℕ
  | 0 => 28
  | 1 => 29
  | 2 => 30
  | 3 => 31
  | 4 => 32
  | 5 => 33
  | 6 => 34
  | 7 => 35
  | 8 => 36
  | 9 => 37
  | 10 => 38
  | 11 => 39
  | 12 => 40
  | 13 => 41
  | 14 => 42
  | 15 => 43
  | 16 => 44
  | 17 => 46
  | 18 => 48
  | 19 => 50
  | 20 => 52
  | 21 => 55
  | 22 => 58
  | 23 => 60
  | 24 => 62
  | 25 => 65
  | 26 => 70
  | 27 => 75
  | _ => 80
def grade (b : Fin 29) : ℕ := gradeN b.val

def contentN : ℕ → ℕ
  | 0 => 12
  | 1 => 13
  | 2 => 13
  | 3 => 13
  | 4 => 13
  | 5 => 13
  | 6 => 13
  | 7 => 13
  | 8 => 13
  | 9 => 13
  | 10 => 13
  | 11 => 13
  | 12 => 14
  | 13 => 14
  | 14 => 14
  | 15 => 14
  | 16 => 14
  | 17 => 14
  | 18 => 15
  | 19 => 15
  | 20 => 15
  | 21 => 16
  | 22 => 16
  | 23 => 17
  | 24 => 17
  | 25 => 17
  | 26 => 18
  | 27 => 19
  | _ => 20
def content (b : Fin 29) : ℕ := contentN b.val

def maxGraphN : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 6
  | 3 => 6
  | 4 => 6
  | 5 => 6
  | 6 => 5
  | 7 => 5
  | 8 => 5
  | 9 => 5
  | 10 => 5
  | 11 => 5
  | 12 => 5
  | 13 => 5
  | 14 => 5
  | 15 => 5
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 3
  | _ => 3
def maxGraph (b : Fin 29) : ℕ := maxGraphN b.val

def band (e : ℕ) : Fin 29 :=
  if e < 29 then ⟨0, by decide⟩
  else if e < 30 then ⟨1, by decide⟩
  else if e < 31 then ⟨2, by decide⟩
  else if e < 32 then ⟨3, by decide⟩
  else if e < 33 then ⟨4, by decide⟩
  else if e < 34 then ⟨5, by decide⟩
  else if e < 35 then ⟨6, by decide⟩
  else if e < 36 then ⟨7, by decide⟩
  else if e < 37 then ⟨8, by decide⟩
  else if e < 38 then ⟨9, by decide⟩
  else if e < 39 then ⟨10, by decide⟩
  else if e < 40 then ⟨11, by decide⟩
  else if e < 41 then ⟨12, by decide⟩
  else if e < 42 then ⟨13, by decide⟩
  else if e < 43 then ⟨14, by decide⟩
  else if e < 44 then ⟨15, by decide⟩
  else if e < 46 then ⟨16, by decide⟩
  else if e < 48 then ⟨17, by decide⟩
  else if e < 50 then ⟨18, by decide⟩
  else if e < 52 then ⟨19, by decide⟩
  else if e < 55 then ⟨20, by decide⟩
  else if e < 58 then ⟨21, by decide⟩
  else if e < 60 then ⟨22, by decide⟩
  else if e < 62 then ⟨23, by decide⟩
  else if e < 65 then ⟨24, by decide⟩
  else if e < 70 then ⟨25, by decide⟩
  else if e < 75 then ⟨26, by decide⟩
  else if e < 80 then ⟨27, by decide⟩
  else ⟨28, by decide⟩

theorem band_top {e : ℕ} (h : 80 ≤ e) : band e = ⟨28, by decide⟩ := by
  unfold band; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lower_bound {e : ℕ} (h : 28 ≤ e) : grade (band e) ≤ e := by
  rcases Nat.lt_or_ge e 80 with hl | hl
  · interval_cases e <;> decide
  · rw [band_top hl]; exact hl

theorem classify {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2291 ≤ h) (hi : h ≤ 2645) (b : Fin 29) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : grade b ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧
      G.graphDegree ≤ maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  fin_cases b
  · exact SpreadWide.classify28 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify29 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify30 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify31 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify32 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify33 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify34 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify35 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify36 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify37 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify38 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify39 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify40 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify41 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify42 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify43 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify44 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify46 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify48 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify50 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify52 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify55 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify58 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify60 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify62 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify65 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify70 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify75 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify80 lo hi Crt word S live geo pass whole (large.trans' (by decide))

theorem graph_above {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2291 ≤ h) (hi : h ≤ 2645) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 28 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧
      G.graphDegree ≤ maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end
end Koala6974.Band74U.Classification

end Band74U
