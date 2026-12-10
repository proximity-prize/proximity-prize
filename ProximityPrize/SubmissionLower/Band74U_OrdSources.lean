import ProximityPrize.SubmissionLower.Opt6972FastCover_74
import ProximityPrize.SubmissionLower.Band74U_OrdCore
import ProximityPrize.SubmissionLower.Band74U_O2Small
import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74

namespace Band74U

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6974.Band74U.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74U.OrdinaryBounds (Source)
open Koala6974.Band74U.OrdinaryRoute (Context Region Matches Done)
open Koala6974.Band74U.Order2Small (smallCap seed_zero_card_le_60)
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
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

private theorem bank_2808_3906_854 (u : ℕ) : P3_7_1.BankOK ⟨⟨2808,3906,854,u⟩,669724928901120,6440035562832⟩ :=
  bank_ok 2808 3906 854 u 669724928901120 6440035562832 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2913_4045_897 (u : ℕ) : P3_7_1.BankOK ⟨⟨2913,4045,897,u⟩,754736031072256,7488345307134⟩ :=
  bank_ok 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2924_4062_893 (u : ℕ) : P3_7_1.BankOK ⟨⟨2924,4062,893,u⟩,758553969950720,7563813743010⟩ :=
  bank_ok 2924 4062 893 u 758553969950720 7563813743010 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2955_4109_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2955,4109,900,u⟩,781296308060160,7897067162757⟩ :=
  bank_ok 2955 4109 900 u 781296308060160 7897067162757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def order2Check (m : JointLedger.Book) (g : ℕ) (r : Region) (sHi : ℕ) : Bool :=
  let off := r.content - r.graph
  decide (r.content < r.gradeLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (OrdinaryLedger.due m g off r.gradeLo g m.seedMass true (smallCap r.graph sHi : ℕ) 0 0 ≤
    Koala6974.Band74U.OrdinaryCell.target)

theorem order2_small {m : JointLedger.Book} {g : ℕ} (r : Region) (sHi : ℕ)
    (hhi : r.highSeed = some sHi)
    (ha2 : 2 ≤ r.graph) (ha7 : r.graph ≤ 7) (hs1 : 1 ≤ sHi) (hs30 : sHi ≤ 35)
    (hok : order2Check m g r sHi = true) :
    Done 2291 2645 m g r := by
  intro x hx
  obtain ⟨hloG, _hhiG, hct, hdeg, _hlowS, hupS⟩ := hx
  simp only [order2Check, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hthresh, hgc, hoffSmall, hoffChar⟩, hpaid⟩ := hok
  obtain ⟨onEq, J, seen, off, offBound, _total⟩ :=
    NearTerminal.partition x.packet.geo x.projected r.content (hthresh.trans_le hloG)
      x.native x.primitive (hct ▸ x.control)
  obtain ⟨S⟩ := OffFirst.parts x.family x.packet.parents x.native.poly (Or.inl x.projected)
    (Or.inl seen.1) off (Koala6974.Band74U.OrdinaryCell.remaining_marks391 x.packet)
  have hsafe : x.model.overhead.toNat ≤ 2645 := x.highHeight.trans (by decide)
  have hwithin : S.onLabels ⊆ x.labels := S.onSub.trans Finset.sdiff_subset
  have hcover := Koala6974.Band74U.OrdinaryCell.owners391 x.packet x.native S
  have hytop : onEq.natDegree ≤ x.packet.projected.natDegree :=
    NearTerminal.subset_degree (Finset.filter_subset ..) seen.1 x.projected
  have htopDiv : onEq ∣ x.packet.projected :=
    NativeOrdinateMass.divides_of_member seen.1 (fun q h => x.projected.vanishes q (Finset.mem_filter.mp h).1)
  have htopSeed : K1_14_4.seedDegree onEq ≤ m.seedMass :=
    ((JointProjection.remainder (Or.inl x.projected) htopDiv).2).trans x.packet.seed_cap
  have hyg : S.onEq.natDegree ≤ g :=
    ((Polynomial.natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans hytop).trans x.packet.degree_cap
  have hvz : K1_14_4.seedDegree S.onEq ≤ m.seedMass :=
    ((JointProjection.remainder (Or.inl seen.1) S.divides).2).trans htopSeed
  rw [hdeg] at offBound
  have hnoPole : ∀ j i, (x.poles.block j).eval (K1_14_1.nodeL i) ≠ 0 := by
    intro j i h0
    apply x.nodes i
    have hmul : K1_14_1.poleProduct x.poles = x.poles.block 0 * x.poles.block 1 := rfl
    rw [hmul, Polynomial.eval_mul]
    fin_cases j
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
  have hcard : S.onLabels.card ≤ smallCap r.graph sHi :=
    seed_zero_card_le_60 x.family hwithin x.crt x.lowHeight x.highHeight hnoPole x.residues
      ha2 ha7 hs1 hs30 (Research6969.OrdinaryCell.native_prime x.native x.primitive)
      (NativeGraphMarks.slope_degree x.native x.primitive)
      ((HelperWeightCap.native_degree x.native x.primitive).trans hdeg)
      (hupS sHi hhi)
      (fun z hz => by obtain ⟨q, _, hit, atQ⟩ := hcover z hz; exact atQ x.native.poly hit)
  have hfee := Koala6974.Band74U.OrdinaryCell.invoice391 x.packet x.native S hsafe hgc off offBound hoffSmall hoffChar
    hloG hyg hvz true (smallCap r.graph sHi : ℕ) 0 0 (by
      have hpos : (0 : ℤ) ≤ (g : ℤ) ^ 2 := sq_nonneg _
      have hcardZ : (S.onLabels.card : ℤ) ≤ (smallCap r.graph sHi : ℤ) := by exact_mod_cast hcard
      linarith only [hcardZ, hpos])
  exact_mod_cast hfee.trans hpaid

theorem power_rect_le {first last m g} (r : Region) (eBase wt long short : ℕ) {ends : List ℕ}
    (hbase : eBase ≤ r.gradeLo)
    (floor : wt ≤ Koala6974.Band74U.OrdinaryRoute.baseline last r.graph) (within : long + short ≤ 391000)
    (cert : PhysicalWindow.Cover (Koala6974.Band74U.RectPower.Positive
      (Koala6974.Band74U.RectPower.entry391k eBase r.graph (r.content - r.graph) r.lowSeed wt long short))
      last first ends)
    (large : 0 < eBase) (many : 2 * r.graph - 1 < eBase - (r.content - r.graph))
    (fits : r.graph ≤ r.content) :
    Done first last m g r := by
  intro x hx
  exact Koala6974.Band74U.OrdinaryRoute.power_rect
    ⟨eBase, r.gradeHi, r.content, r.graph, r.lowSeed, r.highSeed⟩ wt long short
    floor within cert large many fits x
    ⟨hbase.trans hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩

private def req_src_0 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,91,2,1,256851,26⟩
def src_0 : Source 2291 2645 := .rect req_src_0 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_1 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,30,3,1,385277,15⟩
def src_1 : Source 2291 2645 := .rect req_src_1 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_2 : Request := ⟨⟨⟨2955,4109,900,391000⟩,781296308060160,7897067162757⟩,46,4,1,513703,22⟩
def src_2 : Source 2291 2645 := .tri req_src_2 ⟨bank_2955_4109_900 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_3 : Request := ⟨⟨⟨2955,4109,900,391000⟩,781296308060160,7897067162757⟩,80,5,1,642129,19⟩
def src_3 : Source 2291 2645 := .tri req_src_3 ⟨bank_2955_4109_900 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2347, 2469, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_4 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,111,6,1,770555,16⟩
def src_4 : Source 2291 2645 := .tri req_src_4 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_5 : Request := ⟨⟨⟨2955,4109,900,391000⟩,781296308060160,7897067162757⟩,138,7,1,898981,14⟩
def src_5 : Source 2291 2645 := .tri req_src_5 ⟨bank_2955_4109_900 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2497, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_6 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,85,2,1,256851,25⟩
def src_6 : Source 2291 2645 := .rect req_src_6 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_7 : Request := ⟨⟨⟨2924,4062,893,150000⟩,758553969950720,7563813743010⟩,80,2,1,256851,25⟩
def src_7 : Source 2291 2645 := .rect req_src_7 10000 ⟨bank_2924_4062_893 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2538, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_8 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,73,2,1,256851,25⟩
def src_8 : Source 2291 2645 := .rect req_src_8 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2343, 2456, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_9 : Request := ⟨⟨⟨2924,4062,893,70000⟩,758553969950720,7563813743010⟩,15,3,1,385277,29⟩
def src_9 : Source 2291 2645 := .tri req_src_9 ⟨bank_2924_4062_893 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2538, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_10 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,13,3,1,385277,29⟩
def src_10 : Source 2291 2645 := .tri req_src_10 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_11 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,32,3,1,385277,17⟩
def src_11 : Source 2291 2645 := .rect req_src_11 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2317, 2374, 2548, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_12 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,27,3,1,385277,34⟩
def src_12 : Source 2291 2645 := .tri req_src_12 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_13 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,23,3,1,385277,34⟩
def src_13 : Source 2291 2645 := .tri req_src_13 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2465, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_14 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,118,3,1,385277,32⟩
def src_14 : Source 2291 2645 := .rect req_src_14 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2343, 2456, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_15 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,114,3,1,385277,32⟩
def src_15 : Source 2291 2645 := .rect req_src_15 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_16 : Request := ⟨⟨⟨2955,4109,900,130000⟩,781296308060160,7897067162757⟩,38,4,1,513703,22⟩
def src_16 : Source 2291 2645 := .tri req_src_16 ⟨bank_2955_4109_900 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2466, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_17 : Request := ⟨⟨⟨2924,4062,893,95000⟩,758553969950720,7563813743010⟩,33,4,1,513703,22⟩
def src_17 : Source 2291 2645 := .tri req_src_17 ⟨bank_2924_4062_893 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2551, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_18 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,27,4,1,513703,22⟩
def src_18 : Source 2291 2645 := .tri req_src_18 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_19 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,68,4,1,513703,20⟩
def src_19 : Source 2291 2645 := .rect req_src_19 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2395, 2619, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_20 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,60,4,1,513703,20⟩
def src_20 : Source 2291 2645 := .rect req_src_20 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2537, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_21 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,58,4,1,513703,39⟩
def src_21 : Source 2291 2645 := .tri req_src_21 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2465, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_22 : Request := ⟨⟨⟨2924,4062,893,70000⟩,758553969950720,7563813743010⟩,58,4,1,513703,39⟩
def src_22 : Source 2291 2645 := .tri req_src_22 ⟨bank_2924_4062_893 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_23 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,57,4,1,513703,39⟩
def src_23 : Source 2291 2645 := .tri req_src_23 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2299, 2320, 2384, 2579, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_24 : Request := ⟨⟨⟨2955,4109,900,240000⟩,781296308060160,7897067162757⟩,76,5,1,642129,19⟩
def src_24 : Source 2291 2645 := .tri req_src_24 ⟨bank_2955_4109_900 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_25 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,67,5,1,642129,19⟩
def src_25 : Source 2291 2645 := .tri req_src_25 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2497, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_26 : Request := ⟨⟨⟨2924,4062,893,95000⟩,758553969950720,7563813743010⟩,59,5,1,642129,19⟩
def src_26 : Source 2291 2645 := .tri req_src_26 ⟨bank_2924_4062_893 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2383, 2582, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_27 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,167,5,1,642129,54⟩
def src_27 : Source 2291 2645 := .rect req_src_27 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2342, 2452, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_28 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,76,2,1,256851,23⟩
def src_28 : Source 2291 2645 := .rect req_src_28 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2412, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_29 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,74,2,1,256851,23⟩
def src_29 : Source 2291 2645 := .rect req_src_29 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_30 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,70,2,1,256851,23⟩
def src_30 : Source 2291 2645 := .rect req_src_30 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2395, 2619, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_31 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,62,2,1,256851,23⟩
def src_31 : Source 2291 2645 := .rect req_src_31 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2537, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_32 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,48,2,1,256851,46⟩
def src_32 : Source 2291 2645 := .tri req_src_32 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2465, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_33 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,121,2,1,256851,34⟩
def src_33 : Source 2291 2645 := .rect req_src_33 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2412, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_34 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,10,3,1,385277,28⟩
def src_34 : Source 2291 2645 := .tri req_src_34 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2319, 2386, 2591, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_35 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,19,3,1,385277,31⟩
def src_35 : Source 2291 2645 := .tri req_src_35 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2342, 2452, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_36 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,35,3,1,385277,37⟩
def src_36 : Source 2291 2645 := .tri req_src_36 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_37 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,32,3,1,385277,37⟩
def src_37 : Source 2291 2645 := .tri req_src_37 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_38 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,74,3,1,385277,24⟩
def src_38 : Source 2291 2645 := .rect req_src_38 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2343, 2456, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_39 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,62,3,1,385277,48⟩
def src_39 : Source 2291 2645 := .tri req_src_39 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2317, 2375, 2551, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_40 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,81,3,1,385277,57⟩
def src_40 : Source 2291 2645 := .tri req_src_40 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2330, 2415, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_41 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,109,3,1,385277,29⟩
def src_41 : Source 2291 2645 := .rect req_src_41 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2343, 2455, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_42 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,95,3,1,385277,29⟩
def src_42 : Source 2291 2645 := .rect req_src_42 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_43 : Request := ⟨⟨⟨2924,4062,893,95000⟩,758553969950720,7563813743010⟩,43,4,1,513703,29⟩
def src_43 : Source 2291 2645 := .tri req_src_43 ⟨bank_2924_4062_893 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2551, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_44 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,40,4,1,513703,29⟩
def src_44 : Source 2291 2645 := .tri req_src_44 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_45 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,34,4,1,513703,29⟩
def src_45 : Source 2291 2645 := .tri req_src_45 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_46 : Request := ⟨⟨⟨2924,4062,893,70000⟩,758553969950720,7563813743010⟩,52,4,1,513703,36⟩
def src_46 : Source 2291 2645 := .tri req_src_46 ⟨bank_2924_4062_893 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2383, 2582, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_47 : Request := ⟨⟨⟨2924,4062,893,50000⟩,758553969950720,7563813743010⟩,49,4,1,513703,36⟩
def src_47 : Source 2291 2645 := .tri req_src_47 ⟨bank_2924_4062_893 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2319, 2386, 2592, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_48 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,42,4,1,513703,36⟩
def src_48 : Source 2291 2645 := .tri req_src_48 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2317, 2375, 2552, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_49 : Request := ⟨⟨⟨2924,4062,893,50000⟩,758553969950720,7563813743010⟩,64,4,1,513703,43⟩
def src_49 : Source 2291 2645 := .tri req_src_49 ⟨bank_2924_4062_893 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2551, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_50 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,59,4,1,513703,43⟩
def src_50 : Source 2291 2645 := .tri req_src_50 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2465, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_51 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,75,4,1,513703,48⟩
def src_51 : Source 2291 2645 := .tri req_src_51 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_52 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,70,4,1,513703,48⟩
def src_52 : Source 2291 2645 := .tri req_src_52 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_53 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,80,4,1,513703,53⟩
def src_53 : Source 2291 2645 := .tri req_src_53 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2455, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_54 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,106,4,1,513703,27⟩
def src_54 : Source 2291 2645 := .rect req_src_54 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_55 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,129,4,1,513703,36⟩
def src_55 : Source 2291 2645 := .rect req_src_55 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2342, 2452, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_56 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,121,4,1,513703,36⟩
def src_56 : Source 2291 2645 := .rect req_src_56 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_57 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,34,2,1,256851,17⟩
def src_57 : Source 2291 2645 := .rect req_src_57 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_58 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,21,2,1,256851,17⟩
def src_58 : Source 2291 2645 := .rect req_src_58 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2342, 2452, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_59 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,16,3,1,385277,30⟩
def src_59 : Source 2291 2645 := .tri req_src_59 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_60 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,24,3,1,385277,33⟩
def src_60 : Source 2291 2645 := .tri req_src_60 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_61 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,20,3,1,385277,33⟩
def src_61 : Source 2291 2645 := .tri req_src_61 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2330, 2415, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_62 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,38,3,1,385277,16⟩
def src_62 : Source 2291 2645 := .rect req_src_62 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_63 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,45,3,1,385277,17⟩
def src_63 : Source 2291 2645 := .rect req_src_63 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2360, 2509, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_64 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,35,3,1,385277,38⟩
def src_64 : Source 2291 2645 := .tri req_src_64 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_65 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,59,3,1,385277,19⟩
def src_65 : Source 2291 2645 := .rect req_src_65 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_66 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,37,3,1,385277,38⟩
def src_66 : Source 2291 2645 := .tri req_src_66 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2319, 2386, 2591, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_67 : Request := ⟨⟨⟨2924,4062,893,391000⟩,758553969950720,7563813743010⟩,20,3,1,385277,14⟩
def src_67 : Source 2291 2645 := .rect req_src_67 10000 ⟨bank_2924_4062_893 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2383, 2582, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_68 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,8,3,1,385277,27⟩
def src_68 : Source 2291 2645 := .tri req_src_68 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_69 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,50,5,1,642129,19⟩
def src_69 : Source 2291 2645 := .tri req_src_69 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_70 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,68,2,1,256851,22⟩
def src_70 : Source 2291 2645 := .rect req_src_70 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2591, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_71 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,65,2,1,256851,22⟩
def src_71 : Source 2291 2645 := .rect req_src_71 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2317, 2375, 2551, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_72 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,56,2,1,256851,22⟩
def src_72 : Source 2291 2645 := .rect req_src_72 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_73 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,42,2,1,256851,44⟩
def src_73 : Source 2291 2645 := .tri req_src_73 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_74 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,110,2,1,256851,32⟩
def src_74 : Source 2291 2645 := .rect req_src_74 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_75 : Request := ⟨⟨⟨2924,4062,893,391000⟩,758553969950720,7563813743010⟩,79,5,1,642129,18⟩
def src_75 : Source 2291 2645 := .tri req_src_75 ⟨bank_2924_4062_893 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2538, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_76 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,66,3,1,385277,21⟩
def src_76 : Source 2291 2645 := .rect req_src_76 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2360, 2509, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_77 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,177,4,1,513703,63⟩
def src_77 : Source 2291 2645 := .rect req_src_77 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2359, 2506, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_78 : Request := ⟨⟨⟨2913,4045,897,240000⟩,754736031072256,7488345307134⟩,75,5,1,642129,18⟩
def src_78 : Source 2291 2645 := .tri req_src_78 ⟨bank_2913_4045_897 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_79 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,66,5,1,642129,18⟩
def src_79 : Source 2291 2645 := .tri req_src_79 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_80 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,187,5,1,642129,75⟩
def src_80 : Source 2291 2645 := .rect req_src_80 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2412, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_81 : Request := ⟨⟨⟨2955,4109,900,240000⟩,781296308060160,7897067162757⟩,106,6,1,770555,16⟩
def src_81 : Source 2291 2645 := .tri req_src_81 ⟨bank_2955_4109_900 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2497, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_82 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,95,6,1,770555,16⟩
def src_82 : Source 2291 2645 := .tri req_src_82 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2317, 2375, 2552, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_83 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,187,6,1,770555,150⟩
def src_83 : Source 2291 2645 := .tri req_src_83 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2319, 2386, 2591, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_84 : Request := ⟨⟨⟨2913,4045,897,95000⟩,754736031072256,7488345307134⟩,59,5,1,642129,18⟩
def src_84 : Source 2291 2645 := .tri req_src_84 ⟨bank_2913_4045_897 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2330, 2415, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_85 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,164,5,1,642129,52⟩
def src_85 : Source 2291 2645 := .rect req_src_85 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_86 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,62,2,1,256851,21⟩
def src_86 : Source 2291 2645 := .rect req_src_86 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2537, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_87 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,58,2,1,256851,21⟩
def src_87 : Source 2291 2645 := .rect req_src_87 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2590, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_88 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,50,2,1,256851,21⟩
def src_88 : Source 2291 2645 := .rect req_src_88 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2360, 2509, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_89 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,36,2,1,256851,42⟩
def src_89 : Source 2291 2645 := .tri req_src_89 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2383, 2581, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_90 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,44,3,1,385277,41⟩
def src_90 : Source 2291 2645 := .tri req_src_90 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2330, 2415, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_91 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,71,3,1,385277,52⟩
def src_91 : Source 2291 2645 := .tri req_src_91 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2317, 2374, 2548, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_92 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,95,3,1,385277,26⟩
def src_92 : Source 2291 2645 := .rect req_src_92 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_93 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,78,4,1,513703,52⟩
def src_93 : Source 2291 2645 := .tri req_src_93 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2465, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_94 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,98,4,1,513703,61⟩
def src_94 : Source 2291 2645 := .tri req_src_94 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_95 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,94,4,1,513703,61⟩
def src_95 : Source 2291 2645 := .tri req_src_95 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2329, 2412, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_96 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,26,2,1,256851,16⟩
def src_96 : Source 2291 2645 := .rect req_src_96 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2330, 2415, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_97 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,12,2,1,256851,16⟩
def src_97 : Source 2291 2645 := .rect req_src_97 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_98 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,45,2,1,256851,19⟩
def src_98 : Source 2291 2645 := .rect req_src_98 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2412, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_99 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,160,2,1,256851,52⟩
def src_99 : Source 2291 2645 := .rect req_src_99 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2411, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_100 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,54,4,1,513703,38⟩
def src_100 : Source 2291 2645 := .tri req_src_100 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2396, 2622, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_101 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,183,4,1,513703,71⟩
def src_101 : Source 2291 2645 := .rect req_src_101 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2343, 2456, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_102 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,33,2,1,256851,41⟩
def src_102 : Source 2291 2645 := .tri req_src_102 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_103 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,107,2,1,256851,31⟩
def src_103 : Source 2291 2645 := .rect req_src_103 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2330, 2415, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_104 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,52,2,1,256851,20⟩
def src_104 : Source 2291 2645 := .rect req_src_104 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2330, 2415, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_105 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,43,2,1,256851,20⟩
def src_105 : Source 2291 2645 := .rect req_src_105 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2395, 2619, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_106 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,30,2,1,256851,40⟩
def src_106 : Source 2291 2645 := .tri req_src_106 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_107 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,144,2,1,256851,43⟩
def src_107 : Source 2291 2645 := .rect req_src_107 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2412, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_108 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,22,3,1,385277,32⟩
def src_108 : Source 2291 2645 := .tri req_src_108 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_109 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,16,3,1,385277,32⟩
def src_109 : Source 2291 2645 := .tri req_src_109 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2395, 2619, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_110 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,36,2,1,256851,19⟩
def src_110 : Source 2291 2645 := .rect req_src_110 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2591, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_111 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,24,2,1,256851,38⟩
def src_111 : Source 2291 2645 := .tri req_src_111 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2299, 2320, 2384, 2579, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_112 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,103,2,1,256851,29⟩
def src_112 : Source 2291 2645 := .rect req_src_112 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_113 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,99,2,1,256851,29⟩
def src_113 : Source 2291 2645 := .rect req_src_113 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2537, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_114 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,83,3,1,385277,58⟩
def src_114 : Source 2291 2645 := .tri req_src_114 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2317, 2375, 2551, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_115 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,44,4,1,513703,37⟩
def src_115 : Source 2291 2645 := .tri req_src_115 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_116 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,61,4,1,513703,44⟩
def src_116 : Source 2291 2645 := .tri req_src_116 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_117 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,74,4,1,513703,50⟩
def src_117 : Source 2291 2645 := .tri req_src_117 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_118 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,95,4,1,513703,59⟩
def src_118 : Source 2291 2645 := .tri req_src_118 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2329, 2412, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_119 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,90,4,1,513703,59⟩
def src_119 : Source 2291 2645 := .tri req_src_119 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2395, 2618, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_120 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,153,3,1,385277,47⟩
def src_120 : Source 2291 2645 := .rect req_src_120 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_121 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,187,4,1,513703,75⟩
def src_121 : Source 2291 2645 := .rect req_src_121 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2383, 2581, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_122 : Request := ⟨⟨⟨2924,4062,893,240000⟩,758553969950720,7563813743010⟩,131,7,1,898981,15⟩
def src_122 : Source 2291 2645 := .tri req_src_122 ⟨bank_2924_4062_893 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2396, 2623, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_123 : Request := ⟨⟨⟨2955,4109,900,240000⟩,781296308060160,7897067162757⟩,132,7,1,898981,15⟩
def src_123 : Source 2291 2645 := .tri req_src_123 ⟨bank_2955_4109_900 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2370, 2542, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_124 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,119,7,1,898981,15⟩
def src_124 : Source 2291 2645 := .tri req_src_124 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2319, 2386, 2591, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_125 : Request := ⟨⟨⟨2913,4045,897,95000⟩,754736031072256,7488345307134⟩,274,7,1,898981,650⟩
def src_125 : Source 2291 2645 := .tri req_src_125 ⟨bank_2913_4045_897 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2395, 2619, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_126 : Request := ⟨⟨⟨2955,4109,900,130000⟩,781296308060160,7897067162757⟩,311,7,1,898981,1800⟩
def src_126 : Source 2291 2645 := .tri req_src_126 ⟨bank_2955_4109_900 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2466, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_127 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,181,2,1,256851,75⟩
def src_127 : Source 2291 2645 := .rect req_src_127 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2317, 2375, 2551, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_128 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,179,4,1,513703,66⟩
def src_128 : Source 2291 2645 := .rect req_src_128 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_129 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,29,2,1,256851,18⟩
def src_129 : Source 2291 2645 := .rect req_src_129 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2343, 2456, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_130 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,17,2,1,256851,36⟩
def src_130 : Source 2291 2645 := .tri req_src_130 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2303, 2333, 2425, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_131 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,82,2,1,256851,27⟩
def src_131 : Source 2291 2645 := .rect req_src_131 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2383, 2581, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_132 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,41,3,1,385277,40⟩
def src_132 : Source 2291 2645 := .tri req_src_132 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_133 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,37,4,1,513703,30⟩
def src_133 : Source 2291 2645 := .tri req_src_133 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_134 : Request := ⟨⟨⟨2955,4109,900,130000⟩,781296308060160,7897067162757⟩,39,4,1,513703,23⟩
def src_134 : Source 2291 2645 := .tri req_src_134 ⟨bank_2955_4109_900 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2497, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_135 : Request := ⟨⟨⟨2913,4045,897,95000⟩,754736031072256,7488345307134⟩,35,4,1,513703,23⟩
def src_135 : Source 2291 2645 := .tri req_src_135 ⟨bank_2913_4045_897 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_136 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,95,6,1,770555,17⟩
def src_136 : Source 2291 2645 := .tri req_src_136 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_137 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,29,4,1,513703,23⟩
def src_137 : Source 2291 2645 := .tri req_src_137 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_138 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,176,5,1,642129,61⟩
def src_138 : Source 2291 2645 := .rect req_src_138 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2537, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_139 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,171,5,1,642129,61⟩
def src_139 : Source 2291 2645 := .rect req_src_139 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2307, 2346, 2465, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_140 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,73,3,1,385277,53⟩
def src_140 : Source 2291 2645 := .tri req_src_140 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2330, 2415, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_141 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,99,3,1,385277,27⟩
def src_141 : Source 2291 2645 := .rect req_src_141 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2396, 2622, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_142 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,87,3,1,385277,27⟩
def src_142 : Source 2291 2645 := .rect req_src_142 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2591, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_143 : Request := ⟨⟨⟨2924,4062,893,50000⟩,758553969950720,7563813743010⟩,38,4,1,513703,31⟩
def src_143 : Source 2291 2645 := .tri req_src_143 ⟨bank_2924_4062_893 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2538, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_144 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,52,4,1,513703,40⟩
def src_144 : Source 2291 2645 := .tri req_src_144 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2303, 2333, 2425, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_145 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,26,3,1,385277,35⟩
def src_145 : Source 2291 2645 := .tri req_src_145 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2311, 2360, 2509, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_146 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,52,3,1,385277,18⟩
def src_146 : Source 2291 2645 := .rect req_src_146 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_147 : Request := ⟨⟨⟨2924,4062,893,391000⟩,758553969950720,7563813743010⟩,44,3,1,385277,17⟩
def src_147 : Source 2291 2645 := .rect req_src_147 10000 ⟨bank_2924_4062_893 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2370, 2541, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_148 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,39,3,1,385277,18⟩
def src_148 : Source 2291 2645 := .rect req_src_148 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2330, 2415, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_149 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,161,3,1,385277,51⟩
def src_149 : Source 2291 2645 := .rect req_src_149 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2360, 2509, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_150 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,181,4,1,513703,74⟩
def src_150 : Source 2291 2645 := .rect req_src_150 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2590, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_151 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,32,3,1,385277,36⟩
def src_151 : Source 2291 2645 := .tri req_src_151 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_152 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,29,3,1,385277,36⟩
def src_152 : Source 2291 2645 := .tri req_src_152 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_153 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,57,3,1,385277,46⟩
def src_153 : Source 2291 2645 := .tri req_src_153 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2303, 2333, 2425, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_154 : Request := ⟨⟨⟨2924,4062,893,50000⟩,758553969950720,7563813743010⟩,40,4,1,513703,32⟩
def src_154 : Source 2291 2645 := .tri req_src_154 ⟨bank_2924_4062_893 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2396, 2623, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_155 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,54,4,1,513703,41⟩
def src_155 : Source 2291 2645 := .tri req_src_155 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_156 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,72,4,1,513703,49⟩
def src_156 : Source 2291 2645 := .tri req_src_156 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_157 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,20,2,1,256851,16⟩
def src_157 : Source 2291 2645 := .rect req_src_157 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2396, 2622, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_158 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,21,3,1,385277,14⟩
def src_158 : Source 2291 2645 := .rect req_src_158 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2537, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_159 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,174,3,1,385277,62⟩
def src_159 : Source 2291 2645 := .rect req_src_159 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_160 : Request := ⟨⟨⟨2924,4062,893,130000⟩,758553969950720,7563813743010⟩,68,5,1,642129,20⟩
def src_160 : Source 2291 2645 := .tri req_src_160 ⟨bank_2924_4062_893 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2291, 2294, 2304, 2334, 2426, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_161 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,144,3,1,385277,42⟩
def src_161 : Source 2291 2645 := .rect req_src_161 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2342, 2452, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_162 : Request := ⟨⟨⟨2924,4062,893,95000⟩,758553969950720,7563813743010⟩,61,5,1,642129,20⟩
def src_162 : Source 2291 2645 := .tri req_src_162 ⟨bank_2924_4062_893 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_163 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,180,5,1,642129,65⟩
def src_163 : Source 2291 2645 := .rect req_src_163 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_164 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,59,3,1,385277,47⟩
def src_164 : Source 2291 2645 := .tri req_src_164 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_165 : Request := ⟨⟨⟨2924,4062,893,70000⟩,758553969950720,7563813743010⟩,31,4,1,513703,24⟩
def src_165 : Source 2291 2645 := .tri req_src_165 ⟨bank_2924_4062_893 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2329, 2412, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_166 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,43,4,1,513703,33⟩
def src_166 : Source 2291 2645 := .tri req_src_166 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2319, 2386, 2591, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_167 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,76,4,1,513703,51⟩
def src_167 : Source 2291 2645 := .tri req_src_167 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_168 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,126,4,1,513703,35⟩
def src_168 : Source 2291 2645 := .rect req_src_168 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_169 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,45,3,1,385277,19⟩
def src_169 : Source 2291 2645 := .rect req_src_169 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2395, 2619, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_170 : Request := ⟨⟨⟨2955,4109,900,130000⟩,781296308060160,7897067162757⟩,40,4,1,513703,24⟩
def src_170 : Source 2291 2645 := .tri req_src_170 ⟨bank_2955_4109_900 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2538, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_171 : Request := ⟨⟨⟨2913,4045,897,95000⟩,754736031072256,7488345307134⟩,36,4,1,513703,24⟩
def src_171 : Source 2291 2645 := .tri req_src_171 ⟨bank_2913_4045_897 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2383, 2581, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_172 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,165,3,1,385277,55⟩
def src_172 : Source 2291 2645 := .rect req_src_172 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_173 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,182,5,1,642129,69⟩
def src_173 : Source 2291 2645 := .rect req_src_173 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2359, 2506, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_174 : Request := ⟨⟨⟨2924,4062,893,391000⟩,758553969950720,7563813743010⟩,91,3,1,385277,25⟩
def src_174 : Source 2291 2645 := .rect req_src_174 10000 ⟨bank_2924_4062_893 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2370, 2541, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_175 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,64,3,1,385277,49⟩
def src_175 : Source 2291 2645 := .tri req_src_175 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2307, 2346, 2465, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_176 : Request := ⟨⟨⟨2924,4062,893,270000⟩,758553969950720,7563813743010⟩,184,3,1,385277,75⟩
def src_176 : Source 2291 2645 := .rect req_src_176 10000 ⟨bank_2924_4062_893 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2538, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_177 : Request := ⟨⟨⟨2924,4062,893,130000⟩,758553969950720,7563813743010⟩,68,5,1,642129,21⟩
def src_177 : Source 2291 2645 := .tri req_src_177 ⟨bank_2924_4062_893 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2383, 2582, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_178 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,165,3,1,385277,54⟩
def src_178 : Source 2291 2645 := .rect req_src_178 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2591, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_179 : Request := ⟨⟨⟨2913,4045,897,95000⟩,754736031072256,7488345307134⟩,62,5,1,642129,21⟩
def src_179 : Source 2291 2645 := .tri req_src_179 ⟨bank_2913_4045_897 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_180 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,139,2,1,256851,41⟩
def src_180 : Source 2291 2645 := .rect req_src_180 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_181 : Request := ⟨⟨⟨2924,4062,893,70000⟩,758553969950720,7563813743010⟩,33,4,1,513703,25⟩
def src_181 : Source 2291 2645 := .tri req_src_181 ⟨bank_2924_4062_893 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_182 : Request := ⟨⟨⟨2924,4062,893,50000⟩,758553969950720,7563813743010⟩,47,4,1,513703,35⟩
def src_182 : Source 2291 2645 := .tri req_src_182 ⟨bank_2924_4062_893 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_183 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,66,4,1,513703,46⟩
def src_183 : Source 2291 2645 := .tri req_src_183 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2329, 2412, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_184 : Request := ⟨⟨⟨2924,4062,893,95000⟩,758553969950720,7563813743010⟩,38,4,1,513703,25⟩
def src_184 : Source 2291 2645 := .tri req_src_184 ⟨bank_2924_4062_893 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2317, 2375, 2552, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_185 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,145,4,1,513703,41⟩
def src_185 : Source 2291 2645 := .rect req_src_185 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2396, 2622, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_186 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,144,4,1,513703,41⟩
def src_186 : Source 2291 2645 := .rect req_src_186 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2497, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_187 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,25,4,1,513703,25⟩
def src_187 : Source 2291 2645 := .tri req_src_187 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_188 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,135,2,1,256851,39⟩
def src_188 : Source 2291 2645 := .rect req_src_188 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_189 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,83,4,1,513703,55⟩
def src_189 : Source 2291 2645 := .tri req_src_189 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2396, 2622, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_190 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,110,4,1,513703,28⟩
def src_190 : Source 2291 2645 := .rect req_src_190 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2330, 2415, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_191 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,88,4,1,513703,55⟩
def src_191 : Source 2291 2645 := .tri req_src_191 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2342, 2452, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_192 : Request := ⟨⟨⟨2955,4109,900,270000⟩,781296308060160,7897067162757⟩,129,3,1,385277,36⟩
def src_192 : Source 2291 2645 := .rect req_src_192 10000 ⟨bank_2955_4109_900 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2360, 2510, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_193 : Request := ⟨⟨⟨2924,4062,893,240000⟩,758553969950720,7563813743010⟩,131,7,1,898981,14⟩
def src_193 : Source 2291 2645 := .tri req_src_193 ⟨bank_2924_4062_893 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2538, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_194 : Request := ⟨⟨⟨2955,4109,900,240000⟩,781296308060160,7897067162757⟩,132,7,1,898981,14⟩
def src_194 : Source 2291 2645 := .tri req_src_194 ⟨bank_2955_4109_900 240000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2457, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_195 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,119,7,1,898981,14⟩
def src_195 : Source 2291 2645 := .tri req_src_195 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2343, 2456, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_196 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,49,3,1,385277,43⟩
def src_196 : Source 2291 2645 := .tri req_src_196 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_197 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,75,3,1,385277,54⟩
def src_197 : Source 2291 2645 := .tri req_src_197 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2330, 2415, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_198 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,85,4,1,513703,56⟩
def src_198 : Source 2291 2645 := .tri req_src_198 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_199 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,90,4,1,513703,56⟩
def src_199 : Source 2291 2645 := .tri req_src_199 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2298, 2316, 2371, 2539, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_200 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,78,2,1,256851,26⟩
def src_200 : Source 2291 2645 := .rect req_src_200 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2330, 2415, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_201 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,63,2,1,256851,52⟩
def src_201 : Source 2291 2645 := .tri req_src_201 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_202 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,47,4,1,513703,38⟩
def src_202 : Source 2291 2645 := .tri req_src_202 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2342, 2452, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_203 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,63,4,1,513703,45⟩
def src_203 : Source 2291 2645 := .tri req_src_203 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2395, 2619, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_204 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,172,5,1,642129,58⟩
def src_204 : Source 2291 2645 := .rect req_src_204 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_205 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,49,4,1,513703,39⟩
def src_205 : Source 2291 2645 := .tri req_src_205 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2297, 2318, 2382, 2578, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_206 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,68,4,1,513703,47⟩
def src_206 : Source 2291 2645 := .tri req_src_206 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2294, 2306, 2342, 2452, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_207 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,82,4,1,513703,54⟩
def src_207 : Source 2291 2645 := .tri req_src_207 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2302, 2329, 2412, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_208 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,52,3,1,385277,20⟩
def src_208 : Source 2291 2645 := .rect req_src_208 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2294, 2306, 2342, 2452, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_209 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,38,3,1,385277,39⟩
def src_209 : Source 2291 2645 := .tri req_src_209 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_210 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,185,5,1,642129,73⟩
def src_210 : Source 2291 2645 := .rect req_src_210 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2315, 2373, 2550, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_211 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,36,4,1,513703,34⟩
def src_211 : Source 2291 2645 := .tri req_src_211 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_212 : Request := ⟨⟨⟨2924,4062,893,270000⟩,758553969950720,7563813743010⟩,157,3,1,385277,50⟩
def src_212 : Source 2291 2645 := .rect req_src_212 10000 ⟨bank_2924_4062_893 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2296, 2314, 2369, 2538, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_213 : Request := ⟨⟨⟨2913,4045,897,391000⟩,754736031072256,7488345307134⟩,87,3,1,385277,24⟩
def src_213 : Source 2291 2645 := .rect req_src_213 10000 ⟨bank_2913_4045_897 391000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2590, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_214 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,124,4,1,513703,34⟩
def src_214 : Source 2291 2645 := .rect req_src_214 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2292, 2298, 2316, 2371, 2539, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_215 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,178,3,1,385277,67⟩
def src_215 : Source 2291 2645 := .rect req_src_215 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2298, 2322, 2396, 2622, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_216 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,150,3,1,385277,45⟩
def src_216 : Source 2291 2645 := .rect req_src_216 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2293, 2302, 2329, 2412, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_217 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,132,2,1,256851,38⟩
def src_217 : Source 2291 2645 := .rect req_src_217 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_218 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,66,3,1,385277,50⟩
def src_218 : Source 2291 2645 := .tri req_src_218 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_219 : Request := ⟨⟨⟨2913,4045,897,150000⟩,754736031072256,7488345307134⟩,32,3,1,385277,16⟩
def src_219 : Source 2291 2645 := .rect req_src_219 10000 ⟨bank_2913_4045_897 150000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_220 : Request := ⟨⟨⟨2924,4062,893,130000⟩,758553969950720,7563813743010⟩,42,4,1,513703,26⟩
def src_220 : Source 2291 2645 := .tri req_src_220 ⟨bank_2924_4062_893 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2314, 2369, 2537, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_221 : Request := ⟨⟨⟨2913,4045,897,95000⟩,754736031072256,7488345307134⟩,39,4,1,513703,26⟩
def src_221 : Source 2291 2645 := .tri req_src_221 ⟨bank_2913_4045_897 95000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2296, 2315, 2373, 2550, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_222 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,97,6,1,770555,19⟩
def src_222 : Source 2291 2645 := .tri req_src_222 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2292, 2299, 2320, 2384, 2579, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_223 : Request := ⟨⟨⟨2913,4045,897,130000⟩,754736031072256,7488345307134⟩,120,7,1,898981,17⟩
def src_223 : Source 2291 2645 := .tri req_src_223 ⟨bank_2913_4045_897 130000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2298, 2322, 2395, 2619, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_224 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,24,3,1,385277,16⟩
def src_224 : Source 2291 2645 := .rect req_src_224 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2310, 2356, 2496, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_225 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,184,3,1,385277,74⟩
def src_225 : Source 2291 2645 := .rect req_src_225 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2319, 2386, 2591, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_226 : Request := ⟨⟨⟨2955,4109,900,270000⟩,781296308060160,7897067162757⟩,156,2,1,256851,50⟩
def src_226 : Source 2291 2645 := .rect req_src_226 10000 ⟨bank_2955_4109_900 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2295, 2311, 2360, 2510, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_227 : Request := ⟨⟨⟨2913,4045,897,70000⟩,754736031072256,7488345307134⟩,35,4,1,513703,26⟩
def src_227 : Source 2291 2645 := .tri req_src_227 ⟨bank_2913_4045_897 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2293, 2303, 2333, 2425, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_228 : Request := ⟨⟨⟨2913,4045,897,270000⟩,754736031072256,7488345307134⟩,161,4,1,513703,51⟩
def src_228 : Source 2291 2645 := .rect req_src_228 10000 ⟨bank_2913_4045_897 270000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2297, 2318, 2382, 2578, 2645], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_229 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,27,4,1,513703,26⟩
def src_229 : Source 2291 2645 := .tri req_src_229 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2295, 2310, 2356, 2496, 2645], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6974.Band74U.OrdSources

end Band74U
