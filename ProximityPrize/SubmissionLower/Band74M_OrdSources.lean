import ProximityPrize.SubmissionLower.Opt6972FastCover_74
import ProximityPrize.SubmissionLower.Band74M_OrdCore
import ProximityPrize.SubmissionLower.Band74M_O2Small
import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74

namespace Band74M

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6974.Band74M.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74M.OrdinaryBounds (Source)
open Koala6974.Band74M.OrdinaryRoute (Context Region Matches Done)
open Koala6974.Band74M.Order2Small (smallCap seed_zero_card_le_60)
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

private theorem bank_2913_4045_897 (u : ℕ) : P3_7_1.BankOK ⟨⟨2913,4045,897,u⟩,754736031072256,7488345307134⟩ :=
  bank_ok 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2955_4109_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2955,4109,900,u⟩,781296308060160,7897067162757⟩ :=
  bank_ok 2955 4109 900 u 781296308060160 7897067162757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def order2Check (m : JointLedger.Book) (g : ℕ) (r : Region) (sHi : ℕ) : Bool :=
  let off := r.content - r.graph
  decide (r.content < r.gradeLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (OrdinaryLedger.due m g off r.gradeLo g m.seedMass true (smallCap r.graph sHi : ℕ) 0 0 ≤
    Koala6974.Band74M.OrdinaryCell.target)

theorem order2_small {m : JointLedger.Book} {g : ℕ} (r : Region) (sHi : ℕ)
    (hhi : r.highSeed = some sHi)
    (ha2 : 2 ≤ r.graph) (ha7 : r.graph ≤ 7) (hs1 : 1 ≤ sHi) (hs30 : sHi ≤ 55)
    (hok : order2Check m g r sHi = true) :
    Done 2277 2290 m g r := by
  intro x hx
  obtain ⟨hloG, _hhiG, hct, hdeg, _hlowS, hupS⟩ := hx
  simp only [order2Check, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hthresh, hgc, hoffSmall, hoffChar⟩, hpaid⟩ := hok
  obtain ⟨onEq, J, seen, off, offBound, _total⟩ :=
    NearTerminal.partition x.packet.geo x.projected r.content (hthresh.trans_le hloG)
      x.native x.primitive (hct ▸ x.control)
  obtain ⟨S⟩ := OffFirst.parts x.family x.packet.parents x.native.poly (Or.inl x.projected)
    (Or.inl seen.1) off (Koala6974.Band74M.OrdinaryCell.remaining_marks391 x.packet)
  have hsafe : x.model.overhead.toNat ≤ 2290 := x.highHeight.trans (by decide)
  have hwithin : S.onLabels ⊆ x.labels := S.onSub.trans Finset.sdiff_subset
  have hcover := Koala6974.Band74M.OrdinaryCell.owners391 x.packet x.native S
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
  have hfee := Koala6974.Band74M.OrdinaryCell.invoice391 x.packet x.native S hsafe hgc off offBound hoffSmall hoffChar
    hloG hyg hvz true (smallCap r.graph sHi : ℕ) 0 0 (by
      have hpos : (0 : ℤ) ≤ (g : ℤ) ^ 2 := sq_nonneg _
      have hcardZ : (S.onLabels.card : ℤ) ≤ (smallCap r.graph sHi : ℤ) := by exact_mod_cast hcard
      linarith only [hcardZ, hpos])
  exact_mod_cast hfee.trans hpaid

theorem power_rect_le {first last m g} (r : Region) (eBase wt long short : ℕ) {ends : List ℕ}
    (hbase : eBase ≤ r.gradeLo)
    (floor : wt ≤ Koala6974.Band74M.OrdinaryRoute.baseline last r.graph) (within : long + short ≤ 340000)
    (cert : PhysicalWindow.Cover (Koala6974.Band74M.RectPower.Positive
      (Koala6974.Band74M.RectPower.entry391k eBase r.graph (r.content - r.graph) r.lowSeed wt long short))
      last first ends)
    (large : 0 < eBase) (many : 2 * r.graph - 1 < eBase - (r.content - r.graph))
    (fits : r.graph ≤ r.content) :
    Done first last m g r := by
  intro x hx
  exact Koala6974.Band74M.OrdinaryRoute.power_rect
    ⟨eBase, r.gradeHi, r.content, r.graph, r.lowSeed, r.highSeed⟩ wt long short
    floor within cert large many fits x
    ⟨hbase.trans hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩

private def req_src_0 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,164,1,1,128780,140⟩
def src_0 : Source 2277 2290 := .tri req_src_0 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_1 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,153,1,1,128780,140⟩
def src_1 : Source 2277 2290 := .tri req_src_1 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_2 : Request := ⟨⟨⟨2913,4045,897,340000⟩,754736031072256,7488345307134⟩,184,1,1,128780,80⟩
def src_2 : Source 2277 2290 := .rect req_src_2 10000 ⟨bank_2913_4045_897 340000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2279, 2288, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_3 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,31,2,1,257561,19⟩
def src_3 : Source 2277 2290 := .rect req_src_3 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2278, 2284, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_4 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,32,2,1,257561,42⟩
def src_4 : Source 2277 2290 := .tri req_src_4 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_5 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,96,2,1,257561,32⟩
def src_5 : Source 2277 2290 := .rect req_src_5 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2282, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_6 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,17,3,1,386342,32⟩
def src_6 : Source 2277 2290 := .tri req_src_6 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_7 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,26,3,1,386342,17⟩
def src_7 : Source 2277 2290 := .rect req_src_7 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2279, 2288, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_8 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,25,3,1,386342,36⟩
def src_8 : Source 2277 2290 := .tri req_src_8 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_9 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,77,3,1,386342,26⟩
def src_9 : Source 2277 2290 := .rect req_src_9 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2282, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_10 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,26,4,1,515123,22⟩
def src_10 : Source 2277 2290 := .tri req_src_10 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_11 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,31,4,1,515123,25⟩
def src_11 : Source 2277 2290 := .tri req_src_11 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_12 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,37,4,1,515123,32⟩
def src_12 : Source 2277 2290 := .tri req_src_12 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_13 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,124,4,1,515123,40⟩
def src_13 : Source 2277 2290 := .rect req_src_13 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2281, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_14 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,44,5,1,643904,14⟩
def src_14 : Source 2277 2290 := .tri req_src_14 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_15 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,46,5,1,643904,16⟩
def src_15 : Source 2277 2290 := .tri req_src_15 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_16 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,49,5,1,643904,18⟩
def src_16 : Source 2277 2290 := .tri req_src_16 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_17 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,59,5,1,643904,25⟩
def src_17 : Source 2277 2290 := .tri req_src_17 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_18 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,87,5,1,643904,50⟩
def src_18 : Source 2277 2290 := .tri req_src_18 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_19 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,174,5,1,643904,140⟩
def src_19 : Source 2277 2290 := .tri req_src_19 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2285, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_20 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,240,5,1,643904,350⟩
def src_20 : Source 2277 2290 := .tri req_src_20 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_21 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,265,5,1,643904,600⟩
def src_21 : Source 2277 2290 := .tri req_src_21 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_22 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,58,6,1,772685,1⟩
def src_22 : Source 2277 2290 := .tri req_src_22 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_23 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,66,6,1,772685,8⟩
def src_23 : Source 2277 2290 := .tri req_src_23 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_24 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,70,6,1,772685,12⟩
def src_24 : Source 2277 2290 := .tri req_src_24 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_25 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,75,6,1,772685,16⟩
def src_25 : Source 2277 2290 := .tri req_src_25 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_26 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,60,6,1,772685,22⟩
def src_26 : Source 2277 2290 := .tri req_src_26 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_27 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,75,6,1,772685,32⟩
def src_27 : Source 2277 2290 := .tri req_src_27 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_28 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,100,6,1,772685,50⟩
def src_28 : Source 2277 2290 := .tri req_src_28 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_29 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,143,6,1,772685,90⟩
def src_29 : Source 2277 2290 := .tri req_src_29 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_30 : Request := ⟨⟨⟨2955,4109,900,50000⟩,781296308060160,7897067162757⟩,177,6,1,772685,140⟩
def src_30 : Source 2277 2290 := .tri req_src_30 ⟨bank_2955_4109_900 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_31 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,205,6,1,772685,220⟩
def src_31 : Source 2277 2290 := .tri req_src_31 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_32 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,241,6,1,772685,350⟩
def src_32 : Source 2277 2290 := .tri req_src_32 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_33 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,266,6,1,772685,600⟩
def src_33 : Source 2277 2290 := .tri req_src_33 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_34 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,62,3,1,386342,50⟩
def src_34 : Source 2277 2290 := .tri req_src_34 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_35 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,104,4,1,515123,32⟩
def src_35 : Source 2277 2290 := .rect req_src_35 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2278, 2284, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_36 : Request := ⟨⟨⟨2955,4109,900,50000⟩,781296308060160,7897067162757⟩,227,5,1,643904,350⟩
def src_36 : Source 2277 2290 := .tri req_src_36 ⟨bank_2955_4109_900 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_37 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,86,7,1,901466,1⟩
def src_37 : Source 2277 2290 := .tri req_src_37 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_38 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,61,7,1,901466,8⟩
def src_38 : Source 2277 2290 := .tri req_src_38 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_39 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,66,7,1,901466,12⟩
def src_39 : Source 2277 2290 := .tri req_src_39 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_40 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,69,7,1,901466,14⟩
def src_40 : Source 2277 2290 := .tri req_src_40 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_41 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,74,7,1,901466,18⟩
def src_41 : Source 2277 2290 := .tri req_src_41 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_42 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,83,7,1,901466,25⟩
def src_42 : Source 2277 2290 := .tri req_src_42 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_43 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,91,7,1,901466,32⟩
def src_43 : Source 2277 2290 := .tri req_src_43 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2283, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_44 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,103,7,1,901466,42⟩
def src_44 : Source 2277 2290 := .tri req_src_44 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_45 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,112,7,1,901466,50⟩
def src_45 : Source 2277 2290 := .tri req_src_45 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_46 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,127,7,1,901466,65⟩
def src_46 : Source 2277 2290 := .tri req_src_46 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_47 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,148,7,1,901466,90⟩
def src_47 : Source 2277 2290 := .tri req_src_47 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_48 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,179,7,1,901466,140⟩
def src_48 : Source 2277 2290 := .tri req_src_48 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_49 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,206,7,1,901466,220⟩
def src_49 : Source 2277 2290 := .tri req_src_49 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_50 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,242,7,1,901466,350⟩
def src_50 : Source 2277 2290 := .tri req_src_50 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_51 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,266,7,1,901466,600⟩
def src_51 : Source 2277 2290 := .tri req_src_51 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_52 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,72,6,1,772685,14⟩
def src_52 : Source 2277 2290 := .tri req_src_52 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_53 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,77,6,1,772685,18⟩
def src_53 : Source 2277 2290 := .tri req_src_53 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_54 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,227,6,1,772685,350⟩
def src_54 : Source 2277 2290 := .tri req_src_54 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_55 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,72,2,1,257561,26⟩
def src_55 : Source 2277 2290 := .rect req_src_55 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_56 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,58,3,1,386342,22⟩
def src_56 : Source 2277 2290 := .rect req_src_56 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2278, 2284, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_57 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,27,4,1,515123,28⟩
def src_57 : Source 2277 2290 := .tri req_src_57 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_58 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,70,4,1,515123,50⟩
def src_58 : Source 2277 2290 := .tri req_src_58 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_59 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,55,5,1,643904,22⟩
def src_59 : Source 2277 2290 := .tri req_src_59 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_60 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,64,5,1,643904,36⟩
def src_60 : Source 2277 2290 := .tri req_src_60 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_61 : Request := ⟨⟨⟨2955,4109,900,50000⟩,781296308060160,7897067162757⟩,138,5,1,643904,90⟩
def src_61 : Source 2277 2290 := .tri req_src_61 ⟨bank_2955_4109_900 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_62 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,42,3,1,386342,42⟩
def src_62 : Source 2277 2290 := .tri req_src_62 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_63 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,127,5,1,643904,40⟩
def src_63 : Source 2277 2290 := .rect req_src_63 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2277, 2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_64 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,69,6,1,772685,28⟩
def src_64 : Source 2277 2290 := .tri req_src_64 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_65 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,89,6,1,772685,42⟩
def src_65 : Source 2277 2290 := .tri req_src_65 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_66 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,106,6,1,772685,65⟩
def src_66 : Source 2277 2290 := .tri req_src_66 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_67 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,54,2,1,257561,50⟩
def src_67 : Source 2277 2290 := .tri req_src_67 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_68 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,52,5,1,643904,20⟩
def src_68 : Source 2277 2290 := .tri req_src_68 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_69 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,74,5,1,643904,42⟩
def src_69 : Source 2277 2290 := .tri req_src_69 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_70 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,59,4,1,515123,42⟩
def src_70 : Source 2277 2290 := .tri req_src_70 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2289, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_71 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,56,5,1,643904,32⟩
def src_71 : Source 2277 2290 := .tri req_src_71 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_72 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,109,5,1,643904,65⟩
def src_72 : Source 2277 2290 := .tri req_src_72 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_73 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,43,5,1,643904,25⟩
def src_73 : Source 2277 2290 := .tri req_src_73 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2279, 2288, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_74 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,100,5,1,643904,65⟩
def src_74 : Source 2277 2290 := .tri req_src_74 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2283, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_75 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,53,6,1,772685,18⟩
def src_75 : Source 2277 2290 := .tri req_src_75 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_76 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,56,6,1,772685,20⟩
def src_76 : Source 2277 2290 := .tri req_src_76 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_77 : Request := ⟨⟨⟨2913,4045,897,40000⟩,754736031072256,7488345307134⟩,75,2,1,257561,32⟩
def src_77 : Source 2277 2290 := .rect req_src_77 10000 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2283, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_78 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,108,5,1,643904,32⟩
def src_78 : Source 2277 2290 := .rect req_src_78 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2277, 2280, 2289, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_79 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,40,3,1,386342,19⟩
def src_79 : Source 2277 2290 := .rect req_src_79 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2278, 2284, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_80 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,49,5,1,643904,28⟩
def src_80 : Source 2277 2290 := .tri req_src_80 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_81 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,52,4,1,515123,42⟩
def src_81 : Source 2277 2290 := .tri req_src_81 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2281, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_82 : Request := ⟨⟨⟨2913,4045,897,220000⟩,754736031072256,7488345307134⟩,109,2,1,257561,32⟩
def src_82 : Source 2277 2290 := .rect req_src_82 10000 ⟨bank_2913_4045_897 220000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2277, 2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_83 : Request := ⟨⟨⟨2913,4045,897,50000⟩,754736031072256,7488345307134⟩,46,4,1,515123,36⟩
def src_83 : Source 2277 2290 := .tri req_src_83 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_84 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,77,5,1,643904,50⟩
def src_84 : Source 2277 2290 := .tri req_src_84 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_85 : Request := ⟨⟨⟨2913,4045,897,35000⟩,754736031072256,7488345307134⟩,12,2,1,257561,36⟩
def src_85 : Source 2277 2290 := .tri req_src_85 ⟨bank_2913_4045_897 35000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2282, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_86 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,51,2,1,257561,22⟩
def src_86 : Source 2277 2290 := .rect req_src_86 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2277, 2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_87 : Request := ⟨⟨⟨2913,4045,897,340000⟩,754736031072256,7488345307134⟩,86,2,1,257561,26⟩
def src_87 : Source 2277 2290 := .rect req_src_87 10000 ⟨bank_2913_4045_897 340000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2282, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_88 : Request := ⟨⟨⟨2913,4045,897,340000⟩,754736031072256,7488345307134⟩,45,2,1,257561,19⟩
def src_88 : Source 2277 2290 := .rect req_src_88 10000 ⟨bank_2913_4045_897 340000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_89 : Request := ⟨⟨⟨2913,4045,897,340000⟩,754736031072256,7488345307134⟩,40,3,1,386342,17⟩
def src_89 : Source 2277 2290 := .rect req_src_89 10000 ⟨bank_2913_4045_897 340000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2281, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_90 : Request := ⟨⟨⟨2913,4045,897,340000⟩,754736031072256,7488345307134⟩,54,3,1,386342,19⟩
def src_90 : Source 2277 2290 := .rect req_src_90 10000 ⟨bank_2913_4045_897 340000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_91 : Request := ⟨⟨⟨2955,4109,900,340000⟩,781296308060160,7897067162757⟩,44,4,1,515123,28⟩
def src_91 : Source 2277 2290 := .tri req_src_91 ⟨bank_2955_4109_900 340000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2278, 2284, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_92 : Request := ⟨⟨⟨2913,4045,897,75000⟩,754736031072256,7488345307134⟩,15,2,1,257561,17⟩
def src_92 : Source 2277 2290 := .rect req_src_92 10000 ⟨bank_2913_4045_897 75000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2280, 2290], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_93 : Request := ⟨⟨⟨2955,4109,900,120000⟩,781296308060160,7897067162757⟩,293,7,1,901466,1100⟩
def src_93 : Source 2277 2290 := .tri req_src_93 ⟨bank_2955_4109_900 120000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2277, 2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_src_94 : Request := ⟨⟨⟨2955,4109,900,120000⟩,781296308060160,7897067162757⟩,305,7,1,901466,1800⟩
def src_94 : Source 2277 2290 := .tri req_src_94 ⟨bank_2955_4109_900 120000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2280, 2290], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6974.Band74M.OrdSources
end Band74M
