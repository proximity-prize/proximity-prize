import ProximityPrize.SubmissionLower.Band2351_OrdCore
import ProximityPrize.SubmissionLower.Band2351_Order2Small
import ProximityPrize.SubmissionLower.MasterBridge6977
import ProximityPrize.SubmissionLower.Band2351_ZPack0642
import ProximityPrize.SubmissionLower.Band2351_ZPoleFast
import ProximityPrize.SubmissionLower.Band2351_ZOpt6972FastCover

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.OrdSources
open B2351
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open PhysicalWindow
open Koala6976.Band2351.OrdinaryBounds (Source)
open Koala6976.Band2351.OrdinaryRoute (Context Region Matches Done)
open Koala6976.Band2351.Order2Small (smallCap seed_zero_card_le_78)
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

private theorem bank_2978_4145_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2978,4145,900,u⟩,794969684312064,8121946626507⟩ :=
  bank_ok 2978 4145 900 u 794969684312064 8121946626507 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def order2Check (m : JointLedger.Book) (g : ℕ) (r : Region) (sHi : ℕ) : Bool :=
  let off := r.content - r.graph
  decide (r.content < r.gradeLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (OrdinaryLedger.due m g off r.gradeLo g m.seedMass true (smallCap r.graph sHi : ℕ) 0 0 ≤
    Koala6976.Band2351.OrdinaryCell.target)

theorem order2_small {m : JointLedger.Book} {g : ℕ} (r : Region) (sHi : ℕ)
    (hhi : r.highSeed = some sHi)
    (ha2 : 2 ≤ r.graph) (ha7 : r.graph ≤ 7) (hs1 : 1 ≤ sHi) (hs30 : sHi ≤ 30)
    (hok : order2Check m g r sHi = true) :
    Done 2371 2428 m g r := by
  intro x hx
  obtain ⟨hloG, _hhiG, hct, hdeg, _hlowS, hupS⟩ := hx
  simp only [order2Check, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hthresh, hgc, hoffSmall, hoffChar⟩, hpaid⟩ := hok
  obtain ⟨onEq, J, seen, off, offBound, _total⟩ :=
    B2351.Research6966.NearTerminal.partition x.packet.geo x.projected r.content (hthresh.trans_le hloG)
      x.native x.primitive (hct ▸ x.control)
  obtain ⟨S⟩ := B2351.Research6969.OffFirst.parts x.family x.packet.parents x.native.poly (Or.inl x.projected)
    (Or.inl seen.1) off (Koala6976.Band2351.OrdinaryCell.remaining_marks530 x.packet)
  have hsafe : x.model.overhead.toNat ≤ 2733 := x.highHeight.trans (by decide)
  have hwithin : S.onLabels ⊆ x.labels := S.onSub.trans Finset.sdiff_subset
  have hcover := Koala6976.Band2351.OrdinaryCell.owners530 x.packet x.native S
  have hytop : onEq.natDegree ≤ x.packet.projected.natDegree :=
    B2351.Research6966.NearTerminal.subset_degree (Finset.filter_subset ..) seen.1 x.projected
  have htopDiv : onEq ∣ x.packet.projected :=
    NativeOrdinateMass.divides_of_member seen.1 (fun q h => x.projected.vanishes q (Finset.mem_filter.mp h).1)
  have htopSeed : K1_14_4.seedDegree onEq ≤ m.seedMass :=
    ((B2351.Research6969.JointProjection.remainder (Or.inl x.projected) htopDiv).2).trans x.packet.seed_cap
  have hyg : S.onEq.natDegree ≤ g :=
    ((Polynomial.natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans hytop).trans x.packet.degree_cap
  have hvz : K1_14_4.seedDegree S.onEq ≤ m.seedMass :=
    ((B2351.Research6969.JointProjection.remainder (Or.inl seen.1) S.divides).2).trans htopSeed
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
    seed_zero_card_le_78 (x.family) hwithin x.crt x.lowHeight (x.highHeight.trans (by decide)) hnoPole x.residues
      ha2 ha7 hs1 hs30 (B2351.Research6969.OrdinaryCell.native_prime x.native x.primitive)
      (NativeGraphMarks.slope_degree x.native x.primitive)
      ((HelperWeightCap.native_degree x.native x.primitive).trans hdeg)
      (hupS sHi hhi)
      (fun z hz => by obtain ⟨q, _, hit, atQ⟩ := hcover z hz; exact atQ x.native.poly hit)
  have hfee := Koala6976.Band2351.OrdinaryCell.invoice530 x.packet x.native S hsafe hgc off offBound hoffSmall hoffChar
    hloG hyg hvz true (smallCap r.graph sHi : ℕ) 0 0 (by
      have hpos : (0 : ℤ) ≤ (g : ℤ) ^ 2 := sq_nonneg _
      have hcardZ : (S.onLabels.card : ℤ) ≤ (smallCap r.graph sHi : ℤ) := by exact_mod_cast hcard
      linarith only [hcardZ, hpos])
  exact_mod_cast hfee.trans hpaid

theorem power_rect_le {first last m g} (r : Region) (eBase wt long short : ℕ) {ends : List ℕ}
    (hbase : eBase ≤ r.gradeLo)
    (floor : wt ≤ Koala6976.Band2351.OrdinaryRoute.baseline last r.graph) (within : long + short ≤ 502000)
    (cert : PhysicalWindow.Cover (Koala6976.Band2351.RectPower.Positive
      (Koala6976.Band2351.RectPower.entry530k eBase r.graph (r.content - r.graph) r.lowSeed wt long short))
      last first ends)
    (large : 0 < eBase) (many : 2 * r.graph - 1 < eBase - (r.content - r.graph))
    (fits : r.graph ≤ r.content) :
    Done first last m g r := by
  intro x hx
  exact Koala6976.Band2351.OrdinaryRoute.power_rect
    ⟨eBase, r.gradeHi, r.content, r.graph, r.lowSeed, r.highSeed⟩ wt long short
    floor within cert large many fits x
    ⟨hbase.trans hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩

private def req_src_0 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,64,2,1,257285,22⟩
def src_0 : Source 2371 2428 := .rect req_src_0 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2382, 2409, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_1 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,16,3,1,385928,28⟩
def src_1 : Source 2371 2428 := .tri req_src_1 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2376, 2394, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_2 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,22,3,1,385928,30⟩
def src_2 : Source 2371 2428 := .tri req_src_2 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2377, 2398, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_3 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,40,3,1,385928,36⟩
def src_3 : Source 2371 2428 := .tri req_src_3 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_4 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,56,3,1,385928,42⟩
def src_4 : Source 2371 2428 := .tri req_src_4 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_5 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,38,4,1,514571,22⟩
def src_5 : Source 2371 2428 := .tri req_src_5 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_6 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,61,4,1,514571,38⟩
def src_6 : Source 2371 2428 := .tri req_src_6 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_7 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,63,5,1,643214,19⟩
def src_7 : Source 2371 2428 := .tri req_src_7 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_8 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,81,5,1,643214,33⟩
def src_8 : Source 2371 2428 := .tri req_src_8 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_9 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,47,2,1,257285,22⟩
def src_9 : Source 2371 2428 := .rect req_src_9 10000 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2394, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_10 : Request := ⟨⟨⟨2913,4045,897,25000⟩,754736031072256,7488345307134⟩,57,2,1,257285,52⟩
def src_10 : Source 2371 2428 := .tri req_src_10 ⟨bank_2913_4045_897 25000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_11 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,37,3,1,385928,35⟩
def src_11 : Source 2371 2428 := .tri req_src_11 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_12 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,61,3,1,385928,44⟩
def src_12 : Source 2371 2428 := .tri req_src_12 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_13 : Request := ⟨⟨⟨2913,4045,897,300000⟩,754736031072256,7488345307134⟩,112,3,1,385928,28⟩
def src_13 : Source 2371 2428 := .rect req_src_13 10000 ⟨bank_2913_4045_897 300000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_14 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,86,3,1,385928,55⟩
def src_14 : Source 2371 2428 := .tri req_src_14 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_15 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,39,4,1,514571,29⟩
def src_15 : Source 2371 2428 := .tri req_src_15 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_16 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,58,4,1,514571,37⟩
def src_16 : Source 2371 2428 := .tri req_src_16 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_17 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,76,4,1,514571,45⟩
def src_17 : Source 2371 2428 := .tri req_src_17 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2421, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_18 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,88,4,1,514571,51⟩
def src_18 : Source 2371 2428 := .tri req_src_18 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_19 : Request := ⟨⟨⟨2913,4045,897,502000⟩,754736031072256,7488345307134⟩,122,4,1,514571,29⟩
def src_19 : Source 2371 2428 := .rect req_src_19 10000 ⟨bank_2913_4045_897 502000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_20 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,101,4,1,514571,58⟩
def src_20 : Source 2371 2428 := .tri req_src_20 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_21 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,44,2,1,257285,18⟩
def src_21 : Source 2371 2428 := .rect req_src_21 10000 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2374, 2386, 2422, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_22 : Request := ⟨⟨⟨2913,4045,897,400000⟩,754736031072256,7488345307134⟩,29,3,1,385928,14⟩
def src_22 : Source 2371 2428 := .rect req_src_22 10000 ⟨bank_2913_4045_897 400000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2382, 2409, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_23 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,16,3,1,385928,28⟩
def src_23 : Source 2371 2428 := .tri req_src_23 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_24 : Request := ⟨⟨⟨2913,4045,897,502000⟩,754736031072256,7488345307134⟩,38,3,1,385928,15⟩
def src_24 : Source 2371 2428 := .rect req_src_24 10000 ⟨bank_2913_4045_897 502000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2382, 2409, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_25 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,19,3,1,385928,29⟩
def src_25 : Source 2371 2428 := .tri req_src_25 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_26 : Request := ⟨⟨⟨2913,4045,897,502000⟩,754736031072256,7488345307134⟩,46,3,1,385928,16⟩
def src_26 : Source 2371 2428 := .rect req_src_26 10000 ⟨bank_2913_4045_897 502000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2381, 2405, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_27 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,25,3,1,385928,31⟩
def src_27 : Source 2371 2428 := .tri req_src_27 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_28 : Request := ⟨⟨⟨2913,4045,897,502000⟩,754736031072256,7488345307134⟩,61,3,1,385928,18⟩
def src_28 : Source 2371 2428 := .rect req_src_28 10000 ⟨bank_2913_4045_897 502000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2409, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_29 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,45,3,1,385928,38⟩
def src_29 : Source 2371 2428 := .tri req_src_29 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2390, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_30 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,51,2,1,257285,20⟩
def src_30 : Source 2371 2428 := .rect req_src_30 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2374, 2386, 2422, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_31 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,48,3,1,385928,39⟩
def src_31 : Source 2371 2428 := .tri req_src_31 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_32 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,76,5,1,643214,19⟩
def src_32 : Source 2371 2428 := .tri req_src_32 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_33 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,83,5,1,643214,35⟩
def src_33 : Source 2371 2428 := .tri req_src_33 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_34 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,104,6,1,771857,16⟩
def src_34 : Source 2371 2428 := .tri req_src_34 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_35 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,114,6,1,771857,43⟩
def src_35 : Source 2371 2428 := .tri req_src_35 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_36 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,58,2,1,257285,21⟩
def src_36 : Source 2371 2428 := .rect req_src_36 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2378, 2396, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_37 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,80,5,1,643214,32⟩
def src_37 : Source 2371 2428 := .tri req_src_37 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2395, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_38 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,69,2,1,257285,26⟩
def src_38 : Source 2371 2428 := .rect req_src_38 10000 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2378, 2396, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_39 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,63,3,1,385928,45⟩
def src_39 : Source 2371 2428 := .tri req_src_39 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2390, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_40 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,36,4,1,514571,21⟩
def src_40 : Source 2371 2428 := .tri req_src_40 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_41 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,56,4,1,514571,36⟩
def src_41 : Source 2371 2428 := .tri req_src_41 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_42 : Request := ⟨⟨⟨2913,4045,897,502000⟩,754736031072256,7488345307134⟩,34,2,1,257285,16⟩
def src_42 : Source 2371 2428 := .rect req_src_42 10000 ⟨bank_2913_4045_897 502000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2374, 2386, 2422, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_43 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,20,2,1,257285,16⟩
def src_43 : Source 2371 2428 := .rect req_src_43 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2381, 2405, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_44 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,44,2,1,257285,19⟩
def src_44 : Source 2371 2428 := .rect req_src_44 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2374, 2386, 2421, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_45 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,53,3,1,385928,19⟩
def src_45 : Source 2371 2428 := .rect req_src_45 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2374, 2386, 2422, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_46 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,91,5,1,643214,41⟩
def src_46 : Source 2371 2428 := .tri req_src_46 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_47 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,142,6,1,771857,78⟩
def src_47 : Source 2371 2428 := .tri req_src_47 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_48 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,128,7,1,900500,14⟩
def src_48 : Source 2371 2428 := .tri req_src_48 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_49 : Request := ⟨⟨⟨2808,3906,854,80000⟩,669724928901120,6440035562832⟩,265,7,1,900500,600⟩
def src_49 : Source 2371 2428 := .tri req_src_49 ⟨bank_2808_3906_854 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_50 : Request := ⟨⟨⟨2955,4109,900,140000⟩,781296308060160,7897067162757⟩,317,7,1,900500,1600⟩
def src_50 : Source 2371 2428 := .tri req_src_50 ⟨bank_2955_4109_900 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_51 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,113,6,1,771857,42⟩
def src_51 : Source 2371 2428 := .tri req_src_51 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_52 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,65,3,1,385928,21⟩
def src_52 : Source 2371 2428 := .rect req_src_52 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2394, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_53 : Request := ⟨⟨⟨2913,4045,897,25000⟩,754736031072256,7488345307134⟩,55,2,1,257285,51⟩
def src_53 : Source 2371 2428 := .tri req_src_53 ⟨bank_2913_4045_897 25000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_54 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,40,4,1,514571,23⟩
def src_54 : Source 2371 2428 := .tri req_src_54 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_55 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,44,4,1,514571,31⟩
def src_55 : Source 2371 2428 := .tri req_src_55 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2421, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_56 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,65,4,1,514571,40⟩
def src_56 : Source 2371 2428 := .tri req_src_56 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2390, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_57 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,82,4,1,514571,48⟩
def src_57 : Source 2371 2428 := .tri req_src_57 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_58 : Request := ⟨⟨⟨2913,4045,897,502000⟩,754736031072256,7488345307134⟩,118,4,1,514571,28⟩
def src_58 : Source 2371 2428 := .rect req_src_58 10000 ⟨bank_2913_4045_897 502000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2374, 2386, 2421, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_59 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,95,4,1,514571,55⟩
def src_59 : Source 2371 2428 := .tri req_src_59 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_60 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,129,7,1,900500,15⟩
def src_60 : Source 2371 2428 := .tri req_src_60 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2421, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_61 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,288,7,1,900500,800⟩
def src_61 : Source 2371 2428 := .tri req_src_61 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_62 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,82,5,1,643214,34⟩
def src_62 : Source 2371 2428 := .tri req_src_62 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2377, 2392, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_63 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,53,3,1,385928,41⟩
def src_63 : Source 2371 2428 := .tri req_src_63 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_64 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,36,2,1,257285,18⟩
def src_64 : Source 2371 2428 := .rect req_src_64 10000 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_65 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,19,3,1,385928,29⟩
def src_65 : Source 2371 2428 := .tri req_src_65 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2377, 2398, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_66 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,43,3,1,385928,37⟩
def src_66 : Source 2371 2428 := .tri req_src_66 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2373, 2379, 2397, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_67 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,87,5,1,643214,38⟩
def src_67 : Source 2371 2428 := .tri req_src_67 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_68 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,105,6,1,771857,17⟩
def src_68 : Source 2371 2428 := .tri req_src_68 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_69 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,138,6,1,771857,74⟩
def src_69 : Source 2371 2428 := .tri req_src_69 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_70 : Request := ⟨⟨⟨2808,3906,854,80000⟩,669724928901120,6440035562832⟩,280,7,1,900500,1000⟩
def src_70 : Source 2371 2428 := .tri req_src_70 ⟨bank_2808_3906_854 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_71 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,108,6,1,771857,37⟩
def src_71 : Source 2371 2428 := .tri req_src_71 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_72 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,34,3,1,385928,34⟩
def src_72 : Source 2371 2428 := .tri req_src_72 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2390, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_73 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,51,3,1,385928,40⟩
def src_73 : Source 2371 2428 := .tri req_src_73 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_74 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,76,5,1,643214,29⟩
def src_74 : Source 2371 2428 := .tri req_src_74 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_75 : Request := ⟨⟨⟨2808,3906,854,25000⟩,669724928901120,6440035562832⟩,48,2,1,257285,49⟩
def src_75 : Source 2371 2428 := .tri req_src_75 ⟨bank_2808_3906_854 25000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_76 : Request := ⟨⟨⟨2924,4062,893,400000⟩,758553969950720,7563813743010⟩,116,3,1,385928,29⟩
def src_76 : Source 2371 2428 := .rect req_src_76 10000 ⟨bank_2924_4062_893 400000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_77 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,46,4,1,514571,32⟩
def src_77 : Source 2371 2428 := .tri req_src_77 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_78 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,70,4,1,514571,42⟩
def src_78 : Source 2371 2428 := .tri req_src_78 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_79 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,28,3,1,385928,32⟩
def src_79 : Source 2371 2428 := .tri req_src_79 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_80 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,24,3,1,385928,15⟩
def src_80 : Source 2371 2428 := .rect req_src_80 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_81 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,46,3,1,385928,18⟩
def src_81 : Source 2371 2428 := .rect req_src_81 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2394, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_82 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,41,4,1,514571,24⟩
def src_82 : Source 2371 2428 := .tri req_src_82 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_83 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,54,4,1,514571,35⟩
def src_83 : Source 2371 2428 := .tri req_src_83 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_84 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,77,5,1,643214,20⟩
def src_84 : Source 2371 2428 := .tri req_src_84 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_85 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,85,5,1,643214,36⟩
def src_85 : Source 2371 2428 := .tri req_src_85 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_86 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,135,6,1,771857,66⟩
def src_86 : Source 2371 2428 := .tri req_src_86 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_87 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,104,6,1,771857,33⟩
def src_87 : Source 2371 2428 := .tri req_src_87 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2390, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_88 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,64,5,1,643214,20⟩
def src_88 : Source 2371 2428 := .tri req_src_88 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_89 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,73,5,1,643214,27⟩
def src_89 : Source 2371 2428 := .tri req_src_89 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_90 : Request := ⟨⟨⟨2913,4045,897,25000⟩,754736031072256,7488345307134⟩,46,2,1,257285,47⟩
def src_90 : Source 2371 2428 := .tri req_src_90 ⟨bank_2913_4045_897 25000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_91 : Request := ⟨⟨⟨2913,4045,897,400000⟩,754736031072256,7488345307134⟩,104,3,1,385928,26⟩
def src_91 : Source 2371 2428 := .rect req_src_91 10000 ⟨bank_2913_4045_897 400000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2394, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_92 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,77,3,1,385928,51⟩
def src_92 : Source 2371 2428 := .tri req_src_92 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_93 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,49,4,1,514571,33⟩
def src_93 : Source 2371 2428 := .tri req_src_93 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_94 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,74,4,1,514571,44⟩
def src_94 : Source 2371 2428 := .tri req_src_94 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_95 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,92,4,1,514571,53⟩
def src_95 : Source 2371 2428 := .tri req_src_95 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_96 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,58,4,1,514571,34⟩
def src_96 : Source 2371 2428 := .tri req_src_96 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_97 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,105,6,1,771857,18⟩
def src_97 : Source 2371 2428 := .tri req_src_97 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_98 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,132,6,1,771857,62⟩
def src_98 : Source 2371 2428 := .tri req_src_98 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_99 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,129,7,1,900500,16⟩
def src_99 : Source 2371 2428 := .tri req_src_99 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_100 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,22,3,1,385928,30⟩
def src_100 : Source 2371 2428 := .tri req_src_100 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_101 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,110,6,1,771857,26⟩
def src_101 : Source 2371 2428 := .tri req_src_101 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_102 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,71,5,1,643214,25⟩
def src_102 : Source 2371 2428 := .tri req_src_102 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_103 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,53,2,1,257285,23⟩
def src_103 : Source 2371 2428 := .rect req_src_103 10000 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2375, 2390, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_104 : Request := ⟨⟨⟨2913,4045,897,300000⟩,754736031072256,7488345307134⟩,108,3,1,385928,27⟩
def src_104 : Source 2371 2428 := .rect req_src_104 10000 ⟨bank_2913_4045_897 300000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_105 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,81,3,1,385928,53⟩
def src_105 : Source 2371 2428 := .tri req_src_105 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_106 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,51,4,1,514571,34⟩
def src_106 : Source 2371 2428 := .tri req_src_106 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_107 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,78,4,1,514571,46⟩
def src_107 : Source 2371 2428 := .tri req_src_107 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_108 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,90,4,1,514571,52⟩
def src_108 : Source 2371 2428 := .tri req_src_108 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_109 : Request := ⟨⟨⟨2913,4045,897,400000⟩,754736031072256,7488345307134⟩,53,3,1,385928,17⟩
def src_109 : Source 2371 2428 := .rect req_src_109 10000 ⟨bank_2913_4045_897 400000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2378, 2396, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_110 : Request := ⟨⟨⟨2924,4062,893,45000⟩,758553969950720,7563813743010⟩,31,3,1,385928,33⟩
def src_110 : Source 2371 2428 := .tri req_src_110 ⟨bank_2924_4062_893 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_111 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,32,3,1,385928,16⟩
def src_111 : Source 2371 2428 := .rect req_src_111 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2374, 2383, 2410, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_112 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,43,4,1,514571,25⟩
def src_112 : Source 2371 2428 := .tri req_src_112 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_113 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,56,4,1,514571,33⟩
def src_113 : Source 2371 2428 := .tri req_src_113 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_114 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,78,5,1,643214,21⟩
def src_114 : Source 2371 2428 := .tri req_src_114 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_115 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,86,5,1,643214,31⟩
def src_115 : Source 2371 2428 := .tri req_src_115 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_116 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,128,6,1,771857,58⟩
def src_116 : Source 2371 2428 := .tri req_src_116 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2408, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_117 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,107,6,1,771857,20⟩
def src_117 : Source 2371 2428 := .tri req_src_117 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2382, 2406, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_118 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,65,5,1,643214,21⟩
def src_118 : Source 2371 2428 := .tri req_src_118 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_119 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,68,5,1,643214,23⟩
def src_119 : Source 2371 2428 := .tri req_src_119 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_120 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,84,3,1,385928,54⟩
def src_120 : Source 2371 2428 := .tri req_src_120 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_121 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,84,4,1,514571,49⟩
def src_121 : Source 2371 2428 := .tri req_src_121 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_122 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,86,4,1,514571,50⟩
def src_122 : Source 2371 2428 := .tri req_src_122 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2386, 2422, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_123 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,28,2,1,257285,17⟩
def src_123 : Source 2371 2428 := .rect req_src_123 10000 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2394, 2428], Compact.rectangleCover (by decide +kernel)⟩

private def req_src_124 : Request := ⟨⟨⟨2924,4062,893,80000⟩,758553969950720,7563813743010⟩,53,4,1,514571,31⟩
def src_124 : Source 2371 2428 := .tri req_src_124 ⟨bank_2924_4062_893 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2382, 2406, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_125 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,82,5,1,643214,26⟩
def src_125 : Source 2371 2428 := .tri req_src_125 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2378, 2396, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_126 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,106,6,1,771857,19⟩
def src_126 : Source 2371 2428 := .tri req_src_126 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_127 : Request := ⟨⟨⟨2913,4045,897,80000⟩,754736031072256,7488345307134⟩,121,6,1,771857,50⟩
def src_127 : Source 2371 2428 := .tri req_src_127 ⟨bank_2913_4045_897 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_128 : Request := ⟨⟨⟨2913,4045,897,140000⟩,754736031072256,7488345307134⟩,130,7,1,900500,17⟩
def src_128 : Source 2371 2428 := .tri req_src_128 ⟨bank_2913_4045_897 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2382, 2409, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_129 : Request := ⟨⟨⟨2955,4109,900,80000⟩,781296308060160,7897067162757⟩,253,7,1,900500,340⟩
def src_129 : Source 2371 2428 := .tri req_src_129 ⟨bank_2955_4109_900 80000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_130 : Request := ⟨⟨⟨2924,4062,893,140000⟩,758553969950720,7563813743010⟩,102,6,1,771857,13⟩
def src_130 : Source 2371 2428 := .tri req_src_130 ⟨bank_2924_4062_893 140000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_131 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,92,3,1,385928,58⟩
def src_131 : Source 2371 2428 := .tri req_src_131 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2374, 2383, 2410, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

private def req_src_132 : Request := ⟨⟨⟨2913,4045,897,45000⟩,754736031072256,7488345307134⟩,31,4,1,514571,26⟩
def src_132 : Source 2371 2428 := .tri req_src_132 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, by decide, by decide, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2390, 2428], _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6976.Band2351.OrdSources
