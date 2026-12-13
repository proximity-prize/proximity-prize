import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Band78A1_O2Small
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78A1.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open K1_14 (Shape)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryRouteS2 (Done Region order2_small)
open Koala6978.ShaveS2Core (dueS2_zero_seed)
open Koala6978.Band78A1.O2Small (smallCap seed_zero_card_le)

abbrev env : Shape := ⟨2978, 4145, 900, 231000⟩
abbrev target : ℕ := 274800565113948169

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

private theorem bank_2206_3067_666 (u : ℕ) : P3_7_1.BankOK ⟨⟨2206, 3067, 666, u⟩, 323067985788928, 2436463767540⟩ :=
  bank_ok 2206 3067 666 u 323067985788928 2436463767540 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2444_3398_738 (u : ℕ) : P3_7_1.BankOK ⟨⟨2444, 3398, 738, u⟩, 439294328832000, 3670615313993⟩ :=
  bank_ok 2444 3398 738 u 439294328832000 3670615313993 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2862_3979_864 (u : ℕ) : P3_7_1.BankOK ⟨⟨2862, 3979, 864, u⟩, 705103508275200, 6897814889432⟩ :=
  bank_ok 2862 3979 864 u 705103508275200 6897814889432 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2913_4045_897 (u : ℕ) : P3_7_1.BankOK ⟨⟨2913, 4045, 897, u⟩, 754736031072256, 7488345307134⟩ :=
  bank_ok 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def order2Check (m : JointLedger.Book) (mWidY g eLo ct a sHi : ℕ) : Bool :=
  let off := ct - a
  decide (ct < eLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (dueS2_zero_seed m mWidY g off eLo g true (smallCap a sHi : ℕ) 0 ≤ target)

theorem o2_seg {m : JointLedger.Book} {mWidY g eLo eHi ct a sLo sHi : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ sHi) (hs55 : sHi ≤ 55)
    (hok : order2Check m mWidY g eLo ct a sHi = true) :
    Done env 2345 2448 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
  simp only [order2Check, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hthresh, hgc, hoffSmall, hoffChar⟩, hpaid⟩ := hok
  refine order2_small hthresh hgc hoffSmall hoffChar hpaid ?_
  intro x hx T hsub hzeros
  obtain ⟨_, _, _, hdeg, _, hupS⟩ := hx
  have hnoPole : ∀ j i, (x.poles.block j).eval (K1_14_1.nodeL i) ≠ 0 := by
    intro j i h0; apply x.nodes i
    have hmul : K1_14_1.poleProduct x.poles = x.poles.block 0 * x.poles.block 1 := rfl
    rw [hmul, Polynomial.eval_mul]; fin_cases j
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
  exact seed_zero_card_le x.family hsub x.crt x.lowHeight x.highHeight hnoPole x.residues
    ha2 ha7 hs1 hs55 (Research6969.OrdinaryCell.native_prime x.native x.primitive)
    (NativeGraphMarks.slope_degree x.native x.primitive)
    ((HelperWeightCap.native_degree x.native x.primitive).trans hdeg)
    (hupS sHi rfl) hzeros

private def req_2_23 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 17, 2, 1, 257245, 20⟩
def src_2_23 : Source env 2345 2448 := .rect req_2_23 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2361,2416,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_24 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 16, 2, 1, 257245, 40⟩
def src_2_24 : Source env 2345 2448 := .tri req_2_24 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_26 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 22, 2, 1, 257245, 42⟩
def src_2_26 : Source env 2345 2448 := .tri req_2_26 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2406,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_28 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 48, 2, 1, 257245, 22⟩
def src_2_28 : Source env 2345 2448 := .rect req_2_28 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2359,2407,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_32 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 26, 2, 1, 257245, 22⟩
def src_2_32 : Source env 2345 2448 := .rect req_2_32 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2359,2408,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_34 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 2, 1, 257245, 46⟩
def src_2_34 : Source env 2345 2448 := .tri req_2_34 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_37 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 44, 2, 1, 257245, 50⟩
def src_2_37 : Source env 2345 2448 := .tri req_2_37 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2360,2411,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_39 : Request := ⟨⟨⟨2913, 4045, 897, 28000⟩, 754736031072256, 7488345307134⟩, 38, 2, 1, 257245, 50⟩
def src_2_39 : Source env 2345 2448 := .tri req_2_39 ⟨bank_2913_4045_897 28000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_40 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 71, 2, 1, 257245, 26⟩
def src_2_40 : Source env 2345 2448 := .rect req_2_40 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2358,2403,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_45 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 98, 2, 1, 257245, 32⟩
def src_2_45 : Source env 2345 2448 := .rect req_2_45 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2355,2390,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_48 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 79, 2, 1, 257245, 32⟩
def src_2_48 : Source env 2345 2448 := .rect req_2_48 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2356,2394,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_14 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 12, 3, 1, 385868, 34⟩
def src_3_14 : Source env 2345 2448 := .tri req_3_14 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_18 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 15, 3, 1, 385868, 35⟩
def src_3_18 : Source env 2345 2448 := .tri req_3_18 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_19 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 18, 3, 1, 385868, 36⟩
def src_3_19 : Source env 2345 2448 := .tri req_3_19 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_23 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 21, 3, 1, 385868, 37⟩
def src_3_23 : Source env 2345 2448 := .tri req_3_23 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_24 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 23, 3, 1, 385868, 38⟩
def src_3_24 : Source env 2345 2448 := .tri req_3_24 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2360,2410,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_25 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 46, 3, 1, 385868, 20⟩
def src_3_25 : Source env 2345 2448 := .rect req_3_25 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2357,2398,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_30 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 29, 3, 1, 385868, 40⟩
def src_3_30 : Source env 2345 2448 := .tri req_3_30 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2398,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_31 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 3, 1, 385868, 42⟩
def src_3_31 : Source env 2345 2448 := .tri req_3_31 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_33 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 58, 3, 1, 385868, 22⟩
def src_3_33 : Source env 2345 2448 := .rect req_3_33 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2356,2394,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_38 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 45, 3, 1, 385868, 46⟩
def src_3_38 : Source env 2345 2448 := .tri req_3_38 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_40 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 54, 3, 1, 385868, 50⟩
def src_3_40 : Source env 2345 2448 := .tri req_3_40 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2398,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_44 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 78, 3, 1, 385868, 26⟩
def src_3_44 : Source env 2345 2448 := .rect req_3_44 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2360,2411,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_51 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 84, 3, 1, 385868, 32⟩
def src_3_51 : Source env 2345 2448 := .rect req_3_51 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2357,2398,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_19 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 22, 4, 1, 514491, 24⟩
def src_4_19 : Source env 2345 2448 := .tri req_4_19 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_25 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 22, 4, 1, 514491, 28⟩
def src_4_25 : Source env 2345 2448 := .tri req_4_25 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2403,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_30 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 26, 4, 1, 514491, 30⟩
def src_4_30 : Source env 2345 2448 := .tri req_4_30 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_34 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 28, 4, 1, 514491, 31⟩
def src_4_34 : Source env 2345 2448 := .tri req_4_34 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_33 : Request := ⟨⟨⟨2913, 4045, 897, 50000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514491, 33⟩
def src_4_33 : Source env 2345 2448 := .tri req_4_33 ⟨bank_2913_4045_897 50000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_39 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514491, 32⟩
def src_4_39 : Source env 2345 2448 := .tri req_4_39 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_41 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 41, 4, 1, 514491, 17⟩
def src_4_41 : Source env 2345 2448 := .rect req_4_41 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2350,2369,2429,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_45 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514491, 33⟩
def src_4_45 : Source env 2345 2448 := .tri req_4_45 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_48 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 34, 4, 1, 514491, 34⟩
def src_4_48 : Source env 2345 2448 := .tri req_4_48 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_49 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 28, 4, 1, 514491, 34⟩
def src_4_49 : Source env 2345 2448 := .tri req_4_49 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2351,2373,2443,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_50 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 46, 4, 1, 514491, 18⟩
def src_4_50 : Source env 2345 2448 := .rect req_4_50 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2356,2394,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_55 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514491, 35⟩
def src_4_55 : Source env 2345 2448 := .tri req_4_55 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2389,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_58 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514491, 36⟩
def src_4_58 : Source env 2345 2448 := .tri req_4_58 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_59 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 52, 4, 1, 514491, 19⟩
def src_4_59 : Source env 2345 2448 := .rect req_4_59 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2354,2386,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_64 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 35, 4, 1, 514491, 37⟩
def src_4_64 : Source env 2345 2448 := .tri req_4_64 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_66 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 37, 4, 1, 514491, 38⟩
def src_4_66 : Source env 2345 2448 := .tri req_4_66 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2399,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_67 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 57, 4, 1, 514491, 20⟩
def src_4_67 : Source env 2345 2448 := .rect req_4_67 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2358,2402,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_71 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514491, 40⟩
def src_4_71 : Source env 2345 2448 := .tri req_4_71 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_73 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 4, 1, 514491, 42⟩
def src_4_73 : Source env 2345 2448 := .tri req_4_73 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2360,2411,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_75 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 68, 4, 1, 514491, 22⟩
def src_4_75 : Source env 2345 2448 := .rect req_4_75 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2354,2385,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_79 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 56, 4, 1, 514491, 46⟩
def src_4_79 : Source env 2345 2448 := .tri req_4_79 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2352,2377,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_81 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 64, 4, 1, 514491, 50⟩
def src_4_81 : Source env 2345 2448 := .tri req_4_81 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2385,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_84 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 86, 4, 1, 514491, 26⟩
def src_4_84 : Source env 2345 2448 := .rect req_4_84 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2356,2394,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_91 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 89, 4, 1, 514491, 32⟩
def src_4_91 : Source env 2345 2448 := .rect req_4_91 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2358,2403,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_20 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 41, 5, 1, 643114, 16⟩
def src_5_20 : Source env 2345 2448 := .tri req_5_20 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_26 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643114, 20⟩
def src_5_26 : Source env 2345 2448 := .tri req_5_26 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2398,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_34 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 39, 5, 1, 643114, 24⟩
def src_5_34 : Source env 2345 2448 := .tri req_5_34 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2399,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_39 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643114, 28⟩
def src_5_39 : Source env 2345 2448 := .tri req_5_39 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_46 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 49, 5, 1, 643114, 30⟩
def src_5_46 : Source env 2345 2448 := .tri req_5_46 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_51 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643114, 31⟩
def src_5_51 : Source env 2345 2448 := .tri req_5_51 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_56 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 5, 1, 643114, 32⟩
def src_5_56 : Source env 2345 2448 := .tri req_5_56 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 54, 5, 1, 643114, 33⟩
def src_5_65 : Source env 2345 2448 := .tri req_5_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2398,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_69 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 56, 5, 1, 643114, 34⟩
def src_5_69 : Source env 2345 2448 := .tri req_5_69 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_77 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 5, 1, 643114, 35⟩
def src_5_77 : Source env 2345 2448 := .tri req_5_77 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_80 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 45, 5, 1, 643114, 35⟩
def src_5_80 : Source env 2345 2448 := .tri req_5_80 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_85 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 47, 5, 1, 643114, 36⟩
def src_5_85 : Source env 2345 2448 := .tri req_5_85 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_92 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 49, 5, 1, 643114, 37⟩
def src_5_92 : Source env 2345 2448 := .tri req_5_92 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_95 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 62, 5, 1, 643114, 38⟩
def src_5_95 : Source env 2345 2448 := .tri req_5_95 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_97 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643114, 38⟩
def src_5_97 : Source env 2345 2448 := .tri req_5_97 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_101 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 65, 5, 1, 643114, 40⟩
def src_5_101 : Source env 2345 2448 := .tri req_5_101 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2395,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_103 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 55, 5, 1, 643114, 40⟩
def src_5_103 : Source env 2345 2448 := .tri req_5_103 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_107 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 59, 5, 1, 643114, 42⟩
def src_5_107 : Source env 2345 2448 := .tri req_5_107 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_114 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 66, 5, 1, 643114, 46⟩
def src_5_114 : Source env 2345 2448 := .tri req_5_114 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2398,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_118 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 73, 5, 1, 643114, 50⟩
def src_5_118 : Source env 2345 2448 := .tri req_5_118 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2399,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_128 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 94, 5, 1, 643114, 32⟩
def src_5_128 : Source env 2345 2448 := .rect req_5_128 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2359,2407,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_130 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 109, 5, 1, 643114, 75⟩
def src_5_130 : Source env 2345 2448 := .tri req_5_130 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_140 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 141, 5, 1, 643114, 55⟩
def src_5_140 : Source env 2345 2448 := .rect req_5_140 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2357,2398,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_160 : Request := ⟨⟨⟨2444, 3398, 738, 60000⟩, 439294328832000, 3670615313993⟩, 167, 5, 1, 643114, 140⟩
def src_5_160 : Source env 2345 2448 := .rect req_5_160 12000 ⟨bank_2444_3398_738 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2356,2394,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_9 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 55, 6, 1, 771737, 1⟩
def src_6_9 : Source env 2345 2448 := .tri req_6_9 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_18 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 66, 6, 1, 771737, 12⟩
def src_6_18 : Source env 2345 2448 := .tri req_6_18 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2398,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_28 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 6, 1, 771737, 16⟩
def src_6_28 : Source env 2345 2448 := .tri req_6_28 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 6, 1, 771737, 20⟩
def src_6_38 : Source env 2345 2448 := .tri req_6_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_47 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 63, 6, 1, 771737, 24⟩
def src_6_47 : Source env 2345 2448 := .tri req_6_47 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_56 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 68, 6, 1, 771737, 28⟩
def src_6_56 : Source env 2345 2448 := .tri req_6_56 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_67 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 70, 6, 1, 771737, 30⟩
def src_6_67 : Source env 2345 2448 := .tri req_6_67 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2360,2411,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_76 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 72, 6, 1, 771737, 31⟩
def src_6_76 : Source env 2345 2448 := .tri req_6_76 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_136 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 81, 6, 1, 771737, 38⟩
def src_6_136 : Source env 2345 2448 := .tri req_6_136 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_158 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 85, 6, 1, 771737, 42⟩
def src_6_158 : Source env 2345 2448 := .tri req_6_158 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2360,2411,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_173 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 77, 6, 1, 771737, 46⟩
def src_6_173 : Source env 2345 2448 := .tri req_6_173 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_193 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 114, 6, 1, 771737, 75⟩
def src_6_193 : Source env 2345 2448 := .tri req_6_193 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2389,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_208 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 143, 6, 1, 771737, 55⟩
def src_6_208 : Source env 2345 2448 := .rect req_6_208 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2357,2398,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_217 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 159, 6, 1, 771737, 140⟩
def src_6_217 : Source env 2345 2448 := .tri req_6_217 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_230 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 198, 6, 1, 771737, 140⟩
def src_6_230 : Source env 2345 2448 := .rect req_6_230 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2355,2390,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_238 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 225, 6, 1, 771737, 350⟩
def src_6_238 : Source env 2345 2448 := .tri req_6_238 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2357,2399,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_10 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 83, 7, 1, 900360, 1⟩
def src_7_10 : Source env 2345 2448 := .tri req_7_10 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_25 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 70, 7, 1, 900360, 12⟩
def src_7_25 : Source env 2345 2448 := .tri req_7_25 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 74, 7, 1, 900360, 16⟩
def src_7_38 : Source env 2345 2448 := .tri req_7_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2407,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_52 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 79, 7, 1, 900360, 20⟩
def src_7_52 : Source env 2345 2448 := .tri req_7_52 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2389,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 83, 7, 1, 900360, 24⟩
def src_7_65 : Source env 2345 2448 := .tri req_7_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2395,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_79 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 87, 7, 1, 900360, 28⟩
def src_7_79 : Source env 2345 2448 := .tri req_7_79 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2402,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_104 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 90, 7, 1, 900360, 31⟩
def src_7_104 : Source env 2345 2448 := .tri req_7_104 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2358,2403,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_135 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 93, 7, 1, 900360, 34⟩
def src_7_135 : Source env 2345 2448 := .tri req_7_135 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2406,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_182 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 99, 7, 1, 900360, 40⟩
def src_7_182 : Source env 2345 2448 := .tri req_7_182 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2359,2406,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_225 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 92, 7, 1, 900360, 50⟩
def src_7_225 : Source env 2345 2448 := .tri req_7_225 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2356,2394,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_234 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 119, 7, 1, 900360, 75⟩
def src_7_234 : Source env 2345 2448 := .tri req_7_234 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_251 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 145, 7, 1, 900360, 55⟩
def src_7_251 : Source env 2345 2448 := .rect req_7_251 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2356,2394,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_256 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 173, 7, 1, 900360, 140⟩
def src_7_256 : Source env 2345 2448 := .tri req_7_256 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_272 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 199, 7, 1, 900360, 140⟩
def src_7_272 : Source env 2345 2448 := .rect req_7_272 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2358,2402,2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_282 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 226, 7, 1, 900360, 350⟩
def src_7_282 : Source env 2345 2448 := .tri req_7_282 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2355,2390,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_301 : Request := ⟨⟨⟨2862, 3979, 864, 90000⟩, 705103508275200, 6897814889432⟩, 268, 7, 1, 900360, 1100⟩
def src_7_301 : Source env 2345 2448 := .tri req_7_301 ⟨bank_2862_3979_864 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2354,2386,2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6978.Band78A1.OrdSources
