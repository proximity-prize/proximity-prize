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
abbrev target : ℕ := 274794844868529405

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
    Done env 2381 2384 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def req_2_23 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 17, 2, 1, 257373, 20⟩
def src_2_23 : Source env 2381 2384 := .rect req_2_23 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_24 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 16, 2, 1, 257373, 40⟩
def src_2_24 : Source env 2381 2384 := .tri req_2_24 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_26 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 22, 2, 1, 257373, 42⟩
def src_2_26 : Source env 2381 2384 := .tri req_2_26 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_28 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 48, 2, 1, 257373, 22⟩
def src_2_28 : Source env 2381 2384 := .rect req_2_28 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_32 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 26, 2, 1, 257373, 22⟩
def src_2_32 : Source env 2381 2384 := .rect req_2_32 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_34 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 2, 1, 257373, 46⟩
def src_2_34 : Source env 2381 2384 := .tri req_2_34 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_37 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 44, 2, 1, 257373, 50⟩
def src_2_37 : Source env 2381 2384 := .tri req_2_37 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_39 : Request := ⟨⟨⟨2913, 4045, 897, 28000⟩, 754736031072256, 7488345307134⟩, 38, 2, 1, 257373, 50⟩
def src_2_39 : Source env 2381 2384 := .tri req_2_39 ⟨bank_2913_4045_897 28000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_40 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 71, 2, 1, 257373, 26⟩
def src_2_40 : Source env 2381 2384 := .rect req_2_40 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_45 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 98, 2, 1, 257373, 32⟩
def src_2_45 : Source env 2381 2384 := .rect req_2_45 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_48 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 79, 2, 1, 257373, 32⟩
def src_2_48 : Source env 2381 2384 := .rect req_2_48 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_14 : Request := ⟨⟨⟨2913, 4045, 897, 37705⟩, 754736031072256, 7488345307134⟩, 12, 3, 1, 386060, 34⟩
def src_3_14 : Source env 2381 2384 := .tri req_3_14 ⟨bank_2913_4045_897 37705, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_18 : Request := ⟨⟨⟨2913, 4045, 897, 37542⟩, 754736031072256, 7488345307134⟩, 15, 3, 1, 386060, 35⟩
def src_3_18 : Source env 2381 2384 := .tri req_3_18 ⟨bank_2913_4045_897 37542, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_19 : Request := ⟨⟨⟨2913, 4045, 897, 37486⟩, 754736031072256, 7488345307134⟩, 18, 3, 1, 386060, 36⟩
def src_3_19 : Source env 2381 2384 := .tri req_3_19 ⟨bank_2913_4045_897 37486, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_23 : Request := ⟨⟨⟨2913, 4045, 897, 37560⟩, 754736031072256, 7488345307134⟩, 21, 3, 1, 386060, 37⟩
def src_3_23 : Source env 2381 2384 := .tri req_3_23 ⟨bank_2913_4045_897 37560, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_24 : Request := ⟨⟨⟨2913, 4045, 897, 35510⟩, 754736031072256, 7488345307134⟩, 23, 3, 1, 386060, 38⟩
def src_3_24 : Source env 2381 2384 := .tri req_3_24 ⟨bank_2913_4045_897 35510, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_25 : Request := ⟨⟨⟨2913, 4045, 897, 190924⟩, 754736031072256, 7488345307134⟩, 46, 3, 1, 386060, 20⟩
def src_3_25 : Source env 2381 2384 := .rect req_3_25 12000 ⟨bank_2913_4045_897 190924, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2381, 2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_30 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 29, 3, 1, 386060, 40⟩
def src_3_30 : Source env 2381 2384 := .tri req_3_30 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_31 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 3, 1, 386060, 42⟩
def src_3_31 : Source env 2381 2384 := .tri req_3_31 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_33 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 58, 3, 1, 386060, 22⟩
def src_3_33 : Source env 2381 2384 := .rect req_3_33 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_38 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 45, 3, 1, 386060, 46⟩
def src_3_38 : Source env 2381 2384 := .tri req_3_38 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_40 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 54, 3, 1, 386060, 50⟩
def src_3_40 : Source env 2381 2384 := .tri req_3_40 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_44 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 78, 3, 1, 386060, 26⟩
def src_3_44 : Source env 2381 2384 := .rect req_3_44 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_51 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 84, 3, 1, 386060, 32⟩
def src_3_51 : Source env 2381 2384 := .rect req_3_51 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_19 : Request := ⟨⟨⟨2913, 4045, 897, 83920⟩, 754736031072256, 7488345307134⟩, 22, 4, 1, 514747, 24⟩
def src_4_19 : Source env 2381 2384 := .tri req_4_19 ⟨bank_2913_4045_897 83920, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_25 : Request := ⟨⟨⟨2913, 4045, 897, 55986⟩, 754736031072256, 7488345307134⟩, 22, 4, 1, 514747, 28⟩
def src_4_25 : Source env 2381 2384 := .tri req_4_25 ⟨bank_2913_4045_897 55986, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_30 : Request := ⟨⟨⟨2913, 4045, 897, 54959⟩, 754736031072256, 7488345307134⟩, 26, 4, 1, 514747, 30⟩
def src_4_30 : Source env 2381 2384 := .tri req_4_30 ⟨bank_2913_4045_897 54959, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_34 : Request := ⟨⟨⟨2913, 4045, 897, 54415⟩, 754736031072256, 7488345307134⟩, 28, 4, 1, 514747, 31⟩
def src_4_34 : Source env 2381 2384 := .tri req_4_34 ⟨bank_2913_4045_897 54415, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_39 : Request := ⟨⟨⟨2913, 4045, 897, 53849⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514747, 32⟩
def src_4_39 : Source env 2381 2384 := .tri req_4_39 ⟨bank_2913_4045_897 53849, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_41 : Request := ⟨⟨⟨2913, 4045, 897, 190883⟩, 754736031072256, 7488345307134⟩, 40, 4, 1, 514747, 17⟩
def src_4_41 : Source env 2381 2384 := .rect req_4_41 12000 ⟨bank_2913_4045_897 190883, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2381, 2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_45 : Request := ⟨⟨⟨2913, 4045, 897, 53259⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514747, 33⟩
def src_4_45 : Source env 2381 2384 := .tri req_4_45 ⟨bank_2913_4045_897 53259, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_48 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 34, 4, 1, 514747, 34⟩
def src_4_48 : Source env 2381 2384 := .tri req_4_48 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_49 : Request := ⟨⟨⟨2913, 4045, 897, 38338⟩, 754736031072256, 7488345307134⟩, 27, 4, 1, 514747, 34⟩
def src_4_49 : Source env 2381 2384 := .tri req_4_49 ⟨bank_2913_4045_897 38338, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_50 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 46, 4, 1, 514747, 18⟩
def src_4_50 : Source env 2381 2384 := .rect req_4_50 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_55 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514747, 35⟩
def src_4_55 : Source env 2381 2384 := .tri req_4_55 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_58 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514747, 36⟩
def src_4_58 : Source env 2381 2384 := .tri req_4_58 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_59 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 52, 4, 1, 514747, 19⟩
def src_4_59 : Source env 2381 2384 := .rect req_4_59 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_64 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 35, 4, 1, 514747, 37⟩
def src_4_64 : Source env 2381 2384 := .tri req_4_64 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_66 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 37, 4, 1, 514747, 38⟩
def src_4_66 : Source env 2381 2384 := .tri req_4_66 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_67 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 57, 4, 1, 514747, 20⟩
def src_4_67 : Source env 2381 2384 := .rect req_4_67 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_71 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514747, 40⟩
def src_4_71 : Source env 2381 2384 := .tri req_4_71 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_73 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 4, 1, 514747, 42⟩
def src_4_73 : Source env 2381 2384 := .tri req_4_73 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_75 : Request := ⟨⟨⟨2913, 4045, 897, 178045⟩, 754736031072256, 7488345307134⟩, 67, 4, 1, 514747, 22⟩
def src_4_75 : Source env 2381 2384 := .rect req_4_75 12000 ⟨bank_2913_4045_897 178045, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2381, 2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_79 : Request := ⟨⟨⟨2913, 4045, 897, 37334⟩, 754736031072256, 7488345307134⟩, 55, 4, 1, 514747, 46⟩
def src_4_79 : Source env 2381 2384 := .tri req_4_79 ⟨bank_2913_4045_897 37334, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2381, 2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_81 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 64, 4, 1, 514747, 50⟩
def src_4_81 : Source env 2381 2384 := .tri req_4_81 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_84 : Request := ⟨⟨⟨2913, 4045, 897, 231000⟩, 754736031072256, 7488345307134⟩, 86, 4, 1, 514747, 26⟩
def src_4_84 : Source env 2381 2384 := .rect req_4_84 12000 ⟨bank_2913_4045_897 231000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_91 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 89, 4, 1, 514747, 32⟩
def src_4_91 : Source env 2381 2384 := .rect req_4_91 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_20 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 41, 5, 1, 643434, 16⟩
def src_5_20 : Source env 2381 2384 := .tri req_5_20 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_26 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643434, 20⟩
def src_5_26 : Source env 2381 2384 := .tri req_5_26 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_34 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 39, 5, 1, 643434, 24⟩
def src_5_34 : Source env 2381 2384 := .tri req_5_34 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_39 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643434, 28⟩
def src_5_39 : Source env 2381 2384 := .tri req_5_39 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_46 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 49, 5, 1, 643434, 30⟩
def src_5_46 : Source env 2381 2384 := .tri req_5_46 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_51 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643434, 31⟩
def src_5_51 : Source env 2381 2384 := .tri req_5_51 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_56 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 5, 1, 643434, 32⟩
def src_5_56 : Source env 2381 2384 := .tri req_5_56 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 54, 5, 1, 643434, 33⟩
def src_5_65 : Source env 2381 2384 := .tri req_5_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_69 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 56, 5, 1, 643434, 34⟩
def src_5_69 : Source env 2381 2384 := .tri req_5_69 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_77 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 5, 1, 643434, 35⟩
def src_5_77 : Source env 2381 2384 := .tri req_5_77 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_80 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 45, 5, 1, 643434, 35⟩
def src_5_80 : Source env 2381 2384 := .tri req_5_80 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_85 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 47, 5, 1, 643434, 36⟩
def src_5_85 : Source env 2381 2384 := .tri req_5_85 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_92 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 49, 5, 1, 643434, 37⟩
def src_5_92 : Source env 2381 2384 := .tri req_5_92 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_95 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 62, 5, 1, 643434, 38⟩
def src_5_95 : Source env 2381 2384 := .tri req_5_95 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_97 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643434, 38⟩
def src_5_97 : Source env 2381 2384 := .tri req_5_97 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_101 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 65, 5, 1, 643434, 40⟩
def src_5_101 : Source env 2381 2384 := .tri req_5_101 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_103 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 55, 5, 1, 643434, 40⟩
def src_5_103 : Source env 2381 2384 := .tri req_5_103 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_107 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 59, 5, 1, 643434, 42⟩
def src_5_107 : Source env 2381 2384 := .tri req_5_107 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_114 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 66, 5, 1, 643434, 46⟩
def src_5_114 : Source env 2381 2384 := .tri req_5_114 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_118 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 73, 5, 1, 643434, 50⟩
def src_5_118 : Source env 2381 2384 := .tri req_5_118 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_128 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 94, 5, 1, 643434, 32⟩
def src_5_128 : Source env 2381 2384 := .rect req_5_128 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_130 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 109, 5, 1, 643434, 75⟩
def src_5_130 : Source env 2381 2384 := .tri req_5_130 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_140 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 141, 5, 1, 643434, 55⟩
def src_5_140 : Source env 2381 2384 := .rect req_5_140 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_160 : Request := ⟨⟨⟨2444, 3398, 738, 60000⟩, 439294328832000, 3670615313993⟩, 167, 5, 1, 643434, 140⟩
def src_5_160 : Source env 2381 2384 := .rect req_5_160 12000 ⟨bank_2444_3398_738 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_9 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 55, 6, 1, 772121, 1⟩
def src_6_9 : Source env 2381 2384 := .tri req_6_9 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_18 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 66, 6, 1, 772121, 12⟩
def src_6_18 : Source env 2381 2384 := .tri req_6_18 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_28 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 6, 1, 772121, 16⟩
def src_6_28 : Source env 2381 2384 := .tri req_6_28 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 6, 1, 772121, 20⟩
def src_6_38 : Source env 2381 2384 := .tri req_6_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_47 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 63, 6, 1, 772121, 24⟩
def src_6_47 : Source env 2381 2384 := .tri req_6_47 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_56 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 68, 6, 1, 772121, 28⟩
def src_6_56 : Source env 2381 2384 := .tri req_6_56 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_67 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 70, 6, 1, 772121, 30⟩
def src_6_67 : Source env 2381 2384 := .tri req_6_67 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_76 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 72, 6, 1, 772121, 31⟩
def src_6_76 : Source env 2381 2384 := .tri req_6_76 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_136 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 81, 6, 1, 772121, 38⟩
def src_6_136 : Source env 2381 2384 := .tri req_6_136 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_158 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 85, 6, 1, 772121, 42⟩
def src_6_158 : Source env 2381 2384 := .tri req_6_158 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_173 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 77, 6, 1, 772121, 46⟩
def src_6_173 : Source env 2381 2384 := .tri req_6_173 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_193 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 114, 6, 1, 772121, 75⟩
def src_6_193 : Source env 2381 2384 := .tri req_6_193 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_208 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 143, 6, 1, 772121, 55⟩
def src_6_208 : Source env 2381 2384 := .rect req_6_208 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_217 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 159, 6, 1, 772121, 140⟩
def src_6_217 : Source env 2381 2384 := .tri req_6_217 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_230 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 198, 6, 1, 772121, 140⟩
def src_6_230 : Source env 2381 2384 := .rect req_6_230 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_238 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 225, 6, 1, 772121, 350⟩
def src_6_238 : Source env 2381 2384 := .tri req_6_238 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_10 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 83, 7, 1, 900808, 1⟩
def src_7_10 : Source env 2381 2384 := .tri req_7_10 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_25 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 70, 7, 1, 900808, 12⟩
def src_7_25 : Source env 2381 2384 := .tri req_7_25 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 74, 7, 1, 900808, 16⟩
def src_7_38 : Source env 2381 2384 := .tri req_7_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_52 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 79, 7, 1, 900808, 20⟩
def src_7_52 : Source env 2381 2384 := .tri req_7_52 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 83, 7, 1, 900808, 24⟩
def src_7_65 : Source env 2381 2384 := .tri req_7_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_79 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 87, 7, 1, 900808, 28⟩
def src_7_79 : Source env 2381 2384 := .tri req_7_79 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_104 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 90, 7, 1, 900808, 31⟩
def src_7_104 : Source env 2381 2384 := .tri req_7_104 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_135 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 93, 7, 1, 900808, 34⟩
def src_7_135 : Source env 2381 2384 := .tri req_7_135 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_182 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 99, 7, 1, 900808, 40⟩
def src_7_182 : Source env 2381 2384 := .tri req_7_182 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_225 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 92, 7, 1, 900808, 50⟩
def src_7_225 : Source env 2381 2384 := .tri req_7_225 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_234 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 119, 7, 1, 900808, 75⟩
def src_7_234 : Source env 2381 2384 := .tri req_7_234 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_251 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 145, 7, 1, 900808, 55⟩
def src_7_251 : Source env 2381 2384 := .rect req_7_251 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_256 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 173, 7, 1, 900808, 140⟩
def src_7_256 : Source env 2381 2384 := .tri req_7_256 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_272 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 199, 7, 1, 900808, 140⟩
def src_7_272 : Source env 2381 2384 := .rect req_7_272 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2384], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_282 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 226, 7, 1, 900808, 350⟩
def src_7_282 : Source env 2381 2384 := .tri req_7_282 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_301 : Request := ⟨⟨⟨2862, 3979, 864, 90000⟩, 705103508275200, 6897814889432⟩, 268, 7, 1, 900808, 1100⟩
def src_7_301 : Source env 2381 2384 := .tri req_7_301 ⟨bank_2862_3979_864 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2384], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6978.Band78A1.OrdSources
