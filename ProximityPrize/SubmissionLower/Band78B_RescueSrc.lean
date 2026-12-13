import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78B_HelperForbid
import ProximityPrize.SubmissionLower.Band78B_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Band78B.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow PhysicalWindow.Compact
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

private theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2406) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2388 req.reserve)
    (hcov : Cover (Triangular req) 2406 2388 ends)
    {h : ℕ} (lo : 2388 ≤ h) (hi : h ≤ 2406)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2388 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  by_contra all
  push Not at all
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank M irr.ne_zero
    hdeg (hsl ▸ sl) hwt hseed hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr sl us hU _ P hP
      rw [RectangularHelperShift.all_axes]; exact all

private theorem avoiding_of_rect_cover (req : Request) (sh : ℕ) (ends : List ℕ)
    (hsh : sh ≤ req.shape.U)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2406) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2388 req.reserve)
    (hcov : Cover (Rectangle req sh) 2406 2388 ends)
    {h : ℕ} (lo : 2388 ≤ h) (hi : h ≤ 2406)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : 2 * req.seed - 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, hrect⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2388 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := rectangle_positive req sh hp ha hb (hJ.trans_le (by omega)) (by omega) hrect
  have haxSum := hseed.trans (Koala6978.RectHelper.seedDegree_le_axis_sum G)
  have hsum : HelperWindowIntervals.box req.shape.U sh 0 + HelperWindowIntervals.box req.shape.U sh 1 ≤ req.shape.U := by
    simp [HelperWindowIntervals.box]; omega
  by_cases h1 : req.seed ≤ PadeNativeQuotient.axis G 1
  · have hlow : ∀ z : Fin 2, HelperWindowIntervals.axis req.seed z ≤ PadeNativeQuotient.axis G z := by
      intro z; fin_cases z
      · simp [HelperWindowIntervals.axis]
      · simpa [HelperWindowIntervals.axis] using h1
    obtain ⟨Q, hQ, hnd⟩ := HelperAvoidance.rect_avoiding hp hl Crt word req.shape
      (HelperWindowIntervals.box req.shape.U sh) (HelperWindowIntervals.axis req.seed)
      M irr sl us hU hdeg (by omega) hwt hlow hsum hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos
    exact ⟨Q, KoalaRect.rectEvaluated_le Crt word _ _ _ hQ, hnd⟩
  · have h0 : req.seed ≤ PadeNativeQuotient.axis G 0 := by omega
    have hlow : ∀ z : Fin 2, Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed) z ≤ PadeNativeQuotient.axis G z := by
      intro z; fin_cases z
      · simpa [Koala6978.RectHelper.swapBox, HelperWindowIntervals.axis] using h0
      · simp [Koala6978.RectHelper.swapBox, HelperWindowIntervals.axis]
    have hsum' : Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh) 0 +
        Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh) 1 ≤ req.shape.U := by
      simp [Koala6978.RectHelper.swapBox, HelperWindowIntervals.box]; omega
    have hpos' : KoalaRect.rectDebit h req.bank.nodeRows req.bank.poleMoment
          (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh)) +
        ∑ W ∈ range (req.top h),
          HelperAvoidance.debitAt req.shape h (req.top h) W req.jet req.slope req.weight
            (HelperAvoidance.rectSlots (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh))
              (Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed))) <
        KoalaRect.area (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh)) *
          K1_14.shapeSum req.shape (fun q j => req.top h + j - q * (131071 - h)) := by
      have hA : KoalaRect.area (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh)) =
          KoalaRect.area (HelperWindowIntervals.box req.shape.U sh) := by
        simp [KoalaRect.area, Koala6978.RectHelper.swapBox]; ring
      have hD : KoalaRect.rectDebit h req.bank.nodeRows req.bank.poleMoment
          (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh)) =
          KoalaRect.rectDebit h req.bank.nodeRows req.bank.poleMoment (HelperWindowIntervals.box req.shape.U sh) := by
        unfold KoalaRect.rectDebit
        rw [hA]
        have hs1 : Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh) 0 +
            Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh) 1 =
            HelperWindowIntervals.box req.shape.U sh 0 + HelperWindowIntervals.box req.shape.U sh 1 := by
          simp [Koala6978.RectHelper.swapBox]; ring
        rw [hs1]
      have hS : ∀ W, HelperAvoidance.debitAt req.shape h (req.top h) W req.jet req.slope req.weight
          (HelperAvoidance.rectSlots (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh))
            (Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed))) =
          HelperAvoidance.debitAt req.shape h (req.top h) W req.jet req.slope req.weight
            (HelperAvoidance.rectSlots (HelperWindowIntervals.box req.shape.U sh) (HelperWindowIntervals.axis req.seed)) := by
        intro W; congr 1; funext k; unfold HelperAvoidance.rectSlots
        have hiff : (∀ z : Fin 2, k * Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed) z ≤ Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh) z) ↔
            (∀ z : Fin 2, k * HelperWindowIntervals.axis req.seed z ≤ HelperWindowIntervals.box req.shape.U sh z) := by
          constructor <;> intro h z <;> fin_cases z
          · simpa [Koala6978.RectHelper.swapBox] using h 1
          · simpa [Koala6978.RectHelper.swapBox] using h 0
          · simpa [Koala6978.RectHelper.swapBox] using h 1
          · simpa [Koala6978.RectHelper.swapBox] using h 0
        simp only [hiff]
        split_ifs
        · simp only [KoalaRect.area, Koala6978.RectHelper.swapBox, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        · rfl
      rw [hD, hA]; simp_rw [hS]; exact hpos
    obtain ⟨Q, hQ, hnd⟩ := HelperAvoidance.rect_avoiding hp hl Crt word req.shape
      (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh))
      (Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed))
      M irr sl us hU hdeg (by omega) hwt hlow hsum' hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos'
    exact ⟨Q, KoalaRect.rectEvaluated_le Crt word _ _ _ hQ, hnd⟩

private abbrev AvS (b : P1_7.Bank) (r a wt sd : ℕ) : Prop :=
  ∀ {h : ℕ}, 2388 ≤ h → h ≤ 2406 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
    a ≤ jetDegree G → wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw → sd ≤ seedDegree G →
    ∃ Q ∈ evaluated Crt word b.shape (Lower6960.HelperSource.cutoffCount b.shape 179623 h r - 1), ¬ G ∣ Q

private theorem mkAv (b : P1_7.Bank) (r a wt sd : ℕ) (ends : List ℕ) (hb : P3_7_1.BankOK b)
    (hJ : b.shape.J < 131071 - 2406 := by decide) (hU : b.shape.U < K1.p := by decide)
    (hres : 2 * r ≤ b.shape.B := by decide)
    (hw : Lower6960.HelperSource.WidthGuard b 179623 2388 r := by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (hcov : Cover (Triangular ⟨b, r, a, 1, wt, sd⟩) 2406 2388 ends := by exact _root_.Opt6972FastCover.triangleCover (by decide +kernel)) :
    AvS b r a wt sd :=
  fun {_} lo hi {_} Crt word {_} M irr sl us hd hwt hs =>
    avoiding_of_tri_cover ⟨b, r, a, 1, wt, sd⟩ ends hb rfl hJ hU hres hw hcov lo hi Crt word M irr sl us hd hwt hs

abbrev bankS_550_765_169 (u : ℕ) : P1_7.Bank := ⟨⟨550, 765, 169, u⟩, 5107022561280, 9636294775⟩
theorem bankS_550_765_169_ok (u : ℕ) : P3_7_1.BankOK (bankS_550_765_169 u) := bank_ok 550 765 169 u 5107022561280 9636294775 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_750_1043_231 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1043, 231, u⟩, 12943495266304, 33265732467⟩
theorem bankS_750_1043_231_ok (u : ℕ) : P3_7_1.BankOK (bankS_750_1043_231 u) := bank_ok 750 1043 231 u 12943495266304 33265732467 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_900_1251_277 (u : ℕ) : P1_7.Bank := ⟨⟨900, 1251, 277, u⟩, 22330855915520, 68743501981⟩
theorem bankS_900_1251_277_ok (u : ℕ) : P3_7_1.BankOK (bankS_900_1251_277 u) := bank_ok 900 1251 277 u 22330855915520 68743501981 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1000_1391_308 (u : ℕ) : P1_7.Bank := ⟨⟨1000, 1391, 308, u⟩, 30632929918976, 105007672509⟩
theorem bankS_1000_1391_308_ok (u : ℕ) : P3_7_1.BankOK (bankS_1000_1391_308 u) := bank_ok 1000 1391 308 u 30632929918976 105007672509 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1200_1669_366 (u : ℕ) : P1_7.Bank := ⟨⟨1200, 1669, 366, u⟩, 52501327642624, 215795999824⟩
theorem bankS_1200_1669_366_ok (u : ℕ) : P3_7_1.BankOK (bankS_1200_1669_366 u) := bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1300_1808_400 (u : ℕ) : P1_7.Bank := ⟨⟨1300, 1808, 400, u⟩, 67176772403200, 299106299112⟩
theorem bankS_1300_1808_400_ok (u : ℕ) : P3_7_1.BankOK (bankS_1300_1808_400 u) := bank_ok 1300 1808 400 u 67176772403200 299106299112 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1500_2086_462 (u : ℕ) : P1_7.Bank := ⟨⟨1500, 2086, 462, u⟩, 103224423219200, 530132475704⟩
theorem bankS_1500_2086_462_ok (u : ℕ) : P3_7_1.BankOK (bankS_1500_2086_462 u) := bank_ok 1500 2086 462 u 103224423219200 530132475704 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1700_2364_523 (u : ℕ) : P1_7.Bank := ⟨⟨1700, 2364, 523, u⟩, 150078298259456, 873263377872⟩
theorem bankS_1700_2364_523_ok (u : ℕ) : P3_7_1.BankOK (bankS_1700_2364_523 u) := bank_ok 1700 2364 523 u 150078298259456 873263377872 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1800_2503_554 (u : ℕ) : P1_7.Bank := ⟨⟨1800, 2503, 554, u⟩, 178181165547520, 1097652891342⟩
theorem bankS_1800_2503_554_ok (u : ℕ) : P3_7_1.BankOK (bankS_1800_2503_554 u) := bank_ok 1800 2503 554 u 178181165547520 1097652891342 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2066_2873_630 (u : ℕ) : P1_7.Bank := ⟨⟨2066, 2873, 630, u⟩, 267443819249664, 1890743776856⟩
theorem bankS_2066_2873_630_ok (u : ℕ) : P3_7_1.BankOK (bankS_2066_2873_630 u) := bank_ok 2066 2873 630 u 267443819249664 1890743776856 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2200_3060_677 (u : ℕ) : P1_7.Bank := ⟨⟨2200, 3060, 677, u⟩, 325126207569920, 2449643267876⟩
theorem bankS_2200_3060_677_ok (u : ℕ) : P3_7_1.BankOK (bankS_2200_3060_677 u) := bank_ok 2200 3060 677 u 325126207569920 2449643267876 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2400_3338_739 (u : ℕ) : P1_7.Bank := ⟨⟨2400, 3338, 739, u⟩, 422224065986560, 3469685073278⟩
theorem bankS_2400_3338_739_ok (u : ℕ) : P3_7_1.BankOK (bankS_2400_3338_739 u) := bank_ok 2400 3338 739 u 422224065986560 3469685073278 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2582_3591_788 (u : ℕ) : P1_7.Bank := ⟨⟨2582, 3591, 788, u⟩, 522137658720256, 4614629714184⟩
theorem bankS_2582_3591_788_ok (u : ℕ) : P3_7_1.BankOK (bankS_2582_3591_788 u) := bank_ok 2582 3591 788 u 522137658720256 4614629714184 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2750_3824_838 (u : ℕ) : P1_7.Bank := ⟨⟨2750, 3824, 838, u⟩, 630035852558336, 5926931532826⟩
theorem bankS_2750_3824_838_ok (u : ℕ) : P3_7_1.BankOK (bankS_2750_3824_838 u) := bank_ok 2750 3824 838 u 630035852558336 5926931532826 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3000_4173_924 (u : ℕ) : P1_7.Bank := ⟨⟨3000, 4173, 924, u⟩, 824502530867200, 8471730816917⟩
theorem bankS_3000_4173_924_ok (u : ℕ) : P3_7_1.BankOK (bankS_3000_4173_924 u) := bank_ok 3000 4173 924 u 824502530867200 8471730816917 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3163_4399_965 (u : ℕ) : P1_7.Bank := ⟨⟨3163, 4399, 965, u⟩, 959312268099584, 10384799081403⟩
theorem bankS_3163_4399_965_ok (u : ℕ) : P3_7_1.BankOK (bankS_3163_4399_965 u) := bank_ok 3163 4399 965 u 959312268099584 10384799081403 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3200_4451_985 (u : ℕ) : P1_7.Bank := ⟨⟨3200, 4451, 985, u⟩, 1000080430858240, 10958832141786⟩
theorem bankS_3200_4451_985_ok (u : ℕ) : P3_7_1.BankOK (bankS_3200_4451_985 u) := bank_ok 3200 4451 985 u 1000080430858240 10958832141786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3400_4729_1047 (u : ℕ) : P1_7.Bank := ⟨⟨3400, 4729, 1047, u⟩, 1199836134113280, 13967474750589⟩
theorem bankS_3400_4729_1047_ok (u : ℕ) : P3_7_1.BankOK (bankS_3400_4729_1047 u) := bank_ok 3400 4729 1047 u 1199836134113280 13967474750589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3629_5047_1126 (u : ℕ) : P1_7.Bank := ⟨⟨3629, 5047, 1126, u⟩, 1467231441256448, 18226904912059⟩
theorem bankS_3629_5047_1126_ok (u : ℕ) : P3_7_1.BankOK (bankS_3629_5047_1126 u) := bank_ok 3629 5047 1126 u 1467231441256448 18226904912059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4000_5564_1232 (u : ℕ) : P1_7.Bank := ⟨⟨4000, 5564, 1232, u⟩, 1953610554408960, 26761481368731⟩
theorem bankS_4000_5564_1232_ok (u : ℕ) : P3_7_1.BankOK (bankS_4000_5564_1232 u) := bank_ok 4000 5564 1232 u 1953610554408960 26761481368731 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4132_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4132, 5745, 1260, u⟩, 2137102826340352, 30190922234628⟩
theorem bankS_4132_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankS_4132_5745_1260 u) := bank_ok 4132 5745 1260 u 2137102826340352 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4200_5842_1293 (u : ℕ) : P1_7.Bank := ⟨⟨4200, 5842, 1293, u⟩, 2260625590583296, 32511104194711⟩
theorem bankS_4200_5842_1293_ok (u : ℕ) : P3_7_1.BankOK (bankS_4200_5842_1293 u) := bank_ok 4200 5842 1293 u 2260625590583296 32511104194711 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4544_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4544, 6320, 1386, u⟩, 2842507046289408, 44207931012786⟩
theorem bankS_4544_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankS_4544_6320_1386 u) := bank_ok 4544 6320 1386 u 2842507046289408 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4546_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4546, 6320, 1386, u⟩, 2845308535963648, 44207931012786⟩
theorem bankS_4546_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankS_4546_6320_1386 u) := bank_ok 4546 6320 1386 u 2845308535963648 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4600_6398_1416 (u : ℕ) : P1_7.Bank := ⟨⟨4600, 6398, 1416, u⟩, 2969468324020224, 46762163505803⟩
theorem bankS_4600_6398_1416_ok (u : ℕ) : P3_7_1.BankOK (bankS_4600_6398_1416 u) := bank_ok 4600 6398 1416 u 2969468324020224 46762163505803 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4950_6883_1508 (u : ℕ) : P1_7.Bank := ⟨⟨4950, 6883, 1508, u⟩, 3670819151282176, 62139346622452⟩
theorem bankS_4950_6883_1508_ok (u : ℕ) : P3_7_1.BankOK (bankS_4950_6883_1508 u) := bank_ok 4950 6883 1508 u 3670819151282176 62139346622452 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5164_7181_1575 (u : ℕ) : P1_7.Bank := ⟨⟨5164, 7181, 1575, u⟩, 4171264578027520, 73678556455117⟩
theorem bankS_5164_7181_1575_ok (u : ℕ) : P3_7_1.BankOK (bankS_5164_7181_1575 u) := bank_ok 5164 7181 1575 u 4171264578027520 73678556455117 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5200_7233_1601 (u : ℕ) : P1_7.Bank := ⟨⟨5200, 7233, 1601, u⟩, 4289697363001344, 76377958449929⟩
theorem bankS_5200_7233_1601_ok (u : ℕ) : P3_7_1.BankOK (bankS_5200_7233_1601 u) := bank_ok 5200 7233 1601 u 4289697363001344 76377958449929 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5443_7571_1660 (u : ℕ) : P1_7.Bank := ⟨⟨5443, 7571, 1660, u⟩, 4884104616607744, 91007799472568⟩
theorem bankS_5443_7571_1660_ok (u : ℕ) : P3_7_1.BankOK (bankS_5443_7571_1660 u) := bank_ok 5443 7571 1660 u 4884104616607744 91007799472568 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6000_8346_1848 (u : ℕ) : P1_7.Bank := ⟨⟨6000, 8346, 1848, u⟩, 6590851428909056, 135412325261649⟩
theorem bankS_6000_8346_1848_ok (u : ℕ) : P3_7_1.BankOK (bankS_6000_8346_1848 u) := bank_ok 6000 8346 1848 u 6590851428909056 135412325261649 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6200_8624_1909 (u : ℕ) : P1_7.Bank := ⟨⟨6200, 8624, 1909, u⟩, 7270231424368640, 154336024213345⟩
theorem bankS_6200_8624_1909_ok (u : ℕ) : P3_7_1.BankOK (bankS_6200_8624_1909 u) := bank_ok 6200 8624 1909 u 7270231424368640 154336024213345 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_7500_10432_2310 (u : ℕ) : P1_7.Bank := ⟨⟨7500, 10432, 2310, u⟩, 12870738034032640, 330479400667760⟩
theorem bankS_7500_10432_2310_ok (u : ℕ) : P3_7_1.BankOK (bankS_7500_10432_2310 u) := bank_ok 7500 10432 2310 u 12870738034032640 330479400667760 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8000_11128_2464 (u : ℕ) : P1_7.Bank := ⟨⟨8000, 11128, 2464, u⟩, 15619696581672960, 427862899293106⟩
theorem bankS_8000_11128_2464_ok (u : ℕ) : P3_7_1.BankOK (bankS_8000_11128_2464 u) := bank_ok 8000 11128 2464 u 15619696581672960 427862899293106 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8179_11376_2495 (u : ℕ) : P1_7.Bank := ⟨⟨8179, 11376, 2495, u⟩, 16569934083522560, 463832821353168⟩
theorem bankS_8179_11376_2495_ok (u : ℕ) : P3_7_1.BankOK (bankS_8179_11376_2495 u) := bank_ok 8179 11376 2495 u 16569934083522560 463832821353168 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8263_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8263, 11492, 2521, u⟩, 17087562202480640, 483122636685517⟩
theorem bankS_8263_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankS_8263_11492_2521 u) := bank_ok 8263 11492 2521 u 17087562202480640 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9055_12591_2818 (u : ℕ) : P1_7.Bank := ⟨⟨9055, 12591, 2818, u⟩, 22827255166140416, 707068686740132⟩
theorem bankS_9055_12591_2818_ok (u : ℕ) : P3_7_1.BankOK (bankS_9055_12591_2818 u) := bank_ok 9055 12591 2818 u 22827255166140416 707068686740132 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9056_12591_2818 (u : ℕ) : P1_7.Bank := ⟨⟨9056, 12591, 2818, u⟩, 22832906176299008, 707068686740132⟩
theorem bankS_9056_12591_2818_ok (u : ℕ) : P3_7_1.BankOK (bankS_9056_12591_2818 u) := bank_ok 9056 12591 2818 u 22832906176299008 707068686740132 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10291_14308_3202 (u : ℕ) : P1_7.Bank := ⟨⟨10291, 14308, 3202, u⟩, 33501697852047360, 1178887184264970⟩
theorem bankS_10291_14308_3202_ok (u : ℕ) : P3_7_1.BankOK (bankS_10291_14308_3202 u) := bank_ok 10291 14308 3202 u 33501697852047360 1178887184264970 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10331_14365_3151 (u : ℕ) : P1_7.Bank := ⟨⟨10331, 14365, 3151, u⟩, 33384585576316928, 1179253760430386⟩
theorem bankS_10331_14365_3151_ok (u : ℕ) : P3_7_1.BankOK (bankS_10331_14365_3151 u) := bank_ok 10331 14365 3151 u 33384585576316928 1179253760430386 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10500_14605_3234 (u : ℕ) : P1_7.Bank := ⟨⟨10500, 14605, 3234, u⟩, 35310975093309440, 1269335632849963⟩
theorem bankS_10500_14605_3234_ok (u : ℕ) : P3_7_1.BankOK (bankS_10500_14605_3234 u) := bank_ok 10500 14605 3234 u 35310975093309440 1269335632849963 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10886_15142_3321 (u : ℕ) : P1_7.Bank := ⟨⟨10886, 15142, 3321, u⟩, 39064802976595968, 1455660819669337⟩
theorem bankS_10886_15142_3321_ok (u : ℕ) : P3_7_1.BankOK (bankS_10886_15142_3321 u) := bank_ok 10886 15142 3321 u 39064802976595968 1455660819669337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_11983_16663_3655 (u : ℕ) : P1_7.Bank := ⟨⟨11983, 16663, 3655, u⟩, 52095493754322944, 2134793647901587⟩
theorem bankS_11983_16663_3655_ok (u : ℕ) : P3_7_1.BankOK (bankS_11983_16663_3655 u) := bank_ok 11983 16663 3655 u 52095493754322944 2134793647901587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_12500_17387_3850 (u : ℕ) : P1_7.Bank := ⟨⟨12500, 17387, 3850, u⟩, 59571798402662400, 2549337292562565⟩
theorem bankS_12500_17387_3850_ok (u : ℕ) : P3_7_1.BankOK (bankS_12500_17387_3850 u) := bank_ok 12500 17387 3850 u 59571798402662400 2549337292562565 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14000_19474_4312 (u : ℕ) : P1_7.Bank := ⟨⟨14000, 19474, 4312, u⟩, 83690711810048000, 4011596941753893⟩
theorem bankS_14000_19474_4312_ok (u : ℕ) : P3_7_1.BankOK (bankS_14000_19474_4312 u) := bank_ok 14000 19474 4312 u 83690711810048000 4011596941753893 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14500_20169_4466 (u : ℕ) : P1_7.Bank := ⟨⟨14500, 20169, 4466, u⟩, 92980553572941824, 4615683932585509⟩
theorem bankS_14500_20169_4466_ok (u : ℕ) : P3_7_1.BankOK (bankS_14500_20169_4466 u) := bank_ok 14500 20169 4466 u 92980553572941824 4615683932585509 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14872_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872, 20685, 4537, u⟩, 99594947834150912, 5068815110180087⟩
theorem bankS_14872_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14872_20685_4537 u) := bank_ok 14872 20685 4537 u 99594947834150912 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14873_20686_4538 (u : ℕ) : P1_7.Bank := ⟨⟨14873, 20686, 4538, u⟩, 99626643532021760, 5070475042365353⟩
theorem bankS_14873_20686_4538_ok (u : ℕ) : P3_7_1.BankOK (bankS_14873_20686_4538 u) := bank_ok 14873 20686 4538 u 99626643532021760 5070475042365353 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14874_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14874, 20685, 4537, u⟩, 99624937888940032, 5068815110180087⟩
theorem bankS_14874_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14874_20685_4537 u) := bank_ok 14874 20685 4537 u 99624937888940032 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16366_22754_4991 (u : ℕ) : P1_7.Bank := ⟨⟨16366, 22754, 4991, u⟩, 132686505268215808, 7421851739929240⟩
theorem bankS_16366_22754_4991_ok (u : ℕ) : P3_7_1.BankOK (bankS_16366_22754_4991 u) := bank_ok 16366 22754 4991 u 132686505268215808 7421851739929240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16500_22951_5082 (u : ℕ) : P1_7.Bank := ⟨⟨16500, 22951, 5082, u⟩, 137000726014197760, 7738953877768147⟩
theorem bankS_16500_22951_5082_ok (u : ℕ) : P3_7_1.BankOK (bankS_16500_22951_5082 u) := bank_ok 16500 22951 5082 u 137000726014197760 7738953877768147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21000_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21000, 29211, 6468, u⟩, 282424505488900096, 20305809478396639⟩
theorem bankS_21000_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankS_21000_29211_6468 u) := bank_ok 21000 29211 6468 u 282424505488900096 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21443_29807_6538 (u : ℕ) : P1_7.Bank := ⟨⟨21443, 29807, 6538, u⟩, 298373907939328000, 21853148538536044⟩
theorem bankS_21443_29807_6538_ok (u : ℕ) : P3_7_1.BankOK (bankS_21443_29807_6538 u) := bank_ok 21443 29807 6538 u 298373907939328000 21853148538536044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21787_30285_6643 (u : ℕ) : P1_7.Bank := ⟨⟨21787, 30285, 6643, u⟩, 312968522174038016, 23289338119682095⟩
theorem bankS_21787_30285_6643_ok (u : ℕ) : P3_7_1.BankOK (bankS_21787_30285_6643 u) := bank_ok 21787 30285 6643 u 312968522174038016 23289338119682095 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_23635_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23635, 32867, 7209, u⟩, 399653761767178240, 32304329414079368⟩
theorem bankS_23635_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankS_23635_32867_7209 u) := bank_ok 23635 32867 7209 u 399653761767178240 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_23646_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23646, 32867, 7209, u⟩, 400070333438361600, 32304329414079368⟩
theorem bankS_23646_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankS_23646_32867_7209 u) := bank_ok 23646 32867 7209 u 400070333438361600 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_25000_34775_7700 (u : ℕ) : P1_7.Bank := ⟨⟨25000, 34775, 7700, u⟩, 476484685122764800, 40783389340180588⟩
theorem bankS_25000_34775_7700_ok (u : ℕ) : P3_7_1.BankOK (bankS_25000_34775_7700 u) := bank_ok 25000 34775 7700 u 476484685122764800 40783389340180588 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26000_36153_7930 (u : ℕ) : P1_7.Bank := ⟨⟨26000, 36153, 7930, u⟩, 532003293522821120, 47293188339362755⟩
theorem bankS_26000_36153_7930_ok (u : ℕ) : P3_7_1.BankOK (bankS_26000_36153_7930 u) := bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26770_37233_8167 (u : ℕ) : P1_7.Bank := ⟨⟨26770, 37233, 8167, u⟩, 580796663773265920, 53202844997699535⟩
theorem bankS_26770_37233_8167_ok (u : ℕ) : P3_7_1.BankOK (bankS_26770_37233_8167 u) := bank_ok 26770 37233 8167 u 580796663773265920 53202844997699535 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26862_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26862, 37349, 8192, u⟩, 586637836432965632, 53866651880632352⟩
theorem bankS_26862_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26862_37349_8192 u) := bank_ok 26862 37349 8192 u 586637836432965632 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26865_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26865, 37349, 8192, u⟩, 586784536061542400, 53866651880632352⟩
theorem bankS_26865_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26865_37349_8192 u) := bank_ok 26865 37349 8192 u 586784536061542400 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_34000_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34000, 47294, 10472, u⟩, 1198516534462382080, 139511936222289927⟩
theorem bankS_34000_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34000_47294_10472 u) := bank_ok 34000 47294 10472 u 1198516534462382080 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_131860_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 131860, 29260, u⟩, 26142041060543037440, 8443456498650589470⟩
theorem bankS_95000_131860_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_131860_29260 u) := bank_ok 95000 131860 29260 u 26142041060543037440 8443456498650589470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_132003_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 132003, 29260, u⟩, 26142041060543037440, 8472990770036377210⟩
theorem bankS_95000_132003_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_132003_29260 u) := bank_ok 95000 132003 29260 u 26142041060543037440 8472990770036377210 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS_94957_131860_29260 (u : ℕ) : P1_7.Bank := ⟨⟨94957, 131860, 29260, u⟩, 26115539099106148352, 8443456498650589470⟩
theorem bankS_94957_131860_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_94957_131860_29260 u) := bank_ok 94957 131860 29260 u 26115539099106148352 8443456498650589470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16501_22951_5082 (u : ℕ) : P1_7.Bank := ⟨⟨16501, 22951, 5082, u⟩, 137019327406407680, 7738953877768147⟩
theorem bankS_16501_22951_5082_ok (u : ℕ) : P3_7_1.BankOK (bankS_16501_22951_5082 u) := bank_ok 16501 22951 5082 u 137019327406407680 7738953877768147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21004_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21004, 29211, 6468, u⟩, 282545033455861760, 20305809478396639⟩
theorem bankS_21004_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankS_21004_29211_6468 u) := bank_ok 21004 29211 6468 u 282545033455861760 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21002_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21002, 29211, 6468, u⟩, 282484766080761856, 20305809478396639⟩
theorem bankS_21002_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankS_21002_29211_6468 u) := bank_ok 21002 29211 6468 u 282484766080761856 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_34055_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34055, 47294, 10472, u⟩, 1202864094104780800, 139511936222289927⟩
theorem bankS_34055_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34055_47294_10472 u) := bank_ok 34055 47294 10472 u 1202864094104780800 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankK3 : P1_7.Bank := bankS_3629_5047_1126 150000
abbrev resK3 : ℕ := 50
private def req_k3_a2 : Request := ⟨bankK3, resK3, 2, 1, 257329, 21⟩
theorem av_k3_a2 : AvS bankK3 resK3 2 257329 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a2 12000 [2406] (by decide) (bankS_3629_5047_1126_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a2 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a2; omega)
private def req_k3_a3 : Request := ⟨bankK3, resK3, 3, 1, 385994, 20⟩
theorem av_k3_a3 : AvS bankK3 resK3 3 385994 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a3 12000 [2406] (by decide) (bankS_3629_5047_1126_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a3 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a3; omega)
theorem av_k3_a4 : AvS bankK3 resK3 4 514659 33 := mkAv bankK3 resK3 4 514659 33 [2395, 2406] (bankS_3629_5047_1126_ok 150000)
theorem av_k3_a5 : AvS bankK3 resK3 5 643324 17 := mkAv bankK3 resK3 5 643324 17 [2406] (bankS_3629_5047_1126_ok 150000)
theorem av_k3_a6 : AvS bankK3 resK3 6 771989 1 := mkAv bankK3 resK3 6 771989 1 [2406] (bankS_3629_5047_1126_ok 150000)
theorem av_k3_a7 : AvS bankK3 resK3 7 900654 1 := mkAv bankK3 resK3 7 900654 1 [2406] (bankS_3629_5047_1126_ok 150000)

abbrev numCls : ℕ := 6
def clsBank (idx : Fin numCls) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_2750_3824_838 88458
  | 1 => bankS_4544_6320_1386 118826
  | 2 => bankS_8263_11492_2521 201520
  | 3 => bankS_14872_20685_4537 342148
  | 4 => bankS_2750_3824_838 59368
  | _ => bankS_4544_6320_1386 102936
def clsRes (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 1
  | 1 => 7
  | 2 => 20
  | 3 => 42
  | 4 => 1
  | _ => 9
def clsSdReq (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 27
  | 1 => 27
  | 2 => 27
  | 3 => 27
  | 4 => 28
  | _ => 28
theorem av_cls_0 : AvS (bankS_2750_3824_838 88458) 1 3 385994 27 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2750_3824_838_ok 88458)
theorem av_cls_1 : AvS (bankS_4544_6320_1386 118826) 7 3 385994 27 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4544_6320_1386_ok 118826)
theorem av_cls_2 : AvS (bankS_8263_11492_2521 201520) 20 3 385994 27 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_8263_11492_2521_ok 201520)
theorem av_cls_3 : AvS (bankS_14872_20685_4537 342148) 42 3 385994 27 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_14872_20685_4537_ok 342148)
theorem av_cls_4 : AvS (bankS_2750_3824_838 59368) 1 3 385994 28 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2750_3824_838_ok 59368)
theorem av_cls_5 : AvS (bankS_4544_6320_1386 102936) 9 3 385994 28 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4544_6320_1386_ok 102936)

abbrev numSolo : ℕ := 309
def soloBank (idx : Fin numSolo) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_3163_4399_965 171350
  | 1 => bankS_5443_7571_1660 269609
  | 2 => bankS_10886_15142_3321 558618
  | 3 => bankS_14873_20686_4538 1255037
  | 4 => bankS_26770_37233_8167 1305280
  | 5 => bankS_3163_4399_965 88342
  | 6 => bankS_4950_6883_1508 156170
  | 7 => bankS_8179_11376_2495 295328
  | 8 => bankS_1200_1669_366 40585
  | 9 => bankS_2582_3591_788 91841
  | 10 => bankS_5164_7181_1575 197144
  | 11 => bankS_11983_16663_3655 469911
  | 12 => bankS_14874_20685_4537 560640
  | 13 => bankS_23635_32867_7209 830709
  | 14 => bankS_26862_37349_8192 411709
  | 15 => bankS_9055_12591_2818 144316
  | 16 => bankS_10291_14308_3202 135387
  | 17 => bankS_9056_12591_2818 129570
  | 18 => bankS_1200_1669_366 21867
  | 19 => bankS_2066_2873_630 44530
  | 20 => bankS_4132_5745_1260 126024
  | 21 => bankS_10331_14365_3151 308238
  | 22 => bankS_16366_22754_4991 586172
  | 23 => bankS_26000_36153_7930 550000
  | 24 => bankS_1200_1669_366 17137
  | 25 => bankS_2066_2873_630 39545
  | 26 => bankS_4546_6320_1386 128993
  | 27 => bankS_21443_29807_6538 722533
  | 28 => bankS_21787_30285_6643 723165
  | 29 => bankS_23646_32867_7209 758296
  | 30 => bankS_26862_37349_8192 289911
  | 31 => bankS_26865_37349_8192 306374
  | 32 => bankS_9056_12591_2818 210938
  | 33 => bankS_9056_12591_2818 160281
  | 34 => bankS_95000_132003_29260 3158216
  | 35 => bankS_94957_131860_29260 1104747
  | 36 => bankS_1700_2364_523 18633
  | 37 => bankS_2400_3338_739 25881
  | 38 => bankS_4000_5564_1232 39648
  | 39 => bankS_4600_6398_1416 54900
  | 40 => bankS_10500_14605_3234 105578
  | 41 => bankS_16500_22951_5082 180188
  | 42 => bankS_1000_1391_308 9225
  | 43 => bankS_1300_1808_400 12490
  | 44 => bankS_2200_3060_677 19274
  | 45 => bankS_2400_3338_739 26392
  | 46 => bankS_6000_8346_1848 52407
  | 47 => bankS_10500_14605_3234 93060
  | 48 => bankS_16501_22951_5082 151844
  | 49 => bankS_750_1043_231 7164
  | 50 => bankS_1300_1808_400 10981
  | 51 => bankS_1500_2086_462 14143
  | 52 => bankS_2400_3338_739 21627
  | 53 => bankS_4200_5842_1293 38860
  | 54 => bankS_7500_10432_2310 70035
  | 55 => bankS_550_765_169 6296
  | 56 => bankS_900_1251_277 8228
  | 57 => bankS_1500_2086_462 12481
  | 58 => bankS_2400_3338_739 19380
  | 59 => bankS_4200_5842_1293 34521
  | 60 => bankS_7500_10432_2310 62000
  | 61 => bankS_12500_17387_3850 104219
  | 62 => bankS_21000_29211_6468 176331
  | 63 => bankS_34000_47294_10472 291831
  | 64 => bankS_550_765_169 5207
  | 65 => bankS_900_1251_277 7539
  | 66 => bankS_1500_2086_462 11689
  | 67 => bankS_2400_3338_739 18248
  | 68 => bankS_4200_5842_1293 32396
  | 69 => bankS_7500_10432_2310 58114
  | 70 => bankS_12500_17387_3850 97521
  | 71 => bankS_21000_29211_6468 164762
  | 72 => bankS_34000_47294_10472 271413
  | 73 => bankS_550_765_169 4776
  | 74 => bankS_900_1251_277 7105
  | 75 => bankS_1500_2086_462 11137
  | 76 => bankS_2400_3338_739 17440
  | 77 => bankS_4200_5842_1293 30902
  | 78 => bankS_7500_10432_2310 55396
  | 79 => bankS_12500_17387_3850 92872
  | 80 => bankS_21000_29211_6468 156781
  | 81 => bankS_34000_47294_10472 257616
  | 82 => bankS_4200_5842_1293 125474
  | 83 => bankS_5200_7233_1601 252200
  | 84 => bankS_7500_10432_2310 597579
  | 85 => bankS_14500_20169_4466 600170
  | 86 => bankS_3200_4451_985 78578
  | 87 => bankS_5200_7233_1601 99567
  | 88 => bankS_7500_10432_2310 149527
  | 89 => bankS_12500_17387_3850 293831
  | 90 => bankS_3200_4451_985 55410
  | 91 => bankS_4000_5564_1232 87384
  | 92 => bankS_6200_8624_1909 122525
  | 93 => bankS_10500_14605_3234 268540
  | 94 => bankS_21000_29211_6468 395761
  | 95 => bankS_1700_2364_523 26733
  | 96 => bankS_2400_3338_739 36666
  | 97 => bankS_4000_5564_1232 52345
  | 98 => bankS_4600_6398_1416 88640
  | 99 => bankS_10500_14605_3234 140841
  | 100 => bankS_16500_22951_5082 257940
  | 101 => bankS_1700_2364_523 21959
  | 102 => bankS_2400_3338_739 30508
  | 103 => bankS_3000_4173_924 43568
  | 104 => bankS_4600_6398_1416 64395
  | 105 => bankS_8000_11128_2464 119745
  | 106 => bankS_14000_19474_4312 225240
  | 107 => bankS_25000_34775_7700 364944
  | 108 => bankS_1300_1808_400 19741
  | 109 => bankS_1800_2503_554 27279
  | 110 => bankS_3000_4173_924 36710
  | 111 => bankS_4600_6398_1416 55128
  | 112 => bankS_8000_11128_2464 99506
  | 113 => bankS_14000_19474_4312 180137
  | 114 => bankS_21000_29211_6468 334062
  | 115 => bankS_1300_1808_400 14332
  | 116 => bankS_1800_2503_554 19819
  | 117 => bankS_2200_3060_677 28186
  | 118 => bankS_3400_4729_1047 41416
  | 119 => bankS_6000_8346_1848 76292
  | 120 => bankS_10500_14605_3234 141767
  | 121 => bankS_750_1043_231 8823
  | 122 => bankS_1300_1808_400 12437
  | 123 => bankS_1500_2086_462 17189
  | 124 => bankS_2400_3338_739 25349
  | 125 => bankS_4200_5842_1293 46462
  | 126 => bankS_7500_10432_2310 84455
  | 127 => bankS_12500_17387_3850 144644
  | 128 => bankS_21000_29211_6468 249178
  | 129 => bankS_750_1043_231 7157
  | 130 => bankS_900_1251_277 9854
  | 131 => bankS_1500_2086_462 14144
  | 132 => bankS_2400_3338_739 21718
  | 133 => bankS_4200_5842_1293 38944
  | 134 => bankS_7500_10432_2310 70121
  | 135 => bankS_12500_17387_3850 118294
  | 136 => bankS_21000_29211_6468 200764
  | 137 => bankS_34000_47294_10472 335757
  | 138 => bankS_750_1043_231 6642
  | 139 => bankS_900_1251_277 8769
  | 140 => bankS_1500_2086_462 13154
  | 141 => bankS_2400_3338_739 20364
  | 142 => bankS_4200_5842_1293 36339
  | 143 => bankS_7500_10432_2310 65309
  | 144 => bankS_12500_17387_3850 109882
  | 145 => bankS_21000_29211_6468 186056
  | 146 => bankS_34000_47294_10472 308681
  | 147 => bankS_550_765_169 5316
  | 148 => bankS_900_1251_277 7703
  | 149 => bankS_1500_2086_462 11931
  | 150 => bankS_2400_3338_739 18617
  | 151 => bankS_4200_5842_1293 33061
  | 152 => bankS_7500_10432_2310 59313
  | 153 => bankS_12500_17387_3850 99547
  | 154 => bankS_21000_29211_6468 168201
  | 155 => bankS_34000_47294_10472 277158
  | 156 => bankS_550_765_169 4764
  | 157 => bankS_900_1251_277 7116
  | 158 => bankS_1500_2086_462 11173
  | 159 => bankS_2400_3338_739 17503
  | 160 => bankS_4200_5842_1293 31006
  | 161 => bankS_7500_10432_2310 55578
  | 162 => bankS_12500_17387_3850 93164
  | 163 => bankS_21000_29211_6468 157259
  | 164 => bankS_34000_47294_10472 258313
  | 165 => bankS_1800_2503_554 76324
  | 166 => bankS_2200_3060_677 108927
  | 167 => bankS_3400_4729_1047 161287
  | 168 => bankS_6000_8346_1848 295486
  | 169 => bankS_10500_14605_3234 540244
  | 170 => bankS_1300_1808_400 65042
  | 171 => bankS_2200_3060_677 84197
  | 172 => bankS_3400_4729_1047 124734
  | 173 => bankS_6000_8346_1848 228395
  | 174 => bankS_10500_14605_3234 417287
  | 175 => bankS_16500_22951_5082 731399
  | 176 => bankS_1300_1808_400 61238
  | 177 => bankS_2200_3060_677 79401
  | 178 => bankS_3400_4729_1047 117654
  | 179 => bankS_6000_8346_1848 215385
  | 180 => bankS_10500_14605_3234 393413
  | 181 => bankS_16500_22951_5082 689120
  | 182 => bankS_1000_1391_308 32254
  | 183 => bankS_1300_1808_400 46545
  | 184 => bankS_2200_3060_677 61051
  | 185 => bankS_3400_4729_1047 90614
  | 186 => bankS_6000_8346_1848 165622
  | 187 => bankS_10500_14605_3234 301941
  | 188 => bankS_16500_22951_5082 526472
  | 189 => bankS_1000_1391_308 19524
  | 190 => bankS_1300_1808_400 27669
  | 191 => bankS_2200_3060_677 38137
  | 192 => bankS_2400_3338_739 65895
  | 193 => bankS_4200_5842_1293 128770
  | 194 => bankS_10500_14605_3234 187221
  | 195 => bankS_16500_22951_5082 319999
  | 196 => bankS_750_1043_231 13974
  | 197 => bankS_1300_1808_400 17682
  | 198 => bankS_1500_2086_462 26935
  | 199 => bankS_2400_3338_739 38213
  | 200 => bankS_4200_5842_1293 71554
  | 201 => bankS_7500_10432_2310 131128
  | 202 => bankS_12500_17387_3850 226657
  | 203 => bankS_550_765_169 10077
  | 204 => bankS_900_1251_277 10806
  | 205 => bankS_1500_2086_462 15481
  | 206 => bankS_2400_3338_739 23684
  | 207 => bankS_4200_5842_1293 42562
  | 208 => bankS_7500_10432_2310 76695
  | 209 => bankS_12500_17387_3850 129506
  | 210 => bankS_21000_29211_6468 219949
  | 211 => bankS_34000_47294_10472 368517
  | 212 => bankS_550_765_169 5774
  | 213 => bankS_900_1251_277 8245
  | 214 => bankS_1500_2086_462 12666
  | 215 => bankS_2400_3338_739 19714
  | 216 => bankS_4200_5842_1293 35065
  | 217 => bankS_7500_10432_2310 62945
  | 218 => bankS_12500_17387_3850 105722
  | 219 => bankS_21000_29211_6468 178748
  | 220 => bankS_34000_47294_10472 295107
  | 221 => bankS_550_765_169 4736
  | 222 => bankS_900_1251_277 7111
  | 223 => bankS_1500_2086_462 11187
  | 224 => bankS_2400_3338_739 17535
  | 225 => bankS_4200_5842_1293 31053
  | 226 => bankS_7500_10432_2310 55655
  | 227 => bankS_12500_17387_3850 93278
  | 228 => bankS_21000_29211_6468 157428
  | 229 => bankS_34000_47294_10472 258471
  | 230 => bankS_550_765_169 22618
  | 231 => bankS_900_1251_277 29117
  | 232 => bankS_1500_2086_462 41310
  | 233 => bankS_2400_3338_739 62515
  | 234 => bankS_4200_5842_1293 112958
  | 235 => bankS_7500_10432_2310 204044
  | 236 => bankS_12500_17387_3850 345328
  | 237 => bankS_21004_29211_6468 587439
  | 238 => bankS_550_765_169 19164
  | 239 => bankS_900_1251_277 24710
  | 240 => bankS_1500_2086_462 35122
  | 241 => bankS_2400_3338_739 53191
  | 242 => bankS_4200_5842_1293 96086
  | 243 => bankS_7500_10432_2310 173533
  | 244 => bankS_12500_17387_3850 293646
  | 245 => bankS_21002_29211_6468 499465
  | 246 => bankS_550_765_169 11576
  | 247 => bankS_900_1251_277 15239
  | 248 => bankS_1500_2086_462 22051
  | 249 => bankS_2400_3338_739 33621
  | 250 => bankS_4200_5842_1293 60529
  | 251 => bankS_7500_10432_2310 109149
  | 252 => bankS_12500_17387_3850 184390
  | 253 => bankS_21000_29211_6468 313216
  | 254 => bankS_550_765_169 9028
  | 255 => bankS_900_1251_277 12188
  | 256 => bankS_1500_2086_462 17961
  | 257 => bankS_2400_3338_739 27562
  | 258 => bankS_4200_5842_1293 49443
  | 259 => bankS_7500_10432_2310 89031
  | 260 => bankS_12500_17387_3850 150144
  | 261 => bankS_21000_29211_6468 254687
  | 262 => bankS_34055_47294_10472 424717
  | 263 => bankS_550_765_169 7102
  | 264 => bankS_900_1251_277 9937
  | 265 => bankS_1500_2086_462 14990
  | 266 => bankS_2400_3338_739 23183
  | 267 => bankS_4200_5842_1293 41397
  | 268 => bankS_7500_10432_2310 74415
  | 269 => bankS_12500_17387_3850 125219
  | 270 => bankS_550_765_169 5336
  | 271 => bankS_900_1251_277 7877
  | 272 => bankS_1500_2086_462 12264
  | 273 => bankS_2400_3338_739 19157
  | 274 => bankS_4200_5842_1293 33999
  | 275 => bankS_7500_10432_2310 60981
  | 276 => bankS_12500_17387_3850 102309
  | 277 => bankS_21000_29211_6468 172814
  | 278 => bankS_34000_47294_10472 284453
  | 279 => bankS_550_765_169 11837
  | 280 => bankS_900_1251_277 17094
  | 281 => bankS_1500_2086_462 26029
  | 282 => bankS_2400_3338_739 40309
  | 283 => bankS_4200_5842_1293 71903
  | 284 => bankS_7500_10432_2310 129233
  | 285 => bankS_12500_17387_3850 217328
  | 286 => bankS_21000_29211_6468 367779
  | 287 => bankS_34055_47294_10472 608758
  | 288 => bankS_550_765_169 11327
  | 289 => bankS_900_1251_277 16359
  | 290 => bankS_1500_2086_462 24916
  | 291 => bankS_2400_3338_739 38590
  | 292 => bankS_4200_5842_1293 68834
  | 293 => bankS_7500_10432_2310 123713
  | 294 => bankS_12500_17387_3850 208041
  | 295 => bankS_550_765_169 7615
  | 296 => bankS_900_1251_277 11084
  | 297 => bankS_1500_2086_462 17004
  | 298 => bankS_2400_3338_739 26409
  | 299 => bankS_4200_5842_1293 47035
  | 300 => bankS_7500_10432_2310 84477
  | 301 => bankS_12500_17387_3850 141958
  | 302 => bankS_21000_29211_6468 240093
  | 303 => bankS_34055_47294_10472 396691
  | 304 => bankS_4200_5842_1293 59067
  | 305 => bankS_7500_10432_2310 105973
  | 306 => bankS_12500_17387_3850 177803
  | 307 => bankS_21000_29211_6468 300332
  | _ => bankS_34055_47294_10472 494274
def soloRes (idx : Fin numSolo) : ℕ :=
  match idx.val with
  | 0 => 0
  | 1 => 7
  | 2 => 25
  | 3 => 45
  | 4 => 75
  | 5 => 0
  | 6 => 7
  | 7 => 20
  | 8 => 0
  | 9 => 13
  | 10 => 39
  | 11 => 107
  | 12 => 131
  | 13 => 245
  | 14 => 377
  | 15 => 150
  | 16 => 166
  | 17 => 194
  | 18 => 0
  | 19 => 14
  | 20 => 60
  | 21 => 162
  | 22 => 297
  | 23 => 225
  | 24 => 0
  | 25 => 24
  | 26 => 101
  | 27 => 569
  | 28 => 573
  | 29 => 614
  | 30 => 398
  | 31 => 462
  | 32 => 172
  | 33 => 199
  | 34 => 997
  | 35 => 1472
  | 36 => 0
  | 37 => 4
  | 38 => 10
  | 39 => 20
  | 40 => 45
  | 41 => 90
  | 42 => 0
  | 43 => 4
  | 44 => 10
  | 45 => 20
  | 46 => 45
  | 47 => 90
  | 48 => 160
  | 49 => 0
  | 50 => 4
  | 51 => 10
  | 52 => 20
  | 53 => 45
  | 54 => 90
  | 55 => 0
  | 56 => 4
  | 57 => 10
  | 58 => 20
  | 59 => 45
  | 60 => 90
  | 61 => 160
  | 62 => 280
  | 63 => 480
  | 64 => 0
  | 65 => 4
  | 66 => 10
  | 67 => 20
  | 68 => 45
  | 69 => 90
  | 70 => 160
  | 71 => 280
  | 72 => 480
  | 73 => 0
  | 74 => 4
  | 75 => 10
  | 76 => 20
  | 77 => 45
  | 78 => 90
  | 79 => 160
  | 80 => 280
  | 81 => 480
  | 82 => 4
  | 83 => 10
  | 84 => 20
  | 85 => 45
  | 86 => 4
  | 87 => 10
  | 88 => 20
  | 89 => 45
  | 90 => 4
  | 91 => 10
  | 92 => 20
  | 93 => 45
  | 94 => 90
  | 95 => 0
  | 96 => 4
  | 97 => 10
  | 98 => 20
  | 99 => 45
  | 100 => 90
  | 101 => 0
  | 102 => 4
  | 103 => 10
  | 104 => 20
  | 105 => 45
  | 106 => 90
  | 107 => 160
  | 108 => 0
  | 109 => 4
  | 110 => 10
  | 111 => 20
  | 112 => 45
  | 113 => 90
  | 114 => 160
  | 115 => 0
  | 116 => 4
  | 117 => 10
  | 118 => 20
  | 119 => 45
  | 120 => 90
  | 121 => 0
  | 122 => 4
  | 123 => 10
  | 124 => 20
  | 125 => 45
  | 126 => 90
  | 127 => 160
  | 128 => 280
  | 129 => 0
  | 130 => 4
  | 131 => 10
  | 132 => 20
  | 133 => 45
  | 134 => 90
  | 135 => 160
  | 136 => 280
  | 137 => 480
  | 138 => 0
  | 139 => 4
  | 140 => 10
  | 141 => 20
  | 142 => 45
  | 143 => 90
  | 144 => 160
  | 145 => 280
  | 146 => 480
  | 147 => 0
  | 148 => 4
  | 149 => 10
  | 150 => 20
  | 151 => 45
  | 152 => 90
  | 153 => 160
  | 154 => 280
  | 155 => 480
  | 156 => 0
  | 157 => 4
  | 158 => 10
  | 159 => 20
  | 160 => 45
  | 161 => 90
  | 162 => 160
  | 163 => 280
  | 164 => 480
  | 165 => 4
  | 166 => 10
  | 167 => 20
  | 168 => 45
  | 169 => 90
  | 170 => 4
  | 171 => 10
  | 172 => 20
  | 173 => 45
  | 174 => 90
  | 175 => 160
  | 176 => 4
  | 177 => 10
  | 178 => 20
  | 179 => 45
  | 180 => 90
  | 181 => 160
  | 182 => 0
  | 183 => 4
  | 184 => 10
  | 185 => 20
  | 186 => 45
  | 187 => 90
  | 188 => 160
  | 189 => 0
  | 190 => 4
  | 191 => 10
  | 192 => 20
  | 193 => 45
  | 194 => 90
  | 195 => 160
  | 196 => 0
  | 197 => 4
  | 198 => 10
  | 199 => 20
  | 200 => 45
  | 201 => 90
  | 202 => 160
  | 203 => 0
  | 204 => 4
  | 205 => 10
  | 206 => 20
  | 207 => 45
  | 208 => 90
  | 209 => 160
  | 210 => 280
  | 211 => 480
  | 212 => 0
  | 213 => 4
  | 214 => 10
  | 215 => 20
  | 216 => 45
  | 217 => 90
  | 218 => 160
  | 219 => 280
  | 220 => 480
  | 221 => 0
  | 222 => 4
  | 223 => 10
  | 224 => 20
  | 225 => 45
  | 226 => 90
  | 227 => 160
  | 228 => 280
  | 229 => 480
  | 230 => 0
  | 231 => 4
  | 232 => 10
  | 233 => 20
  | 234 => 45
  | 235 => 90
  | 236 => 160
  | 237 => 280
  | 238 => 0
  | 239 => 4
  | 240 => 10
  | 241 => 20
  | 242 => 45
  | 243 => 90
  | 244 => 160
  | 245 => 280
  | 246 => 0
  | 247 => 4
  | 248 => 10
  | 249 => 20
  | 250 => 45
  | 251 => 90
  | 252 => 160
  | 253 => 280
  | 254 => 0
  | 255 => 4
  | 256 => 10
  | 257 => 20
  | 258 => 45
  | 259 => 90
  | 260 => 160
  | 261 => 280
  | 262 => 480
  | 263 => 0
  | 264 => 4
  | 265 => 10
  | 266 => 20
  | 267 => 45
  | 268 => 90
  | 269 => 160
  | 270 => 0
  | 271 => 4
  | 272 => 10
  | 273 => 20
  | 274 => 45
  | 275 => 90
  | 276 => 160
  | 277 => 280
  | 278 => 480
  | 279 => 0
  | 280 => 4
  | 281 => 10
  | 282 => 20
  | 283 => 45
  | 284 => 90
  | 285 => 160
  | 286 => 280
  | 287 => 480
  | 288 => 0
  | 289 => 4
  | 290 => 10
  | 291 => 20
  | 292 => 45
  | 293 => 90
  | 294 => 160
  | 295 => 0
  | 296 => 4
  | 297 => 10
  | 298 => 20
  | 299 => 45
  | 300 => 90
  | 301 => 160
  | 302 => 280
  | 303 => 480
  | 304 => 45
  | 305 => 90
  | 306 => 160
  | 307 => 280
  | _ => 480
theorem av_solo_0 : AvS (bankS_3163_4399_965 171350) 0 3 385994 24 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_3163_4399_965_ok 171350)
theorem av_solo_1 : AvS (bankS_5443_7571_1660 269609) 7 3 385994 24 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_5443_7571_1660_ok 269609)
theorem av_solo_2 : AvS (bankS_10886_15142_3321 558618) 25 3 385994 24 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10886_15142_3321_ok 558618)
theorem av_solo_3 : AvS (bankS_14873_20686_4538 1255037) 45 3 385994 24 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_14873_20686_4538_ok 1255037)
theorem av_solo_4 : AvS (bankS_26770_37233_8167 1305280) 75 3 385994 24 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_26770_37233_8167_ok 1305280)
theorem av_solo_5 : AvS (bankS_3163_4399_965 88342) 0 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3163_4399_965_ok 88342)
theorem av_solo_6 : AvS (bankS_4950_6883_1508 156170) 7 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4950_6883_1508_ok 156170)
theorem av_solo_7 : AvS (bankS_8179_11376_2495 295328) 20 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_8179_11376_2495_ok 295328)
theorem av_solo_8 : AvS (bankS_1200_1669_366 40585) 0 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1200_1669_366_ok 40585)
theorem av_solo_9 : AvS (bankS_2582_3591_788 91841) 13 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2582_3591_788_ok 91841)
theorem av_solo_10 : AvS (bankS_5164_7181_1575 197144) 39 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_5164_7181_1575_ok 197144)
theorem av_solo_11 : AvS (bankS_11983_16663_3655 469911) 107 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_11983_16663_3655_ok 469911)
theorem av_solo_12 : AvS (bankS_14874_20685_4537 560640) 131 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_14874_20685_4537_ok 560640)
theorem av_solo_13 : AvS (bankS_23635_32867_7209 830709) 245 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_23635_32867_7209_ok 830709)
theorem av_solo_14 : AvS (bankS_26862_37349_8192 411709) 377 4 514659 34 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_26862_37349_8192_ok 411709)
theorem av_solo_15 : AvS (bankS_9055_12591_2818 144316) 150 4 514659 37 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_9055_12591_2818_ok 144316)
theorem av_solo_16 : AvS (bankS_10291_14308_3202 135387) 166 4 514659 38 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_10291_14308_3202_ok 135387)
theorem av_solo_17 : AvS (bankS_9056_12591_2818 129570) 194 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_9056_12591_2818_ok 129570)
theorem av_solo_18 : AvS (bankS_1200_1669_366 21867) 0 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1200_1669_366_ok 21867)
theorem av_solo_19 : AvS (bankS_2066_2873_630 44530) 14 5 643324 13 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_2066_2873_630_ok 44530)
theorem av_solo_20 : AvS (bankS_4132_5745_1260 126024) 60 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4132_5745_1260_ok 126024)
theorem av_solo_21 : AvS (bankS_10331_14365_3151 308238) 162 5 643324 13 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_10331_14365_3151_ok 308238)
theorem av_solo_22 : AvS (bankS_16366_22754_4991 586172) 297 5 643324 13 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_16366_22754_4991_ok 586172)
theorem av_solo_23 : AvS (bankS_26000_36153_7930 550000) 225 5 643324 9 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_26000_36153_7930_ok 550000)
theorem av_solo_24 : AvS (bankS_1200_1669_366 17137) 0 6 771989 9 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_1200_1669_366_ok 17137)
theorem av_solo_25 : AvS (bankS_2066_2873_630 39545) 24 6 771989 9 := mkAv _ _ _ _ _ [2391, 2404, 2406] (bankS_2066_2873_630_ok 39545)
theorem av_solo_26 : AvS (bankS_4546_6320_1386 128993) 101 6 771989 9 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_4546_6320_1386_ok 128993)
theorem av_solo_27 : AvS (bankS_21443_29807_6538 722533) 569 6 771989 9 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_21443_29807_6538_ok 722533)
theorem av_solo_28 : AvS (bankS_21787_30285_6643 723165) 573 6 771989 9 := mkAv _ _ _ _ _ [2390, 2399, 2406] (bankS_21787_30285_6643_ok 723165)
theorem av_solo_29 : AvS (bankS_23646_32867_7209 758296) 614 6 771989 9 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_23646_32867_7209_ok 758296)
theorem av_solo_30 : AvS (bankS_26862_37349_8192 289911) 398 3 385994 43 := mkAv _ _ _ _ _ [2388, 2392, 2404, 2406] (bankS_26862_37349_8192_ok 289911)
theorem av_solo_31 : AvS (bankS_26865_37349_8192 306374) 462 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_26865_37349_8192_ok 306374)
theorem av_solo_32 : AvS (bankS_9056_12591_2818 210938) 172 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_9056_12591_2818_ok 210938)
theorem av_solo_33 : AvS (bankS_9056_12591_2818 160281) 199 5 643324 35 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_9056_12591_2818_ok 160281)
theorem av_solo_34 : AvS (bankS_95000_132003_29260 3158216) 997 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_95000_132003_29260_ok 3158216)
theorem av_solo_35 : AvS (bankS_94957_131860_29260 1104747) 1472 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_94957_131860_29260_ok 1104747)
theorem av_solo_36 : AvS (bankS_1700_2364_523 18633) 0 2 291442 36 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_1700_2364_523_ok 18633)
theorem av_solo_37 : AvS (bankS_2400_3338_739 25881) 4 2 291442 36 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 25881)
theorem av_solo_38 : AvS (bankS_4000_5564_1232 39648) 10 2 291442 36 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4000_5564_1232_ok 39648)
theorem av_solo_39 : AvS (bankS_4600_6398_1416 54900) 20 2 291442 36 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4600_6398_1416_ok 54900)
theorem av_solo_40 : AvS (bankS_10500_14605_3234 105578) 45 2 291442 36 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 105578)
theorem av_solo_41 : AvS (bankS_16500_22951_5082 180188) 90 2 291442 36 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16500_22951_5082_ok 180188)
theorem av_solo_42 : AvS (bankS_1000_1391_308 9225) 0 2 289670 42 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_1000_1391_308_ok 9225)
theorem av_solo_43 : AvS (bankS_1300_1808_400 12490) 4 2 289670 42 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 12490)
theorem av_solo_44 : AvS (bankS_2200_3060_677 19274) 10 2 289670 42 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2200_3060_677_ok 19274)
theorem av_solo_45 : AvS (bankS_2400_3338_739 26392) 20 2 289670 42 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 26392)
theorem av_solo_46 : AvS (bankS_6000_8346_1848 52407) 45 2 289670 42 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6000_8346_1848_ok 52407)
theorem av_solo_47 : AvS (bankS_10500_14605_3234 93060) 90 2 289670 42 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 93060)
theorem av_solo_48 : AvS (bankS_16501_22951_5082 151844) 160 2 289670 42 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16501_22951_5082_ok 151844)
theorem av_solo_49 : AvS (bankS_750_1043_231 7164) 0 2 289670 45 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_750_1043_231_ok 7164)
theorem av_solo_50 : AvS (bankS_1300_1808_400 10981) 4 2 289670 45 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_1300_1808_400_ok 10981)
theorem av_solo_51 : AvS (bankS_1500_2086_462 14143) 10 2 289670 45 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 14143)
theorem av_solo_52 : AvS (bankS_2400_3338_739 21627) 20 2 289670 45 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 21627)
theorem av_solo_53 : AvS (bankS_4200_5842_1293 38860) 45 2 289670 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 38860)
theorem av_solo_54 : AvS (bankS_7500_10432_2310 70035) 90 2 289670 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 70035)
theorem av_solo_55 : AvS (bankS_550_765_169 6296) 0 2 257329 49 := mkAv _ _ _ _ _ [2388, 2392, 2406] (bankS_550_765_169_ok 6296)
theorem av_solo_56 : AvS (bankS_900_1251_277 8228) 4 2 257329 49 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_900_1251_277_ok 8228)
theorem av_solo_57 : AvS (bankS_1500_2086_462 12481) 10 2 257329 49 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_1500_2086_462_ok 12481)
theorem av_solo_58 : AvS (bankS_2400_3338_739 19380) 20 2 257329 49 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 19380)
theorem av_solo_59 : AvS (bankS_4200_5842_1293 34521) 45 2 257329 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 34521)
theorem av_solo_60 : AvS (bankS_7500_10432_2310 62000) 90 2 257329 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 62000)
theorem av_solo_61 : AvS (bankS_12500_17387_3850 104219) 160 2 257329 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 104219)
theorem av_solo_62 : AvS (bankS_21000_29211_6468 176331) 280 2 257329 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 176331)
theorem av_solo_63 : AvS (bankS_34000_47294_10472 291831) 480 2 257329 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 291831)
theorem av_solo_64 : AvS (bankS_550_765_169 5207) 0 2 257329 52 := mkAv _ _ _ _ _ [2390, 2401, 2406] (bankS_550_765_169_ok 5207)
theorem av_solo_65 : AvS (bankS_900_1251_277 7539) 4 2 257329 52 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_900_1251_277_ok 7539)
theorem av_solo_66 : AvS (bankS_1500_2086_462 11689) 10 2 257329 52 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_1500_2086_462_ok 11689)
theorem av_solo_67 : AvS (bankS_2400_3338_739 18248) 20 2 257329 52 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_2400_3338_739_ok 18248)
theorem av_solo_68 : AvS (bankS_4200_5842_1293 32396) 45 2 257329 52 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_4200_5842_1293_ok 32396)
theorem av_solo_69 : AvS (bankS_7500_10432_2310 58114) 90 2 257329 52 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 58114)
theorem av_solo_70 : AvS (bankS_12500_17387_3850 97521) 160 2 257329 52 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 97521)
theorem av_solo_71 : AvS (bankS_21000_29211_6468 164762) 280 2 257329 52 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 164762)
theorem av_solo_72 : AvS (bankS_34000_47294_10472 271413) 480 2 257329 52 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 271413)
theorem av_solo_73 : AvS (bankS_550_765_169 4776) 0 2 257329 55 := mkAv _ _ _ _ _ [2391, 2405, 2406] (bankS_550_765_169_ok 4776)
theorem av_solo_74 : AvS (bankS_900_1251_277 7105) 4 2 257329 55 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_900_1251_277_ok 7105)
theorem av_solo_75 : AvS (bankS_1500_2086_462 11137) 10 2 257329 55 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_1500_2086_462_ok 11137)
theorem av_solo_76 : AvS (bankS_2400_3338_739 17440) 20 2 257329 55 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_2400_3338_739_ok 17440)
theorem av_solo_77 : AvS (bankS_4200_5842_1293 30902) 45 2 257329 55 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_4200_5842_1293_ok 30902)
theorem av_solo_78 : AvS (bankS_7500_10432_2310 55396) 90 2 257329 55 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 55396)
theorem av_solo_79 : AvS (bankS_12500_17387_3850 92872) 160 2 257329 55 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 92872)
theorem av_solo_80 : AvS (bankS_21000_29211_6468 156781) 280 2 257329 55 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 156781)
theorem av_solo_81 : AvS (bankS_34000_47294_10472 257616) 480 2 257329 55 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 257616)
theorem av_solo_82 : AvS (bankS_4200_5842_1293 125474) 4 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 125474)
theorem av_solo_83 : AvS (bankS_5200_7233_1601 252200) 10 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_5200_7233_1601_ok 252200)
theorem av_solo_84 : AvS (bankS_7500_10432_2310 597579) 20 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 597579)
theorem av_solo_85 : AvS (bankS_14500_20169_4466 600170) 45 3 385994 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_14500_20169_4466_ok 600170)
theorem av_solo_86 : AvS (bankS_3200_4451_985 78578) 4 3 385994 28 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3200_4451_985_ok 78578)
theorem av_solo_87 : AvS (bankS_5200_7233_1601 99567) 10 3 385994 28 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_5200_7233_1601_ok 99567)
theorem av_solo_88 : AvS (bankS_7500_10432_2310 149527) 20 3 385994 28 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 149527)
theorem av_solo_89 : AvS (bankS_12500_17387_3850 293831) 45 3 385994 28 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 293831)
theorem av_solo_90 : AvS (bankS_3200_4451_985 55410) 4 3 385994 29 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3200_4451_985_ok 55410)
theorem av_solo_91 : AvS (bankS_4000_5564_1232 87384) 10 3 385994 29 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4000_5564_1232_ok 87384)
theorem av_solo_92 : AvS (bankS_6200_8624_1909 122525) 20 3 385994 29 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6200_8624_1909_ok 122525)
theorem av_solo_93 : AvS (bankS_10500_14605_3234 268540) 45 3 385994 29 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 268540)
theorem av_solo_94 : AvS (bankS_21000_29211_6468 395761) 90 3 385994 29 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 395761)
theorem av_solo_95 : AvS (bankS_1700_2364_523 26733) 0 3 385994 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_1700_2364_523_ok 26733)
theorem av_solo_96 : AvS (bankS_2400_3338_739 36666) 4 3 385994 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 36666)
theorem av_solo_97 : AvS (bankS_4000_5564_1232 52345) 10 3 385994 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4000_5564_1232_ok 52345)
theorem av_solo_98 : AvS (bankS_4600_6398_1416 88640) 20 3 385994 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4600_6398_1416_ok 88640)
theorem av_solo_99 : AvS (bankS_10500_14605_3234 140841) 45 3 385994 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 140841)
theorem av_solo_100 : AvS (bankS_16500_22951_5082 257940) 90 3 385994 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16500_22951_5082_ok 257940)
theorem av_solo_101 : AvS (bankS_1700_2364_523 21959) 0 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1700_2364_523_ok 21959)
theorem av_solo_102 : AvS (bankS_2400_3338_739 30508) 4 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 30508)
theorem av_solo_103 : AvS (bankS_3000_4173_924 43568) 10 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3000_4173_924_ok 43568)
theorem av_solo_104 : AvS (bankS_4600_6398_1416 64395) 20 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4600_6398_1416_ok 64395)
theorem av_solo_105 : AvS (bankS_8000_11128_2464 119745) 45 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_8000_11128_2464_ok 119745)
theorem av_solo_106 : AvS (bankS_14000_19474_4312 225240) 90 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_14000_19474_4312_ok 225240)
theorem av_solo_107 : AvS (bankS_25000_34775_7700 364944) 160 3 385994 32 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_25000_34775_7700_ok 364944)
theorem av_solo_108 : AvS (bankS_1300_1808_400 19741) 0 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 19741)
theorem av_solo_109 : AvS (bankS_1800_2503_554 27279) 4 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_1800_2503_554_ok 27279)
theorem av_solo_110 : AvS (bankS_3000_4173_924 36710) 10 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3000_4173_924_ok 36710)
theorem av_solo_111 : AvS (bankS_4600_6398_1416 55128) 20 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4600_6398_1416_ok 55128)
theorem av_solo_112 : AvS (bankS_8000_11128_2464 99506) 45 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_8000_11128_2464_ok 99506)
theorem av_solo_113 : AvS (bankS_14000_19474_4312 180137) 90 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_14000_19474_4312_ok 180137)
theorem av_solo_114 : AvS (bankS_21000_29211_6468 334062) 160 3 385994 33 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 334062)
theorem av_solo_115 : AvS (bankS_1300_1808_400 14332) 0 3 385994 35 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 14332)
theorem av_solo_116 : AvS (bankS_1800_2503_554 19819) 4 3 385994 35 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1800_2503_554_ok 19819)
theorem av_solo_117 : AvS (bankS_2200_3060_677 28186) 10 3 385994 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2200_3060_677_ok 28186)
theorem av_solo_118 : AvS (bankS_3400_4729_1047 41416) 20 3 385994 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3400_4729_1047_ok 41416)
theorem av_solo_119 : AvS (bankS_6000_8346_1848 76292) 45 3 385994 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6000_8346_1848_ok 76292)
theorem av_solo_120 : AvS (bankS_10500_14605_3234 141767) 90 3 385994 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 141767)
theorem av_solo_121 : AvS (bankS_750_1043_231 8823) 0 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2402, 2406] (bankS_750_1043_231_ok 8823)
theorem av_solo_122 : AvS (bankS_1300_1808_400 12437) 4 3 385994 40 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_1300_1808_400_ok 12437)
theorem av_solo_123 : AvS (bankS_1500_2086_462 17189) 10 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 17189)
theorem av_solo_124 : AvS (bankS_2400_3338_739 25349) 20 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 25349)
theorem av_solo_125 : AvS (bankS_4200_5842_1293 46462) 45 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 46462)
theorem av_solo_126 : AvS (bankS_7500_10432_2310 84455) 90 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 84455)
theorem av_solo_127 : AvS (bankS_12500_17387_3850 144644) 160 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 144644)
theorem av_solo_128 : AvS (bankS_21000_29211_6468 249178) 280 3 385994 40 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 249178)
theorem av_solo_129 : AvS (bankS_750_1043_231 7157) 0 3 385994 43 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_750_1043_231_ok 7157)
theorem av_solo_130 : AvS (bankS_900_1251_277 9854) 4 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2402, 2406] (bankS_900_1251_277_ok 9854)
theorem av_solo_131 : AvS (bankS_1500_2086_462 14144) 10 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 14144)
theorem av_solo_132 : AvS (bankS_2400_3338_739 21718) 20 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 21718)
theorem av_solo_133 : AvS (bankS_4200_5842_1293 38944) 45 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 38944)
theorem av_solo_134 : AvS (bankS_7500_10432_2310 70121) 90 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 70121)
theorem av_solo_135 : AvS (bankS_12500_17387_3850 118294) 160 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 118294)
theorem av_solo_136 : AvS (bankS_21000_29211_6468 200764) 280 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 200764)
theorem av_solo_137 : AvS (bankS_34000_47294_10472 335757) 480 3 385994 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 335757)
theorem av_solo_138 : AvS (bankS_750_1043_231 6642) 0 3 385994 45 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_750_1043_231_ok 6642)
theorem av_solo_139 : AvS (bankS_900_1251_277 8769) 4 3 385994 45 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_900_1251_277_ok 8769)
theorem av_solo_140 : AvS (bankS_1500_2086_462 13154) 10 3 385994 45 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_1500_2086_462_ok 13154)
theorem av_solo_141 : AvS (bankS_2400_3338_739 20364) 20 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 20364)
theorem av_solo_142 : AvS (bankS_4200_5842_1293 36339) 45 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 36339)
theorem av_solo_143 : AvS (bankS_7500_10432_2310 65309) 90 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 65309)
theorem av_solo_144 : AvS (bankS_12500_17387_3850 109882) 160 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 109882)
theorem av_solo_145 : AvS (bankS_21000_29211_6468 186056) 280 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 186056)
theorem av_solo_146 : AvS (bankS_34000_47294_10472 308681) 480 3 385994 45 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 308681)
theorem av_solo_147 : AvS (bankS_550_765_169 5316) 0 3 385994 49 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_550_765_169_ok 5316)
theorem av_solo_148 : AvS (bankS_900_1251_277 7703) 4 3 385994 49 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_900_1251_277_ok 7703)
theorem av_solo_149 : AvS (bankS_1500_2086_462 11931) 10 3 385994 49 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_1500_2086_462_ok 11931)
theorem av_solo_150 : AvS (bankS_2400_3338_739 18617) 20 3 385994 49 := mkAv _ _ _ _ _ [2388, 2392, 2404, 2406] (bankS_2400_3338_739_ok 18617)
theorem av_solo_151 : AvS (bankS_4200_5842_1293 33061) 45 3 385994 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 33061)
theorem av_solo_152 : AvS (bankS_7500_10432_2310 59313) 90 3 385994 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 59313)
theorem av_solo_153 : AvS (bankS_12500_17387_3850 99547) 160 3 385994 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 99547)
theorem av_solo_154 : AvS (bankS_21000_29211_6468 168201) 280 3 385994 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 168201)
theorem av_solo_155 : AvS (bankS_34000_47294_10472 277158) 480 3 385994 49 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 277158)
theorem av_solo_156 : AvS (bankS_550_765_169 4764) 0 3 385994 53 := mkAv _ _ _ _ _ [2391, 2405, 2406] (bankS_550_765_169_ok 4764)
theorem av_solo_157 : AvS (bankS_900_1251_277 7116) 4 3 385994 53 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_900_1251_277_ok 7116)
theorem av_solo_158 : AvS (bankS_1500_2086_462 11173) 10 3 385994 53 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_1500_2086_462_ok 11173)
theorem av_solo_159 : AvS (bankS_2400_3338_739 17503) 20 3 385994 53 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_2400_3338_739_ok 17503)
theorem av_solo_160 : AvS (bankS_4200_5842_1293 31006) 45 3 385994 53 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_4200_5842_1293_ok 31006)
theorem av_solo_161 : AvS (bankS_7500_10432_2310 55578) 90 3 385994 53 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 55578)
theorem av_solo_162 : AvS (bankS_12500_17387_3850 93164) 160 3 385994 53 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 93164)
theorem av_solo_163 : AvS (bankS_21000_29211_6468 157259) 280 3 385994 53 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 157259)
theorem av_solo_164 : AvS (bankS_34000_47294_10472 258313) 480 3 385994 53 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 258313)
theorem av_solo_165 : AvS (bankS_1800_2503_554 76324) 4 4 514659 10 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_1800_2503_554_ok 76324)
theorem av_solo_166 : AvS (bankS_2200_3060_677 108927) 10 4 514659 10 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2200_3060_677_ok 108927)
theorem av_solo_167 : AvS (bankS_3400_4729_1047 161287) 20 4 514659 10 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3400_4729_1047_ok 161287)
theorem av_solo_168 : AvS (bankS_6000_8346_1848 295486) 45 4 514659 10 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6000_8346_1848_ok 295486)
theorem av_solo_169 : AvS (bankS_10500_14605_3234 540244) 90 4 514659 10 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 540244)
theorem av_solo_170 : AvS (bankS_1300_1808_400 65042) 4 4 514659 15 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 65042)
theorem av_solo_171 : AvS (bankS_2200_3060_677 84197) 10 4 514659 15 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2200_3060_677_ok 84197)
theorem av_solo_172 : AvS (bankS_3400_4729_1047 124734) 20 4 514659 15 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3400_4729_1047_ok 124734)
theorem av_solo_173 : AvS (bankS_6000_8346_1848 228395) 45 4 514659 15 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6000_8346_1848_ok 228395)
theorem av_solo_174 : AvS (bankS_10500_14605_3234 417287) 90 4 514659 15 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 417287)
theorem av_solo_175 : AvS (bankS_16500_22951_5082 731399) 160 4 514659 15 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16500_22951_5082_ok 731399)
theorem av_solo_176 : AvS (bankS_1300_1808_400 61238) 4 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 61238)
theorem av_solo_177 : AvS (bankS_2200_3060_677 79401) 10 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2200_3060_677_ok 79401)
theorem av_solo_178 : AvS (bankS_3400_4729_1047 117654) 20 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3400_4729_1047_ok 117654)
theorem av_solo_179 : AvS (bankS_6000_8346_1848 215385) 45 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6000_8346_1848_ok 215385)
theorem av_solo_180 : AvS (bankS_10500_14605_3234 393413) 90 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 393413)
theorem av_solo_181 : AvS (bankS_16500_22951_5082 689120) 160 4 514659 16 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16500_22951_5082_ok 689120)
theorem av_solo_182 : AvS (bankS_1000_1391_308 32254) 0 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1000_1391_308_ok 32254)
theorem av_solo_183 : AvS (bankS_1300_1808_400 46545) 4 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 46545)
theorem av_solo_184 : AvS (bankS_2200_3060_677 61051) 10 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2200_3060_677_ok 61051)
theorem av_solo_185 : AvS (bankS_3400_4729_1047 90614) 20 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_3400_4729_1047_ok 90614)
theorem av_solo_186 : AvS (bankS_6000_8346_1848 165622) 45 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_6000_8346_1848_ok 165622)
theorem av_solo_187 : AvS (bankS_10500_14605_3234 301941) 90 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 301941)
theorem av_solo_188 : AvS (bankS_16500_22951_5082 526472) 160 4 514659 20 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16500_22951_5082_ok 526472)
theorem av_solo_189 : AvS (bankS_1000_1391_308 19524) 0 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1000_1391_308_ok 19524)
theorem av_solo_190 : AvS (bankS_1300_1808_400 27669) 4 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 27669)
theorem av_solo_191 : AvS (bankS_2200_3060_677 38137) 10 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2200_3060_677_ok 38137)
theorem av_solo_192 : AvS (bankS_2400_3338_739 65895) 20 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 65895)
theorem av_solo_193 : AvS (bankS_4200_5842_1293 128770) 45 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 128770)
theorem av_solo_194 : AvS (bankS_10500_14605_3234 187221) 90 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_10500_14605_3234_ok 187221)
theorem av_solo_195 : AvS (bankS_16500_22951_5082 319999) 160 4 514659 26 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_16500_22951_5082_ok 319999)
theorem av_solo_196 : AvS (bankS_750_1043_231 13974) 0 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_750_1043_231_ok 13974)
theorem av_solo_197 : AvS (bankS_1300_1808_400 17682) 4 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1300_1808_400_ok 17682)
theorem av_solo_198 : AvS (bankS_1500_2086_462 26935) 10 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 26935)
theorem av_solo_199 : AvS (bankS_2400_3338_739 38213) 20 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 38213)
theorem av_solo_200 : AvS (bankS_4200_5842_1293 71554) 45 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 71554)
theorem av_solo_201 : AvS (bankS_7500_10432_2310 131128) 90 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 131128)
theorem av_solo_202 : AvS (bankS_12500_17387_3850 226657) 160 4 514659 31 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 226657)
theorem av_solo_203 : AvS (bankS_550_765_169 10077) 0 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2402, 2406] (bankS_550_765_169_ok 10077)
theorem av_solo_204 : AvS (bankS_900_1251_277 10806) 4 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2402, 2406] (bankS_900_1251_277_ok 10806)
theorem av_solo_205 : AvS (bankS_1500_2086_462 15481) 10 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 15481)
theorem av_solo_206 : AvS (bankS_2400_3338_739 23684) 20 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 23684)
theorem av_solo_207 : AvS (bankS_4200_5842_1293 42562) 45 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 42562)
theorem av_solo_208 : AvS (bankS_7500_10432_2310 76695) 90 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 76695)
theorem av_solo_209 : AvS (bankS_12500_17387_3850 129506) 160 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 129506)
theorem av_solo_210 : AvS (bankS_21000_29211_6468 219949) 280 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 219949)
theorem av_solo_211 : AvS (bankS_34000_47294_10472 368517) 480 4 514659 38 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 368517)
theorem av_solo_212 : AvS (bankS_550_765_169 5774) 0 4 514659 44 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_550_765_169_ok 5774)
theorem av_solo_213 : AvS (bankS_900_1251_277 8245) 4 4 514659 44 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_900_1251_277_ok 8245)
theorem av_solo_214 : AvS (bankS_1500_2086_462 12666) 10 4 514659 44 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_1500_2086_462_ok 12666)
theorem av_solo_215 : AvS (bankS_2400_3338_739 19714) 20 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 19714)
theorem av_solo_216 : AvS (bankS_4200_5842_1293 35065) 45 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 35065)
theorem av_solo_217 : AvS (bankS_7500_10432_2310 62945) 90 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 62945)
theorem av_solo_218 : AvS (bankS_12500_17387_3850 105722) 160 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 105722)
theorem av_solo_219 : AvS (bankS_21000_29211_6468 178748) 280 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 178748)
theorem av_solo_220 : AvS (bankS_34000_47294_10472 295107) 480 4 514659 44 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 295107)
theorem av_solo_221 : AvS (bankS_550_765_169 4736) 0 4 514659 51 := mkAv _ _ _ _ _ [2391, 2406] (bankS_550_765_169_ok 4736)
theorem av_solo_222 : AvS (bankS_900_1251_277 7111) 4 4 514659 51 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_900_1251_277_ok 7111)
theorem av_solo_223 : AvS (bankS_1500_2086_462 11187) 10 4 514659 51 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_1500_2086_462_ok 11187)
theorem av_solo_224 : AvS (bankS_2400_3338_739 17535) 20 4 514659 51 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_2400_3338_739_ok 17535)
theorem av_solo_225 : AvS (bankS_4200_5842_1293 31053) 45 4 514659 51 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_4200_5842_1293_ok 31053)
theorem av_solo_226 : AvS (bankS_7500_10432_2310 55655) 90 4 514659 51 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 55655)
theorem av_solo_227 : AvS (bankS_12500_17387_3850 93278) 160 4 514659 51 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 93278)
theorem av_solo_228 : AvS (bankS_21000_29211_6468 157428) 280 4 514659 51 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 157428)
theorem av_solo_229 : AvS (bankS_34000_47294_10472 258471) 480 4 514659 51 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 258471)
theorem av_solo_230 : AvS (bankS_550_765_169 22618) 0 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2402, 2406] (bankS_550_765_169_ok 22618)
theorem av_solo_231 : AvS (bankS_900_1251_277 29117) 4 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_900_1251_277_ok 29117)
theorem av_solo_232 : AvS (bankS_1500_2086_462 41310) 10 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 41310)
theorem av_solo_233 : AvS (bankS_2400_3338_739 62515) 20 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 62515)
theorem av_solo_234 : AvS (bankS_4200_5842_1293 112958) 45 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 112958)
theorem av_solo_235 : AvS (bankS_7500_10432_2310 204044) 90 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 204044)
theorem av_solo_236 : AvS (bankS_12500_17387_3850 345328) 160 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 345328)
theorem av_solo_237 : AvS (bankS_21004_29211_6468 587439) 280 5 643324 8 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21004_29211_6468_ok 587439)
theorem av_solo_238 : AvS (bankS_550_765_169 19164) 0 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2402, 2406] (bankS_550_765_169_ok 19164)
theorem av_solo_239 : AvS (bankS_900_1251_277 24710) 4 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_900_1251_277_ok 24710)
theorem av_solo_240 : AvS (bankS_1500_2086_462 35122) 10 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 35122)
theorem av_solo_241 : AvS (bankS_2400_3338_739 53191) 20 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 53191)
theorem av_solo_242 : AvS (bankS_4200_5842_1293 96086) 45 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 96086)
theorem av_solo_243 : AvS (bankS_7500_10432_2310 173533) 90 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 173533)
theorem av_solo_244 : AvS (bankS_12500_17387_3850 293646) 160 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 293646)
theorem av_solo_245 : AvS (bankS_21002_29211_6468 499465) 280 5 643324 13 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21002_29211_6468_ok 499465)
theorem av_solo_246 : AvS (bankS_550_765_169 11576) 0 5 643324 25 := mkAv _ _ _ _ _ [2388, 2392, 2406] (bankS_550_765_169_ok 11576)
theorem av_solo_247 : AvS (bankS_900_1251_277 15239) 4 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_900_1251_277_ok 15239)
theorem av_solo_248 : AvS (bankS_1500_2086_462 22051) 10 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 22051)
theorem av_solo_249 : AvS (bankS_2400_3338_739 33621) 20 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 33621)
theorem av_solo_250 : AvS (bankS_4200_5842_1293 60529) 45 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 60529)
theorem av_solo_251 : AvS (bankS_7500_10432_2310 109149) 90 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 109149)
theorem av_solo_252 : AvS (bankS_12500_17387_3850 184390) 160 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 184390)
theorem av_solo_253 : AvS (bankS_21000_29211_6468 313216) 280 5 643324 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 313216)
theorem av_solo_254 : AvS (bankS_550_765_169 9028) 0 5 643324 30 := mkAv _ _ _ _ _ [2388, 2392, 2406] (bankS_550_765_169_ok 9028)
theorem av_solo_255 : AvS (bankS_900_1251_277 12188) 4 5 643324 30 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_900_1251_277_ok 12188)
theorem av_solo_256 : AvS (bankS_1500_2086_462 17961) 10 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 17961)
theorem av_solo_257 : AvS (bankS_2400_3338_739 27562) 20 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 27562)
theorem av_solo_258 : AvS (bankS_4200_5842_1293 49443) 45 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 49443)
theorem av_solo_259 : AvS (bankS_7500_10432_2310 89031) 90 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 89031)
theorem av_solo_260 : AvS (bankS_12500_17387_3850 150144) 160 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 150144)
theorem av_solo_261 : AvS (bankS_21000_29211_6468 254687) 280 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 254687)
theorem av_solo_262 : AvS (bankS_34055_47294_10472 424717) 480 5 643324 30 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34055_47294_10472_ok 424717)
theorem av_solo_263 : AvS (bankS_550_765_169 7102) 0 5 643324 35 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_550_765_169_ok 7102)
theorem av_solo_264 : AvS (bankS_900_1251_277 9937) 4 5 643324 35 := mkAv _ _ _ _ _ [2389, 2395, 2406] (bankS_900_1251_277_ok 9937)
theorem av_solo_265 : AvS (bankS_1500_2086_462 14990) 10 5 643324 35 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_1500_2086_462_ok 14990)
theorem av_solo_266 : AvS (bankS_2400_3338_739 23183) 20 5 643324 35 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 23183)
theorem av_solo_267 : AvS (bankS_4200_5842_1293 41397) 45 5 643324 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 41397)
theorem av_solo_268 : AvS (bankS_7500_10432_2310 74415) 90 5 643324 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 74415)
theorem av_solo_269 : AvS (bankS_12500_17387_3850 125219) 160 5 643324 35 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 125219)
theorem av_solo_270 : AvS (bankS_550_765_169 5336) 0 5 643324 43 := mkAv _ _ _ _ _ [2390, 2401, 2406] (bankS_550_765_169_ok 5336)
theorem av_solo_271 : AvS (bankS_900_1251_277 7877) 4 5 643324 43 := mkAv _ _ _ _ _ [2390, 2400, 2406] (bankS_900_1251_277_ok 7877)
theorem av_solo_272 : AvS (bankS_1500_2086_462 12264) 10 5 643324 43 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_1500_2086_462_ok 12264)
theorem av_solo_273 : AvS (bankS_2400_3338_739 19157) 20 5 643324 43 := mkAv _ _ _ _ _ [2388, 2392, 2404, 2406] (bankS_2400_3338_739_ok 19157)
theorem av_solo_274 : AvS (bankS_4200_5842_1293 33999) 45 5 643324 43 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_4200_5842_1293_ok 33999)
theorem av_solo_275 : AvS (bankS_7500_10432_2310 60981) 90 5 643324 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 60981)
theorem av_solo_276 : AvS (bankS_12500_17387_3850 102309) 160 5 643324 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 102309)
theorem av_solo_277 : AvS (bankS_21000_29211_6468 172814) 280 5 643324 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 172814)
theorem av_solo_278 : AvS (bankS_34000_47294_10472 284453) 480 5 643324 43 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34000_47294_10472_ok 284453)
theorem av_solo_279 : AvS (bankS_550_765_169 11837) 0 6 771989 7 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_550_765_169_ok 11837)
theorem av_solo_280 : AvS (bankS_900_1251_277 17094) 4 6 771989 7 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_900_1251_277_ok 17094)
theorem av_solo_281 : AvS (bankS_1500_2086_462 26029) 10 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 26029)
theorem av_solo_282 : AvS (bankS_2400_3338_739 40309) 20 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_2400_3338_739_ok 40309)
theorem av_solo_283 : AvS (bankS_4200_5842_1293 71903) 45 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 71903)
theorem av_solo_284 : AvS (bankS_7500_10432_2310 129233) 90 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 129233)
theorem av_solo_285 : AvS (bankS_12500_17387_3850 217328) 160 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 217328)
theorem av_solo_286 : AvS (bankS_21000_29211_6468 367779) 280 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 367779)
theorem av_solo_287 : AvS (bankS_34055_47294_10472 608758) 480 6 771989 7 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34055_47294_10472_ok 608758)
theorem av_solo_288 : AvS (bankS_550_765_169 11327) 0 6 771989 9 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_550_765_169_ok 11327)
theorem av_solo_289 : AvS (bankS_900_1251_277 16359) 4 6 771989 9 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_900_1251_277_ok 16359)
theorem av_solo_290 : AvS (bankS_1500_2086_462 24916) 10 6 771989 9 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_1500_2086_462_ok 24916)
theorem av_solo_291 : AvS (bankS_2400_3338_739 38590) 20 6 771989 9 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 38590)
theorem av_solo_292 : AvS (bankS_4200_5842_1293 68834) 45 6 771989 9 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 68834)
theorem av_solo_293 : AvS (bankS_7500_10432_2310 123713) 90 6 771989 9 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 123713)
theorem av_solo_294 : AvS (bankS_12500_17387_3850 208041) 160 6 771989 9 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 208041)
theorem av_solo_295 : AvS (bankS_550_765_169 7615) 0 6 771989 25 := mkAv _ _ _ _ _ [2389, 2397, 2406] (bankS_550_765_169_ok 7615)
theorem av_solo_296 : AvS (bankS_900_1251_277 11084) 4 6 771989 25 := mkAv _ _ _ _ _ [2389, 2396, 2406] (bankS_900_1251_277_ok 11084)
theorem av_solo_297 : AvS (bankS_1500_2086_462 17004) 10 6 771989 25 := mkAv _ _ _ _ _ [2388, 2392, 2405, 2406] (bankS_1500_2086_462_ok 17004)
theorem av_solo_298 : AvS (bankS_2400_3338_739 26409) 20 6 771989 25 := mkAv _ _ _ _ _ [2388, 2391, 2401, 2406] (bankS_2400_3338_739_ok 26409)
theorem av_solo_299 : AvS (bankS_4200_5842_1293 47035) 45 6 771989 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 47035)
theorem av_solo_300 : AvS (bankS_7500_10432_2310 84477) 90 6 771989 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 84477)
theorem av_solo_301 : AvS (bankS_12500_17387_3850 141958) 160 6 771989 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 141958)
theorem av_solo_302 : AvS (bankS_21000_29211_6468 240093) 280 6 771989 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 240093)
theorem av_solo_303 : AvS (bankS_34055_47294_10472 396691) 480 6 771989 25 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34055_47294_10472_ok 396691)
theorem av_solo_304 : AvS (bankS_4200_5842_1293 59067) 45 7 900654 3 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_4200_5842_1293_ok 59067)
theorem av_solo_305 : AvS (bankS_7500_10432_2310 105973) 90 7 900654 3 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_7500_10432_2310_ok 105973)
theorem av_solo_306 : AvS (bankS_12500_17387_3850 177803) 160 7 900654 3 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_12500_17387_3850_ok 177803)
theorem av_solo_307 : AvS (bankS_21000_29211_6468 300332) 280 7 900654 3 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_21000_29211_6468_ok 300332)
theorem av_solo_308 : AvS (bankS_34055_47294_10472 494274) 480 7 900654 3 := mkAv _ _ _ _ _ [2388, 2391, 2400, 2406] (bankS_34055_47294_10472_ok 494274)

end
end Koala6978.Band78B.RescueSrc
