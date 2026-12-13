import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78D_HelperForbid
import ProximityPrize.SubmissionLower.Band78D_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Band78D.RescueSrc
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
    (hJ : req.shape.J < 131071 - 2486) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2407 req.reserve)
    (hcov : Cover (Triangular req) 2486 2407 ends)
    {h : ℕ} (lo : 2407 ≤ h) (hi : h ≤ 2486)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2407 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2486) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2407 req.reserve)
    (hcov : Cover (Rectangle req sh) 2486 2407 ends)
    {h : ℕ} (lo : 2407 ≤ h) (hi : h ≤ 2486)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2407 h req.reserve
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
  ∀ {h : ℕ}, 2407 ≤ h → h ≤ 2486 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
    a ≤ jetDegree G → wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw → sd ≤ seedDegree G →
    ∃ Q ∈ evaluated Crt word b.shape (Lower6960.HelperSource.cutoffCount b.shape 179623 h r - 1), ¬ G ∣ Q

private theorem mkAv (b : P1_7.Bank) (r a wt sd : ℕ) (ends : List ℕ) (hb : P3_7_1.BankOK b)
    (hJ : b.shape.J < 131071 - 2486 := by decide) (hU : b.shape.U < K1.p := by decide)
    (hres : 2 * r ≤ b.shape.B := by decide)
    (hw : Lower6960.HelperSource.WidthGuard b 179623 2407 r := by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (hcov : Cover (Triangular ⟨b, r, a, 1, wt, sd⟩) 2486 2407 ends := by exact _root_.Opt6972FastCover.triangleCover (by decide +kernel)) :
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
abbrev bankS_1200_1669_369 (u : ℕ) : P1_7.Bank := ⟨⟨1200, 1669, 369, u⟩, 52827244462080, 217168833508⟩
theorem bankS_1200_1669_369_ok (u : ℕ) : P3_7_1.BankOK (bankS_1200_1669_369 u) := bank_ok 1200 1669 369 u 52827244462080 217168833508 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1400_1947_431 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1947, 431, u⟩, 83914553032704, 402296971994⟩
theorem bankS_1400_1947_431_ok (u : ℕ) : P3_7_1.BankOK (bankS_1400_1947_431 u) := bank_ok 1400 1947 431 u 83914553032704 402296971994 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1500_2086_462 (u : ℕ) : P1_7.Bank := ⟨⟨1500, 2086, 462, u⟩, 103224423219200, 530132475704⟩
theorem bankS_1500_2086_462_ok (u : ℕ) : P3_7_1.BankOK (bankS_1500_2086_462 u) := bank_ok 1500 2086 462 u 103224423219200 530132475704 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1600_2225_492 (u : ℕ) : P1_7.Bank := ⟨⟨1600, 2225, 492, u⟩, 125097531146240, 685173904061⟩
theorem bankS_1600_2225_492_ok (u : ℕ) : P3_7_1.BankOK (bankS_1600_2225_492 u) := bank_ok 1600 2225 492 u 125097531146240 685173904061 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2000_2782_616 (u : ℕ) : P1_7.Bank := ⟨⟨2000, 2782, 616, u⟩, 244488548122624, 1675100478711⟩
theorem bankS_2000_2782_616_ok (u : ℕ) : P3_7_1.BankOK (bankS_2000_2782_616 u) := bank_ok 2000 2782 616 u 244488548122624 1675100478711 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2066_2873_630 (u : ℕ) : P1_7.Bank := ⟨⟨2066, 2873, 630, u⟩, 267443819249664, 1890743776856⟩
theorem bankS_2066_2873_630_ok (u : ℕ) : P3_7_1.BankOK (bankS_2066_2873_630 u) := bank_ok 2066 2873 630 u 267443819249664 1890743776856 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2196_3055_670 (u : ℕ) : P1_7.Bank := ⟨⟨2196, 3055, 670, u⟩, 321259663785984, 2417159450212⟩
theorem bankS_2196_3055_670_ok (u : ℕ) : P3_7_1.BankOK (bankS_2196_3055_670 u) := bank_ok 2196 3055 670 u 321259663785984 2417159450212 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2200_3060_677 (u : ℕ) : P1_7.Bank := ⟨⟨2200, 3060, 677, u⟩, 325126207569920, 2449643267876⟩
theorem bankS_2200_3060_677_ok (u : ℕ) : P3_7_1.BankOK (bankS_2200_3060_677 u) := bank_ok 2200 3060 677 u 325126207569920 2449643267876 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2400_3338_739 (u : ℕ) : P1_7.Bank := ⟨⟨2400, 3338, 739, u⟩, 422224065986560, 3469685073278⟩
theorem bankS_2400_3338_739_ok (u : ℕ) : P3_7_1.BankOK (bankS_2400_3338_739 u) := bank_ok 2400 3338 739 u 422224065986560 3469685073278 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2548_3544_777 (u : ℕ) : P1_7.Bank := ⟨⟨2548, 3544, 777, u⟩, 501487917858816, 4374868372027⟩
theorem bankS_2548_3544_777_ok (u : ℕ) : P3_7_1.BankOK (bankS_2548_3544_777 u) := bank_ok 2548 3544 777 u 501487917858816 4374868372027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2750_3824_838 (u : ℕ) : P1_7.Bank := ⟨⟨2750, 3824, 838, u⟩, 630035852558336, 5926931532826⟩
theorem bankS_2750_3824_838_ok (u : ℕ) : P3_7_1.BankOK (bankS_2750_3824_838 u) := bank_ok 2750 3824 838 u 630035852558336 5926931532826 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2800_3894_862 (u : ℕ) : P1_7.Bank := ⟨⟨2800, 3894, 862, u⟩, 670190213529600, 6422990218849⟩
theorem bankS_2800_3894_862_ok (u : ℕ) : P3_7_1.BankOK (bankS_2800_3894_862 u) := bank_ok 2800 3894 862 u 670190213529600 6422990218849 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3200_4451_985 (u : ℕ) : P1_7.Bank := ⟨⟨3200, 4451, 985, u⟩, 1000080430858240, 10958832141786⟩
theorem bankS_3200_4451_985_ok (u : ℕ) : P3_7_1.BankOK (bankS_3200_4451_985 u) := bank_ok 3200 4451 985 u 1000080430858240 10958832141786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3438_4780_1048 (u : ℕ) : P1_7.Bank := ⟨⟨3438, 4780, 1048, u⟩, 1230962385223680, 14469085469976⟩
theorem bankS_3438_4780_1048_ok (u : ℕ) : P3_7_1.BankOK (bankS_3438_4780_1048 u) := bank_ok 3438 4780 1048 u 1230962385223680 14469085469976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3600_5007_1108 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 5007, 1108, u⟩, 1423588158078976, 17544503710285⟩
theorem bankS_3600_5007_1108_ok (u : ℕ) : P3_7_1.BankOK (bankS_3600_5007_1108 u) := bank_ok 3600 5007 1108 u 1423588158078976 17544503710285 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3629_5047_1126 (u : ℕ) : P1_7.Bank := ⟨⟨3629, 5047, 1126, u⟩, 1467231441256448, 18226904912059⟩
theorem bankS_3629_5047_1126_ok (u : ℕ) : P3_7_1.BankOK (bankS_3629_5047_1126 u) := bank_ok 3629 5047 1126 u 1467231441256448 18226904912059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4132_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4132, 5745, 1260, u⟩, 2137102826340352, 30190922234628⟩
theorem bankS_4132_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankS_4132_5745_1260 u) := bank_ok 4132 5745 1260 u 2137102826340352 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4133_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4133, 5745, 1260, u⟩, 2138260790575104, 30190922234628⟩
theorem bankS_4133_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankS_4133_5745_1260 u) := bank_ok 4133 5745 1260 u 2138260790575104 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4200_5842_1293 (u : ℕ) : P1_7.Bank := ⟨⟨4200, 5842, 1293, u⟩, 2260625590583296, 32511104194711⟩
theorem bankS_4200_5842_1293_ok (u : ℕ) : P3_7_1.BankOK (bankS_4200_5842_1293 u) := bank_ok 4200 5842 1293 u 2260625590583296 32511104194711 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4385_6099_1337 (u : ℕ) : P1_7.Bank := ⟨⟨4385, 6099, 1337, u⟩, 2553805172899840, 38331183064187⟩
theorem bankS_4385_6099_1337_ok (u : ℕ) : P3_7_1.BankOK (bankS_4385_6099_1337 u) := bank_ok 4385 6099 1337 u 2553805172899840 38331183064187 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4400_6120_1355 (u : ℕ) : P1_7.Bank := ⟨⟨4400, 6120, 1355, u⟩, 2599686433669120, 39163404000226⟩
theorem bankS_4400_6120_1355_ok (u : ℕ) : P3_7_1.BankOK (bankS_4400_6120_1355 u) := bank_ok 4400 6120 1355 u 2599686433669120 39163404000226 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4544_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4544, 6320, 1386, u⟩, 2842507046289408, 44207931012786⟩
theorem bankS_4544_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankS_4544_6320_1386 u) := bank_ok 4544 6320 1386 u 2842507046289408 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5600_7789_1724 (u : ℕ) : P1_7.Bank := ⟨⟨5600, 7789, 1724, u⟩, 5357019293286400, 102700315584404⟩
theorem bankS_5600_7789_1724_ok (u : ℕ) : P3_7_1.BankOK (bankS_5600_7789_1724 u) := bank_ok 5600 7789 1724 u 5357019293286400 102700315584404 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6589_9164_2010 (u : ℕ) : P1_7.Bank := ⟨⟨6589, 9164, 2010, u⟩, 8664510443028480, 195363779543092⟩
theorem bankS_6589_9164_2010_ok (u : ℕ) : P3_7_1.BankOK (bankS_6589_9164_2010 u) := bank_ok 6589 9164 2010 u 8664510443028480 195363779543092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_7200_10015_2217 (u : ℕ) : P1_7.Bank := ⟨⟨7200, 10015, 2217, u⟩, 11385163450941440, 280667061077566⟩
theorem bankS_7200_10015_2217_ok (u : ℕ) : P3_7_1.BankOK (bankS_7200_10015_2217 u) := bank_ok 7200 10015 2217 u 11385163450941440 280667061077566 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_7500_10432_2310 (u : ℕ) : P1_7.Bank := ⟨⟨7500, 10432, 2310, u⟩, 12870738034032640, 330479400667760⟩
theorem bankS_7500_10432_2310_ok (u : ℕ) : P3_7_1.BankOK (bankS_7500_10432_2310 u) := bank_ok 7500 10432 2310 u 12870738034032640 330479400667760 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8232_11446_2562 (u : ℕ) : P1_7.Bank := ⟨⟨8232, 11446, 2562, u⟩, 17153112353800192, 482946474432907⟩
theorem bankS_8232_11446_2562_ok (u : ℕ) : P3_7_1.BankOK (bankS_8232_11446_2562 u) := bank_ok 8232 11446 2562 u 17153112353800192 482946474432907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8233_11446_2562 (u : ℕ) : P1_7.Bank := ⟨⟨8233, 11446, 2562, u⟩, 17157783229300736, 482946474432907⟩
theorem bankS_8233_11446_2562_ok (u : ℕ) : P3_7_1.BankOK (bankS_8233_11446_2562 u) := bank_ok 8233 11446 2562 u 17157783229300736 482946474432907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8263_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8263, 11492, 2521, u⟩, 17087562202480640, 483122636685517⟩
theorem bankS_8263_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankS_8263_11492_2521 u) := bank_ok 8263 11492 2521 u 17087562202480640 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8770_12197_2675 (u : ℕ) : P1_7.Bank := ⟨⟨8770, 12197, 2675, u⟩, 20425227504189440, 612894546932811⟩
theorem bankS_8770_12197_2675_ok (u : ℕ) : P3_7_1.BankOK (bankS_8770_12197_2675 u) := bank_ok 8770 12197 2675 u 20425227504189440 612894546932811 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9056_12591_2818 (u : ℕ) : P1_7.Bank := ⟨⟨9056, 12591, 2818, u⟩, 22832906176299008, 707068686740132⟩
theorem bankS_9056_12591_2818_ok (u : ℕ) : P3_7_1.BankOK (bankS_9056_12591_2818 u) := bank_ok 9056 12591 2818 u 22832906176299008 707068686740132 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9092_12641_2773 (u : ℕ) : P1_7.Bank := ⟨⟨9092, 12641, 2773, u⟩, 22756864944766976, 707237070715230⟩
theorem bankS_9092_12641_2773_ok (u : ℕ) : P3_7_1.BankOK (bankS_9092_12641_2773 u) := bank_ok 9092 12641 2773 u 22756864944766976 707237070715230 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9200_12797_2833 (u : ℕ) : P1_7.Bank := ⟨⟨9200, 12797, 2833, u⟩, 23749964104728576, 748100737891628⟩
theorem bankS_9200_12797_2833_ok (u : ℕ) : P3_7_1.BankOK (bankS_9200_12797_2833 u) := bank_ok 9200 12797 2833 u 23749964104728576 748100737891628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9600_13353_2956 (u : ℕ) : P1_7.Bank := ⟨⟨9600, 13353, 2956, u⟩, 26982644728725504, 886790493412641⟩
theorem bankS_9600_13353_2956_ok (u : ℕ) : P3_7_1.BankOK (bankS_9600_13353_2956 u) := bank_ok 9600 13353 2956 u 26982644728725504 886790493412641 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10330_14365_3151 (u : ℕ) : P1_7.Bank := ⟨⟨10330, 14365, 3151, u⟩, 33377351100268544, 1179253760430386⟩
theorem bankS_10330_14365_3151_ok (u : ℕ) : P3_7_1.BankOK (bankS_10330_14365_3151 u) := bank_ok 10330 14365 3151 u 33377351100268544 1179253760430386 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_11981_16663_3655 (u : ℕ) : P1_7.Bank := ⟨⟨11981, 16663, 3655, u⟩, 52076028681519104, 2134793647901587⟩
theorem bankS_11981_16663_3655_ok (u : ℕ) : P3_7_1.BankOK (bankS_11981_16663_3655 u) := bank_ok 11981 16663 3655 u 52076028681519104 2134793647901587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_12500_17387_3850 (u : ℕ) : P1_7.Bank := ⟨⟨12500, 17387, 3850, u⟩, 59571798402662400, 2549337292562565⟩
theorem bankS_12500_17387_3850_ok (u : ℕ) : P3_7_1.BankOK (bankS_12500_17387_3850 u) := bank_ok 12500 17387 3850 u 59571798402662400 2549337292562565 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14872_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872, 20685, 4537, u⟩, 99594947834150912, 5068815110180087⟩
theorem bankS_14872_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14872_20685_4537 u) := bank_ok 14872 20685 4537 u 99594947834150912 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14874_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14874, 20685, 4537, u⟩, 99624937888940032, 5068815110180087⟩
theorem bankS_14874_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14874_20685_4537 u) := bank_ok 14874 20685 4537 u 99624937888940032 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14878_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14878, 20685, 4537, u⟩, 99684932273831936, 5068815110180087⟩
theorem bankS_14878_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14878_20685_4537 u) := bank_ok 14878 20685 4537 u 99684932273831936 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16000_22256_4928 (u : ℕ) : P1_7.Bank := ⟨⟨16000, 22256, 4928, u⟩, 124920828176367616, 6843240798598358⟩
theorem bankS_16000_22256_4928_ok (u : ℕ) : P3_7_1.BankOK (bankS_16000_22256_4928 u) := bank_ok 16000 22256 4928 u 124920828176367616 6843240798598358 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_18590_25856_5671 (u : ℕ) : P1_7.Bank := ⟨⟨18590, 25856, 5671, u⟩, 194502479691382784, 12373223936682793⟩
theorem bankS_18590_25856_5671_ok (u : ℕ) : P3_7_1.BankOK (bankS_18590_25856_5671 u) := bank_ok 18590 25856 5671 u 194502479691382784 12373223936682793 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21000_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21000, 29211, 6468, u⟩, 282424505488900096, 20305809478396639⟩
theorem bankS_21000_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankS_21000_29211_6468 u) := bank_ok 21000 29211 6468 u 282424505488900096 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21443_29807_6538 (u : ℕ) : P1_7.Bank := ⟨⟨21443, 29807, 6538, u⟩, 298373907939328000, 21853148538536044⟩
theorem bankS_21443_29807_6538_ok (u : ℕ) : P3_7_1.BankOK (bankS_21443_29807_6538 u) := bank_ok 21443 29807 6538 u 298373907939328000 21853148538536044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21486_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21486, 29879, 6554, u⟩, 300273097048064000, 22065592170957173⟩
theorem bankS_21486_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankS_21486_29879_6554 u) := bank_ok 21486 29879 6554 u 300273097048064000 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21487_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21487, 29879, 6554, u⟩, 300304388272947200, 22065592170957173⟩
theorem bankS_21487_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankS_21487_29879_6554 u) := bank_ok 21487 29879 6554 u 300304388272947200 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21496_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21496, 29879, 6554, u⟩, 300586086622822400, 22065592170957173⟩
theorem bankS_21496_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankS_21496_29879_6554 u) := bank_ok 21496 29879 6554 u 300586086622822400 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21787_30285_6643 (u : ℕ) : P1_7.Bank := ⟨⟨21787, 30285, 6643, u⟩, 312968522174038016, 23289338119682095⟩
theorem bankS_21787_30285_6643_ok (u : ℕ) : P3_7_1.BankOK (bankS_21787_30285_6643 u) := bank_ok 21787 30285 6643 u 312968522174038016 23289338119682095 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_23636_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23636, 32867, 7209, u⟩, 399691622468812800, 32304329414079368⟩
theorem bankS_23636_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankS_23636_32867_7209 u) := bank_ok 23636 32867 7209 u 399691622468812800 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_23639_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23639, 32867, 7209, u⟩, 399805215914065920, 32304329414079368⟩
theorem bankS_23639_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankS_23639_32867_7209 u) := bank_ok 23639 32867 7209 u 399805215914065920 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_23641_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23641, 32867, 7209, u⟩, 399880954327859200, 32304329414079368⟩
theorem bankS_23641_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankS_23641_32867_7209 u) := bank_ok 23641 32867 7209 u 399880954327859200 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26000_36153_7930 (u : ℕ) : P1_7.Bank := ⟨⟨26000, 36153, 7930, u⟩, 532003293522821120, 47293188339362755⟩
theorem bankS_26000_36153_7930_ok (u : ℕ) : P3_7_1.BankOK (bankS_26000_36153_7930 u) := bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_27000_37557_8316 (u : ℕ) : P1_7.Bank := ⟨⟨27000, 37557, 8316, u⟩, 600225105745281024, 55484364837797684⟩
theorem bankS_27000_37557_8316_ok (u : ℕ) : P3_7_1.BankOK (bankS_27000_37557_8316 u) := bank_ok 27000 37557 8316 u 600225105745281024 55484364837797684 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_28600_39768_8723 (u : ℕ) : P1_7.Bank := ⟨⟨28600, 39768, 8723, u⟩, 708084664309907456, 69238815949068399⟩
theorem bankS_28600_39768_8723_ok (u : ℕ) : P3_7_1.BankOK (bankS_28600_39768_8723 u) := bank_ok 28600 39768 8723 u 708084664309907456 69238815949068399 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_34000_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34000, 47294, 10472, u⟩, 1198516534462382080, 139511936222289927⟩
theorem bankS_34000_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34000_47294_10472 u) := bank_ok 34000 47294 10472 u 1198516534462382080 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_42000_58422_12936 (u : ℕ) : P1_7.Bank := ⟨⟨42000, 58422, 12936, u⟩, 2259142881091518464, 324846554842022041⟩
theorem bankS_42000_58422_12936_ok (u : ℕ) : P3_7_1.BankOK (bankS_42000_58422_12936 u) := bank_ok 42000 58422 12936 u 2259142881091518464 324846554842022041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_44000_61204_13552 (u : ℕ) : P1_7.Bank := ⟨⟨44000, 61204, 13552, u⟩, 2597476608371589120, 391281207619508828⟩
theorem bankS_44000_61204_13552_ok (u : ℕ) : P3_7_1.BankOK (bankS_44000_61204_13552 u) := bank_ok 44000 61204 13552 u 2597476608371589120 391281207619508828 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_56000_77896_17248 (u : ℕ) : P1_7.Bank := ⟨⟨56000, 77896, 17248, u⟩, 5354855329857273856, 1026638874026970126⟩
theorem bankS_56000_77896_17248_ok (u : ℕ) : P3_7_1.BankOK (bankS_56000_77896_17248 u) := bank_ok 56000 77896 17248 u 5354855329857273856 1026638874026970126 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_64000_89024_19712 (u : ℕ) : P1_7.Bank := ⟨⟨64000, 89024, 19712, u⟩, 7993169462637363200, 1751377144172542673⟩
theorem bankS_64000_89024_19712_ok (u : ℕ) : P3_7_1.BankOK (bankS_64000_89024_19712 u) := bank_ok 64000 89024 19712 u 7993169462637363200 1751377144172542673 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_131860_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 131860, 29260, u⟩, 26142041060543037440, 8443456498650589470⟩
theorem bankS_95000_131860_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_131860_29260 u) := bank_ok 95000 131860 29260 u 26142041060543037440 8443456498650589470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS_4549_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4549, 6320, 1386, u⟩, 2849513497427968, 44207931012786⟩
theorem bankS_4549_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankS_4549_6320_1386 u) := bank_ok 4549 6320 1386 u 2849513497427968 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8246_11446_2562 (u : ℕ) : P1_7.Bank := ⟨⟨8246, 11446, 2562, u⟩, 17218565751439360, 482946474432907⟩
theorem bankS_8246_11446_2562_ok (u : ℕ) : P3_7_1.BankOK (bankS_8246_11446_2562 u) := bank_ok 8246 11446 2562 u 17218565751439360 482946474432907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_7512_10432_2310 (u : ℕ) : P1_7.Bank := ⟨⟨7512, 10432, 2310, u⟩, 12916912025239552, 330479400667760⟩
theorem bankS_7512_10432_2310_ok (u : ℕ) : P3_7_1.BankOK (bankS_7512_10432_2310 u) := bank_ok 7512 10432 2310 u 12916912025239552 330479400667760 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_12520_17387_3850 (u : ℕ) : P1_7.Bank := ⟨⟨12520, 17387, 3850, u⟩, 59785523150192640, 2549337292562565⟩
theorem bankS_12520_17387_3850_ok (u : ℕ) : P3_7_1.BankOK (bankS_12520_17387_3850 u) := bank_ok 12520 17387 3850 u 59785523150192640 2549337292562565 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21034_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21034, 29211, 6468, u⟩, 283449858070937600, 20305809478396639⟩
theorem bankS_21034_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankS_21034_29211_6468 u) := bank_ok 21034 29211 6468 u 283449858070937600 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_34055_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34055, 47294, 10472, u⟩, 1202864094104780800, 139511936222289927⟩
theorem bankS_34055_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34055_47294_10472 u) := bank_ok 34055 47294 10472 u 1202864094104780800 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_56090_77896_17248 (u : ℕ) : P1_7.Bank := ⟨⟨56090, 77896, 17248, u⟩, 5374153744826761216, 1026638874026970126⟩
theorem bankS_56090_77896_17248_ok (u : ℕ) : P3_7_1.BankOK (bankS_56090_77896_17248 u) := bank_ok 56090 77896 17248 u 5374153744826761216 1026638874026970126 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5609_7789_1724 (u : ℕ) : P1_7.Bank := ⟨⟨5609, 7789, 1724, u⟩, 5376322286387200, 102700315584404⟩
theorem bankS_5609_7789_1724_ok (u : ℕ) : P3_7_1.BankOK (bankS_5609_7789_1724 u) := bank_ok 5609 7789 1724 u 5376322286387200 102700315584404 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4407_6120_1355 (u : ℕ) : P1_7.Bank := ⟨⟨4407, 6120, 1355, u⟩, 2608958974984192, 39163404000226⟩
theorem bankS_4407_6120_1355_ok (u : ℕ) : P3_7_1.BankOK (bankS_4407_6120_1355 u) := bank_ok 4407 6120 1355 u 2608958974984192 39163404000226 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9215_12797_2833 (u : ℕ) : P1_7.Bank := ⟨⟨9215, 12797, 2833, u⟩, 23836790566158336, 748100737891628⟩
theorem bankS_9215_12797_2833_ok (u : ℕ) : P3_7_1.BankOK (bankS_9215_12797_2833 u) := bank_ok 9215 12797 2833 u 23836790566158336 748100737891628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_7211_10015_2217 (u : ℕ) : P1_7.Bank := ⟨⟨7211, 10015, 2217, u⟩, 11424161776271360, 280667061077566⟩
theorem bankS_7211_10015_2217_ok (u : ℕ) : P3_7_1.BankOK (bankS_7211_10015_2217 u) := bank_ok 7211 10015 2217 u 11424161776271360 280667061077566 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9615_13353_2956 (u : ℕ) : P1_7.Bank := ⟨⟨9615, 13353, 2956, u⟩, 27077175467311104, 886790493412641⟩
theorem bankS_9615_13353_2956_ok (u : ℕ) : P3_7_1.BankOK (bankS_9615_13353_2956 u) := bank_ok 9615 13353 2956 u 27077175467311104 886790493412641 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16026_22256_4928 (u : ℕ) : P1_7.Bank := ⟨⟨16026, 22256, 4928, u⟩, 125376020948451328, 6843240798598358⟩
theorem bankS_16026_22256_4928_ok (u : ℕ) : P3_7_1.BankOK (bankS_16026_22256_4928 u) := bank_ok 16026 22256 4928 u 125376020948451328 6843240798598358 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_27043_37557_8316 (u : ℕ) : P1_7.Bank := ⟨⟨27043, 37557, 8316, u⟩, 602368624513515520, 55484364837797684⟩
theorem bankS_27043_37557_8316_ok (u : ℕ) : P3_7_1.BankOK (bankS_27043_37557_8316 u) := bank_ok 27043 37557 8316 u 602368624513515520 55484364837797684 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankK3 : P1_7.Bank := bankS_3629_5047_1126 85000
abbrev resK3 : ℕ := 50
private def req_k3_a2 : Request := ⟨bankK3, resK3, 2, 1, 257169, 21⟩
theorem av_k3_a2 : AvS bankK3 resK3 2 257169 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a2 12750 [2434, 2486] (by decide) (bankS_3629_5047_1126_ok 85000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a2 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a2; omega)
private def req_k3_a3 : Request := ⟨bankK3, resK3, 3, 1, 385754, 20⟩
theorem av_k3_a3 : AvS bankK3 resK3 3 385754 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a3 12750 [2447, 2486] (by decide) (bankS_3629_5047_1126_ok 85000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a3 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a3; omega)
theorem av_k3_a4 : AvS bankK3 resK3 4 514339 31 := mkAv bankK3 resK3 4 514339 31 [2415, 2443, 2486] (bankS_3629_5047_1126_ok 85000)
theorem av_k3_a5 : AvS bankK3 resK3 5 642924 17 := mkAv bankK3 resK3 5 642924 17 [2432, 2486] (bankS_3629_5047_1126_ok 85000)
theorem av_k3_a6 : AvS bankK3 resK3 6 771509 1 := mkAv bankK3 resK3 6 771509 1 [2477, 2486] (bankS_3629_5047_1126_ok 85000)
theorem av_k3_a7 : AvS bankK3 resK3 7 900094 1 := mkAv bankK3 resK3 7 900094 1 [2486] (bankS_3629_5047_1126_ok 85000)

abbrev numCls : ℕ := 8
def clsBank (idx : Fin numCls) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_2750_3824_838 72804
  | 1 => bankS_4549_6320_1386 96118
  | 2 => bankS_8263_11492_2521 165039
  | 3 => bankS_14872_20685_4537 284886
  | 4 => bankS_2750_3824_838 60941
  | 5 => bankS_4544_6320_1386 85299
  | 6 => bankS_8263_11492_2521 148898
  | _ => bankS_14872_20685_4537 257364
def clsRes (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 6
  | 1 => 14
  | 2 => 32
  | 3 => 63
  | 4 => 7
  | 5 => 16
  | 6 => 36
  | _ => 70
def clsSdReq (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 27
  | 1 => 27
  | 2 => 27
  | 3 => 27
  | 4 => 28
  | 5 => 28
  | 6 => 28
  | _ => 28
theorem av_cls_0 : AvS (bankS_2750_3824_838 72804) 6 3 385754 27 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2750_3824_838_ok 72804)
theorem av_cls_1 : AvS (bankS_4549_6320_1386 96118) 14 3 385754 27 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4549_6320_1386_ok 96118)
theorem av_cls_2 : AvS (bankS_8263_11492_2521 165039) 32 3 385754 27 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_8263_11492_2521_ok 165039)
theorem av_cls_3 : AvS (bankS_14872_20685_4537 284886) 63 3 385754 27 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_14872_20685_4537_ok 284886)
theorem av_cls_4 : AvS (bankS_2750_3824_838 60941) 7 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2750_3824_838_ok 60941)
theorem av_cls_5 : AvS (bankS_4544_6320_1386 85299) 16 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4544_6320_1386_ok 85299)
theorem av_cls_6 : AvS (bankS_8263_11492_2521 148898) 36 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_8263_11492_2521_ok 148898)
theorem av_cls_7 : AvS (bankS_14872_20685_4537 257364) 70 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_14872_20685_4537_ok 257364)

abbrev numSolo : ℕ := 240
def soloBank (idx : Fin numSolo) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_2548_3544_777 71798
  | 1 => bankS_4385_6099_1337 121112
  | 2 => bankS_8770_12197_2675 247394
  | 3 => bankS_11981_16663_3655 417097
  | 4 => bankS_18590_25856_5671 641891
  | 5 => bankS_2196_3055_670 48833
  | 6 => bankS_3438_4780_1048 84728
  | 7 => bankS_6589_9164_2010 143516
  | 8 => bankS_11981_16663_3655 274968
  | 9 => bankS_18590_25856_5671 417393
  | 10 => bankS_23636_32867_7209 325425
  | 11 => bankS_28600_39768_8723 381411
  | 12 => bankS_1200_1669_366 32563
  | 13 => bankS_2066_2873_630 75325
  | 14 => bankS_4544_6320_1386 156281
  | 15 => bankS_10330_14365_3151 380859
  | 16 => bankS_14874_20685_4537 441650
  | 17 => bankS_21486_29879_6554 750638
  | 18 => bankS_21486_29879_6554 653452
  | 19 => bankS_21487_29879_6554 506276
  | 20 => bankS_23639_32867_7209 355985
  | 21 => bankS_8232_11446_2562 124390
  | 22 => bankS_9056_12591_2818 122071
  | 23 => bankS_9056_12591_2818 102820
  | 24 => bankS_1200_1669_366 20013
  | 25 => bankS_2066_2873_630 39785
  | 26 => bankS_4132_5745_1260 107924
  | 27 => bankS_9092_12641_2773 275625
  | 28 => bankS_14878_20685_4537 520774
  | 29 => bankS_21487_29879_6554 439561
  | 30 => bankS_26000_36153_7930 502735
  | 31 => bankS_1200_1669_366 16099
  | 32 => bankS_2066_2873_630 36222
  | 33 => bankS_4133_5745_1260 119379
  | 34 => bankS_21443_29807_6538 624847
  | 35 => bankS_21787_30285_6643 625310
  | 36 => bankS_21496_29879_6554 720412
  | 37 => bankS_23639_32867_7209 254483
  | 38 => bankS_23641_32867_7209 279918
  | 39 => bankS_8246_11446_2562 190163
  | 40 => bankS_8246_11446_2562 148179
  | 41 => bankS_95000_131860_29260 2425577
  | 42 => bankS_95000_131860_29260 1696143
  | 43 => bankS_95000_131860_29260 1196895
  | 44 => bankS_95000_131860_29260 1063905
  | 45 => bankS_95000_131860_29260 2352050
  | 46 => bankS_95000_131860_29260 2225526
  | 47 => bankS_1400_1947_431 14066
  | 48 => bankS_1600_2225_492 21362
  | 49 => bankS_2800_3894_862 27913
  | 50 => bankS_4400_6120_1355 42700
  | 51 => bankS_7200_10015_2217 74789
  | 52 => bankS_12500_17387_3850 134818
  | 53 => bankS_21000_29211_6468 229191
  | 54 => bankS_34000_47294_10472 397433
  | 55 => bankS_64000_89024_19712 665298
  | 56 => bankS_750_1043_231 7457
  | 57 => bankS_1200_1669_369 10800
  | 58 => bankS_1500_2086_462 14734
  | 59 => bankS_2400_3338_739 22340
  | 60 => bankS_4200_5842_1293 40397
  | 61 => bankS_7500_10432_2310 73169
  | 62 => bankS_12500_17387_3850 124263
  | 63 => bankS_21000_29211_6468 212150
  | 64 => bankS_34000_47294_10472 362986
  | 65 => bankS_550_765_169 5225
  | 66 => bankS_900_1251_277 7537
  | 67 => bankS_1500_2086_462 11670
  | 68 => bankS_2400_3338_739 18215
  | 69 => bankS_4200_5842_1293 32366
  | 70 => bankS_7512_10432_2310 58084
  | 71 => bankS_12520_17387_3850 97507
  | 72 => bankS_21034_29211_6468 164785
  | 73 => bankS_34055_47294_10472 271641
  | 74 => bankS_56090_77896_17248 448084
  | 75 => bankS_550_765_169 4445
  | 76 => bankS_900_1251_277 6715
  | 77 => bankS_1500_2086_462 10607
  | 78 => bankS_2400_3338_739 16651
  | 79 => bankS_4200_5842_1293 29476
  | 80 => bankS_7500_10432_2310 52825
  | 81 => bankS_12520_17387_3850 88515
  | 82 => bankS_21034_29211_6468 149359
  | 83 => bankS_34055_47294_10472 245046
  | 84 => bankS_56090_77896_17248 404044
  | 85 => bankS_2000_2782_616 31596
  | 86 => bankS_2200_3060_677 51561
  | 87 => bankS_3600_5007_1108 62672
  | 88 => bankS_5609_7789_1724 92839
  | 89 => bankS_9200_12797_2833 178150
  | 90 => bankS_16000_22256_4928 341098
  | 91 => bankS_27000_37557_8316 586702
  | 92 => bankS_1400_1947_431 36345
  | 93 => bankS_2200_3060_677 37347
  | 94 => bankS_2800_3894_862 64082
  | 95 => bankS_4407_6120_1355 83612
  | 96 => bankS_9215_12797_2833 140705
  | 97 => bankS_16000_22256_4928 259462
  | 98 => bankS_27000_37557_8316 442165
  | 99 => bankS_42000_58422_12936 822291
  | 100 => bankS_1400_1947_431 18739
  | 101 => bankS_2200_3060_677 26612
  | 102 => bankS_2800_3894_862 36944
  | 103 => bankS_4400_6120_1355 55453
  | 104 => bankS_7211_10015_2217 101729
  | 105 => bankS_12500_17387_3850 190348
  | 106 => bankS_21000_29211_6468 327268
  | 107 => bankS_34000_47294_10472 615702
  | 108 => bankS_64000_89024_19712 909070
  | 109 => bankS_1000_1391_308 16551
  | 110 => bankS_1600_2225_492 19749
  | 111 => bankS_2000_2782_616 31141
  | 112 => bankS_3200_4451_985 42610
  | 113 => bankS_5609_7789_1724 80758
  | 114 => bankS_12520_17387_3850 140052
  | 115 => bankS_21034_29211_6468 237173
  | 116 => bankS_34000_47294_10472 402518
  | 117 => bankS_56000_77896_17248 679552
  | 118 => bankS_1000_1391_308 11226
  | 119 => bankS_1200_1669_369 17426
  | 120 => bankS_2000_2782_616 22175
  | 121 => bankS_3200_4451_985 33628
  | 122 => bankS_5609_7789_1724 60716
  | 123 => bankS_9615_13353_2956 109634
  | 124 => bankS_16026_22256_4928 186430
  | 125 => bankS_27043_37557_8316 318440
  | 126 => bankS_44000_61204_13552 549299
  | 127 => bankS_750_1043_231 7870
  | 128 => bankS_1200_1669_369 11343
  | 129 => bankS_1500_2086_462 15541
  | 130 => bankS_2400_3338_739 23510
  | 131 => bankS_4200_5842_1293 42592
  | 132 => bankS_7512_10432_2310 77025
  | 133 => bankS_12520_17387_3850 130721
  | 134 => bankS_21034_29211_6468 223049
  | 135 => bankS_34055_47294_10472 380555
  | 136 => bankS_550_765_169 6498
  | 137 => bankS_900_1251_277 8561
  | 138 => bankS_1500_2086_462 12918
  | 139 => bankS_2400_3338_739 20031
  | 140 => bankS_4200_5842_1293 35746
  | 141 => bankS_7512_10432_2310 64252
  | 142 => bankS_12520_17387_3850 108096
  | 143 => bankS_21034_29211_6468 183013
  | 144 => bankS_34055_47294_10472 303444
  | 145 => bankS_550_765_169 5595
  | 146 => bankS_900_1251_277 7948
  | 147 => bankS_1500_2086_462 12218
  | 148 => bankS_2400_3338_739 19032
  | 149 => bankS_4200_5842_1293 33863
  | 150 => bankS_7512_10432_2310 60801
  | 151 => bankS_12520_17387_3850 102136
  | 152 => bankS_21034_29211_6468 172703
  | 153 => bankS_34055_47294_10472 285178
  | 154 => bankS_550_765_169 4450
  | 155 => bankS_900_1251_277 6736
  | 156 => bankS_1500_2086_462 10650
  | 157 => bankS_2400_3338_739 16721
  | 158 => bankS_4200_5842_1293 29596
  | 159 => bankS_7500_10432_2310 53038
  | 160 => bankS_12520_17387_3850 88866
  | 161 => bankS_21034_29211_6468 149942
  | 162 => bankS_34055_47294_10472 245953
  | 163 => bankS_750_1043_231 17302
  | 164 => bankS_1200_1669_369 22071
  | 165 => bankS_1500_2086_462 33630
  | 166 => bankS_2400_3338_739 47767
  | 167 => bankS_4200_5842_1293 89674
  | 168 => bankS_7500_10432_2310 165187
  | 169 => bankS_12500_17387_3850 286095
  | 170 => bankS_21000_29211_6468 496217
  | 171 => bankS_34000_47294_10472 888598
  | 172 => bankS_750_1043_231 10698
  | 173 => bankS_900_1251_277 16650
  | 174 => bankS_1500_2086_462 21042
  | 175 => bankS_2400_3338_739 31254
  | 176 => bankS_4200_5842_1293 57240
  | 177 => bankS_7512_10432_2310 103948
  | 178 => bankS_12520_17387_3850 177261
  | 179 => bankS_21000_29211_6468 304879
  | 180 => bankS_34000_47294_10472 525345
  | 181 => bankS_550_765_169 7032
  | 182 => bankS_900_1251_277 9377
  | 183 => bankS_1500_2086_462 14017
  | 184 => bankS_2400_3338_739 21662
  | 185 => bankS_4200_5842_1293 38740
  | 186 => bankS_7512_10432_2310 69690
  | 187 => bankS_12520_17387_3850 117363
  | 188 => bankS_21034_29211_6468 198863
  | 189 => bankS_34055_47294_10472 330522
  | 190 => bankS_550_765_169 5197
  | 191 => bankS_900_1251_277 7645
  | 192 => bankS_1500_2086_462 11898
  | 193 => bankS_2400_3338_739 18592
  | 194 => bankS_4200_5842_1293 33012
  | 195 => bankS_7512_10432_2310 59230
  | 196 => bankS_12520_17387_3850 99393
  | 197 => bankS_21034_29211_6468 167917
  | 198 => bankS_34055_47294_10472 276502
  | 199 => bankS_550_765_169 4442
  | 200 => bankS_900_1251_277 6744
  | 201 => bankS_1500_2086_462 10676
  | 202 => bankS_2400_3338_739 16769
  | 203 => bankS_4200_5842_1293 29673
  | 204 => bankS_7500_10432_2310 53172
  | 205 => bankS_12520_17387_3850 89079
  | 206 => bankS_21034_29211_6468 150289
  | 207 => bankS_34055_47294_10472 246448
  | 208 => bankS_550_765_169 9770
  | 209 => bankS_900_1251_277 13373
  | 210 => bankS_1500_2086_462 19773
  | 211 => bankS_2400_3338_739 30359
  | 212 => bankS_4200_5842_1293 54504
  | 213 => bankS_7512_10432_2310 98198
  | 214 => bankS_12500_17387_3850 165925
  | 215 => bankS_21000_29211_6468 281626
  | 216 => bankS_34000_47294_10472 469820
  | 217 => bankS_550_765_169 6295
  | 218 => bankS_900_1251_277 9059
  | 219 => bankS_1500_2086_462 13874
  | 220 => bankS_2400_3338_739 21560
  | 221 => bankS_4200_5842_1293 38421
  | 222 => bankS_7512_10432_2310 69023
  | 223 => bankS_12520_17387_3850 116022
  | 224 => bankS_21034_29211_6468 196276
  | 225 => bankS_34055_47294_10472 324512
  | 226 => bankS_550_765_169 4937
  | 227 => bankS_900_1251_277 7397
  | 228 => bankS_1500_2086_462 11611
  | 229 => bankS_2400_3338_739 18187
  | 230 => bankS_4200_5842_1293 32243
  | 231 => bankS_7512_10432_2310 57816
  | 232 => bankS_12520_17387_3850 96945
  | 233 => bankS_21034_29211_6468 163675
  | 234 => bankS_34055_47294_10472 268972
  | 235 => bankS_4200_5842_1293 55923
  | 236 => bankS_7512_10432_2310 100327
  | 237 => bankS_12520_17387_3850 168288
  | 238 => bankS_21000_29211_6468 284520
  | _ => bankS_34000_47294_10472 467936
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
  | 8 => 47
  | 9 => 77
  | 10 => 258
  | 11 => 450
  | 12 => 0
  | 13 => 13
  | 14 => 39
  | 15 => 107
  | 16 => 131
  | 17 => 225
  | 18 => 245
  | 19 => 282
  | 20 => 377
  | 21 => 150
  | 22 => 166
  | 23 => 194
  | 24 => 0
  | 25 => 14
  | 26 => 60
  | 27 => 162
  | 28 => 297
  | 29 => 268
  | 30 => 225
  | 31 => 0
  | 32 => 24
  | 33 => 101
  | 34 => 569
  | 35 => 573
  | 36 => 614
  | 37 => 398
  | 38 => 462
  | 39 => 172
  | 40 => 199
  | 41 => 997
  | 42 => 1472
  | 43 => 1757
  | 44 => 2090
  | 45 => 1757
  | 46 => 2090
  | 47 => 0
  | 48 => 4
  | 49 => 10
  | 50 => 20
  | 51 => 45
  | 52 => 90
  | 53 => 160
  | 54 => 280
  | 55 => 480
  | 56 => 0
  | 57 => 4
  | 58 => 10
  | 59 => 20
  | 60 => 45
  | 61 => 90
  | 62 => 160
  | 63 => 280
  | 64 => 480
  | 65 => 0
  | 66 => 4
  | 67 => 10
  | 68 => 20
  | 69 => 45
  | 70 => 90
  | 71 => 160
  | 72 => 280
  | 73 => 480
  | 74 => 800
  | 75 => 0
  | 76 => 4
  | 77 => 10
  | 78 => 20
  | 79 => 45
  | 80 => 90
  | 81 => 160
  | 82 => 280
  | 83 => 480
  | 84 => 800
  | 85 => 0
  | 86 => 4
  | 87 => 10
  | 88 => 20
  | 89 => 45
  | 90 => 90
  | 91 => 160
  | 92 => 0
  | 93 => 4
  | 94 => 10
  | 95 => 20
  | 96 => 45
  | 97 => 90
  | 98 => 160
  | 99 => 280
  | 100 => 0
  | 101 => 4
  | 102 => 10
  | 103 => 20
  | 104 => 45
  | 105 => 90
  | 106 => 160
  | 107 => 280
  | 108 => 480
  | 109 => 0
  | 110 => 4
  | 111 => 10
  | 112 => 20
  | 113 => 45
  | 114 => 90
  | 115 => 160
  | 116 => 280
  | 117 => 480
  | 118 => 0
  | 119 => 4
  | 120 => 10
  | 121 => 20
  | 122 => 45
  | 123 => 90
  | 124 => 160
  | 125 => 280
  | 126 => 480
  | 127 => 0
  | 128 => 4
  | 129 => 10
  | 130 => 20
  | 131 => 45
  | 132 => 90
  | 133 => 160
  | 134 => 280
  | 135 => 480
  | 136 => 0
  | 137 => 4
  | 138 => 10
  | 139 => 20
  | 140 => 45
  | 141 => 90
  | 142 => 160
  | 143 => 280
  | 144 => 480
  | 145 => 0
  | 146 => 4
  | 147 => 10
  | 148 => 20
  | 149 => 45
  | 150 => 90
  | 151 => 160
  | 152 => 280
  | 153 => 480
  | 154 => 0
  | 155 => 4
  | 156 => 10
  | 157 => 20
  | 158 => 45
  | 159 => 90
  | 160 => 160
  | 161 => 280
  | 162 => 480
  | 163 => 0
  | 164 => 4
  | 165 => 10
  | 166 => 20
  | 167 => 45
  | 168 => 90
  | 169 => 160
  | 170 => 280
  | 171 => 480
  | 172 => 0
  | 173 => 4
  | 174 => 10
  | 175 => 20
  | 176 => 45
  | 177 => 90
  | 178 => 160
  | 179 => 280
  | 180 => 480
  | 181 => 0
  | 182 => 4
  | 183 => 10
  | 184 => 20
  | 185 => 45
  | 186 => 90
  | 187 => 160
  | 188 => 280
  | 189 => 480
  | 190 => 0
  | 191 => 4
  | 192 => 10
  | 193 => 20
  | 194 => 45
  | 195 => 90
  | 196 => 160
  | 197 => 280
  | 198 => 480
  | 199 => 0
  | 200 => 4
  | 201 => 10
  | 202 => 20
  | 203 => 45
  | 204 => 90
  | 205 => 160
  | 206 => 280
  | 207 => 480
  | 208 => 0
  | 209 => 4
  | 210 => 10
  | 211 => 20
  | 212 => 45
  | 213 => 90
  | 214 => 160
  | 215 => 280
  | 216 => 480
  | 217 => 0
  | 218 => 4
  | 219 => 10
  | 220 => 20
  | 221 => 45
  | 222 => 90
  | 223 => 160
  | 224 => 280
  | 225 => 480
  | 226 => 0
  | 227 => 4
  | 228 => 10
  | 229 => 20
  | 230 => 45
  | 231 => 90
  | 232 => 160
  | 233 => 280
  | 234 => 480
  | 235 => 45
  | 236 => 90
  | 237 => 160
  | 238 => 280
  | _ => 480
theorem av_solo_0 : AvS (bankS_2548_3544_777 71798) 0 3 385754 24 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2548_3544_777_ok 71798)
theorem av_solo_1 : AvS (bankS_4385_6099_1337 121112) 7 3 385754 24 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4385_6099_1337_ok 121112)
theorem av_solo_2 : AvS (bankS_8770_12197_2675 247394) 25 3 385754 24 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_8770_12197_2675_ok 247394)
theorem av_solo_3 : AvS (bankS_11981_16663_3655 417097) 45 3 385754 24 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_11981_16663_3655_ok 417097)
theorem av_solo_4 : AvS (bankS_18590_25856_5671 641891) 75 3 385754 24 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_18590_25856_5671_ok 641891)
theorem av_solo_5 : AvS (bankS_2196_3055_670 48833) 0 3 385754 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2196_3055_670_ok 48833)
theorem av_solo_6 : AvS (bankS_3438_4780_1048 84728) 7 3 385754 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_3438_4780_1048_ok 84728)
theorem av_solo_7 : AvS (bankS_6589_9164_2010 143516) 20 3 385754 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_6589_9164_2010_ok 143516)
theorem av_solo_8 : AvS (bankS_11981_16663_3655 274968) 47 3 385754 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_11981_16663_3655_ok 274968)
theorem av_solo_9 : AvS (bankS_18590_25856_5671 417393) 77 3 385754 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_18590_25856_5671_ok 417393)
theorem av_solo_10 : AvS (bankS_23636_32867_7209 325425) 258 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_23636_32867_7209_ok 325425)
theorem av_solo_11 : AvS (bankS_28600_39768_8723 381411) 450 3 385754 40 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_28600_39768_8723_ok 381411)
theorem av_solo_12 : AvS (bankS_1200_1669_366 32563) 0 4 514339 16 := mkAv _ _ _ _ _ [2408, 2414, 2434, 2486] (bankS_1200_1669_366_ok 32563)
theorem av_solo_13 : AvS (bankS_2066_2873_630 75325) 13 4 514339 16 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_2066_2873_630_ok 75325)
theorem av_solo_14 : AvS (bankS_4544_6320_1386 156281) 39 4 514339 16 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4544_6320_1386_ok 156281)
theorem av_solo_15 : AvS (bankS_10330_14365_3151 380859) 107 4 514339 16 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_10330_14365_3151_ok 380859)
theorem av_solo_16 : AvS (bankS_14874_20685_4537 441650) 131 4 514339 16 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_14874_20685_4537_ok 441650)
theorem av_solo_17 : AvS (bankS_21486_29879_6554 750638) 225 4 514339 16 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21486_29879_6554_ok 750638)
theorem av_solo_18 : AvS (bankS_21486_29879_6554 653452) 245 4 514339 20 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21486_29879_6554_ok 653452)
theorem av_solo_19 : AvS (bankS_21487_29879_6554 506276) 282 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21487_29879_6554_ok 506276)
theorem av_solo_20 : AvS (bankS_23639_32867_7209 355985) 377 4 514339 34 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_23639_32867_7209_ok 355985)
theorem av_solo_21 : AvS (bankS_8232_11446_2562 124390) 150 4 514339 37 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_8232_11446_2562_ok 124390)
theorem av_solo_22 : AvS (bankS_9056_12591_2818 122071) 166 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_9056_12591_2818_ok 122071)
theorem av_solo_23 : AvS (bankS_9056_12591_2818 102820) 194 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_9056_12591_2818_ok 102820)
theorem av_solo_24 : AvS (bankS_1200_1669_366 20013) 0 5 642924 13 := mkAv _ _ _ _ _ [2410, 2423, 2465, 2486] (bankS_1200_1669_366_ok 20013)
theorem av_solo_25 : AvS (bankS_2066_2873_630 39785) 14 5 642924 13 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_2066_2873_630_ok 39785)
theorem av_solo_26 : AvS (bankS_4132_5745_1260 107924) 60 5 642924 13 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4132_5745_1260_ok 107924)
theorem av_solo_27 : AvS (bankS_9092_12641_2773 275625) 162 5 642924 13 := mkAv _ _ _ _ _ [2408, 2414, 2432, 2486] (bankS_9092_12641_2773_ok 275625)
theorem av_solo_28 : AvS (bankS_14878_20685_4537 520774) 297 5 642924 13 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_14878_20685_4537_ok 520774)
theorem av_solo_29 : AvS (bankS_21487_29879_6554 439561) 268 5 642924 13 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21487_29879_6554_ok 439561)
theorem av_solo_30 : AvS (bankS_26000_36153_7930 502735) 225 5 642924 9 := mkAv _ _ _ _ _ [2409, 2418, 2445, 2486] (bankS_26000_36153_7930_ok 502735)
theorem av_solo_31 : AvS (bankS_1200_1669_366 16099) 0 6 771509 9 := mkAv _ _ _ _ _ [2409, 2419, 2451, 2486] (bankS_1200_1669_366_ok 16099)
theorem av_solo_32 : AvS (bankS_2066_2873_630 36222) 24 6 771509 9 := mkAv _ _ _ _ _ [2409, 2418, 2446, 2486] (bankS_2066_2873_630_ok 36222)
theorem av_solo_33 : AvS (bankS_4133_5745_1260 119379) 101 6 771509 9 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4133_5745_1260_ok 119379)
theorem av_solo_34 : AvS (bankS_21443_29807_6538 624847) 569 6 771509 9 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21443_29807_6538_ok 624847)
theorem av_solo_35 : AvS (bankS_21787_30285_6643 625310) 573 6 771509 9 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21787_30285_6643_ok 625310)
theorem av_solo_36 : AvS (bankS_21496_29879_6554 720412) 614 6 771509 9 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21496_29879_6554_ok 720412)
theorem av_solo_37 : AvS (bankS_23639_32867_7209 254483) 398 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_23639_32867_7209_ok 254483)
theorem av_solo_38 : AvS (bankS_23641_32867_7209 279918) 462 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_23641_32867_7209_ok 279918)
theorem av_solo_39 : AvS (bankS_8246_11446_2562 190163) 172 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_8246_11446_2562_ok 190163)
theorem av_solo_40 : AvS (bankS_8246_11446_2562 148179) 199 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_8246_11446_2562_ok 148179)
theorem av_solo_41 : AvS (bankS_95000_131860_29260 2425577) 997 4 514339 20 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_95000_131860_29260_ok 2425577)
theorem av_solo_42 : AvS (bankS_95000_131860_29260 1696143) 1472 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_95000_131860_29260_ok 1696143)
theorem av_solo_43 : AvS (bankS_95000_131860_29260 1196895) 1757 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_95000_131860_29260_ok 1196895)
theorem av_solo_44 : AvS (bankS_95000_131860_29260 1063905) 2090 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_95000_131860_29260_ok 1063905)
theorem av_solo_45 : AvS (bankS_95000_131860_29260 2352050) 1757 5 642924 17 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_95000_131860_29260_ok 2352050)
theorem av_solo_46 : AvS (bankS_95000_131860_29260 2225526) 2090 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_95000_131860_29260_ok 2225526)
theorem av_solo_47 : AvS (bankS_1400_1947_431 14066) 0 2 291339 36 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_1400_1947_431_ok 14066)
theorem av_solo_48 : AvS (bankS_1600_2225_492 21362) 4 2 291339 36 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_1600_2225_492_ok 21362)
theorem av_solo_49 : AvS (bankS_2800_3894_862 27913) 10 2 291339 36 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2800_3894_862_ok 27913)
theorem av_solo_50 : AvS (bankS_4400_6120_1355 42700) 20 2 291339 36 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4400_6120_1355_ok 42700)
theorem av_solo_51 : AvS (bankS_7200_10015_2217 74789) 45 2 291339 36 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7200_10015_2217_ok 74789)
theorem av_solo_52 : AvS (bankS_12500_17387_3850 134818) 90 2 291339 36 := mkAv _ _ _ _ _ [2407, 2410, 2418, 2442, 2486] (bankS_12500_17387_3850_ok 134818)
theorem av_solo_53 : AvS (bankS_21000_29211_6468 229191) 160 2 291339 36 := mkAv _ _ _ _ _ [2407, 2409, 2415, 2433, 2486] (bankS_21000_29211_6468_ok 229191)
theorem av_solo_54 : AvS (bankS_34000_47294_10472 397433) 280 2 291339 36 := mkAv _ _ _ _ _ [2407, 2409, 2415, 2433, 2486] (bankS_34000_47294_10472_ok 397433)
theorem av_solo_55 : AvS (bankS_64000_89024_19712 665298) 480 2 291339 36 := mkAv _ _ _ _ _ [2407, 2409, 2415, 2433, 2486] (bankS_64000_89024_19712_ok 665298)
theorem av_solo_56 : AvS (bankS_750_1043_231 7457) 0 2 289557 42 := mkAv _ _ _ _ _ [2407, 2411, 2424, 2468, 2486] (bankS_750_1043_231_ok 7457)
theorem av_solo_57 : AvS (bankS_1200_1669_369 10800) 4 2 289557 42 := mkAv _ _ _ _ _ [2407, 2411, 2423, 2462, 2486] (bankS_1200_1669_369_ok 10800)
theorem av_solo_58 : AvS (bankS_1500_2086_462 14734) 10 2 289557 42 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_1500_2086_462_ok 14734)
theorem av_solo_59 : AvS (bankS_2400_3338_739 22340) 20 2 289557 42 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2400_3338_739_ok 22340)
theorem av_solo_60 : AvS (bankS_4200_5842_1293 40397) 45 2 289557 42 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4200_5842_1293_ok 40397)
theorem av_solo_61 : AvS (bankS_7500_10432_2310 73169) 90 2 289557 42 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7500_10432_2310_ok 73169)
theorem av_solo_62 : AvS (bankS_12500_17387_3850 124263) 160 2 289557 42 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12500_17387_3850_ok 124263)
theorem av_solo_63 : AvS (bankS_21000_29211_6468 212150) 280 2 289557 42 := mkAv _ _ _ _ _ [2407, 2409, 2415, 2433, 2486] (bankS_21000_29211_6468_ok 212150)
theorem av_solo_64 : AvS (bankS_34000_47294_10472 362986) 480 2 289557 42 := mkAv _ _ _ _ _ [2407, 2409, 2415, 2433, 2486] (bankS_34000_47294_10472_ok 362986)
theorem av_solo_65 : AvS (bankS_550_765_169 5225) 0 2 257169 49 := mkAv _ _ _ _ _ [2408, 2416, 2444, 2486] (bankS_550_765_169_ok 5225)
theorem av_solo_66 : AvS (bankS_900_1251_277 7537) 4 2 257169 49 := mkAv _ _ _ _ _ [2408, 2415, 2438, 2486] (bankS_900_1251_277_ok 7537)
theorem av_solo_67 : AvS (bankS_1500_2086_462 11670) 10 2 257169 49 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_1500_2086_462_ok 11670)
theorem av_solo_68 : AvS (bankS_2400_3338_739 18215) 20 2 257169 49 := mkAv _ _ _ _ _ [2407, 2411, 2423, 2460, 2486] (bankS_2400_3338_739_ok 18215)
theorem av_solo_69 : AvS (bankS_4200_5842_1293 32366) 45 2 257169 49 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 32366)
theorem av_solo_70 : AvS (bankS_7512_10432_2310 58084) 90 2 257169 49 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2450, 2486] (bankS_7512_10432_2310_ok 58084)
theorem av_solo_71 : AvS (bankS_12520_17387_3850 97507) 160 2 257169 49 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 97507)
theorem av_solo_72 : AvS (bankS_21034_29211_6468 164785) 280 2 257169 49 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 164785)
theorem av_solo_73 : AvS (bankS_34055_47294_10472 271641) 480 2 257169 49 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 271641)
theorem av_solo_74 : AvS (bankS_56090_77896_17248 448084) 800 2 257169 49 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_56090_77896_17248_ok 448084)
theorem av_solo_75 : AvS (bankS_550_765_169 4445) 0 2 257169 55 := mkAv _ _ _ _ _ [2411, 2428, 2486] (bankS_550_765_169_ok 4445)
theorem av_solo_76 : AvS (bankS_900_1251_277 6715) 4 2 257169 55 := mkAv _ _ _ _ _ [2410, 2423, 2466, 2486] (bankS_900_1251_277_ok 6715)
theorem av_solo_77 : AvS (bankS_1500_2086_462 10607) 10 2 257169 55 := mkAv _ _ _ _ _ [2409, 2418, 2447, 2486] (bankS_1500_2086_462_ok 10607)
theorem av_solo_78 : AvS (bankS_2400_3338_739 16651) 20 2 257169 55 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_2400_3338_739_ok 16651)
theorem av_solo_79 : AvS (bankS_4200_5842_1293 29476) 45 2 257169 55 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2450, 2486] (bankS_4200_5842_1293_ok 29476)
theorem av_solo_80 : AvS (bankS_7500_10432_2310 52825) 90 2 257169 55 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7500_10432_2310_ok 52825)
theorem av_solo_81 : AvS (bankS_12520_17387_3850 88515) 160 2 257169 55 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 88515)
theorem av_solo_82 : AvS (bankS_21034_29211_6468 149359) 280 2 257169 55 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 149359)
theorem av_solo_83 : AvS (bankS_34055_47294_10472 245046) 480 2 257169 55 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 245046)
theorem av_solo_84 : AvS (bankS_56090_77896_17248 404044) 800 2 257169 55 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_56090_77896_17248_ok 404044)
theorem av_solo_85 : AvS (bankS_2000_2782_616 31596) 0 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2000_2782_616_ok 31596)
theorem av_solo_86 : AvS (bankS_2200_3060_677 51561) 4 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2200_3060_677_ok 51561)
theorem av_solo_87 : AvS (bankS_3600_5007_1108 62672) 10 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_3600_5007_1108_ok 62672)
theorem av_solo_88 : AvS (bankS_5609_7789_1724 92839) 20 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_5609_7789_1724_ok 92839)
theorem av_solo_89 : AvS (bankS_9200_12797_2833 178150) 45 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_9200_12797_2833_ok 178150)
theorem av_solo_90 : AvS (bankS_16000_22256_4928 341098) 90 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_16000_22256_4928_ok 341098)
theorem av_solo_91 : AvS (bankS_27000_37557_8316 586702) 160 3 385754 28 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_27000_37557_8316_ok 586702)
theorem av_solo_92 : AvS (bankS_1400_1947_431 36345) 0 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2448, 2486] (bankS_1400_1947_431_ok 36345)
theorem av_solo_93 : AvS (bankS_2200_3060_677 37347) 4 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2200_3060_677_ok 37347)
theorem av_solo_94 : AvS (bankS_2800_3894_862 64082) 10 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2800_3894_862_ok 64082)
theorem av_solo_95 : AvS (bankS_4407_6120_1355 83612) 20 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4407_6120_1355_ok 83612)
theorem av_solo_96 : AvS (bankS_9215_12797_2833 140705) 45 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_9215_12797_2833_ok 140705)
theorem av_solo_97 : AvS (bankS_16000_22256_4928 259462) 90 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_16000_22256_4928_ok 259462)
theorem av_solo_98 : AvS (bankS_27000_37557_8316 442165) 160 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_27000_37557_8316_ok 442165)
theorem av_solo_99 : AvS (bankS_42000_58422_12936 822291) 280 3 385754 29 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_42000_58422_12936_ok 822291)
theorem av_solo_100 : AvS (bankS_1400_1947_431 18739) 0 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2448, 2486] (bankS_1400_1947_431_ok 18739)
theorem av_solo_101 : AvS (bankS_2200_3060_677 26612) 4 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2200_3060_677_ok 26612)
theorem av_solo_102 : AvS (bankS_2800_3894_862 36944) 10 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2800_3894_862_ok 36944)
theorem av_solo_103 : AvS (bankS_4400_6120_1355 55453) 20 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4400_6120_1355_ok 55453)
theorem av_solo_104 : AvS (bankS_7211_10015_2217 101729) 45 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7211_10015_2217_ok 101729)
theorem av_solo_105 : AvS (bankS_12500_17387_3850 190348) 90 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12500_17387_3850_ok 190348)
theorem av_solo_106 : AvS (bankS_21000_29211_6468 327268) 160 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21000_29211_6468_ok 327268)
theorem av_solo_107 : AvS (bankS_34000_47294_10472 615702) 280 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34000_47294_10472_ok 615702)
theorem av_solo_108 : AvS (bankS_64000_89024_19712 909070) 480 3 385754 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_64000_89024_19712_ok 909070)
theorem av_solo_109 : AvS (bankS_1000_1391_308 16551) 0 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2452, 2486] (bankS_1000_1391_308_ok 16551)
theorem av_solo_110 : AvS (bankS_1600_2225_492 19749) 4 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2448, 2486] (bankS_1600_2225_492_ok 19749)
theorem av_solo_111 : AvS (bankS_2000_2782_616 31141) 10 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2000_2782_616_ok 31141)
theorem av_solo_112 : AvS (bankS_3200_4451_985 42610) 20 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_3200_4451_985_ok 42610)
theorem av_solo_113 : AvS (bankS_5609_7789_1724 80758) 45 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_5609_7789_1724_ok 80758)
theorem av_solo_114 : AvS (bankS_12520_17387_3850 140052) 90 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 140052)
theorem av_solo_115 : AvS (bankS_21034_29211_6468 237173) 160 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 237173)
theorem av_solo_116 : AvS (bankS_34000_47294_10472 402518) 280 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34000_47294_10472_ok 402518)
theorem av_solo_117 : AvS (bankS_56000_77896_17248 679552) 480 3 385754 33 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_56000_77896_17248_ok 679552)
theorem av_solo_118 : AvS (bankS_1000_1391_308 11226) 0 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2453, 2486] (bankS_1000_1391_308_ok 11226)
theorem av_solo_119 : AvS (bankS_1200_1669_369 17426) 4 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2448, 2486] (bankS_1200_1669_369_ok 17426)
theorem av_solo_120 : AvS (bankS_2000_2782_616 22175) 10 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2000_2782_616_ok 22175)
theorem av_solo_121 : AvS (bankS_3200_4451_985 33628) 20 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_3200_4451_985_ok 33628)
theorem av_solo_122 : AvS (bankS_5609_7789_1724 60716) 45 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_5609_7789_1724_ok 60716)
theorem av_solo_123 : AvS (bankS_9615_13353_2956 109634) 90 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_9615_13353_2956_ok 109634)
theorem av_solo_124 : AvS (bankS_16026_22256_4928 186430) 160 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_16026_22256_4928_ok 186430)
theorem av_solo_125 : AvS (bankS_27043_37557_8316 318440) 280 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_27043_37557_8316_ok 318440)
theorem av_solo_126 : AvS (bankS_44000_61204_13552 549299) 480 3 385754 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_44000_61204_13552_ok 549299)
theorem av_solo_127 : AvS (bankS_750_1043_231 7870) 0 3 385754 39 := mkAv _ _ _ _ _ [2407, 2411, 2424, 2468, 2486] (bankS_750_1043_231_ok 7870)
theorem av_solo_128 : AvS (bankS_1200_1669_369 11343) 4 3 385754 39 := mkAv _ _ _ _ _ [2407, 2411, 2424, 2465, 2486] (bankS_1200_1669_369_ok 11343)
theorem av_solo_129 : AvS (bankS_1500_2086_462 15541) 10 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_1500_2086_462_ok 15541)
theorem av_solo_130 : AvS (bankS_2400_3338_739 23510) 20 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2400_3338_739_ok 23510)
theorem av_solo_131 : AvS (bankS_4200_5842_1293 42592) 45 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4200_5842_1293_ok 42592)
theorem av_solo_132 : AvS (bankS_7512_10432_2310 77025) 90 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_7512_10432_2310_ok 77025)
theorem av_solo_133 : AvS (bankS_12520_17387_3850 130721) 160 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 130721)
theorem av_solo_134 : AvS (bankS_21034_29211_6468 223049) 280 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 223049)
theorem av_solo_135 : AvS (bankS_34055_47294_10472 380555) 480 3 385754 39 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 380555)
theorem av_solo_136 : AvS (bankS_550_765_169 6498) 0 3 385754 43 := mkAv _ _ _ _ _ [2407, 2411, 2425, 2474, 2486] (bankS_550_765_169_ok 6498)
theorem av_solo_137 : AvS (bankS_900_1251_277 8561) 4 3 385754 43 := mkAv _ _ _ _ _ [2408, 2414, 2434, 2486] (bankS_900_1251_277_ok 8561)
theorem av_solo_138 : AvS (bankS_1500_2086_462 12918) 10 3 385754 43 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_1500_2086_462_ok 12918)
theorem av_solo_139 : AvS (bankS_2400_3338_739 20031) 20 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_2400_3338_739_ok 20031)
theorem av_solo_140 : AvS (bankS_4200_5842_1293 35746) 45 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 35746)
theorem av_solo_141 : AvS (bankS_7512_10432_2310 64252) 90 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_7512_10432_2310_ok 64252)
theorem av_solo_142 : AvS (bankS_12520_17387_3850 108096) 160 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 108096)
theorem av_solo_143 : AvS (bankS_21034_29211_6468 183013) 280 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 183013)
theorem av_solo_144 : AvS (bankS_34055_47294_10472 303444) 480 3 385754 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 303444)
theorem av_solo_145 : AvS (bankS_550_765_169 5595) 0 3 385754 45 := mkAv _ _ _ _ _ [2408, 2415, 2440, 2486] (bankS_550_765_169_ok 5595)
theorem av_solo_146 : AvS (bankS_900_1251_277 7948) 4 3 385754 45 := mkAv _ _ _ _ _ [2408, 2415, 2438, 2486] (bankS_900_1251_277_ok 7948)
theorem av_solo_147 : AvS (bankS_1500_2086_462 12218) 10 3 385754 45 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_1500_2086_462_ok 12218)
theorem av_solo_148 : AvS (bankS_2400_3338_739 19032) 20 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_2400_3338_739_ok 19032)
theorem av_solo_149 : AvS (bankS_4200_5842_1293 33863) 45 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 33863)
theorem av_solo_150 : AvS (bankS_7512_10432_2310 60801) 90 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2450, 2486] (bankS_7512_10432_2310_ok 60801)
theorem av_solo_151 : AvS (bankS_12520_17387_3850 102136) 160 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 102136)
theorem av_solo_152 : AvS (bankS_21034_29211_6468 172703) 280 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 172703)
theorem av_solo_153 : AvS (bankS_34055_47294_10472 285178) 480 3 385754 45 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 285178)
theorem av_solo_154 : AvS (bankS_550_765_169 4450) 0 3 385754 53 := mkAv _ _ _ _ _ [2411, 2429, 2486] (bankS_550_765_169_ok 4450)
theorem av_solo_155 : AvS (bankS_900_1251_277 6736) 4 3 385754 53 := mkAv _ _ _ _ _ [2410, 2423, 2466, 2486] (bankS_900_1251_277_ok 6736)
theorem av_solo_156 : AvS (bankS_1500_2086_462 10650) 10 3 385754 53 := mkAv _ _ _ _ _ [2409, 2418, 2447, 2486] (bankS_1500_2086_462_ok 10650)
theorem av_solo_157 : AvS (bankS_2400_3338_739 16721) 20 3 385754 53 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_2400_3338_739_ok 16721)
theorem av_solo_158 : AvS (bankS_4200_5842_1293 29596) 45 3 385754 53 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2450, 2486] (bankS_4200_5842_1293_ok 29596)
theorem av_solo_159 : AvS (bankS_7500_10432_2310 53038) 90 3 385754 53 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7500_10432_2310_ok 53038)
theorem av_solo_160 : AvS (bankS_12520_17387_3850 88866) 160 3 385754 53 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 88866)
theorem av_solo_161 : AvS (bankS_21034_29211_6468 149942) 280 3 385754 53 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 149942)
theorem av_solo_162 : AvS (bankS_34055_47294_10472 245953) 480 3 385754 53 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 245953)
theorem av_solo_163 : AvS (bankS_750_1043_231 17302) 0 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2454, 2486] (bankS_750_1043_231_ok 17302)
theorem av_solo_164 : AvS (bankS_1200_1669_369 22071) 4 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2452, 2486] (bankS_1200_1669_369_ok 22071)
theorem av_solo_165 : AvS (bankS_1500_2086_462 33630) 10 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2448, 2486] (bankS_1500_2086_462_ok 33630)
theorem av_solo_166 : AvS (bankS_2400_3338_739 47767) 20 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2400_3338_739_ok 47767)
theorem av_solo_167 : AvS (bankS_4200_5842_1293 89674) 45 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4200_5842_1293_ok 89674)
theorem av_solo_168 : AvS (bankS_7500_10432_2310 165187) 90 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7500_10432_2310_ok 165187)
theorem av_solo_169 : AvS (bankS_12500_17387_3850 286095) 160 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12500_17387_3850_ok 286095)
theorem av_solo_170 : AvS (bankS_21000_29211_6468 496217) 280 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21000_29211_6468_ok 496217)
theorem av_solo_171 : AvS (bankS_34000_47294_10472 888598) 480 4 514339 26 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34000_47294_10472_ok 888598)
theorem av_solo_172 : AvS (bankS_750_1043_231 10698) 0 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2454, 2486] (bankS_750_1043_231_ok 10698)
theorem av_solo_173 : AvS (bankS_900_1251_277 16650) 4 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2453, 2486] (bankS_900_1251_277_ok 16650)
theorem av_solo_174 : AvS (bankS_1500_2086_462 21042) 10 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2448, 2486] (bankS_1500_2086_462_ok 21042)
theorem av_solo_175 : AvS (bankS_2400_3338_739 31254) 20 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2400_3338_739_ok 31254)
theorem av_solo_176 : AvS (bankS_4200_5842_1293 57240) 45 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4200_5842_1293_ok 57240)
theorem av_solo_177 : AvS (bankS_7512_10432_2310 103948) 90 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7512_10432_2310_ok 103948)
theorem av_solo_178 : AvS (bankS_12520_17387_3850 177261) 160 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 177261)
theorem av_solo_179 : AvS (bankS_21000_29211_6468 304879) 280 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21000_29211_6468_ok 304879)
theorem av_solo_180 : AvS (bankS_34000_47294_10472 525345) 480 4 514339 31 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34000_47294_10472_ok 525345)
theorem av_solo_181 : AvS (bankS_550_765_169 7032) 0 4 514339 38 := mkAv _ _ _ _ _ [2407, 2411, 2425, 2474, 2486] (bankS_550_765_169_ok 7032)
theorem av_solo_182 : AvS (bankS_900_1251_277 9377) 4 4 514339 38 := mkAv _ _ _ _ _ [2408, 2414, 2434, 2486] (bankS_900_1251_277_ok 9377)
theorem av_solo_183 : AvS (bankS_1500_2086_462 14017) 10 4 514339 38 := mkAv _ _ _ _ _ [2407, 2411, 2423, 2461, 2486] (bankS_1500_2086_462_ok 14017)
theorem av_solo_184 : AvS (bankS_2400_3338_739 21662) 20 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_2400_3338_739_ok 21662)
theorem av_solo_185 : AvS (bankS_4200_5842_1293 38740) 45 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 38740)
theorem av_solo_186 : AvS (bankS_7512_10432_2310 69690) 90 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_7512_10432_2310_ok 69690)
theorem av_solo_187 : AvS (bankS_12520_17387_3850 117363) 160 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 117363)
theorem av_solo_188 : AvS (bankS_21034_29211_6468 198863) 280 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 198863)
theorem av_solo_189 : AvS (bankS_34055_47294_10472 330522) 480 4 514339 38 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 330522)
theorem av_solo_190 : AvS (bankS_550_765_169 5197) 0 4 514339 44 := mkAv _ _ _ _ _ [2409, 2420, 2459, 2486] (bankS_550_765_169_ok 5197)
theorem av_solo_191 : AvS (bankS_900_1251_277 7645) 4 4 514339 44 := mkAv _ _ _ _ _ [2409, 2419, 2452, 2486] (bankS_900_1251_277_ok 7645)
theorem av_solo_192 : AvS (bankS_1500_2086_462 11898) 10 4 514339 44 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_1500_2086_462_ok 11898)
theorem av_solo_193 : AvS (bankS_2400_3338_739 18592) 20 4 514339 44 := mkAv _ _ _ _ _ [2408, 2414, 2432, 2486] (bankS_2400_3338_739_ok 18592)
theorem av_solo_194 : AvS (bankS_4200_5842_1293 33012) 45 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 33012)
theorem av_solo_195 : AvS (bankS_7512_10432_2310 59230) 90 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2450, 2486] (bankS_7512_10432_2310_ok 59230)
theorem av_solo_196 : AvS (bankS_12520_17387_3850 99393) 160 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 99393)
theorem av_solo_197 : AvS (bankS_21034_29211_6468 167917) 280 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 167917)
theorem av_solo_198 : AvS (bankS_34055_47294_10472 276502) 480 4 514339 44 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 276502)
theorem av_solo_199 : AvS (bankS_550_765_169 4442) 0 4 514339 51 := mkAv _ _ _ _ _ [2411, 2429, 2486] (bankS_550_765_169_ok 4442)
theorem av_solo_200 : AvS (bankS_900_1251_277 6744) 4 4 514339 51 := mkAv _ _ _ _ _ [2410, 2423, 2466, 2486] (bankS_900_1251_277_ok 6744)
theorem av_solo_201 : AvS (bankS_1500_2086_462 10676) 10 4 514339 51 := mkAv _ _ _ _ _ [2409, 2418, 2447, 2486] (bankS_1500_2086_462_ok 10676)
theorem av_solo_202 : AvS (bankS_2400_3338_739 16769) 20 4 514339 51 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_2400_3338_739_ok 16769)
theorem av_solo_203 : AvS (bankS_4200_5842_1293 29673) 45 4 514339 51 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2450, 2486] (bankS_4200_5842_1293_ok 29673)
theorem av_solo_204 : AvS (bankS_7500_10432_2310 53172) 90 4 514339 51 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7500_10432_2310_ok 53172)
theorem av_solo_205 : AvS (bankS_12520_17387_3850 89079) 160 4 514339 51 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 89079)
theorem av_solo_206 : AvS (bankS_21034_29211_6468 150289) 280 4 514339 51 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 150289)
theorem av_solo_207 : AvS (bankS_34055_47294_10472 246448) 480 4 514339 51 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 246448)
theorem av_solo_208 : AvS (bankS_550_765_169 9770) 0 5 642924 25 := mkAv _ _ _ _ _ [2407, 2411, 2425, 2474, 2486] (bankS_550_765_169_ok 9770)
theorem av_solo_209 : AvS (bankS_900_1251_277 13373) 4 5 642924 25 := mkAv _ _ _ _ _ [2407, 2411, 2424, 2467, 2486] (bankS_900_1251_277_ok 13373)
theorem av_solo_210 : AvS (bankS_1500_2086_462 19773) 10 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2452, 2486] (bankS_1500_2086_462_ok 19773)
theorem av_solo_211 : AvS (bankS_2400_3338_739 30359) 20 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_2400_3338_739_ok 30359)
theorem av_solo_212 : AvS (bankS_4200_5842_1293 54504) 45 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_4200_5842_1293_ok 54504)
theorem av_solo_213 : AvS (bankS_7512_10432_2310 98198) 90 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7512_10432_2310_ok 98198)
theorem av_solo_214 : AvS (bankS_12500_17387_3850 165925) 160 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12500_17387_3850_ok 165925)
theorem av_solo_215 : AvS (bankS_21000_29211_6468 281626) 280 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21000_29211_6468_ok 281626)
theorem av_solo_216 : AvS (bankS_34000_47294_10472 469820) 480 5 642924 25 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34000_47294_10472_ok 469820)
theorem av_solo_217 : AvS (bankS_550_765_169 6295) 0 5 642924 35 := mkAv _ _ _ _ _ [2408, 2415, 2440, 2486] (bankS_550_765_169_ok 6295)
theorem av_solo_218 : AvS (bankS_900_1251_277 9059) 4 5 642924 35 := mkAv _ _ _ _ _ [2408, 2415, 2438, 2486] (bankS_900_1251_277_ok 9059)
theorem av_solo_219 : AvS (bankS_1500_2086_462 13874) 10 5 642924 35 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_1500_2086_462_ok 13874)
theorem av_solo_220 : AvS (bankS_2400_3338_739 21560) 20 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2420, 2451, 2486] (bankS_2400_3338_739_ok 21560)
theorem av_solo_221 : AvS (bankS_4200_5842_1293 38421) 45 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 38421)
theorem av_solo_222 : AvS (bankS_7512_10432_2310 69023) 90 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_7512_10432_2310_ok 69023)
theorem av_solo_223 : AvS (bankS_12520_17387_3850 116022) 160 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 116022)
theorem av_solo_224 : AvS (bankS_21034_29211_6468 196276) 280 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 196276)
theorem av_solo_225 : AvS (bankS_34055_47294_10472 324512) 480 5 642924 35 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 324512)
theorem av_solo_226 : AvS (bankS_550_765_169 4937) 0 5 642924 43 := mkAv _ _ _ _ _ [2410, 2424, 2474, 2486] (bankS_550_765_169_ok 4937)
theorem av_solo_227 : AvS (bankS_900_1251_277 7397) 4 5 642924 43 := mkAv _ _ _ _ _ [2409, 2419, 2452, 2486] (bankS_900_1251_277_ok 7397)
theorem av_solo_228 : AvS (bankS_1500_2086_462 11611) 10 5 642924 43 := mkAv _ _ _ _ _ [2408, 2415, 2437, 2486] (bankS_1500_2086_462_ok 11611)
theorem av_solo_229 : AvS (bankS_2400_3338_739 18187) 20 5 642924 43 := mkAv _ _ _ _ _ [2408, 2414, 2433, 2486] (bankS_2400_3338_739_ok 18187)
theorem av_solo_230 : AvS (bankS_4200_5842_1293 32243) 45 5 642924 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 32243)
theorem av_solo_231 : AvS (bankS_7512_10432_2310 57816) 90 5 642924 43 := mkAv _ _ _ _ _ [2407, 2411, 2423, 2459, 2486] (bankS_7512_10432_2310_ok 57816)
theorem av_solo_232 : AvS (bankS_12520_17387_3850 96945) 160 5 642924 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 96945)
theorem av_solo_233 : AvS (bankS_21034_29211_6468 163675) 280 5 642924 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21034_29211_6468_ok 163675)
theorem av_solo_234 : AvS (bankS_34055_47294_10472 268972) 480 5 642924 43 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34055_47294_10472_ok 268972)
theorem av_solo_235 : AvS (bankS_4200_5842_1293 55923) 45 7 900094 3 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2447, 2486] (bankS_4200_5842_1293_ok 55923)
theorem av_solo_236 : AvS (bankS_7512_10432_2310 100327) 90 7 900094 3 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_7512_10432_2310_ok 100327)
theorem av_solo_237 : AvS (bankS_12520_17387_3850 168288) 160 7 900094 3 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_12520_17387_3850_ok 168288)
theorem av_solo_238 : AvS (bankS_21000_29211_6468 284520) 280 7 900094 3 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_21000_29211_6468_ok 284520)
theorem av_solo_239 : AvS (bankS_34000_47294_10472 467936) 480 7 900094 3 := mkAv _ _ _ _ _ [2407, 2410, 2419, 2446, 2486] (bankS_34000_47294_10472_ok 467936)

end
end Koala6978.Band78D.RescueSrc
