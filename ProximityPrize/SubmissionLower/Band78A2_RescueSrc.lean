import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A2_HelperForbid
import ProximityPrize.SubmissionLower.Band78A2_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Band78A2.RescueSrc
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
    (hJ : req.shape.J < 131071 - 2387) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2385 req.reserve)
    (hcov : Cover (Triangular req) 2387 2385 ends)
    {h : ℕ} (lo : 2385 ≤ h) (hi : h ≤ 2387)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2385 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2387) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2385 req.reserve)
    (hcov : Cover (Rectangle req sh) 2387 2385 ends)
    {h : ℕ} (lo : 2385 ≤ h) (hi : h ≤ 2387)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2385 h req.reserve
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
  ∀ {h : ℕ}, 2385 ≤ h → h ≤ 2387 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
    a ≤ jetDegree G → wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw → sd ≤ seedDegree G →
    ∃ Q ∈ evaluated Crt word b.shape (Lower6960.HelperSource.cutoffCount b.shape 179623 h r - 1), ¬ G ∣ Q

private theorem mkAv (b : P1_7.Bank) (r a wt sd : ℕ) (ends : List ℕ) (hb : P3_7_1.BankOK b)
    (hJ : b.shape.J < 131071 - 2387 := by decide) (hU : b.shape.U < K1.p := by decide)
    (hres : 2 * r ≤ b.shape.B := by decide)
    (hw : Lower6960.HelperSource.WidthGuard b 179623 2385 r := by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (hcov : Cover (Triangular ⟨b, r, a, 1, wt, sd⟩) 2387 2385 ends := by exact _root_.Opt6972FastCover.triangleCover (by decide +kernel)) :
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
abbrev bankS_3200_4451_985 (u : ℕ) : P1_7.Bank := ⟨⟨3200, 4451, 985, u⟩, 1000080430858240, 10958832141786⟩
theorem bankS_3200_4451_985_ok (u : ℕ) : P3_7_1.BankOK (bankS_3200_4451_985 u) := bank_ok 3200 4451 985 u 1000080430858240 10958832141786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3400_4729_1047 (u : ℕ) : P1_7.Bank := ⟨⟨3400, 4729, 1047, u⟩, 1199836134113280, 13967474750589⟩
theorem bankS_3400_4729_1047_ok (u : ℕ) : P3_7_1.BankOK (bankS_3400_4729_1047 u) := bank_ok 3400 4729 1047 u 1199836134113280 13967474750589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3919_5451_1216 (u : ℕ) : P1_7.Bank := ⟨⟨3919, 5451, 1216, u⟩, 1847682136014848, 24796727564614⟩
theorem bankS_3919_5451_1216_ok (u : ℕ) : P3_7_1.BankOK (bankS_3919_5451_1216 u) := bank_ok 3919 5451 1216 u 1847682136014848 24796727564614 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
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
abbrev bankS_5164_7181_1575 (u : ℕ) : P1_7.Bank := ⟨⟨5164, 7181, 1575, u⟩, 4171264578027520, 73678556455117⟩
theorem bankS_5164_7181_1575_ok (u : ℕ) : P3_7_1.BankOK (bankS_5164_7181_1575 u) := bank_ok 5164 7181 1575 u 4171264578027520 73678556455117 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5200_7233_1601 (u : ℕ) : P1_7.Bank := ⟨⟨5200, 7233, 1601, u⟩, 4289697363001344, 76377958449929⟩
theorem bankS_5200_7233_1601_ok (u : ℕ) : P3_7_1.BankOK (bankS_5200_7233_1601 u) := bank_ok 5200 7233 1601 u 4289697363001344 76377958449929 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6000_8346_1848 (u : ℕ) : P1_7.Bank := ⟨⟨6000, 8346, 1848, u⟩, 6590851428909056, 135412325261649⟩
theorem bankS_6000_8346_1848_ok (u : ℕ) : P3_7_1.BankOK (bankS_6000_8346_1848 u) := bank_ok 6000 8346 1848 u 6590851428909056 135412325261649 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6200_8624_1909 (u : ℕ) : P1_7.Bank := ⟨⟨6200, 8624, 1909, u⟩, 7270231424368640, 154336024213345⟩
theorem bankS_6200_8624_1909_ok (u : ℕ) : P3_7_1.BankOK (bankS_6200_8624_1909 u) := bank_ok 6200 8624 1909 u 7270231424368640 154336024213345 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_7500_10432_2310 (u : ℕ) : P1_7.Bank := ⟨⟨7500, 10432, 2310, u⟩, 12870738034032640, 330479400667760⟩
theorem bankS_7500_10432_2310_ok (u : ℕ) : P3_7_1.BankOK (bankS_7500_10432_2310 u) := bank_ok 7500 10432 2310 u 12870738034032640 330479400667760 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8000_11128_2464 (u : ℕ) : P1_7.Bank := ⟨⟨8000, 11128, 2464, u⟩, 15619696581672960, 427862899293106⟩
theorem bankS_8000_11128_2464_ok (u : ℕ) : P3_7_1.BankOK (bankS_8000_11128_2464 u) := bank_ok 8000 11128 2464 u 15619696581672960 427862899293106 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8263_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8263, 11492, 2521, u⟩, 17087562202480640, 483122636685517⟩
theorem bankS_8263_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankS_8263_11492_2521 u) := bank_ok 8263 11492 2521 u 17087562202480640 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_9056_12591_2818 (u : ℕ) : P1_7.Bank := ⟨⟨9056, 12591, 2818, u⟩, 22832906176299008, 707068686740132⟩
theorem bankS_9056_12591_2818_ok (u : ℕ) : P3_7_1.BankOK (bankS_9056_12591_2818 u) := bank_ok 9056 12591 2818 u 22832906176299008 707068686740132 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10290_14308_3202 (u : ℕ) : P1_7.Bank := ⟨⟨10290, 14308, 3202, u⟩, 33494401317601280, 1178887184264970⟩
theorem bankS_10290_14308_3202_ok (u : ℕ) : P3_7_1.BankOK (bankS_10290_14308_3202 u) := bank_ok 10290 14308 3202 u 33494401317601280 1178887184264970 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10291_14308_3202 (u : ℕ) : P1_7.Bank := ⟨⟨10291, 14308, 3202, u⟩, 33501697852047360, 1178887184264970⟩
theorem bankS_10291_14308_3202_ok (u : ℕ) : P3_7_1.BankOK (bankS_10291_14308_3202 u) := bank_ok 10291 14308 3202 u 33501697852047360 1178887184264970 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10331_14365_3151 (u : ℕ) : P1_7.Bank := ⟨⟨10331, 14365, 3151, u⟩, 33384585576316928, 1179253760430386⟩
theorem bankS_10331_14365_3151_ok (u : ℕ) : P3_7_1.BankOK (bankS_10331_14365_3151 u) := bank_ok 10331 14365 3151 u 33384585576316928 1179253760430386 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10500_14605_3234 (u : ℕ) : P1_7.Bank := ⟨⟨10500, 14605, 3234, u⟩, 35310975093309440, 1269335632849963⟩
theorem bankS_10500_14605_3234_ok (u : ℕ) : P3_7_1.BankOK (bankS_10500_14605_3234 u) := bank_ok 10500 14605 3234 u 35310975093309440 1269335632849963 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_11200_15579_3449 (u : ℕ) : P1_7.Bank := ⟨⟨11200, 15579, 3449, u⟩, 42847584734412800, 1643035671304219⟩
theorem bankS_11200_15579_3449_ok (u : ℕ) : P3_7_1.BankOK (bankS_11200_15579_3449 u) := bank_ok 11200 15579 3449 u 42847584734412800 1643035671304219 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_11983_16663_3655 (u : ℕ) : P1_7.Bank := ⟨⟨11983, 16663, 3655, u⟩, 52095493754322944, 2134793647901587⟩
theorem bankS_11983_16663_3655_ok (u : ℕ) : P3_7_1.BankOK (bankS_11983_16663_3655 u) := bank_ok 11983 16663 3655 u 52095493754322944 2134793647901587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_12500_17387_3850 (u : ℕ) : P1_7.Bank := ⟨⟨12500, 17387, 3850, u⟩, 59571798402662400, 2549337292562565⟩
theorem bankS_12500_17387_3850_ok (u : ℕ) : P3_7_1.BankOK (bankS_12500_17387_3850 u) := bank_ok 12500 17387 3850 u 59571798402662400 2549337292562565 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14000_19474_4312 (u : ℕ) : P1_7.Bank := ⟨⟨14000, 19474, 4312, u⟩, 83690711810048000, 4011596941753893⟩
theorem bankS_14000_19474_4312_ok (u : ℕ) : P3_7_1.BankOK (bankS_14000_19474_4312 u) := bank_ok 14000 19474 4312 u 83690711810048000 4011596941753893 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_14872_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872, 20685, 4537, u⟩, 99594947834150912, 5068815110180087⟩
theorem bankS_14872_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14872_20685_4537 u) := bank_ok 14872 20685 4537 u 99594947834150912 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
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
abbrev bankS_26862_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26862, 37349, 8192, u⟩, 586637836432965632, 53866651880632352⟩
theorem bankS_26862_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26862_37349_8192 u) := bank_ok 26862 37349 8192 u 586637836432965632 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26865_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26865, 37349, 8192, u⟩, 586784536061542400, 53866651880632352⟩
theorem bankS_26865_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26865_37349_8192 u) := bank_ok 26865 37349 8192 u 586784536061542400 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_30000_41730_9240 (u : ℕ) : P1_7.Bank := ⟨⟨30000, 41730, 9240, u⟩, 823339702901800960, 84565054432815446⟩
theorem bankS_30000_41730_9240_ok (u : ℕ) : P3_7_1.BankOK (bankS_30000_41730_9240 u) := bank_ok 30000 41730 9240 u 823339702901800960 84565054432815446 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_34000_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34000, 47294, 10472, u⟩, 1198516534462382080, 139511936222289927⟩
theorem bankS_34000_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34000_47294_10472 u) := bank_ok 34000 47294 10472 u 1198516534462382080 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_131860_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 131860, 29260, u⟩, 26142041060543037440, 8443456498650589470⟩
theorem bankS_95000_131860_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_131860_29260 u) := bank_ok 95000 131860 29260 u 26142041060543037440 8443456498650589470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_132003_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 132003, 29260, u⟩, 26142041060543037440, 8472990770036377210⟩
theorem bankS_95000_132003_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_132003_29260 u) := bank_ok 95000 132003 29260 u 26142041060543037440 8472990770036377210 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS_34007_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34007, 47294, 10472, u⟩, 1199069399002120192, 139511936222289927⟩
theorem bankS_34007_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34007_47294_10472 u) := bank_ok 34007 47294 10472 u 1199069399002120192 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankK3 : P1_7.Bank := bankS_3919_5451_1216 150000
abbrev resK3 : ℕ := 50
private def req_k3_a2 : Request := ⟨bankK3, resK3, 2, 1, 257367, 21⟩
theorem av_k3_a2 : AvS bankK3 resK3 2 257367 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a2 12000 [2387] (by decide) (bankS_3919_5451_1216_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a2 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a2; omega)
private def req_k3_a3 : Request := ⟨bankK3, resK3, 3, 1, 386051, 20⟩
theorem av_k3_a3 : AvS bankK3 resK3 3 386051 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a3 12000 [2387] (by decide) (bankS_3919_5451_1216_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a3 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a3; omega)
private def req_k3_a4 : Request := ⟨bankK3, resK3, 4, 1, 514735, 17⟩
theorem av_k3_a4 : AvS bankK3 resK3 4 514735 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a4 12000 [2387] (by decide) (bankS_3919_5451_1216_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a4 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a4; omega)
theorem av_k3_a5 : AvS bankK3 resK3 5 643419 17 := mkAv bankK3 resK3 5 643419 17 [2387] (bankS_3919_5451_1216_ok 150000)
theorem av_k3_a6 : AvS bankK3 resK3 6 772103 1 := mkAv bankK3 resK3 6 772103 1 [2387] (bankS_3919_5451_1216_ok 150000)
theorem av_k3_a7 : AvS bankK3 resK3 7 900787 1 := mkAv bankK3 resK3 7 900787 1 [2387] (bankS_3919_5451_1216_ok 150000)

abbrev numCls : ℕ := 8
def clsBank (idx : Fin numCls) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_2750_3824_838 86445
  | 1 => bankS_4544_6320_1386 126363
  | 2 => bankS_8263_11492_2521 209727
  | 3 => bankS_14872_20685_4537 350264
  | 4 => bankS_2750_3824_838 58766
  | 5 => bankS_4544_6320_1386 108761
  | 6 => bankS_8263_11492_2521 176832
  | _ => bankS_14872_20685_4537 303456
def clsRes (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 0
  | 1 => 6
  | 2 => 18
  | 3 => 38
  | 4 => 0
  | 5 => 8
  | 6 => 21
  | _ => 44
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
theorem av_cls_0 : AvS (bankS_2750_3824_838 86445) 0 3 386051 27 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2750_3824_838_ok 86445)
theorem av_cls_1 : AvS (bankS_4544_6320_1386 126363) 6 3 386051 27 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4544_6320_1386_ok 126363)
theorem av_cls_2 : AvS (bankS_8263_11492_2521 209727) 18 3 386051 27 := mkAv _ _ _ _ _ [2385, 2387] (bankS_8263_11492_2521_ok 209727)
theorem av_cls_3 : AvS (bankS_14872_20685_4537 350264) 38 3 386051 27 := mkAv _ _ _ _ _ [2385, 2387] (bankS_14872_20685_4537_ok 350264)
theorem av_cls_4 : AvS (bankS_2750_3824_838 58766) 0 3 386051 28 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2750_3824_838_ok 58766)
theorem av_cls_5 : AvS (bankS_4544_6320_1386 108761) 8 3 386051 28 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4544_6320_1386_ok 108761)
theorem av_cls_6 : AvS (bankS_8263_11492_2521 176832) 21 3 386051 28 := mkAv _ _ _ _ _ [2385, 2387] (bankS_8263_11492_2521_ok 176832)
theorem av_cls_7 : AvS (bankS_14872_20685_4537 303456) 44 3 386051 28 := mkAv _ _ _ _ _ [2385, 2387] (bankS_14872_20685_4537_ok 303456)

abbrev numSolo : ℕ := 303
def soloBank (idx : Fin numSolo) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_1200_1669_366 42413
  | 1 => bankS_2582_3591_788 95699
  | 2 => bankS_5164_7181_1575 205290
  | 3 => bankS_11983_16663_3655 494009
  | 4 => bankS_14874_20685_4537 588672
  | 5 => bankS_23635_32867_7209 874431
  | 6 => bankS_26862_37349_8192 427245
  | 7 => bankS_10290_14308_3202 130609
  | 8 => bankS_10291_14308_3202 139826
  | 9 => bankS_10291_14308_3202 114941
  | 10 => bankS_1200_1669_366 22237
  | 11 => bankS_2066_2873_630 45260
  | 12 => bankS_4132_5745_1260 129660
  | 13 => bankS_10331_14365_3151 315696
  | 14 => bankS_16366_22754_4991 600586
  | 15 => bankS_1200_1669_366 17294
  | 16 => bankS_2066_2873_630 39877
  | 17 => bankS_4546_6320_1386 131318
  | 18 => bankS_21443_29807_6538 736563
  | 19 => bankS_21787_30285_6643 737207
  | 20 => bankS_23646_32867_7209 778790
  | 21 => bankS_26862_37349_8192 298355
  | 22 => bankS_26865_37349_8192 319247
  | 23 => bankS_9056_12591_2818 217969
  | 24 => bankS_9056_12591_2818 165714
  | 25 => bankS_95000_132003_29260 3321662
  | 26 => bankS_95000_131860_29260 1133321
  | 27 => bankS_95000_131860_29260 993048
  | 28 => bankS_1700_2364_523 20134
  | 29 => bankS_2400_3338_739 27656
  | 30 => bankS_4000_5564_1232 41144
  | 31 => bankS_6200_8624_1909 62728
  | 32 => bankS_10500_14605_3234 109899
  | 33 => bankS_16500_22951_5082 193743
  | 34 => bankS_1000_1391_308 9439
  | 35 => bankS_1300_1808_400 12840
  | 36 => bankS_2200_3060_677 19630
  | 37 => bankS_2400_3338_739 28588
  | 38 => bankS_6000_8346_1848 53357
  | 39 => bankS_10500_14605_3234 94846
  | 40 => bankS_16500_22951_5082 155263
  | 41 => bankS_750_1043_231 7347
  | 42 => bankS_1300_1808_400 11148
  | 43 => bankS_1500_2086_462 14477
  | 44 => bankS_2400_3338_739 22044
  | 45 => bankS_4200_5842_1293 39695
  | 46 => bankS_7500_10432_2310 71601
  | 47 => bankS_12500_17387_3850 121127
  | 48 => bankS_21000_29211_6468 206101
  | 49 => bankS_34007_47294_10472 348447
  | 50 => bankS_750_1043_231 6378
  | 51 => bankS_900_1251_277 8368
  | 52 => bankS_1500_2086_462 12632
  | 53 => bankS_2400_3338_739 19593
  | 54 => bankS_4200_5842_1293 34918
  | 55 => bankS_7500_10432_2310 62723
  | 56 => bankS_12500_17387_3850 105466
  | 57 => bankS_21000_29211_6468 178486
  | 58 => bankS_34000_47294_10472 295655
  | 59 => bankS_550_765_169 5304
  | 60 => bankS_900_1251_277 7630
  | 61 => bankS_1500_2086_462 11802
  | 62 => bankS_2400_3338_739 18412
  | 63 => bankS_4200_5842_1293 32697
  | 64 => bankS_7500_10432_2310 58659
  | 65 => bankS_12500_17387_3850 98451
  | 66 => bankS_21000_29211_6468 166355
  | 67 => bankS_34000_47294_10472 274160
  | 68 => bankS_550_765_169 4838
  | 69 => bankS_900_1251_277 7174
  | 70 => bankS_1500_2086_462 11230
  | 71 => bankS_2400_3338_739 17577
  | 72 => bankS_4200_5842_1293 31151
  | 73 => bankS_7500_10432_2310 55845
  | 74 => bankS_12500_17387_3850 93633
  | 75 => bankS_21000_29211_6468 158079
  | 76 => bankS_34000_47294_10472 259824
  | 77 => bankS_4200_5842_1293 568326
  | 78 => bankS_4200_5842_1293 162423
  | 79 => bankS_3200_4451_985 61573
  | 80 => bankS_5200_7233_1601 84920
  | 81 => bankS_6200_8624_1909 151066
  | 82 => bankS_11200_15579_3449 287533
  | 83 => bankS_21000_29211_6468 462050
  | 84 => bankS_1700_2364_523 29927
  | 85 => bankS_2400_3338_739 40345
  | 86 => bankS_4000_5564_1232 54962
  | 87 => bankS_6200_8624_1909 82782
  | 88 => bankS_10500_14605_3234 148526
  | 89 => bankS_16500_22951_5082 286777
  | 90 => bankS_30000_41730_9240 460865
  | 91 => bankS_1700_2364_523 23117
  | 92 => bankS_2400_3338_739 32006
  | 93 => bankS_3000_4173_924 47600
  | 94 => bankS_4600_6398_1416 69215
  | 95 => bankS_8000_11128_2464 132998
  | 96 => bankS_14000_19474_4312 282942
  | 97 => bankS_25000_34775_7700 399123
  | 98 => bankS_1700_2364_523 20014
  | 99 => bankS_2400_3338_739 27898
  | 100 => bankS_3000_4173_924 38362
  | 101 => bankS_4600_6398_1416 57392
  | 102 => bankS_8000_11128_2464 104267
  | 103 => bankS_14000_19474_4312 190155
  | 104 => bankS_1300_1808_400 14796
  | 105 => bankS_1800_2503_554 20453
  | 106 => bankS_2200_3060_677 30064
  | 107 => bankS_3400_4729_1047 43490
  | 108 => bankS_6000_8346_1848 81110
  | 109 => bankS_10500_14605_3234 155502
  | 110 => bankS_750_1043_231 9286
  | 111 => bankS_1300_1808_400 12671
  | 112 => bankS_1500_2086_462 17930
  | 113 => bankS_2400_3338_739 26053
  | 114 => bankS_4200_5842_1293 48069
  | 115 => bankS_7500_10432_2310 87669
  | 116 => bankS_12500_17387_3850 151118
  | 117 => bankS_21000_29211_6468 262407
  | 118 => bankS_750_1043_231 7289
  | 119 => bankS_900_1251_277 10186
  | 120 => bankS_1500_2086_462 14389
  | 121 => bankS_2400_3338_739 22043
  | 122 => bankS_4200_5842_1293 39573
  | 123 => bankS_7500_10432_2310 71282
  | 124 => bankS_12500_17387_3850 120334
  | 125 => bankS_21000_29211_6468 204350
  | 126 => bankS_34000_47294_10472 342526
  | 127 => bankS_750_1043_231 6735
  | 128 => bankS_900_1251_277 8939
  | 129 => bankS_1500_2086_462 13330
  | 130 => bankS_2400_3338_739 20610
  | 131 => bankS_4200_5842_1293 36801
  | 132 => bankS_7500_10432_2310 66152
  | 133 => bankS_12500_17387_3850 111339
  | 134 => bankS_21000_29211_6468 188580
  | 135 => bankS_34000_47294_10472 313198
  | 136 => bankS_550_765_169 5413
  | 137 => bankS_900_1251_277 7797
  | 138 => bankS_1500_2086_462 12048
  | 139 => bankS_2400_3338_739 18788
  | 140 => bankS_4200_5842_1293 33374
  | 141 => bankS_7500_10432_2310 59880
  | 142 => bankS_12500_17387_3850 100512
  | 143 => bankS_21000_29211_6468 169855
  | 144 => bankS_34000_47294_10472 280005
  | 145 => bankS_550_765_169 4822
  | 146 => bankS_900_1251_277 7184
  | 147 => bankS_1500_2086_462 11264
  | 148 => bankS_2400_3338_739 17638
  | 149 => bankS_4200_5842_1293 31251
  | 150 => bankS_7500_10432_2310 56018
  | 151 => bankS_12500_17387_3850 93911
  | 152 => bankS_21000_29211_6468 158532
  | 153 => bankS_34000_47294_10472 260472
  | 154 => bankS_1800_2503_554 79335
  | 155 => bankS_2200_3060_677 113959
  | 156 => bankS_3400_4729_1047 168365
  | 157 => bankS_6000_8346_1848 308899
  | 158 => bankS_10500_14605_3234 565861
  | 159 => bankS_21000_29211_6468 936812
  | 160 => bankS_1800_2503_554 61427
  | 161 => bankS_2200_3060_677 88024
  | 162 => bankS_3400_4729_1047 130117
  | 163 => bankS_6000_8346_1848 238597
  | 164 => bankS_10500_14605_3234 436770
  | 165 => bankS_16500_22951_5082 769809
  | 166 => bankS_34000_47294_10472 1236054
  | 167 => bankS_1300_1808_400 65003
  | 168 => bankS_2200_3060_677 82988
  | 169 => bankS_3400_4729_1047 122699
  | 170 => bankS_6000_8346_1848 224947
  | 171 => bankS_10500_14605_3234 411673
  | 172 => bankS_1000_1391_308 33959
  | 173 => bankS_1300_1808_400 49302
  | 174 => bankS_2200_3060_677 63686
  | 175 => bankS_3400_4729_1047 94320
  | 176 => bankS_6000_8346_1848 172644
  | 177 => bankS_10500_14605_3234 315345
  | 178 => bankS_16500_22951_5082 552872
  | 179 => bankS_1000_1391_308 20358
  | 180 => bankS_1300_1808_400 29007
  | 181 => bankS_2200_3060_677 39457
  | 182 => bankS_2400_3338_739 70523
  | 183 => bankS_6000_8346_1848 107045
  | 184 => bankS_10500_14605_3234 193910
  | 185 => bankS_16500_22951_5082 333007
  | 186 => bankS_750_1043_231 14838
  | 187 => bankS_1300_1808_400 18219
  | 188 => bankS_1500_2086_462 28424
  | 189 => bankS_2400_3338_739 39816
  | 190 => bankS_4200_5842_1293 74996
  | 191 => bankS_7500_10432_2310 137783
  | 192 => bankS_12500_17387_3850 239083
  | 193 => bankS_550_765_169 12086
  | 194 => bankS_900_1251_277 11123
  | 195 => bankS_1500_2086_462 15769
  | 196 => bankS_2400_3338_739 24071
  | 197 => bankS_4200_5842_1293 43304
  | 198 => bankS_7500_10432_2310 78061
  | 199 => bankS_12500_17387_3850 131891
  | 200 => bankS_21000_29211_6468 224117
  | 201 => bankS_34000_47294_10472 376193
  | 202 => bankS_550_765_169 5892
  | 203 => bankS_900_1251_277 8357
  | 204 => bankS_1500_2086_462 12804
  | 205 => bankS_2400_3338_739 19914
  | 206 => bankS_4200_5842_1293 35433
  | 207 => bankS_7500_10432_2310 63610
  | 208 => bankS_12500_17387_3850 106858
  | 209 => bankS_21000_29211_6468 180697
  | 210 => bankS_34000_47294_10472 298479
  | 211 => bankS_550_765_169 4790
  | 212 => bankS_900_1251_277 7175
  | 213 => bankS_1500_2086_462 11276
  | 214 => bankS_2400_3338_739 17667
  | 215 => bankS_4200_5842_1293 31291
  | 216 => bankS_7500_10432_2310 56084
  | 217 => bankS_12500_17387_3850 94003
  | 218 => bankS_21000_29211_6468 158662
  | 219 => bankS_34000_47294_10472 260556
  | 220 => bankS_550_765_169 23385
  | 221 => bankS_900_1251_277 29870
  | 222 => bankS_1500_2086_462 42198
  | 223 => bankS_2400_3338_739 63770
  | 224 => bankS_4200_5842_1293 115284
  | 225 => bankS_7500_10432_2310 208280
  | 226 => bankS_12500_17387_3850 352593
  | 227 => bankS_21000_29211_6468 599939
  | 228 => bankS_550_765_169 19809
  | 229 => bankS_900_1251_277 25343
  | 230 => bankS_1500_2086_462 35869
  | 231 => bankS_2400_3338_739 54248
  | 232 => bankS_4200_5842_1293 98045
  | 233 => bankS_7500_10432_2310 177101
  | 234 => bankS_12500_17387_3850 299766
  | 235 => bankS_21000_29211_6468 509995
  | 236 => bankS_550_765_169 11933
  | 237 => bankS_900_1251_277 15591
  | 238 => bankS_1500_2086_462 22469
  | 239 => bankS_2400_3338_739 34214
  | 240 => bankS_4200_5842_1293 61628
  | 241 => bankS_7500_10432_2310 111149
  | 242 => bankS_12500_17387_3850 187820
  | 243 => bankS_21000_29211_6468 319116
  | 244 => bankS_550_765_169 9275
  | 245 => bankS_900_1251_277 12435
  | 246 => bankS_1500_2086_462 18258
  | 247 => bankS_2400_3338_739 27986
  | 248 => bankS_4200_5842_1293 50226
  | 249 => bankS_7500_10432_2310 90455
  | 250 => bankS_12500_17387_3850 152582
  | 251 => bankS_21000_29211_6468 258877
  | 252 => bankS_34000_47294_10472 432015
  | 253 => bankS_550_765_169 7258
  | 254 => bankS_900_1251_277 10100
  | 255 => bankS_1500_2086_462 15192
  | 256 => bankS_2400_3338_739 23473
  | 257 => bankS_4200_5842_1293 41931
  | 258 => bankS_7500_10432_2310 75385
  | 259 => bankS_12500_17387_3850 126876
  | 260 => bankS_550_765_169 5409
  | 261 => bankS_900_1251_277 7962
  | 262 => bankS_1500_2086_462 12378
  | 263 => bankS_2400_3338_739 19326
  | 264 => bankS_4200_5842_1293 34305
  | 265 => bankS_7500_10432_2310 61533
  | 266 => bankS_12500_17387_3850 103246
  | 267 => bankS_21000_29211_6468 174412
  | 268 => bankS_34000_47294_10472 287170
  | 269 => bankS_550_765_169 12028
  | 270 => bankS_900_1251_277 17331
  | 271 => bankS_1500_2086_462 26352
  | 272 => bankS_2400_3338_739 40789
  | 273 => bankS_4200_5842_1293 72769
  | 274 => bankS_7500_10432_2310 130794
  | 275 => bankS_12500_17387_3850 219971
  | 276 => bankS_21000_29211_6468 372278
  | 277 => bankS_34000_47294_10472 616369
  | 278 => bankS_550_765_169 11509
  | 279 => bankS_900_1251_277 16586
  | 280 => bankS_1500_2086_462 25225
  | 281 => bankS_2400_3338_739 39048
  | 282 => bankS_4200_5842_1293 69661
  | 283 => bankS_7500_10432_2310 125204
  | 284 => bankS_12500_17387_3850 210566
  | 285 => bankS_550_765_169 7729
  | 286 => bankS_900_1251_277 11226
  | 287 => bankS_1500_2086_462 17199
  | 288 => bankS_2400_3338_739 26699
  | 289 => bankS_4200_5842_1293 47558
  | 290 => bankS_7500_10432_2310 85419
  | 291 => bankS_12500_17387_3850 143553
  | 292 => bankS_21000_29211_6468 242809
  | 293 => bankS_34000_47294_10472 401284
  | 294 => bankS_550_765_169 9244
  | 295 => bankS_900_1251_277 13802
  | 296 => bankS_1500_2086_462 21506
  | 297 => bankS_2400_3338_739 33570
  | 298 => bankS_4200_5842_1293 59598
  | 299 => bankS_7500_10432_2310 106927
  | 300 => bankS_12500_17387_3850 179410
  | 301 => bankS_21000_29211_6468 303057
  | _ => bankS_34000_47294_10472 498831
def soloRes (idx : Fin numSolo) : ℕ :=
  match idx.val with
  | 0 => 0
  | 1 => 13
  | 2 => 39
  | 3 => 107
  | 4 => 131
  | 5 => 245
  | 6 => 377
  | 7 => 150
  | 8 => 166
  | 9 => 194
  | 10 => 0
  | 11 => 14
  | 12 => 60
  | 13 => 162
  | 14 => 297
  | 15 => 0
  | 16 => 24
  | 17 => 101
  | 18 => 569
  | 19 => 573
  | 20 => 614
  | 21 => 398
  | 22 => 462
  | 23 => 172
  | 24 => 199
  | 25 => 997
  | 26 => 1472
  | 27 => 1757
  | 28 => 0
  | 29 => 4
  | 30 => 10
  | 31 => 20
  | 32 => 45
  | 33 => 90
  | 34 => 0
  | 35 => 4
  | 36 => 10
  | 37 => 20
  | 38 => 45
  | 39 => 90
  | 40 => 160
  | 41 => 0
  | 42 => 4
  | 43 => 10
  | 44 => 20
  | 45 => 45
  | 46 => 90
  | 47 => 160
  | 48 => 280
  | 49 => 480
  | 50 => 0
  | 51 => 4
  | 52 => 10
  | 53 => 20
  | 54 => 45
  | 55 => 90
  | 56 => 160
  | 57 => 280
  | 58 => 480
  | 59 => 0
  | 60 => 4
  | 61 => 10
  | 62 => 20
  | 63 => 45
  | 64 => 90
  | 65 => 160
  | 66 => 280
  | 67 => 480
  | 68 => 0
  | 69 => 4
  | 70 => 10
  | 71 => 20
  | 72 => 45
  | 73 => 90
  | 74 => 160
  | 75 => 280
  | 76 => 480
  | 77 => 4
  | 78 => 4
  | 79 => 4
  | 80 => 10
  | 81 => 20
  | 82 => 45
  | 83 => 90
  | 84 => 0
  | 85 => 4
  | 86 => 10
  | 87 => 20
  | 88 => 45
  | 89 => 90
  | 90 => 160
  | 91 => 0
  | 92 => 4
  | 93 => 10
  | 94 => 20
  | 95 => 45
  | 96 => 90
  | 97 => 160
  | 98 => 0
  | 99 => 4
  | 100 => 10
  | 101 => 20
  | 102 => 45
  | 103 => 90
  | 104 => 0
  | 105 => 4
  | 106 => 10
  | 107 => 20
  | 108 => 45
  | 109 => 90
  | 110 => 0
  | 111 => 4
  | 112 => 10
  | 113 => 20
  | 114 => 45
  | 115 => 90
  | 116 => 160
  | 117 => 280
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
  | 154 => 4
  | 155 => 10
  | 156 => 20
  | 157 => 45
  | 158 => 90
  | 159 => 160
  | 160 => 4
  | 161 => 10
  | 162 => 20
  | 163 => 45
  | 164 => 90
  | 165 => 160
  | 166 => 280
  | 167 => 4
  | 168 => 10
  | 169 => 20
  | 170 => 45
  | 171 => 90
  | 172 => 0
  | 173 => 4
  | 174 => 10
  | 175 => 20
  | 176 => 45
  | 177 => 90
  | 178 => 160
  | 179 => 0
  | 180 => 4
  | 181 => 10
  | 182 => 20
  | 183 => 45
  | 184 => 90
  | 185 => 160
  | 186 => 0
  | 187 => 4
  | 188 => 10
  | 189 => 20
  | 190 => 45
  | 191 => 90
  | 192 => 160
  | 193 => 0
  | 194 => 4
  | 195 => 10
  | 196 => 20
  | 197 => 45
  | 198 => 90
  | 199 => 160
  | 200 => 280
  | 201 => 480
  | 202 => 0
  | 203 => 4
  | 204 => 10
  | 205 => 20
  | 206 => 45
  | 207 => 90
  | 208 => 160
  | 209 => 280
  | 210 => 480
  | 211 => 0
  | 212 => 4
  | 213 => 10
  | 214 => 20
  | 215 => 45
  | 216 => 90
  | 217 => 160
  | 218 => 280
  | 219 => 480
  | 220 => 0
  | 221 => 4
  | 222 => 10
  | 223 => 20
  | 224 => 45
  | 225 => 90
  | 226 => 160
  | 227 => 280
  | 228 => 0
  | 229 => 4
  | 230 => 10
  | 231 => 20
  | 232 => 45
  | 233 => 90
  | 234 => 160
  | 235 => 280
  | 236 => 0
  | 237 => 4
  | 238 => 10
  | 239 => 20
  | 240 => 45
  | 241 => 90
  | 242 => 160
  | 243 => 280
  | 244 => 0
  | 245 => 4
  | 246 => 10
  | 247 => 20
  | 248 => 45
  | 249 => 90
  | 250 => 160
  | 251 => 280
  | 252 => 480
  | 253 => 0
  | 254 => 4
  | 255 => 10
  | 256 => 20
  | 257 => 45
  | 258 => 90
  | 259 => 160
  | 260 => 0
  | 261 => 4
  | 262 => 10
  | 263 => 20
  | 264 => 45
  | 265 => 90
  | 266 => 160
  | 267 => 280
  | 268 => 480
  | 269 => 0
  | 270 => 4
  | 271 => 10
  | 272 => 20
  | 273 => 45
  | 274 => 90
  | 275 => 160
  | 276 => 280
  | 277 => 480
  | 278 => 0
  | 279 => 4
  | 280 => 10
  | 281 => 20
  | 282 => 45
  | 283 => 90
  | 284 => 160
  | 285 => 0
  | 286 => 4
  | 287 => 10
  | 288 => 20
  | 289 => 45
  | 290 => 90
  | 291 => 160
  | 292 => 280
  | 293 => 480
  | 294 => 0
  | 295 => 4
  | 296 => 10
  | 297 => 20
  | 298 => 45
  | 299 => 90
  | 300 => 160
  | 301 => 280
  | _ => 480
theorem av_solo_0 : AvS (bankS_1200_1669_366 42413) 0 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1200_1669_366_ok 42413)
theorem av_solo_1 : AvS (bankS_2582_3591_788 95699) 13 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2582_3591_788_ok 95699)
theorem av_solo_2 : AvS (bankS_5164_7181_1575 205290) 39 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_5164_7181_1575_ok 205290)
theorem av_solo_3 : AvS (bankS_11983_16663_3655 494009) 107 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_11983_16663_3655_ok 494009)
theorem av_solo_4 : AvS (bankS_14874_20685_4537 588672) 131 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_14874_20685_4537_ok 588672)
theorem av_solo_5 : AvS (bankS_23635_32867_7209 874431) 245 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_23635_32867_7209_ok 874431)
theorem av_solo_6 : AvS (bankS_26862_37349_8192 427245) 377 4 514735 34 := mkAv _ _ _ _ _ [2385, 2387] (bankS_26862_37349_8192_ok 427245)
theorem av_solo_7 : AvS (bankS_10290_14308_3202 130609) 150 4 514735 37 := mkAv _ _ _ _ _ [2386, 2387] (bankS_10290_14308_3202_ok 130609)
theorem av_solo_8 : AvS (bankS_10291_14308_3202 139826) 166 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10291_14308_3202_ok 139826)
theorem av_solo_9 : AvS (bankS_10291_14308_3202 114941) 194 4 514735 44 := mkAv _ _ _ _ _ [2386, 2387] (bankS_10291_14308_3202_ok 114941)
theorem av_solo_10 : AvS (bankS_1200_1669_366 22237) 0 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1200_1669_366_ok 22237)
theorem av_solo_11 : AvS (bankS_2066_2873_630 45260) 14 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2066_2873_630_ok 45260)
theorem av_solo_12 : AvS (bankS_4132_5745_1260 129660) 60 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4132_5745_1260_ok 129660)
theorem av_solo_13 : AvS (bankS_10331_14365_3151 315696) 162 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10331_14365_3151_ok 315696)
theorem av_solo_14 : AvS (bankS_16366_22754_4991 600586) 297 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16366_22754_4991_ok 600586)
theorem av_solo_15 : AvS (bankS_1200_1669_366 17294) 0 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1200_1669_366_ok 17294)
theorem av_solo_16 : AvS (bankS_2066_2873_630 39877) 24 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2066_2873_630_ok 39877)
theorem av_solo_17 : AvS (bankS_4546_6320_1386 131318) 101 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4546_6320_1386_ok 131318)
theorem av_solo_18 : AvS (bankS_21443_29807_6538 736563) 569 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21443_29807_6538_ok 736563)
theorem av_solo_19 : AvS (bankS_21787_30285_6643 737207) 573 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21787_30285_6643_ok 737207)
theorem av_solo_20 : AvS (bankS_23646_32867_7209 778790) 614 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_23646_32867_7209_ok 778790)
theorem av_solo_21 : AvS (bankS_26862_37349_8192 298355) 398 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_26862_37349_8192_ok 298355)
theorem av_solo_22 : AvS (bankS_26865_37349_8192 319247) 462 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_26865_37349_8192_ok 319247)
theorem av_solo_23 : AvS (bankS_9056_12591_2818 217969) 172 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_9056_12591_2818_ok 217969)
theorem av_solo_24 : AvS (bankS_9056_12591_2818 165714) 199 5 643419 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_9056_12591_2818_ok 165714)
theorem av_solo_25 : AvS (bankS_95000_132003_29260 3321662) 997 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_95000_132003_29260_ok 3321662)
theorem av_solo_26 : AvS (bankS_95000_131860_29260 1133321) 1472 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_95000_131860_29260_ok 1133321)
theorem av_solo_27 : AvS (bankS_95000_131860_29260 993048) 1757 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_95000_131860_29260_ok 993048)
theorem av_solo_28 : AvS (bankS_1700_2364_523 20134) 0 2 287446 36 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1700_2364_523_ok 20134)
theorem av_solo_29 : AvS (bankS_2400_3338_739 27656) 4 2 287446 36 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 27656)
theorem av_solo_30 : AvS (bankS_4000_5564_1232 41144) 10 2 287446 36 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4000_5564_1232_ok 41144)
theorem av_solo_31 : AvS (bankS_6200_8624_1909 62728) 20 2 287446 36 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6200_8624_1909_ok 62728)
theorem av_solo_32 : AvS (bankS_10500_14605_3234 109899) 45 2 287446 36 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 109899)
theorem av_solo_33 : AvS (bankS_16500_22951_5082 193743) 90 2 287446 36 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16500_22951_5082_ok 193743)
theorem av_solo_34 : AvS (bankS_1000_1391_308 9439) 0 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1000_1391_308_ok 9439)
theorem av_solo_35 : AvS (bankS_1300_1808_400 12840) 4 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 12840)
theorem av_solo_36 : AvS (bankS_2200_3060_677 19630) 10 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 19630)
theorem av_solo_37 : AvS (bankS_2400_3338_739 28588) 20 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 28588)
theorem av_solo_38 : AvS (bankS_6000_8346_1848 53357) 45 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 53357)
theorem av_solo_39 : AvS (bankS_10500_14605_3234 94846) 90 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 94846)
theorem av_solo_40 : AvS (bankS_16500_22951_5082 155263) 160 2 285675 42 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16500_22951_5082_ok 155263)
theorem av_solo_41 : AvS (bankS_750_1043_231 7347) 0 2 285675 45 := mkAv _ _ _ _ _ [2386, 2387] (bankS_750_1043_231_ok 7347)
theorem av_solo_42 : AvS (bankS_1300_1808_400 11148) 4 2 285675 45 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1300_1808_400_ok 11148)
theorem av_solo_43 : AvS (bankS_1500_2086_462 14477) 10 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 14477)
theorem av_solo_44 : AvS (bankS_2400_3338_739 22044) 20 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 22044)
theorem av_solo_45 : AvS (bankS_4200_5842_1293 39695) 45 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 39695)
theorem av_solo_46 : AvS (bankS_7500_10432_2310 71601) 90 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 71601)
theorem av_solo_47 : AvS (bankS_12500_17387_3850 121127) 160 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 121127)
theorem av_solo_48 : AvS (bankS_21000_29211_6468 206101) 280 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 206101)
theorem av_solo_49 : AvS (bankS_34007_47294_10472 348447) 480 2 285675 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34007_47294_10472_ok 348447)
theorem av_solo_50 : AvS (bankS_750_1043_231 6378) 0 2 257367 49 := mkAv _ _ _ _ _ [2387] (bankS_750_1043_231_ok 6378)
theorem av_solo_51 : AvS (bankS_900_1251_277 8368) 4 2 257367 49 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 8368)
theorem av_solo_52 : AvS (bankS_1500_2086_462 12632) 10 2 257367 49 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 12632)
theorem av_solo_53 : AvS (bankS_2400_3338_739 19593) 20 2 257367 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 19593)
theorem av_solo_54 : AvS (bankS_4200_5842_1293 34918) 45 2 257367 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 34918)
theorem av_solo_55 : AvS (bankS_7500_10432_2310 62723) 90 2 257367 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 62723)
theorem av_solo_56 : AvS (bankS_12500_17387_3850 105466) 160 2 257367 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 105466)
theorem av_solo_57 : AvS (bankS_21000_29211_6468 178486) 280 2 257367 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 178486)
theorem av_solo_58 : AvS (bankS_34000_47294_10472 295655) 480 2 257367 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 295655)
theorem av_solo_59 : AvS (bankS_550_765_169 5304) 0 2 257367 52 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 5304)
theorem av_solo_60 : AvS (bankS_900_1251_277 7630) 4 2 257367 52 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 7630)
theorem av_solo_61 : AvS (bankS_1500_2086_462 11802) 10 2 257367 52 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 11802)
theorem av_solo_62 : AvS (bankS_2400_3338_739 18412) 20 2 257367 52 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 18412)
theorem av_solo_63 : AvS (bankS_4200_5842_1293 32697) 45 2 257367 52 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 32697)
theorem av_solo_64 : AvS (bankS_7500_10432_2310 58659) 90 2 257367 52 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 58659)
theorem av_solo_65 : AvS (bankS_12500_17387_3850 98451) 160 2 257367 52 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 98451)
theorem av_solo_66 : AvS (bankS_21000_29211_6468 166355) 280 2 257367 52 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 166355)
theorem av_solo_67 : AvS (bankS_34000_47294_10472 274160) 480 2 257367 52 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 274160)
theorem av_solo_68 : AvS (bankS_550_765_169 4838) 0 2 257367 55 := mkAv _ _ _ _ _ [2387] (bankS_550_765_169_ok 4838)
theorem av_solo_69 : AvS (bankS_900_1251_277 7174) 4 2 257367 55 := mkAv _ _ _ _ _ [2387] (bankS_900_1251_277_ok 7174)
theorem av_solo_70 : AvS (bankS_1500_2086_462 11230) 10 2 257367 55 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 11230)
theorem av_solo_71 : AvS (bankS_2400_3338_739 17577) 20 2 257367 55 := mkAv _ _ _ _ _ [2386, 2387] (bankS_2400_3338_739_ok 17577)
theorem av_solo_72 : AvS (bankS_4200_5842_1293 31151) 45 2 257367 55 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 31151)
theorem av_solo_73 : AvS (bankS_7500_10432_2310 55845) 90 2 257367 55 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 55845)
theorem av_solo_74 : AvS (bankS_12500_17387_3850 93633) 160 2 257367 55 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 93633)
theorem av_solo_75 : AvS (bankS_21000_29211_6468 158079) 280 2 257367 55 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 158079)
theorem av_solo_76 : AvS (bankS_34000_47294_10472 259824) 480 2 257367 55 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 259824)
theorem av_solo_77 : AvS (bankS_4200_5842_1293 568326) 4 3 386051 24 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 568326)
theorem av_solo_78 : AvS (bankS_4200_5842_1293 162423) 4 3 386051 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 162423)
theorem av_solo_79 : AvS (bankS_3200_4451_985 61573) 4 3 386051 29 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3200_4451_985_ok 61573)
theorem av_solo_80 : AvS (bankS_5200_7233_1601 84920) 10 3 386051 29 := mkAv _ _ _ _ _ [2385, 2387] (bankS_5200_7233_1601_ok 84920)
theorem av_solo_81 : AvS (bankS_6200_8624_1909 151066) 20 3 386051 29 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6200_8624_1909_ok 151066)
theorem av_solo_82 : AvS (bankS_11200_15579_3449 287533) 45 3 386051 29 := mkAv _ _ _ _ _ [2385, 2387] (bankS_11200_15579_3449_ok 287533)
theorem av_solo_83 : AvS (bankS_21000_29211_6468 462050) 90 3 386051 29 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 462050)
theorem av_solo_84 : AvS (bankS_1700_2364_523 29927) 0 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1700_2364_523_ok 29927)
theorem av_solo_85 : AvS (bankS_2400_3338_739 40345) 4 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 40345)
theorem av_solo_86 : AvS (bankS_4000_5564_1232 54962) 10 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4000_5564_1232_ok 54962)
theorem av_solo_87 : AvS (bankS_6200_8624_1909 82782) 20 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6200_8624_1909_ok 82782)
theorem av_solo_88 : AvS (bankS_10500_14605_3234 148526) 45 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 148526)
theorem av_solo_89 : AvS (bankS_16500_22951_5082 286777) 90 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16500_22951_5082_ok 286777)
theorem av_solo_90 : AvS (bankS_30000_41730_9240 460865) 160 3 386051 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_30000_41730_9240_ok 460865)
theorem av_solo_91 : AvS (bankS_1700_2364_523 23117) 0 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1700_2364_523_ok 23117)
theorem av_solo_92 : AvS (bankS_2400_3338_739 32006) 4 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 32006)
theorem av_solo_93 : AvS (bankS_3000_4173_924 47600) 10 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3000_4173_924_ok 47600)
theorem av_solo_94 : AvS (bankS_4600_6398_1416 69215) 20 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4600_6398_1416_ok 69215)
theorem av_solo_95 : AvS (bankS_8000_11128_2464 132998) 45 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_8000_11128_2464_ok 132998)
theorem av_solo_96 : AvS (bankS_14000_19474_4312 282942) 90 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_14000_19474_4312_ok 282942)
theorem av_solo_97 : AvS (bankS_25000_34775_7700 399123) 160 3 386051 32 := mkAv _ _ _ _ _ [2385, 2387] (bankS_25000_34775_7700_ok 399123)
theorem av_solo_98 : AvS (bankS_1700_2364_523 20014) 0 3 386051 33 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1700_2364_523_ok 20014)
theorem av_solo_99 : AvS (bankS_2400_3338_739 27898) 4 3 386051 33 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 27898)
theorem av_solo_100 : AvS (bankS_3000_4173_924 38362) 10 3 386051 33 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3000_4173_924_ok 38362)
theorem av_solo_101 : AvS (bankS_4600_6398_1416 57392) 20 3 386051 33 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4600_6398_1416_ok 57392)
theorem av_solo_102 : AvS (bankS_8000_11128_2464 104267) 45 3 386051 33 := mkAv _ _ _ _ _ [2385, 2387] (bankS_8000_11128_2464_ok 104267)
theorem av_solo_103 : AvS (bankS_14000_19474_4312 190155) 90 3 386051 33 := mkAv _ _ _ _ _ [2385, 2387] (bankS_14000_19474_4312_ok 190155)
theorem av_solo_104 : AvS (bankS_1300_1808_400 14796) 0 3 386051 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 14796)
theorem av_solo_105 : AvS (bankS_1800_2503_554 20453) 4 3 386051 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1800_2503_554_ok 20453)
theorem av_solo_106 : AvS (bankS_2200_3060_677 30064) 10 3 386051 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 30064)
theorem av_solo_107 : AvS (bankS_3400_4729_1047 43490) 20 3 386051 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3400_4729_1047_ok 43490)
theorem av_solo_108 : AvS (bankS_6000_8346_1848 81110) 45 3 386051 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 81110)
theorem av_solo_109 : AvS (bankS_10500_14605_3234 155502) 90 3 386051 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 155502)
theorem av_solo_110 : AvS (bankS_750_1043_231 9286) 0 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_750_1043_231_ok 9286)
theorem av_solo_111 : AvS (bankS_1300_1808_400 12671) 4 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 12671)
theorem av_solo_112 : AvS (bankS_1500_2086_462 17930) 10 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 17930)
theorem av_solo_113 : AvS (bankS_2400_3338_739 26053) 20 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 26053)
theorem av_solo_114 : AvS (bankS_4200_5842_1293 48069) 45 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 48069)
theorem av_solo_115 : AvS (bankS_7500_10432_2310 87669) 90 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 87669)
theorem av_solo_116 : AvS (bankS_12500_17387_3850 151118) 160 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 151118)
theorem av_solo_117 : AvS (bankS_21000_29211_6468 262407) 280 3 386051 40 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 262407)
theorem av_solo_118 : AvS (bankS_750_1043_231 7289) 0 3 386051 43 := mkAv _ _ _ _ _ [2386, 2387] (bankS_750_1043_231_ok 7289)
theorem av_solo_119 : AvS (bankS_900_1251_277 10186) 4 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 10186)
theorem av_solo_120 : AvS (bankS_1500_2086_462 14389) 10 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 14389)
theorem av_solo_121 : AvS (bankS_2400_3338_739 22043) 20 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 22043)
theorem av_solo_122 : AvS (bankS_4200_5842_1293 39573) 45 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 39573)
theorem av_solo_123 : AvS (bankS_7500_10432_2310 71282) 90 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 71282)
theorem av_solo_124 : AvS (bankS_12500_17387_3850 120334) 160 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 120334)
theorem av_solo_125 : AvS (bankS_21000_29211_6468 204350) 280 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 204350)
theorem av_solo_126 : AvS (bankS_34000_47294_10472 342526) 480 3 386051 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 342526)
theorem av_solo_127 : AvS (bankS_750_1043_231 6735) 0 3 386051 45 := mkAv _ _ _ _ _ [2386, 2387] (bankS_750_1043_231_ok 6735)
theorem av_solo_128 : AvS (bankS_900_1251_277 8939) 4 3 386051 45 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 8939)
theorem av_solo_129 : AvS (bankS_1500_2086_462 13330) 10 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 13330)
theorem av_solo_130 : AvS (bankS_2400_3338_739 20610) 20 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 20610)
theorem av_solo_131 : AvS (bankS_4200_5842_1293 36801) 45 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 36801)
theorem av_solo_132 : AvS (bankS_7500_10432_2310 66152) 90 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 66152)
theorem av_solo_133 : AvS (bankS_12500_17387_3850 111339) 160 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 111339)
theorem av_solo_134 : AvS (bankS_21000_29211_6468 188580) 280 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 188580)
theorem av_solo_135 : AvS (bankS_34000_47294_10472 313198) 480 3 386051 45 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 313198)
theorem av_solo_136 : AvS (bankS_550_765_169 5413) 0 3 386051 49 := mkAv _ _ _ _ _ [2387] (bankS_550_765_169_ok 5413)
theorem av_solo_137 : AvS (bankS_900_1251_277 7797) 4 3 386051 49 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 7797)
theorem av_solo_138 : AvS (bankS_1500_2086_462 12048) 10 3 386051 49 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 12048)
theorem av_solo_139 : AvS (bankS_2400_3338_739 18788) 20 3 386051 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 18788)
theorem av_solo_140 : AvS (bankS_4200_5842_1293 33374) 45 3 386051 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 33374)
theorem av_solo_141 : AvS (bankS_7500_10432_2310 59880) 90 3 386051 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 59880)
theorem av_solo_142 : AvS (bankS_12500_17387_3850 100512) 160 3 386051 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 100512)
theorem av_solo_143 : AvS (bankS_21000_29211_6468 169855) 280 3 386051 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 169855)
theorem av_solo_144 : AvS (bankS_34000_47294_10472 280005) 480 3 386051 49 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 280005)
theorem av_solo_145 : AvS (bankS_550_765_169 4822) 0 3 386051 53 := mkAv _ _ _ _ _ [2387] (bankS_550_765_169_ok 4822)
theorem av_solo_146 : AvS (bankS_900_1251_277 7184) 4 3 386051 53 := mkAv _ _ _ _ _ [2387] (bankS_900_1251_277_ok 7184)
theorem av_solo_147 : AvS (bankS_1500_2086_462 11264) 10 3 386051 53 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 11264)
theorem av_solo_148 : AvS (bankS_2400_3338_739 17638) 20 3 386051 53 := mkAv _ _ _ _ _ [2386, 2387] (bankS_2400_3338_739_ok 17638)
theorem av_solo_149 : AvS (bankS_4200_5842_1293 31251) 45 3 386051 53 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 31251)
theorem av_solo_150 : AvS (bankS_7500_10432_2310 56018) 90 3 386051 53 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 56018)
theorem av_solo_151 : AvS (bankS_12500_17387_3850 93911) 160 3 386051 53 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 93911)
theorem av_solo_152 : AvS (bankS_21000_29211_6468 158532) 280 3 386051 53 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 158532)
theorem av_solo_153 : AvS (bankS_34000_47294_10472 260472) 480 3 386051 53 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 260472)
theorem av_solo_154 : AvS (bankS_1800_2503_554 79335) 4 4 514735 10 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1800_2503_554_ok 79335)
theorem av_solo_155 : AvS (bankS_2200_3060_677 113959) 10 4 514735 10 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 113959)
theorem av_solo_156 : AvS (bankS_3400_4729_1047 168365) 20 4 514735 10 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3400_4729_1047_ok 168365)
theorem av_solo_157 : AvS (bankS_6000_8346_1848 308899) 45 4 514735 10 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 308899)
theorem av_solo_158 : AvS (bankS_10500_14605_3234 565861) 90 4 514735 10 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 565861)
theorem av_solo_159 : AvS (bankS_21000_29211_6468 936812) 160 4 514735 10 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 936812)
theorem av_solo_160 : AvS (bankS_1800_2503_554 61427) 4 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1800_2503_554_ok 61427)
theorem av_solo_161 : AvS (bankS_2200_3060_677 88024) 10 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 88024)
theorem av_solo_162 : AvS (bankS_3400_4729_1047 130117) 20 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3400_4729_1047_ok 130117)
theorem av_solo_163 : AvS (bankS_6000_8346_1848 238597) 45 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 238597)
theorem av_solo_164 : AvS (bankS_10500_14605_3234 436770) 90 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 436770)
theorem av_solo_165 : AvS (bankS_16500_22951_5082 769809) 160 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16500_22951_5082_ok 769809)
theorem av_solo_166 : AvS (bankS_34000_47294_10472 1236054) 280 4 514735 15 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 1236054)
theorem av_solo_167 : AvS (bankS_1300_1808_400 65003) 4 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 65003)
theorem av_solo_168 : AvS (bankS_2200_3060_677 82988) 10 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 82988)
theorem av_solo_169 : AvS (bankS_3400_4729_1047 122699) 20 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3400_4729_1047_ok 122699)
theorem av_solo_170 : AvS (bankS_6000_8346_1848 224947) 45 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 224947)
theorem av_solo_171 : AvS (bankS_10500_14605_3234 411673) 90 4 514735 16 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 411673)
theorem av_solo_172 : AvS (bankS_1000_1391_308 33959) 0 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1000_1391_308_ok 33959)
theorem av_solo_173 : AvS (bankS_1300_1808_400 49302) 4 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 49302)
theorem av_solo_174 : AvS (bankS_2200_3060_677 63686) 10 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 63686)
theorem av_solo_175 : AvS (bankS_3400_4729_1047 94320) 20 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_3400_4729_1047_ok 94320)
theorem av_solo_176 : AvS (bankS_6000_8346_1848 172644) 45 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 172644)
theorem av_solo_177 : AvS (bankS_10500_14605_3234 315345) 90 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 315345)
theorem av_solo_178 : AvS (bankS_16500_22951_5082 552872) 160 4 514735 20 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16500_22951_5082_ok 552872)
theorem av_solo_179 : AvS (bankS_1000_1391_308 20358) 0 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1000_1391_308_ok 20358)
theorem av_solo_180 : AvS (bankS_1300_1808_400 29007) 4 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 29007)
theorem av_solo_181 : AvS (bankS_2200_3060_677 39457) 10 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2200_3060_677_ok 39457)
theorem av_solo_182 : AvS (bankS_2400_3338_739 70523) 20 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 70523)
theorem av_solo_183 : AvS (bankS_6000_8346_1848 107045) 45 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_6000_8346_1848_ok 107045)
theorem av_solo_184 : AvS (bankS_10500_14605_3234 193910) 90 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_10500_14605_3234_ok 193910)
theorem av_solo_185 : AvS (bankS_16500_22951_5082 333007) 160 4 514735 26 := mkAv _ _ _ _ _ [2385, 2387] (bankS_16500_22951_5082_ok 333007)
theorem av_solo_186 : AvS (bankS_750_1043_231 14838) 0 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_750_1043_231_ok 14838)
theorem av_solo_187 : AvS (bankS_1300_1808_400 18219) 4 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1300_1808_400_ok 18219)
theorem av_solo_188 : AvS (bankS_1500_2086_462 28424) 10 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 28424)
theorem av_solo_189 : AvS (bankS_2400_3338_739 39816) 20 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 39816)
theorem av_solo_190 : AvS (bankS_4200_5842_1293 74996) 45 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 74996)
theorem av_solo_191 : AvS (bankS_7500_10432_2310 137783) 90 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 137783)
theorem av_solo_192 : AvS (bankS_12500_17387_3850 239083) 160 4 514735 31 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 239083)
theorem av_solo_193 : AvS (bankS_550_765_169 12086) 0 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_550_765_169_ok 12086)
theorem av_solo_194 : AvS (bankS_900_1251_277 11123) 4 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 11123)
theorem av_solo_195 : AvS (bankS_1500_2086_462 15769) 10 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 15769)
theorem av_solo_196 : AvS (bankS_2400_3338_739 24071) 20 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 24071)
theorem av_solo_197 : AvS (bankS_4200_5842_1293 43304) 45 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 43304)
theorem av_solo_198 : AvS (bankS_7500_10432_2310 78061) 90 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 78061)
theorem av_solo_199 : AvS (bankS_12500_17387_3850 131891) 160 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 131891)
theorem av_solo_200 : AvS (bankS_21000_29211_6468 224117) 280 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 224117)
theorem av_solo_201 : AvS (bankS_34000_47294_10472 376193) 480 4 514735 38 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 376193)
theorem av_solo_202 : AvS (bankS_550_765_169 5892) 0 4 514735 44 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 5892)
theorem av_solo_203 : AvS (bankS_900_1251_277 8357) 4 4 514735 44 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 8357)
theorem av_solo_204 : AvS (bankS_1500_2086_462 12804) 10 4 514735 44 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 12804)
theorem av_solo_205 : AvS (bankS_2400_3338_739 19914) 20 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 19914)
theorem av_solo_206 : AvS (bankS_4200_5842_1293 35433) 45 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 35433)
theorem av_solo_207 : AvS (bankS_7500_10432_2310 63610) 90 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 63610)
theorem av_solo_208 : AvS (bankS_12500_17387_3850 106858) 160 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 106858)
theorem av_solo_209 : AvS (bankS_21000_29211_6468 180697) 280 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 180697)
theorem av_solo_210 : AvS (bankS_34000_47294_10472 298479) 480 4 514735 44 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 298479)
theorem av_solo_211 : AvS (bankS_550_765_169 4790) 0 4 514735 51 := mkAv _ _ _ _ _ [2387] (bankS_550_765_169_ok 4790)
theorem av_solo_212 : AvS (bankS_900_1251_277 7175) 4 4 514735 51 := mkAv _ _ _ _ _ [2387] (bankS_900_1251_277_ok 7175)
theorem av_solo_213 : AvS (bankS_1500_2086_462 11276) 10 4 514735 51 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 11276)
theorem av_solo_214 : AvS (bankS_2400_3338_739 17667) 20 4 514735 51 := mkAv _ _ _ _ _ [2386, 2387] (bankS_2400_3338_739_ok 17667)
theorem av_solo_215 : AvS (bankS_4200_5842_1293 31291) 45 4 514735 51 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 31291)
theorem av_solo_216 : AvS (bankS_7500_10432_2310 56084) 90 4 514735 51 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 56084)
theorem av_solo_217 : AvS (bankS_12500_17387_3850 94003) 160 4 514735 51 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 94003)
theorem av_solo_218 : AvS (bankS_21000_29211_6468 158662) 280 4 514735 51 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 158662)
theorem av_solo_219 : AvS (bankS_34000_47294_10472 260556) 480 4 514735 51 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 260556)
theorem av_solo_220 : AvS (bankS_550_765_169 23385) 0 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_550_765_169_ok 23385)
theorem av_solo_221 : AvS (bankS_900_1251_277 29870) 4 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 29870)
theorem av_solo_222 : AvS (bankS_1500_2086_462 42198) 10 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 42198)
theorem av_solo_223 : AvS (bankS_2400_3338_739 63770) 20 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 63770)
theorem av_solo_224 : AvS (bankS_4200_5842_1293 115284) 45 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 115284)
theorem av_solo_225 : AvS (bankS_7500_10432_2310 208280) 90 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 208280)
theorem av_solo_226 : AvS (bankS_12500_17387_3850 352593) 160 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 352593)
theorem av_solo_227 : AvS (bankS_21000_29211_6468 599939) 280 5 643419 8 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 599939)
theorem av_solo_228 : AvS (bankS_550_765_169 19809) 0 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_550_765_169_ok 19809)
theorem av_solo_229 : AvS (bankS_900_1251_277 25343) 4 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 25343)
theorem av_solo_230 : AvS (bankS_1500_2086_462 35869) 10 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 35869)
theorem av_solo_231 : AvS (bankS_2400_3338_739 54248) 20 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 54248)
theorem av_solo_232 : AvS (bankS_4200_5842_1293 98045) 45 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 98045)
theorem av_solo_233 : AvS (bankS_7500_10432_2310 177101) 90 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 177101)
theorem av_solo_234 : AvS (bankS_12500_17387_3850 299766) 160 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 299766)
theorem av_solo_235 : AvS (bankS_21000_29211_6468 509995) 280 5 643419 13 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 509995)
theorem av_solo_236 : AvS (bankS_550_765_169 11933) 0 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_550_765_169_ok 11933)
theorem av_solo_237 : AvS (bankS_900_1251_277 15591) 4 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 15591)
theorem av_solo_238 : AvS (bankS_1500_2086_462 22469) 10 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 22469)
theorem av_solo_239 : AvS (bankS_2400_3338_739 34214) 20 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 34214)
theorem av_solo_240 : AvS (bankS_4200_5842_1293 61628) 45 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 61628)
theorem av_solo_241 : AvS (bankS_7500_10432_2310 111149) 90 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 111149)
theorem av_solo_242 : AvS (bankS_12500_17387_3850 187820) 160 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 187820)
theorem av_solo_243 : AvS (bankS_21000_29211_6468 319116) 280 5 643419 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 319116)
theorem av_solo_244 : AvS (bankS_550_765_169 9275) 0 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_550_765_169_ok 9275)
theorem av_solo_245 : AvS (bankS_900_1251_277 12435) 4 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 12435)
theorem av_solo_246 : AvS (bankS_1500_2086_462 18258) 10 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 18258)
theorem av_solo_247 : AvS (bankS_2400_3338_739 27986) 20 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 27986)
theorem av_solo_248 : AvS (bankS_4200_5842_1293 50226) 45 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 50226)
theorem av_solo_249 : AvS (bankS_7500_10432_2310 90455) 90 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 90455)
theorem av_solo_250 : AvS (bankS_12500_17387_3850 152582) 160 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 152582)
theorem av_solo_251 : AvS (bankS_21000_29211_6468 258877) 280 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 258877)
theorem av_solo_252 : AvS (bankS_34000_47294_10472 432015) 480 5 643419 30 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 432015)
theorem av_solo_253 : AvS (bankS_550_765_169 7258) 0 5 643419 35 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 7258)
theorem av_solo_254 : AvS (bankS_900_1251_277 10100) 4 5 643419 35 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 10100)
theorem av_solo_255 : AvS (bankS_1500_2086_462 15192) 10 5 643419 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 15192)
theorem av_solo_256 : AvS (bankS_2400_3338_739 23473) 20 5 643419 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 23473)
theorem av_solo_257 : AvS (bankS_4200_5842_1293 41931) 45 5 643419 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 41931)
theorem av_solo_258 : AvS (bankS_7500_10432_2310 75385) 90 5 643419 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 75385)
theorem av_solo_259 : AvS (bankS_12500_17387_3850 126876) 160 5 643419 35 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 126876)
theorem av_solo_260 : AvS (bankS_550_765_169 5409) 0 5 643419 43 := mkAv _ _ _ _ _ [2387] (bankS_550_765_169_ok 5409)
theorem av_solo_261 : AvS (bankS_900_1251_277 7962) 4 5 643419 43 := mkAv _ _ _ _ _ [2387] (bankS_900_1251_277_ok 7962)
theorem av_solo_262 : AvS (bankS_1500_2086_462 12378) 10 5 643419 43 := mkAv _ _ _ _ _ [2386, 2387] (bankS_1500_2086_462_ok 12378)
theorem av_solo_263 : AvS (bankS_2400_3338_739 19326) 20 5 643419 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 19326)
theorem av_solo_264 : AvS (bankS_4200_5842_1293 34305) 45 5 643419 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 34305)
theorem av_solo_265 : AvS (bankS_7500_10432_2310 61533) 90 5 643419 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 61533)
theorem av_solo_266 : AvS (bankS_12500_17387_3850 103246) 160 5 643419 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 103246)
theorem av_solo_267 : AvS (bankS_21000_29211_6468 174412) 280 5 643419 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 174412)
theorem av_solo_268 : AvS (bankS_34000_47294_10472 287170) 480 5 643419 43 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 287170)
theorem av_solo_269 : AvS (bankS_550_765_169 12028) 0 6 772103 7 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 12028)
theorem av_solo_270 : AvS (bankS_900_1251_277 17331) 4 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 17331)
theorem av_solo_271 : AvS (bankS_1500_2086_462 26352) 10 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 26352)
theorem av_solo_272 : AvS (bankS_2400_3338_739 40789) 20 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 40789)
theorem av_solo_273 : AvS (bankS_4200_5842_1293 72769) 45 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 72769)
theorem av_solo_274 : AvS (bankS_7500_10432_2310 130794) 90 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 130794)
theorem av_solo_275 : AvS (bankS_12500_17387_3850 219971) 160 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 219971)
theorem av_solo_276 : AvS (bankS_21000_29211_6468 372278) 280 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 372278)
theorem av_solo_277 : AvS (bankS_34000_47294_10472 616369) 480 6 772103 7 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 616369)
theorem av_solo_278 : AvS (bankS_550_765_169 11509) 0 6 772103 9 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 11509)
theorem av_solo_279 : AvS (bankS_900_1251_277 16586) 4 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_900_1251_277_ok 16586)
theorem av_solo_280 : AvS (bankS_1500_2086_462 25225) 10 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 25225)
theorem av_solo_281 : AvS (bankS_2400_3338_739 39048) 20 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 39048)
theorem av_solo_282 : AvS (bankS_4200_5842_1293 69661) 45 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 69661)
theorem av_solo_283 : AvS (bankS_7500_10432_2310 125204) 90 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 125204)
theorem av_solo_284 : AvS (bankS_12500_17387_3850 210566) 160 6 772103 9 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 210566)
theorem av_solo_285 : AvS (bankS_550_765_169 7729) 0 6 772103 25 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 7729)
theorem av_solo_286 : AvS (bankS_900_1251_277 11226) 4 6 772103 25 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 11226)
theorem av_solo_287 : AvS (bankS_1500_2086_462 17199) 10 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 17199)
theorem av_solo_288 : AvS (bankS_2400_3338_739 26699) 20 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 26699)
theorem av_solo_289 : AvS (bankS_4200_5842_1293 47558) 45 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 47558)
theorem av_solo_290 : AvS (bankS_7500_10432_2310 85419) 90 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 85419)
theorem av_solo_291 : AvS (bankS_12500_17387_3850 143553) 160 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 143553)
theorem av_solo_292 : AvS (bankS_21000_29211_6468 242809) 280 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 242809)
theorem av_solo_293 : AvS (bankS_34000_47294_10472 401284) 480 6 772103 25 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 401284)
theorem av_solo_294 : AvS (bankS_550_765_169 9244) 0 7 900787 3 := mkAv _ _ _ _ _ [2386, 2387] (bankS_550_765_169_ok 9244)
theorem av_solo_295 : AvS (bankS_900_1251_277 13802) 4 7 900787 3 := mkAv _ _ _ _ _ [2386, 2387] (bankS_900_1251_277_ok 13802)
theorem av_solo_296 : AvS (bankS_1500_2086_462 21506) 10 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_1500_2086_462_ok 21506)
theorem av_solo_297 : AvS (bankS_2400_3338_739 33570) 20 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_2400_3338_739_ok 33570)
theorem av_solo_298 : AvS (bankS_4200_5842_1293 59598) 45 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_4200_5842_1293_ok 59598)
theorem av_solo_299 : AvS (bankS_7500_10432_2310 106927) 90 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_7500_10432_2310_ok 106927)
theorem av_solo_300 : AvS (bankS_12500_17387_3850 179410) 160 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_12500_17387_3850_ok 179410)
theorem av_solo_301 : AvS (bankS_21000_29211_6468 303057) 280 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_21000_29211_6468_ok 303057)
theorem av_solo_302 : AvS (bankS_34000_47294_10472 498831) 480 7 900787 3 := mkAv _ _ _ _ _ [2385, 2387] (bankS_34000_47294_10472_ok 498831)

end
end Koala6978.Band78A2.RescueSrc
