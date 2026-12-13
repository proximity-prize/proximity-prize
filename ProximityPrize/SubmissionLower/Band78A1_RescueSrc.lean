import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid
import ProximityPrize.SubmissionLower.Band78A1_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Band78A1.RescueSrc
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
    (hJ : req.shape.J < 131071 - 2448) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179643 2345 req.reserve)
    (hcov : Cover (Triangular req) 2448 2345 ends)
    {h : ℕ} (lo : 2345 ≤ h) (hi : h ≤ 2448)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179643 2345 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2448) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179643 2345 req.reserve)
    (hcov : Cover (Rectangle req sh) 2448 2345 ends)
    {h : ℕ} (lo : 2345 ≤ h) (hi : h ≤ 2448)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179643 2345 h req.reserve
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
  ∀ {h : ℕ}, 2345 ≤ h → h ≤ 2448 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
    a ≤ jetDegree G → wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw → sd ≤ seedDegree G →
    ∃ Q ∈ evaluated Crt word b.shape (Lower6960.HelperSource.cutoffCount b.shape 179643 h r - 1), ¬ G ∣ Q

private theorem mkAv (b : P1_7.Bank) (r a wt sd : ℕ) (ends : List ℕ) (hb : P3_7_1.BankOK b)
    (hJ : b.shape.J < 131071 - 2448 := by decide) (hU : b.shape.U < K1.p := by decide)
    (hres : 2 * r ≤ b.shape.B := by decide)
    (hw : Lower6960.HelperSource.WidthGuard b 179643 2345 r := by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (hcov : Cover (Triangular ⟨b, r, a, 1, wt, sd⟩) 2448 2345 ends := by exact _root_.Opt6972FastCover.triangleCover (by decide +kernel)) :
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
abbrev bankS_3000_4173_924 (u : ℕ) : P1_7.Bank := ⟨⟨3000, 4173, 924, u⟩, 824502530867200, 8471730816917⟩
theorem bankS_3000_4173_924_ok (u : ℕ) : P3_7_1.BankOK (bankS_3000_4173_924 u) := bank_ok 3000 4173 924 u 824502530867200 8471730816917 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3163_4399_965 (u : ℕ) : P1_7.Bank := ⟨⟨3163, 4399, 965, u⟩, 959312268099584, 10384799081403⟩
theorem bankS_3163_4399_965_ok (u : ℕ) : P3_7_1.BankOK (bankS_3163_4399_965 u) := bank_ok 3163 4399 965 u 959312268099584 10384799081403 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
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
abbrev bankS_14874_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14874, 20685, 4537, u⟩, 99624937888940032, 5068815110180087⟩
theorem bankS_14874_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankS_14874_20685_4537 u) := bank_ok 14874 20685 4537 u 99624937888940032 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16366_22754_4991 (u : ℕ) : P1_7.Bank := ⟨⟨16366, 22754, 4991, u⟩, 132686505268215808, 7421851739929240⟩
theorem bankS_16366_22754_4991_ok (u : ℕ) : P3_7_1.BankOK (bankS_16366_22754_4991 u) := bank_ok 16366 22754 4991 u 132686505268215808 7421851739929240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_16500_22951_5082 (u : ℕ) : P1_7.Bank := ⟨⟨16500, 22951, 5082, u⟩, 137000726014197760, 7738953877768147⟩
theorem bankS_16500_22951_5082_ok (u : ℕ) : P3_7_1.BankOK (bankS_16500_22951_5082 u) := bank_ok 16500 22951 5082 u 137000726014197760 7738953877768147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_18500_25733_5698 (u : ℕ) : P1_7.Bank := ⟨⟨18500, 25733, 5698, u⟩, 193095801136480256, 12229807537510894⟩
theorem bankS_18500_25733_5698_ok (u : ℕ) : P3_7_1.BankOK (bankS_18500_25733_5698 u) := bank_ok 18500 25733 5698 u 193095801136480256 12229807537510894 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21000_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21000, 29211, 6468, u⟩, 282424505488900096, 20305809478396639⟩
theorem bankS_21000_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankS_21000_29211_6468 u) := bank_ok 21000 29211 6468 u 282424505488900096 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21443_29807_6538 (u : ℕ) : P1_7.Bank := ⟨⟨21443, 29807, 6538, u⟩, 298373907939328000, 21853148538536044⟩
theorem bankS_21443_29807_6538_ok (u : ℕ) : P3_7_1.BankOK (bankS_21443_29807_6538 u) := bank_ok 21443 29807 6538 u 298373907939328000 21853148538536044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_21787_30285_6643 (u : ℕ) : P1_7.Bank := ⟨⟨21787, 30285, 6643, u⟩, 312968522174038016, 23289338119682095⟩
theorem bankS_21787_30285_6643_ok (u : ℕ) : P3_7_1.BankOK (bankS_21787_30285_6643 u) := bank_ok 21787 30285 6643 u 312968522174038016 23289338119682095 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_23646_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23646, 32867, 7209, u⟩, 400070333438361600, 32304329414079368⟩
theorem bankS_23646_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankS_23646_32867_7209 u) := bank_ok 23646 32867 7209 u 400070333438361600 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_25000_34775_7700 (u : ℕ) : P1_7.Bank := ⟨⟨25000, 34775, 7700, u⟩, 476484685122764800, 40783389340180588⟩
theorem bankS_25000_34775_7700_ok (u : ℕ) : P3_7_1.BankOK (bankS_25000_34775_7700 u) := bank_ok 25000 34775 7700 u 476484685122764800 40783389340180588 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26770_37233_8167 (u : ℕ) : P1_7.Bank := ⟨⟨26770, 37233, 8167, u⟩, 580796663773265920, 53202844997699535⟩
theorem bankS_26770_37233_8167_ok (u : ℕ) : P3_7_1.BankOK (bankS_26770_37233_8167 u) := bank_ok 26770 37233 8167 u 580796663773265920 53202844997699535 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26858_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26858, 37349, 8192, u⟩, 586442266996637696, 53866651880632352⟩
theorem bankS_26858_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26858_37349_8192 u) := bank_ok 26858 37349 8192 u 586442266996637696 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26859_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26859, 37349, 8192, u⟩, 586491156134100992, 53866651880632352⟩
theorem bankS_26859_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26859_37349_8192 u) := bank_ok 26859 37349 8192 u 586491156134100992 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26862_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26862, 37349, 8192, u⟩, 586637836432965632, 53866651880632352⟩
theorem bankS_26862_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26862_37349_8192 u) := bank_ok 26862 37349 8192 u 586637836432965632 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_26865_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26865, 37349, 8192, u⟩, 586784536061542400, 53866651880632352⟩
theorem bankS_26865_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankS_26865_37349_8192 u) := bank_ok 26865 37349 8192 u 586784536061542400 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_30000_41730_9240 (u : ℕ) : P1_7.Bank := ⟨⟨30000, 41730, 9240, u⟩, 823339702901800960, 84565054432815446⟩
theorem bankS_30000_41730_9240_ok (u : ℕ) : P3_7_1.BankOK (bankS_30000_41730_9240 u) := bank_ok 30000 41730 9240 u 823339702901800960 84565054432815446 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_34000_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34000, 47294, 10472, u⟩, 1198516534462382080, 139511936222289927⟩
theorem bankS_34000_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankS_34000_47294_10472 u) := bank_ok 34000 47294 10472 u 1198516534462382080 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_38671_53782_11797 (u : ℕ) : P1_7.Bank := ⟨⟨38671, 53782, 11797, u⟩, 1750613481349447680, 231601055839138295⟩
theorem bankS_38671_53782_11797_ok (u : ℕ) : P3_7_1.BankOK (bankS_38671_53782_11797 u) := bank_ok 38671 53782 11797 u 1750613481349447680 231601055839138295 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_131860_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 131860, 29260, u⟩, 26142041060543037440, 8443456498650589470⟩
theorem bankS_95000_131860_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_131860_29260 u) := bank_ok 95000 131860 29260 u 26142041060543037440 8443456498650589470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_95000_132003_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 132003, 29260, u⟩, 26142041060543037440, 8472990770036377210⟩
theorem bankS_95000_132003_29260_ok (u : ℕ) : P3_7_1.BankOK (bankS_95000_132003_29260 u) := bank_ok 95000 132003 29260 u 26142041060543037440 8472990770036377210 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankK3 : P1_7.Bank := bankS_3919_5451_1216 150000
abbrev resK3 : ℕ := 50
private def req_k3_a2 : Request := ⟨bankK3, resK3, 2, 1, 257245, 21⟩
theorem av_k3_a2 : AvS bankK3 resK3 2 257245 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a2 12000 [2415,2448] (by decide) (bankS_3919_5451_1216_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a2 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a2; omega)
private def req_k3_a3 : Request := ⟨bankK3, resK3, 3, 1, 385868, 20⟩
theorem av_k3_a3 : AvS bankK3 resK3 3 385868 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover req_k3_a3 12000 [2419,2448] (by decide) (bankS_3919_5451_1216_ok 150000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_k3_a3 bankK3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by unfold req_k3_a3; omega)
theorem av_k3_a4 : AvS bankK3 resK3 4 514491 33 := mkAv bankK3 resK3 4 514491 33 [2365,2431,2448] (bankS_3919_5451_1216_ok 150000)
theorem av_k3_a5 : AvS bankK3 resK3 5 643114 17 := mkAv bankK3 resK3 5 643114 17 [2448] (bankS_3919_5451_1216_ok 150000)
theorem av_k3_a6 : AvS bankK3 resK3 6 771737 1 := mkAv bankK3 resK3 6 771737 1 [2448] (bankS_3919_5451_1216_ok 150000)
theorem av_k3_a7 : AvS bankK3 resK3 7 900360 1 := mkAv bankK3 resK3 7 900360 1 [2448] (bankS_3919_5451_1216_ok 150000)

abbrev numCls : ℕ := 4
def clsBank (idx : Fin numCls) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_4544_6320_1386 149280
  | 1 => bankS_4544_6320_1386 109312
  | 2 => bankS_8263_11492_2521 182837
  | _ => bankS_14872_20685_4537 315236
def clsRes (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 5
  | 1 => 6
  | 2 => 18
  | _ => 39
def clsSdReq (idx : Fin numCls) : ℕ :=
  match idx.val with
  | 0 => 27
  | 1 => 28
  | 2 => 28
  | _ => 28
theorem av_cls_0 : AvS (bankS_4544_6320_1386 149280) 5 3 385868 27 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4544_6320_1386_ok 149280)
theorem av_cls_1 : AvS (bankS_4544_6320_1386 109312) 6 3 385868 28 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4544_6320_1386_ok 109312)
theorem av_cls_2 : AvS (bankS_8263_11492_2521 182837) 18 3 385868 28 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_8263_11492_2521_ok 182837)
theorem av_cls_3 : AvS (bankS_14872_20685_4537 315236) 39 3 385868 28 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_14872_20685_4537_ok 315236)

abbrev numSolo : ℕ := 308
def soloBank (idx : Fin numSolo) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_5443_7571_1660 795944
  | 1 => bankS_10886_15142_3321 1911848
  | 2 => bankS_26770_37233_8167 3769258
  | 3 => bankS_3163_4399_965 176841
  | 4 => bankS_26770_37233_8167 1388863
  | 5 => bankS_38671_53782_11797 753490
  | 6 => bankS_1200_1669_366 44973
  | 7 => bankS_2582_3591_788 101749
  | 8 => bankS_5164_7181_1575 221061
  | 9 => bankS_11983_16663_3655 527143
  | 10 => bankS_14874_20685_4537 629552
  | 11 => bankS_26858_37349_8192 869462
  | 12 => bankS_26859_37349_8192 644743
  | 13 => bankS_26862_37349_8192 458318
  | 14 => bankS_10290_14308_3202 136829
  | 15 => bankS_10291_14308_3202 148426
  | 16 => bankS_10291_14308_3202 118741
  | 17 => bankS_1200_1669_366 22793
  | 18 => bankS_2066_2873_630 46720
  | 19 => bankS_4132_5745_1260 134507
  | 20 => bankS_10331_14365_3151 329368
  | 21 => bankS_16366_22754_4991 633449
  | 22 => bankS_1200_1669_366 17608
  | 23 => bankS_2066_2873_630 40874
  | 24 => bankS_4546_6320_1386 135966
  | 25 => bankS_21443_29807_6538 764623
  | 26 => bankS_21787_30285_6643 765291
  | 27 => bankS_23646_32867_7209 806116
  | 28 => bankS_26862_37349_8192 312429
  | 29 => bankS_26865_37349_8192 344348
  | 30 => bankS_9056_12591_2818 229499
  | 31 => bankS_9056_12591_2818 173863
  | 32 => bankS_95000_132003_29260 3575118
  | 33 => bankS_95000_131860_29260 1174884
  | 34 => bankS_95000_131860_29260 1016427
  | 35 => bankS_2200_3060_677 22852
  | 36 => bankS_3200_4451_985 32526
  | 37 => bankS_4000_5564_1232 43140
  | 38 => bankS_6200_8624_1909 65471
  | 39 => bankS_10500_14605_3234 115856
  | 40 => bankS_18500_25733_5698 208820
  | 41 => bankS_30000_41730_9240 355622
  | 42 => bankS_1000_1391_308 9710
  | 43 => bankS_1300_1808_400 13302
  | 44 => bankS_2200_3060_677 20070
  | 45 => bankS_3400_4729_1047 30463
  | 46 => bankS_6000_8346_1848 54528
  | 47 => bankS_10500_14605_3234 97054
  | 48 => bankS_16500_22951_5082 159560
  | 49 => bankS_750_1043_231 7588
  | 50 => bankS_1300_1808_400 11356
  | 51 => bankS_1500_2086_462 14911
  | 52 => bankS_2400_3338_739 22569
  | 53 => bankS_4200_5842_1293 40758
  | 54 => bankS_7500_10432_2310 73604
  | 55 => bankS_12500_17387_3850 124762
  | 56 => bankS_21000_29211_6468 212694
  | 57 => bankS_34000_47294_10472 362807
  | 58 => bankS_750_1043_231 6491
  | 59 => bankS_900_1251_277 8575
  | 60 => bankS_1500_2086_462 12846
  | 61 => bankS_2400_3338_739 19892
  | 62 => bankS_4200_5842_1293 35479
  | 63 => bankS_7500_10432_2310 63747
  | 64 => bankS_12500_17387_3850 107232
  | 65 => bankS_21000_29211_6468 181545
  | 66 => bankS_34000_47294_10472 301126
  | 67 => bankS_550_765_169 5450
  | 68 => bankS_900_1251_277 7758
  | 69 => bankS_1500_2086_462 11959
  | 70 => bankS_2400_3338_739 18641
  | 71 => bankS_4200_5842_1293 33116
  | 72 => bankS_7500_10432_2310 59418
  | 73 => bankS_12500_17387_3850 99746
  | 74 => bankS_21000_29211_6468 168575
  | 75 => bankS_34000_47294_10472 278001
  | 76 => bankS_550_765_169 4927
  | 77 => bankS_900_1251_277 7271
  | 78 => bankS_1500_2086_462 11358
  | 79 => bankS_2400_3338_739 17766
  | 80 => bankS_4200_5842_1293 31494
  | 81 => bankS_7500_10432_2310 56464
  | 82 => bankS_12500_17387_3850 94683
  | 83 => bankS_21000_29211_6468 159873
  | 84 => bankS_34000_47294_10472 262880
  | 85 => bankS_4200_5842_1293 88934
  | 86 => bankS_5200_7233_1601 156048
  | 87 => bankS_14500_20169_4466 383897
  | 88 => bankS_3200_4451_985 43046
  | 89 => bankS_4000_5564_1232 59663
  | 90 => bankS_6200_8624_1909 89009
  | 91 => bankS_10500_14605_3234 162912
  | 92 => bankS_18500_25733_5698 298970
  | 93 => bankS_30000_41730_9240 530982
  | 94 => bankS_1700_2364_523 25306
  | 95 => bankS_2400_3338_739 34741
  | 96 => bankS_4000_5564_1232 50164
  | 97 => bankS_4600_6398_1416 81979
  | 98 => bankS_10500_14605_3234 134646
  | 99 => bankS_16500_22951_5082 243392
  | 100 => bankS_30000_41730_9240 408867
  | 101 => bankS_1700_2364_523 21090
  | 102 => bankS_2400_3338_739 29315
  | 103 => bankS_3000_4173_924 41328
  | 104 => bankS_4600_6398_1416 61301
  | 105 => bankS_8000_11128_2464 113068
  | 106 => bankS_14000_19474_4312 210494
  | 107 => bankS_25000_34775_7700 345467
  | 108 => bankS_1300_1808_400 15553
  | 109 => bankS_1800_2503_554 21487
  | 110 => bankS_3000_4173_924 31974
  | 111 => bankS_3400_4729_1047 47669
  | 112 => bankS_6000_8346_1848 94165
  | 113 => bankS_14000_19474_4312 153828
  | 114 => bankS_21000_29211_6468 254615
  | 115 => bankS_34000_47294_10472 438886
  | 116 => bankS_1000_1391_308 9620
  | 117 => bankS_1300_1808_400 13018
  | 118 => bankS_1500_2086_462 19453
  | 119 => bankS_2400_3338_739 27192
  | 120 => bankS_4200_5842_1293 50910
  | 121 => bankS_7500_10432_2310 93681
  | 122 => bankS_12500_17387_3850 165003
  | 123 => bankS_750_1043_231 7485
  | 124 => bankS_900_1251_277 10775
  | 125 => bankS_1500_2086_462 14749
  | 126 => bankS_2400_3338_739 22512
  | 127 => bankS_4200_5842_1293 40488
  | 128 => bankS_7500_10432_2310 72978
  | 129 => bankS_12500_17387_3850 123330
  | 130 => bankS_21000_29211_6468 209644
  | 131 => bankS_34000_47294_10472 352731
  | 132 => bankS_750_1043_231 6869
  | 133 => bankS_900_1251_277 9193
  | 134 => bankS_1500_2086_462 13581
  | 135 => bankS_2400_3338_739 20957
  | 136 => bankS_4200_5842_1293 37456
  | 137 => bankS_7500_10432_2310 67350
  | 138 => bankS_12500_17387_3850 113415
  | 139 => bankS_21000_29211_6468 192183
  | 140 => bankS_34000_47294_10472 319699
  | 141 => bankS_550_765_169 5555
  | 142 => bankS_900_1251_277 7928
  | 143 => bankS_1500_2086_462 12211
  | 144 => bankS_2400_3338_739 19026
  | 145 => bankS_4200_5842_1293 33809
  | 146 => bankS_7500_10432_2310 60667
  | 147 => bankS_12500_17387_3850 101856
  | 148 => bankS_21000_29211_6468 172157
  | 149 => bankS_34000_47294_10472 283982
  | 150 => bankS_550_765_169 4904
  | 151 => bankS_900_1251_277 7277
  | 152 => bankS_1500_2086_462 11389
  | 153 => bankS_2400_3338_739 17824
  | 154 => bankS_4200_5842_1293 31588
  | 155 => bankS_7500_10432_2310 56626
  | 156 => bankS_12500_17387_3850 94941
  | 157 => bankS_21000_29211_6468 160287
  | 158 => bankS_34000_47294_10472 263452
  | 159 => bankS_1800_2503_554 83811
  | 160 => bankS_2200_3060_677 121567
  | 161 => bankS_3400_4729_1047 179008
  | 162 => bankS_6000_8346_1848 329150
  | 163 => bankS_10500_14605_3234 604722
  | 164 => bankS_21000_29211_6468 989208
  | 165 => bankS_1800_2503_554 64827
  | 166 => bankS_2200_3060_677 93806
  | 167 => bankS_3400_4729_1047 138203
  | 168 => bankS_6000_8346_1848 253985
  | 169 => bankS_10500_14605_3234 466299
  | 170 => bankS_21000_29211_6468 765310
  | 171 => bankS_1800_2503_554 61152
  | 172 => bankS_2200_3060_677 88405
  | 173 => bankS_3400_4729_1047 130275
  | 174 => bankS_6000_8346_1848 239365
  | 175 => bankS_10500_14605_3234 439340
  | 176 => bankS_16500_22951_5082 780445
  | 177 => bankS_34000_47294_10472 1233275
  | 178 => bankS_1000_1391_308 36594
  | 179 => bankS_1300_1808_400 53628
  | 180 => bankS_2200_3060_677 67657
  | 181 => bankS_3400_4729_1047 99875
  | 182 => bankS_6000_8346_1848 183214
  | 183 => bankS_10500_14605_3234 335622
  | 184 => bankS_16500_22951_5082 593392
  | 185 => bankS_1000_1391_308 21635
  | 186 => bankS_1300_1808_400 31085
  | 187 => bankS_2200_3060_677 41430
  | 188 => bankS_2400_3338_739 78177
  | 189 => bankS_6000_8346_1848 112297
  | 190 => bankS_10500_14605_3234 203932
  | 191 => bankS_16500_22951_5082 352781
  | 192 => bankS_750_1043_231 16309
  | 193 => bankS_1300_1808_400 19024
  | 194 => bankS_1500_2086_462 30890
  | 195 => bankS_2400_3338_739 42333
  | 196 => bankS_4200_5842_1293 80533
  | 197 => bankS_7500_10432_2310 148605
  | 198 => bankS_12500_17387_3850 259620
  | 199 => bankS_750_1043_231 8220
  | 200 => bankS_900_1251_277 11611
  | 201 => bankS_1500_2086_462 16187
  | 202 => bankS_2400_3338_739 24627
  | 203 => bankS_4200_5842_1293 44376
  | 204 => bankS_7500_10432_2310 80039
  | 205 => bankS_12500_17387_3850 135356
  | 206 => bankS_21000_29211_6468 230188
  | 207 => bankS_34000_47294_10472 387487
  | 208 => bankS_550_765_169 6066
  | 209 => bankS_900_1251_277 8516
  | 210 => bankS_1500_2086_462 12997
  | 211 => bankS_2400_3338_739 20192
  | 212 => bankS_4200_5842_1293 35945
  | 213 => bankS_7500_10432_2310 64538
  | 214 => bankS_12500_17387_3850 108445
  | 215 => bankS_21000_29211_6468 183420
  | 216 => bankS_34000_47294_10472 303203
  | 217 => bankS_550_765_169 4864
  | 218 => bankS_900_1251_277 7264
  | 219 => bankS_1500_2086_462 11397
  | 220 => bankS_2400_3338_739 17848
  | 221 => bankS_4200_5842_1293 31618
  | 222 => bankS_7500_10432_2310 56673
  | 223 => bankS_12500_17387_3850 95000
  | 224 => bankS_21000_29211_6468 160360
  | 225 => bankS_34000_47294_10472 263428
  | 226 => bankS_900_1251_277 30954
  | 227 => bankS_1500_2086_462 43464
  | 228 => bankS_2400_3338_739 65556
  | 229 => bankS_4200_5842_1293 118600
  | 230 => bankS_7500_10432_2310 214319
  | 231 => bankS_12500_17387_3850 362962
  | 232 => bankS_21000_29211_6468 617791
  | 233 => bankS_550_765_169 20757
  | 234 => bankS_900_1251_277 26254
  | 235 => bankS_1500_2086_462 36934
  | 236 => bankS_2400_3338_739 55750
  | 237 => bankS_4200_5842_1293 100834
  | 238 => bankS_7500_10432_2310 182180
  | 239 => bankS_12500_17387_3850 308487
  | 240 => bankS_21000_29211_6468 525011
  | 241 => bankS_550_765_169 12456
  | 242 => bankS_900_1251_277 16095
  | 243 => bankS_1500_2086_462 23061
  | 244 => bankS_2400_3338_739 35052
  | 245 => bankS_4200_5842_1293 63183
  | 246 => bankS_7500_10432_2310 113979
  | 247 => bankS_12500_17387_3850 192677
  | 248 => bankS_21000_29211_6468 327477
  | 249 => bankS_550_765_169 9634
  | 250 => bankS_900_1251_277 12786
  | 251 => bankS_1500_2086_462 18677
  | 252 => bankS_2400_3338_739 28581
  | 253 => bankS_4200_5842_1293 51329
  | 254 => bankS_7500_10432_2310 92460
  | 255 => bankS_12500_17387_3850 156019
  | 256 => bankS_21000_29211_6468 264788
  | 257 => bankS_34000_47294_10472 442331
  | 258 => bankS_550_765_169 7483
  | 259 => bankS_900_1251_277 10329
  | 260 => bankS_1500_2086_462 15474
  | 261 => bankS_2400_3338_739 23879
  | 262 => bankS_4200_5842_1293 42679
  | 263 => bankS_7500_10432_2310 76742
  | 264 => bankS_12500_17387_3850 129195
  | 265 => bankS_550_765_169 5512
  | 266 => bankS_900_1251_277 8081
  | 267 => bankS_1500_2086_462 12536
  | 268 => bankS_2400_3338_739 19559
  | 269 => bankS_4200_5842_1293 34727
  | 270 => bankS_7500_10432_2310 62296
  | 271 => bankS_12500_17387_3850 104540
  | 272 => bankS_21000_29211_6468 176621
  | 273 => bankS_34000_47294_10472 290930
  | 274 => bankS_550_765_169 12296
  | 275 => bankS_900_1251_277 17662
  | 276 => bankS_1500_2086_462 26803
  | 277 => bankS_2400_3338_739 41457
  | 278 => bankS_4200_5842_1293 73976
  | 279 => bankS_7500_10432_2310 132970
  | 280 => bankS_12500_17387_3850 223659
  | 281 => bankS_21000_29211_6468 378558
  | 282 => bankS_34000_47294_10472 626999
  | 283 => bankS_550_765_169 11765
  | 284 => bankS_900_1251_277 16902
  | 285 => bankS_1500_2086_462 25655
  | 286 => bankS_2400_3338_739 39686
  | 287 => bankS_4200_5842_1293 70814
  | 288 => bankS_7500_10432_2310 127283
  | 289 => bankS_12500_17387_3850 214088
  | 290 => bankS_550_765_169 7889
  | 291 => bankS_900_1251_277 11424
  | 292 => bankS_1500_2086_462 17469
  | 293 => bankS_2400_3338_739 27099
  | 294 => bankS_4200_5842_1293 48282
  | 295 => bankS_7500_10432_2310 86724
  | 296 => bankS_12500_17387_3850 145763
  | 297 => bankS_21000_29211_6468 246573
  | 298 => bankS_34000_47294_10472 407653
  | 299 => bankS_550_765_169 9387
  | 300 => bankS_900_1251_277 13992
  | 301 => bankS_1500_2086_462 21778
  | 302 => bankS_2400_3338_739 33980
  | 303 => bankS_4200_5842_1293 60332
  | 304 => bankS_7500_10432_2310 108245
  | 305 => bankS_12500_17387_3850 181633
  | 306 => bankS_21000_29211_6468 306827
  | _ => bankS_34000_47294_10472 505137
def soloRes (idx : Fin numSolo) : ℕ :=
  match idx.val with
  | 0 => 7
  | 1 => 25
  | 2 => 75
  | 3 => 0
  | 4 => 77
  | 5 => 141
  | 6 => 0
  | 7 => 13
  | 8 => 39
  | 9 => 107
  | 10 => 131
  | 11 => 245
  | 12 => 282
  | 13 => 377
  | 14 => 150
  | 15 => 166
  | 16 => 194
  | 17 => 0
  | 18 => 14
  | 19 => 60
  | 20 => 162
  | 21 => 297
  | 22 => 0
  | 23 => 24
  | 24 => 101
  | 25 => 569
  | 26 => 573
  | 27 => 614
  | 28 => 398
  | 29 => 462
  | 30 => 172
  | 31 => 199
  | 32 => 997
  | 33 => 1472
  | 34 => 1757
  | 35 => 0
  | 36 => 4
  | 37 => 10
  | 38 => 20
  | 39 => 45
  | 40 => 90
  | 41 => 160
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
  | 55 => 160
  | 56 => 280
  | 57 => 480
  | 58 => 0
  | 59 => 4
  | 60 => 10
  | 61 => 20
  | 62 => 45
  | 63 => 90
  | 64 => 160
  | 65 => 280
  | 66 => 480
  | 67 => 0
  | 68 => 4
  | 69 => 10
  | 70 => 20
  | 71 => 45
  | 72 => 90
  | 73 => 160
  | 74 => 280
  | 75 => 480
  | 76 => 0
  | 77 => 4
  | 78 => 10
  | 79 => 20
  | 80 => 45
  | 81 => 90
  | 82 => 160
  | 83 => 280
  | 84 => 480
  | 85 => 4
  | 86 => 10
  | 87 => 45
  | 88 => 4
  | 89 => 10
  | 90 => 20
  | 91 => 45
  | 92 => 90
  | 93 => 160
  | 94 => 0
  | 95 => 4
  | 96 => 10
  | 97 => 20
  | 98 => 45
  | 99 => 90
  | 100 => 160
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
  | 115 => 280
  | 116 => 0
  | 117 => 4
  | 118 => 10
  | 119 => 20
  | 120 => 45
  | 121 => 90
  | 122 => 160
  | 123 => 0
  | 124 => 4
  | 125 => 10
  | 126 => 20
  | 127 => 45
  | 128 => 90
  | 129 => 160
  | 130 => 280
  | 131 => 480
  | 132 => 0
  | 133 => 4
  | 134 => 10
  | 135 => 20
  | 136 => 45
  | 137 => 90
  | 138 => 160
  | 139 => 280
  | 140 => 480
  | 141 => 0
  | 142 => 4
  | 143 => 10
  | 144 => 20
  | 145 => 45
  | 146 => 90
  | 147 => 160
  | 148 => 280
  | 149 => 480
  | 150 => 0
  | 151 => 4
  | 152 => 10
  | 153 => 20
  | 154 => 45
  | 155 => 90
  | 156 => 160
  | 157 => 280
  | 158 => 480
  | 159 => 4
  | 160 => 10
  | 161 => 20
  | 162 => 45
  | 163 => 90
  | 164 => 160
  | 165 => 4
  | 166 => 10
  | 167 => 20
  | 168 => 45
  | 169 => 90
  | 170 => 160
  | 171 => 4
  | 172 => 10
  | 173 => 20
  | 174 => 45
  | 175 => 90
  | 176 => 160
  | 177 => 280
  | 178 => 0
  | 179 => 4
  | 180 => 10
  | 181 => 20
  | 182 => 45
  | 183 => 90
  | 184 => 160
  | 185 => 0
  | 186 => 4
  | 187 => 10
  | 188 => 20
  | 189 => 45
  | 190 => 90
  | 191 => 160
  | 192 => 0
  | 193 => 4
  | 194 => 10
  | 195 => 20
  | 196 => 45
  | 197 => 90
  | 198 => 160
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
  | 226 => 4
  | 227 => 10
  | 228 => 20
  | 229 => 45
  | 230 => 90
  | 231 => 160
  | 232 => 280
  | 233 => 0
  | 234 => 4
  | 235 => 10
  | 236 => 20
  | 237 => 45
  | 238 => 90
  | 239 => 160
  | 240 => 280
  | 241 => 0
  | 242 => 4
  | 243 => 10
  | 244 => 20
  | 245 => 45
  | 246 => 90
  | 247 => 160
  | 248 => 280
  | 249 => 0
  | 250 => 4
  | 251 => 10
  | 252 => 20
  | 253 => 45
  | 254 => 90
  | 255 => 160
  | 256 => 280
  | 257 => 480
  | 258 => 0
  | 259 => 4
  | 260 => 10
  | 261 => 20
  | 262 => 45
  | 263 => 90
  | 264 => 160
  | 265 => 0
  | 266 => 4
  | 267 => 10
  | 268 => 20
  | 269 => 45
  | 270 => 90
  | 271 => 160
  | 272 => 280
  | 273 => 480
  | 274 => 0
  | 275 => 4
  | 276 => 10
  | 277 => 20
  | 278 => 45
  | 279 => 90
  | 280 => 160
  | 281 => 280
  | 282 => 480
  | 283 => 0
  | 284 => 4
  | 285 => 10
  | 286 => 20
  | 287 => 45
  | 288 => 90
  | 289 => 160
  | 290 => 0
  | 291 => 4
  | 292 => 10
  | 293 => 20
  | 294 => 45
  | 295 => 90
  | 296 => 160
  | 297 => 280
  | 298 => 480
  | 299 => 0
  | 300 => 4
  | 301 => 10
  | 302 => 20
  | 303 => 45
  | 304 => 90
  | 305 => 160
  | 306 => 280
  | _ => 480
theorem av_solo_0 : AvS (bankS_5443_7571_1660 795944) 7 3 385868 24 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_5443_7571_1660_ok 795944)
theorem av_solo_1 : AvS (bankS_10886_15142_3321 1911848) 25 3 385868 24 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_10886_15142_3321_ok 1911848)
theorem av_solo_2 : AvS (bankS_26770_37233_8167 3769258) 75 3 385868 24 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_26770_37233_8167_ok 3769258)
theorem av_solo_3 : AvS (bankS_3163_4399_965 176841) 0 3 385868 26 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_3163_4399_965_ok 176841)
theorem av_solo_4 : AvS (bankS_26770_37233_8167 1388863) 77 3 385868 26 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_26770_37233_8167_ok 1388863)
theorem av_solo_5 : AvS (bankS_38671_53782_11797 753490) 141 3 385868 29 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_38671_53782_11797_ok 753490)
theorem av_solo_6 : AvS (bankS_1200_1669_366 44973) 0 4 514491 16 := mkAv _ _ _ _ _ [2352,2379,2448] (bankS_1200_1669_366_ok 44973)
theorem av_solo_7 : AvS (bankS_2582_3591_788 101749) 13 4 514491 16 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2582_3591_788_ok 101749)
theorem av_solo_8 : AvS (bankS_5164_7181_1575 221061) 39 4 514491 16 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_5164_7181_1575_ok 221061)
theorem av_solo_9 : AvS (bankS_11983_16663_3655 527143) 107 4 514491 16 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_11983_16663_3655_ok 527143)
theorem av_solo_10 : AvS (bankS_14874_20685_4537 629552) 131 4 514491 16 := mkAv _ _ _ _ _ [2351,2372,2437,2448] (bankS_14874_20685_4537_ok 629552)
theorem av_solo_11 : AvS (bankS_26858_37349_8192 869462) 245 4 514491 20 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_26858_37349_8192_ok 869462)
theorem av_solo_12 : AvS (bankS_26859_37349_8192 644743) 282 4 514491 26 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_26859_37349_8192_ok 644743)
theorem av_solo_13 : AvS (bankS_26862_37349_8192 458318) 377 4 514491 34 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_26862_37349_8192_ok 458318)
theorem av_solo_14 : AvS (bankS_10290_14308_3202 136829) 150 4 514491 37 := mkAv _ _ _ _ _ [2351,2373,2441,2448] (bankS_10290_14308_3202_ok 136829)
theorem av_solo_15 : AvS (bankS_10291_14308_3202 148426) 166 4 514491 38 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_10291_14308_3202_ok 148426)
theorem av_solo_16 : AvS (bankS_10291_14308_3202 118741) 194 4 514491 44 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_10291_14308_3202_ok 118741)
theorem av_solo_17 : AvS (bankS_1200_1669_366 22793) 0 5 643114 13 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_1200_1669_366_ok 22793)
theorem av_solo_18 : AvS (bankS_2066_2873_630 46720) 14 5 643114 13 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_2066_2873_630_ok 46720)
theorem av_solo_19 : AvS (bankS_4132_5745_1260 134507) 60 5 643114 13 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4132_5745_1260_ok 134507)
theorem av_solo_20 : AvS (bankS_10331_14365_3151 329368) 162 5 643114 13 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_10331_14365_3151_ok 329368)
theorem av_solo_21 : AvS (bankS_16366_22754_4991 633449) 297 5 643114 13 := mkAv _ _ _ _ _ [2351,2373,2441,2448] (bankS_16366_22754_4991_ok 633449)
theorem av_solo_22 : AvS (bankS_1200_1669_366 17608) 0 6 771737 9 := mkAv _ _ _ _ _ [2354,2387,2448] (bankS_1200_1669_366_ok 17608)
theorem av_solo_23 : AvS (bankS_2066_2873_630 40874) 24 6 771737 9 := mkAv _ _ _ _ _ [2354,2386,2448] (bankS_2066_2873_630_ok 40874)
theorem av_solo_24 : AvS (bankS_4546_6320_1386 135966) 101 6 771737 9 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_4546_6320_1386_ok 135966)
theorem av_solo_25 : AvS (bankS_21443_29807_6538 764623) 569 6 771737 9 := mkAv _ _ _ _ _ [2351,2372,2437,2448] (bankS_21443_29807_6538_ok 764623)
theorem av_solo_26 : AvS (bankS_21787_30285_6643 765291) 573 6 771737 9 := mkAv _ _ _ _ _ [2351,2373,2441,2448] (bankS_21787_30285_6643_ok 765291)
theorem av_solo_27 : AvS (bankS_23646_32867_7209 806116) 614 6 771737 9 := mkAv _ _ _ _ _ [2351,2373,2441,2448] (bankS_23646_32867_7209_ok 806116)
theorem av_solo_28 : AvS (bankS_26862_37349_8192 312429) 398 3 385868 43 := mkAv _ _ _ _ _ [2351,2373,2441,2448] (bankS_26862_37349_8192_ok 312429)
theorem av_solo_29 : AvS (bankS_26865_37349_8192 344348) 462 3 385868 45 := mkAv _ _ _ _ _ [2351,2372,2437,2448] (bankS_26865_37349_8192_ok 344348)
theorem av_solo_30 : AvS (bankS_9056_12591_2818 229499) 172 5 643114 25 := mkAv _ _ _ _ _ [2351,2373,2441,2448] (bankS_9056_12591_2818_ok 229499)
theorem av_solo_31 : AvS (bankS_9056_12591_2818 173863) 199 5 643114 35 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_9056_12591_2818_ok 173863)
theorem av_solo_32 : AvS (bankS_95000_132003_29260 3575118) 997 4 514491 20 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_95000_132003_29260_ok 3575118)
theorem av_solo_33 : AvS (bankS_95000_131860_29260 1174884) 1472 4 514491 38 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_95000_131860_29260_ok 1174884)
theorem av_solo_34 : AvS (bankS_95000_131860_29260 1016427) 1757 4 514491 44 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_95000_131860_29260_ok 1016427)
theorem av_solo_35 : AvS (bankS_2200_3060_677 22852) 0 2 287643 36 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2200_3060_677_ok 22852)
theorem av_solo_36 : AvS (bankS_3200_4451_985 32526) 4 2 287643 36 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_3200_4451_985_ok 32526)
theorem av_solo_37 : AvS (bankS_4000_5564_1232 43140) 10 2 287643 36 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_4000_5564_1232_ok 43140)
theorem av_solo_38 : AvS (bankS_6200_8624_1909 65471) 20 2 287643 36 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6200_8624_1909_ok 65471)
theorem av_solo_39 : AvS (bankS_10500_14605_3234 115856) 45 2 287643 36 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_10500_14605_3234_ok 115856)
theorem av_solo_40 : AvS (bankS_18500_25733_5698 208820) 90 2 287643 36 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_18500_25733_5698_ok 208820)
theorem av_solo_41 : AvS (bankS_30000_41730_9240 355622) 160 2 287643 36 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_30000_41730_9240_ok 355622)
theorem av_solo_42 : AvS (bankS_1000_1391_308 9710) 0 2 285882 42 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_1000_1391_308_ok 9710)
theorem av_solo_43 : AvS (bankS_1300_1808_400 13302) 4 2 285882 42 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1300_1808_400_ok 13302)
theorem av_solo_44 : AvS (bankS_2200_3060_677 20070) 10 2 285882 42 := mkAv _ _ _ _ _ [2351,2374,2447,2448] (bankS_2200_3060_677_ok 20070)
theorem av_solo_45 : AvS (bankS_3400_4729_1047 30463) 20 2 285882 42 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_3400_4729_1047_ok 30463)
theorem av_solo_46 : AvS (bankS_6000_8346_1848 54528) 45 2 285882 42 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6000_8346_1848_ok 54528)
theorem av_solo_47 : AvS (bankS_10500_14605_3234 97054) 90 2 285882 42 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_10500_14605_3234_ok 97054)
theorem av_solo_48 : AvS (bankS_16500_22951_5082 159560) 160 2 285882 42 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_16500_22951_5082_ok 159560)
theorem av_solo_49 : AvS (bankS_750_1043_231 7588) 0 2 285882 45 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_750_1043_231_ok 7588)
theorem av_solo_50 : AvS (bankS_1300_1808_400 11356) 4 2 285882 45 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_1300_1808_400_ok 11356)
theorem av_solo_51 : AvS (bankS_1500_2086_462 14911) 10 2 285882 45 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 14911)
theorem av_solo_52 : AvS (bankS_2400_3338_739 22569) 20 2 285882 45 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 22569)
theorem av_solo_53 : AvS (bankS_4200_5842_1293 40758) 45 2 285882 45 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_4200_5842_1293_ok 40758)
theorem av_solo_54 : AvS (bankS_7500_10432_2310 73604) 90 2 285882 45 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_7500_10432_2310_ok 73604)
theorem av_solo_55 : AvS (bankS_12500_17387_3850 124762) 160 2 285882 45 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_12500_17387_3850_ok 124762)
theorem av_solo_56 : AvS (bankS_21000_29211_6468 212694) 280 2 285882 45 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_21000_29211_6468_ok 212694)
theorem av_solo_57 : AvS (bankS_34000_47294_10472 362807) 480 2 285882 45 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_34000_47294_10472_ok 362807)
theorem av_solo_58 : AvS (bankS_750_1043_231 6491) 0 2 257245 49 := mkAv _ _ _ _ _ [2355,2394,2448] (bankS_750_1043_231_ok 6491)
theorem av_solo_59 : AvS (bankS_900_1251_277 8575) 4 2 257245 49 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_900_1251_277_ok 8575)
theorem av_solo_60 : AvS (bankS_1500_2086_462 12846) 10 2 257245 49 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_1500_2086_462_ok 12846)
theorem av_solo_61 : AvS (bankS_2400_3338_739 19892) 20 2 257245 49 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_2400_3338_739_ok 19892)
theorem av_solo_62 : AvS (bankS_4200_5842_1293 35479) 45 2 257245 49 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 35479)
theorem av_solo_63 : AvS (bankS_7500_10432_2310 63747) 90 2 257245 49 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 63747)
theorem av_solo_64 : AvS (bankS_12500_17387_3850 107232) 160 2 257245 49 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 107232)
theorem av_solo_65 : AvS (bankS_21000_29211_6468 181545) 280 2 257245 49 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 181545)
theorem av_solo_66 : AvS (bankS_34000_47294_10472 301126) 480 2 257245 49 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 301126)
theorem av_solo_67 : AvS (bankS_550_765_169 5450) 0 2 257245 52 := mkAv _ _ _ _ _ [2356,2400,2448] (bankS_550_765_169_ok 5450)
theorem av_solo_68 : AvS (bankS_900_1251_277 7758) 4 2 257245 52 := mkAv _ _ _ _ _ [2355,2392,2448] (bankS_900_1251_277_ok 7758)
theorem av_solo_69 : AvS (bankS_1500_2086_462 11959) 10 2 257245 52 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_1500_2086_462_ok 11959)
theorem av_solo_70 : AvS (bankS_2400_3338_739 18641) 20 2 257245 52 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_2400_3338_739_ok 18641)
theorem av_solo_71 : AvS (bankS_4200_5842_1293 33116) 45 2 257245 52 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 33116)
theorem av_solo_72 : AvS (bankS_7500_10432_2310 59418) 90 2 257245 52 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 59418)
theorem av_solo_73 : AvS (bankS_12500_17387_3850 99746) 160 2 257245 52 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 99746)
theorem av_solo_74 : AvS (bankS_21000_29211_6468 168575) 280 2 257245 52 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 168575)
theorem av_solo_75 : AvS (bankS_34000_47294_10472 278001) 480 2 257245 52 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 278001)
theorem av_solo_76 : AvS (bankS_550_765_169 4927) 0 2 257245 55 := mkAv _ _ _ _ _ [2358,2409,2448] (bankS_550_765_169_ok 4927)
theorem av_solo_77 : AvS (bankS_900_1251_277 7271) 4 2 257245 55 := mkAv _ _ _ _ _ [2355,2392,2448] (bankS_900_1251_277_ok 7271)
theorem av_solo_78 : AvS (bankS_1500_2086_462 11358) 10 2 257245 55 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_1500_2086_462_ok 11358)
theorem av_solo_79 : AvS (bankS_2400_3338_739 17766) 20 2 257245 55 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_2400_3338_739_ok 17766)
theorem av_solo_80 : AvS (bankS_4200_5842_1293 31494) 45 2 257245 55 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 31494)
theorem av_solo_81 : AvS (bankS_7500_10432_2310 56464) 90 2 257245 55 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 56464)
theorem av_solo_82 : AvS (bankS_12500_17387_3850 94683) 160 2 257245 55 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 94683)
theorem av_solo_83 : AvS (bankS_21000_29211_6468 159873) 280 2 257245 55 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 159873)
theorem av_solo_84 : AvS (bankS_34000_47294_10472 262880) 480 2 257245 55 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 262880)
theorem av_solo_85 : AvS (bankS_4200_5842_1293 88934) 4 3 385868 28 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4200_5842_1293_ok 88934)
theorem av_solo_86 : AvS (bankS_5200_7233_1601 156048) 10 3 385868 28 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_5200_7233_1601_ok 156048)
theorem av_solo_87 : AvS (bankS_14500_20169_4466 383897) 45 3 385868 28 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_14500_20169_4466_ok 383897)
theorem av_solo_88 : AvS (bankS_3200_4451_985 43046) 4 3 385868 31 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_3200_4451_985_ok 43046)
theorem av_solo_89 : AvS (bankS_4000_5564_1232 59663) 10 3 385868 31 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4000_5564_1232_ok 59663)
theorem av_solo_90 : AvS (bankS_6200_8624_1909 89009) 20 3 385868 31 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6200_8624_1909_ok 89009)
theorem av_solo_91 : AvS (bankS_10500_14605_3234 162912) 45 3 385868 31 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_10500_14605_3234_ok 162912)
theorem av_solo_92 : AvS (bankS_18500_25733_5698 298970) 90 3 385868 31 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_18500_25733_5698_ok 298970)
theorem av_solo_93 : AvS (bankS_30000_41730_9240 530982) 160 3 385868 31 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_30000_41730_9240_ok 530982)
theorem av_solo_94 : AvS (bankS_1700_2364_523 25306) 0 3 385868 32 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1700_2364_523_ok 25306)
theorem av_solo_95 : AvS (bankS_2400_3338_739 34741) 4 3 385868 32 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 34741)
theorem av_solo_96 : AvS (bankS_4000_5564_1232 50164) 10 3 385868 32 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_4000_5564_1232_ok 50164)
theorem av_solo_97 : AvS (bankS_4600_6398_1416 81979) 20 3 385868 32 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_4600_6398_1416_ok 81979)
theorem av_solo_98 : AvS (bankS_10500_14605_3234 134646) 45 3 385868 32 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_10500_14605_3234_ok 134646)
theorem av_solo_99 : AvS (bankS_16500_22951_5082 243392) 90 3 385868 32 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_16500_22951_5082_ok 243392)
theorem av_solo_100 : AvS (bankS_30000_41730_9240 408867) 160 3 385868 32 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_30000_41730_9240_ok 408867)
theorem av_solo_101 : AvS (bankS_1700_2364_523 21090) 0 3 385868 33 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1700_2364_523_ok 21090)
theorem av_solo_102 : AvS (bankS_2400_3338_739 29315) 4 3 385868 33 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 29315)
theorem av_solo_103 : AvS (bankS_3000_4173_924 41328) 10 3 385868 33 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_3000_4173_924_ok 41328)
theorem av_solo_104 : AvS (bankS_4600_6398_1416 61301) 20 3 385868 33 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4600_6398_1416_ok 61301)
theorem av_solo_105 : AvS (bankS_8000_11128_2464 113068) 45 3 385868 33 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_8000_11128_2464_ok 113068)
theorem av_solo_106 : AvS (bankS_14000_19474_4312 210494) 90 3 385868 33 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_14000_19474_4312_ok 210494)
theorem av_solo_107 : AvS (bankS_25000_34775_7700 345467) 160 3 385868 33 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_25000_34775_7700_ok 345467)
theorem av_solo_108 : AvS (bankS_1300_1808_400 15553) 0 3 385868 35 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1300_1808_400_ok 15553)
theorem av_solo_109 : AvS (bankS_1800_2503_554 21487) 4 3 385868 35 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1800_2503_554_ok 21487)
theorem av_solo_110 : AvS (bankS_3000_4173_924 31974) 10 3 385868 35 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_3000_4173_924_ok 31974)
theorem av_solo_111 : AvS (bankS_3400_4729_1047 47669) 20 3 385868 35 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_3400_4729_1047_ok 47669)
theorem av_solo_112 : AvS (bankS_6000_8346_1848 94165) 45 3 385868 35 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6000_8346_1848_ok 94165)
theorem av_solo_113 : AvS (bankS_14000_19474_4312 153828) 90 3 385868 35 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_14000_19474_4312_ok 153828)
theorem av_solo_114 : AvS (bankS_21000_29211_6468 254615) 160 3 385868 35 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 254615)
theorem av_solo_115 : AvS (bankS_34000_47294_10472 438886) 280 3 385868 35 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_34000_47294_10472_ok 438886)
theorem av_solo_116 : AvS (bankS_1000_1391_308 9620) 0 3 385868 40 := mkAv _ _ _ _ _ [2353,2384,2448] (bankS_1000_1391_308_ok 9620)
theorem av_solo_117 : AvS (bankS_1300_1808_400 13018) 4 3 385868 40 := mkAv _ _ _ _ _ [2352,2379,2448] (bankS_1300_1808_400_ok 13018)
theorem av_solo_118 : AvS (bankS_1500_2086_462 19453) 10 3 385868 40 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 19453)
theorem av_solo_119 : AvS (bankS_2400_3338_739 27192) 20 3 385868 40 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 27192)
theorem av_solo_120 : AvS (bankS_4200_5842_1293 50910) 45 3 385868 40 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_4200_5842_1293_ok 50910)
theorem av_solo_121 : AvS (bankS_7500_10432_2310 93681) 90 3 385868 40 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 93681)
theorem av_solo_122 : AvS (bankS_12500_17387_3850 165003) 160 3 385868 40 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_12500_17387_3850_ok 165003)
theorem av_solo_123 : AvS (bankS_750_1043_231 7485) 0 3 385868 43 := mkAv _ _ _ _ _ [2354,2389,2448] (bankS_750_1043_231_ok 7485)
theorem av_solo_124 : AvS (bankS_900_1251_277 10775) 4 3 385868 43 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_900_1251_277_ok 10775)
theorem av_solo_125 : AvS (bankS_1500_2086_462 14749) 10 3 385868 43 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 14749)
theorem av_solo_126 : AvS (bankS_2400_3338_739 22512) 20 3 385868 43 := mkAv _ _ _ _ _ [2351,2374,2447,2448] (bankS_2400_3338_739_ok 22512)
theorem av_solo_127 : AvS (bankS_4200_5842_1293 40488) 45 3 385868 43 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 40488)
theorem av_solo_128 : AvS (bankS_7500_10432_2310 72978) 90 3 385868 43 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 72978)
theorem av_solo_129 : AvS (bankS_12500_17387_3850 123330) 160 3 385868 43 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 123330)
theorem av_solo_130 : AvS (bankS_21000_29211_6468 209644) 280 3 385868 43 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 209644)
theorem av_solo_131 : AvS (bankS_34000_47294_10472 352731) 480 3 385868 43 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 352731)
theorem av_solo_132 : AvS (bankS_750_1043_231 6869) 0 3 385868 45 := mkAv _ _ _ _ _ [2355,2393,2448] (bankS_750_1043_231_ok 6869)
theorem av_solo_133 : AvS (bankS_900_1251_277 9193) 4 3 385868 45 := mkAv _ _ _ _ _ [2354,2387,2448] (bankS_900_1251_277_ok 9193)
theorem av_solo_134 : AvS (bankS_1500_2086_462 13581) 10 3 385868 45 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 13581)
theorem av_solo_135 : AvS (bankS_2400_3338_739 20957) 20 3 385868 45 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_2400_3338_739_ok 20957)
theorem av_solo_136 : AvS (bankS_4200_5842_1293 37456) 45 3 385868 45 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 37456)
theorem av_solo_137 : AvS (bankS_7500_10432_2310 67350) 90 3 385868 45 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 67350)
theorem av_solo_138 : AvS (bankS_12500_17387_3850 113415) 160 3 385868 45 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 113415)
theorem av_solo_139 : AvS (bankS_21000_29211_6468 192183) 280 3 385868 45 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 192183)
theorem av_solo_140 : AvS (bankS_34000_47294_10472 319699) 480 3 385868 45 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 319699)
theorem av_solo_141 : AvS (bankS_550_765_169 5555) 0 3 385868 49 := mkAv _ _ _ _ _ [2356,2400,2448] (bankS_550_765_169_ok 5555)
theorem av_solo_142 : AvS (bankS_900_1251_277 7928) 4 3 385868 49 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_900_1251_277_ok 7928)
theorem av_solo_143 : AvS (bankS_1500_2086_462 12211) 10 3 385868 49 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_1500_2086_462_ok 12211)
theorem av_solo_144 : AvS (bankS_2400_3338_739 19026) 20 3 385868 49 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_2400_3338_739_ok 19026)
theorem av_solo_145 : AvS (bankS_4200_5842_1293 33809) 45 3 385868 49 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 33809)
theorem av_solo_146 : AvS (bankS_7500_10432_2310 60667) 90 3 385868 49 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 60667)
theorem av_solo_147 : AvS (bankS_12500_17387_3850 101856) 160 3 385868 49 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 101856)
theorem av_solo_148 : AvS (bankS_21000_29211_6468 172157) 280 3 385868 49 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 172157)
theorem av_solo_149 : AvS (bankS_34000_47294_10472 283982) 480 3 385868 49 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 283982)
theorem av_solo_150 : AvS (bankS_550_765_169 4904) 0 3 385868 53 := mkAv _ _ _ _ _ [2358,2409,2448] (bankS_550_765_169_ok 4904)
theorem av_solo_151 : AvS (bankS_900_1251_277 7277) 4 3 385868 53 := mkAv _ _ _ _ _ [2355,2393,2448] (bankS_900_1251_277_ok 7277)
theorem av_solo_152 : AvS (bankS_1500_2086_462 11389) 10 3 385868 53 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_1500_2086_462_ok 11389)
theorem av_solo_153 : AvS (bankS_2400_3338_739 17824) 20 3 385868 53 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_2400_3338_739_ok 17824)
theorem av_solo_154 : AvS (bankS_4200_5842_1293 31588) 45 3 385868 53 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 31588)
theorem av_solo_155 : AvS (bankS_7500_10432_2310 56626) 90 3 385868 53 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 56626)
theorem av_solo_156 : AvS (bankS_12500_17387_3850 94941) 160 3 385868 53 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 94941)
theorem av_solo_157 : AvS (bankS_21000_29211_6468 160287) 280 3 385868 53 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 160287)
theorem av_solo_158 : AvS (bankS_34000_47294_10472 263452) 480 3 385868 53 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 263452)
theorem av_solo_159 : AvS (bankS_1800_2503_554 83811) 4 4 514491 10 := mkAv _ _ _ _ _ [2351,2373,2444,2448] (bankS_1800_2503_554_ok 83811)
theorem av_solo_160 : AvS (bankS_2200_3060_677 121567) 10 4 514491 10 := mkAv _ _ _ _ _ [2350,2370,2433,2448] (bankS_2200_3060_677_ok 121567)
theorem av_solo_161 : AvS (bankS_3400_4729_1047 179008) 20 4 514491 10 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_3400_4729_1047_ok 179008)
theorem av_solo_162 : AvS (bankS_6000_8346_1848 329150) 45 4 514491 10 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_6000_8346_1848_ok 329150)
theorem av_solo_163 : AvS (bankS_10500_14605_3234 604722) 90 4 514491 10 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_10500_14605_3234_ok 604722)
theorem av_solo_164 : AvS (bankS_21000_29211_6468 989208) 160 4 514491 10 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_21000_29211_6468_ok 989208)
theorem av_solo_165 : AvS (bankS_1800_2503_554 64827) 4 4 514491 15 := mkAv _ _ _ _ _ [2351,2373,2444,2448] (bankS_1800_2503_554_ok 64827)
theorem av_solo_166 : AvS (bankS_2200_3060_677 93806) 10 4 514491 15 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2200_3060_677_ok 93806)
theorem av_solo_167 : AvS (bankS_3400_4729_1047 138203) 20 4 514491 15 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_3400_4729_1047_ok 138203)
theorem av_solo_168 : AvS (bankS_6000_8346_1848 253985) 45 4 514491 15 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6000_8346_1848_ok 253985)
theorem av_solo_169 : AvS (bankS_10500_14605_3234 466299) 90 4 514491 15 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_10500_14605_3234_ok 466299)
theorem av_solo_170 : AvS (bankS_21000_29211_6468 765310) 160 4 514491 15 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_21000_29211_6468_ok 765310)
theorem av_solo_171 : AvS (bankS_1800_2503_554 61152) 4 4 514491 16 := mkAv _ _ _ _ _ [2351,2373,2444,2448] (bankS_1800_2503_554_ok 61152)
theorem av_solo_172 : AvS (bankS_2200_3060_677 88405) 10 4 514491 16 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2200_3060_677_ok 88405)
theorem av_solo_173 : AvS (bankS_3400_4729_1047 130275) 20 4 514491 16 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_3400_4729_1047_ok 130275)
theorem av_solo_174 : AvS (bankS_6000_8346_1848 239365) 45 4 514491 16 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6000_8346_1848_ok 239365)
theorem av_solo_175 : AvS (bankS_10500_14605_3234 439340) 90 4 514491 16 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_10500_14605_3234_ok 439340)
theorem av_solo_176 : AvS (bankS_16500_22951_5082 780445) 160 4 514491 16 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_16500_22951_5082_ok 780445)
theorem av_solo_177 : AvS (bankS_34000_47294_10472 1233275) 280 4 514491 16 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_34000_47294_10472_ok 1233275)
theorem av_solo_178 : AvS (bankS_1000_1391_308 36594) 0 4 514491 20 := mkAv _ _ _ _ _ [2352,2379,2448] (bankS_1000_1391_308_ok 36594)
theorem av_solo_179 : AvS (bankS_1300_1808_400 53628) 4 4 514491 20 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1300_1808_400_ok 53628)
theorem av_solo_180 : AvS (bankS_2200_3060_677 67657) 10 4 514491 20 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2200_3060_677_ok 67657)
theorem av_solo_181 : AvS (bankS_3400_4729_1047 99875) 20 4 514491 20 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_3400_4729_1047_ok 99875)
theorem av_solo_182 : AvS (bankS_6000_8346_1848 183214) 45 4 514491 20 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6000_8346_1848_ok 183214)
theorem av_solo_183 : AvS (bankS_10500_14605_3234 335622) 90 4 514491 20 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_10500_14605_3234_ok 335622)
theorem av_solo_184 : AvS (bankS_16500_22951_5082 593392) 160 4 514491 20 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_16500_22951_5082_ok 593392)
theorem av_solo_185 : AvS (bankS_1000_1391_308 21635) 0 4 514491 26 := mkAv _ _ _ _ _ [2352,2379,2448] (bankS_1000_1391_308_ok 21635)
theorem av_solo_186 : AvS (bankS_1300_1808_400 31085) 4 4 514491 26 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1300_1808_400_ok 31085)
theorem av_solo_187 : AvS (bankS_2200_3060_677 41430) 10 4 514491 26 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2200_3060_677_ok 41430)
theorem av_solo_188 : AvS (bankS_2400_3338_739 78177) 20 4 514491 26 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 78177)
theorem av_solo_189 : AvS (bankS_6000_8346_1848 112297) 45 4 514491 26 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_6000_8346_1848_ok 112297)
theorem av_solo_190 : AvS (bankS_10500_14605_3234 203932) 90 4 514491 26 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_10500_14605_3234_ok 203932)
theorem av_solo_191 : AvS (bankS_16500_22951_5082 352781) 160 4 514491 26 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_16500_22951_5082_ok 352781)
theorem av_solo_192 : AvS (bankS_750_1043_231 16309) 0 4 514491 31 := mkAv _ _ _ _ _ [2353,2384,2448] (bankS_750_1043_231_ok 16309)
theorem av_solo_193 : AvS (bankS_1300_1808_400 19024) 4 4 514491 31 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1300_1808_400_ok 19024)
theorem av_solo_194 : AvS (bankS_1500_2086_462 30890) 10 4 514491 31 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1500_2086_462_ok 30890)
theorem av_solo_195 : AvS (bankS_2400_3338_739 42333) 20 4 514491 31 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 42333)
theorem av_solo_196 : AvS (bankS_4200_5842_1293 80533) 45 4 514491 31 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4200_5842_1293_ok 80533)
theorem av_solo_197 : AvS (bankS_7500_10432_2310 148605) 90 4 514491 31 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 148605)
theorem av_solo_198 : AvS (bankS_12500_17387_3850 259620) 160 4 514491 31 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 259620)
theorem av_solo_199 : AvS (bankS_750_1043_231 8220) 0 4 514491 38 := mkAv _ _ _ _ _ [2354,2389,2448] (bankS_750_1043_231_ok 8220)
theorem av_solo_200 : AvS (bankS_900_1251_277 11611) 4 4 514491 38 := mkAv _ _ _ _ _ [2353,2384,2448] (bankS_900_1251_277_ok 11611)
theorem av_solo_201 : AvS (bankS_1500_2086_462 16187) 10 4 514491 38 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 16187)
theorem av_solo_202 : AvS (bankS_2400_3338_739 24627) 20 4 514491 38 := mkAv _ _ _ _ _ [2351,2374,2447,2448] (bankS_2400_3338_739_ok 24627)
theorem av_solo_203 : AvS (bankS_4200_5842_1293 44376) 45 4 514491 38 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 44376)
theorem av_solo_204 : AvS (bankS_7500_10432_2310 80039) 90 4 514491 38 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 80039)
theorem av_solo_205 : AvS (bankS_12500_17387_3850 135356) 160 4 514491 38 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_12500_17387_3850_ok 135356)
theorem av_solo_206 : AvS (bankS_21000_29211_6468 230188) 280 4 514491 38 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 230188)
theorem av_solo_207 : AvS (bankS_34000_47294_10472 387487) 480 4 514491 38 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_34000_47294_10472_ok 387487)
theorem av_solo_208 : AvS (bankS_550_765_169 6066) 0 4 514491 44 := mkAv _ _ _ _ _ [2356,2400,2448] (bankS_550_765_169_ok 6066)
theorem av_solo_209 : AvS (bankS_900_1251_277 8516) 4 4 514491 44 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_900_1251_277_ok 8516)
theorem av_solo_210 : AvS (bankS_1500_2086_462 12997) 10 4 514491 44 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_1500_2086_462_ok 12997)
theorem av_solo_211 : AvS (bankS_2400_3338_739 20192) 20 4 514491 44 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_2400_3338_739_ok 20192)
theorem av_solo_212 : AvS (bankS_4200_5842_1293 35945) 45 4 514491 44 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 35945)
theorem av_solo_213 : AvS (bankS_7500_10432_2310 64538) 90 4 514491 44 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 64538)
theorem av_solo_214 : AvS (bankS_12500_17387_3850 108445) 160 4 514491 44 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 108445)
theorem av_solo_215 : AvS (bankS_21000_29211_6468 183420) 280 4 514491 44 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 183420)
theorem av_solo_216 : AvS (bankS_34000_47294_10472 303203) 480 4 514491 44 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 303203)
theorem av_solo_217 : AvS (bankS_550_765_169 4864) 0 4 514491 51 := mkAv _ _ _ _ _ [2358,2409,2448] (bankS_550_765_169_ok 4864)
theorem av_solo_218 : AvS (bankS_900_1251_277 7264) 4 4 514491 51 := mkAv _ _ _ _ _ [2355,2393,2448] (bankS_900_1251_277_ok 7264)
theorem av_solo_219 : AvS (bankS_1500_2086_462 11397) 10 4 514491 51 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_1500_2086_462_ok 11397)
theorem av_solo_220 : AvS (bankS_2400_3338_739 17848) 20 4 514491 51 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_2400_3338_739_ok 17848)
theorem av_solo_221 : AvS (bankS_4200_5842_1293 31618) 45 4 514491 51 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 31618)
theorem av_solo_222 : AvS (bankS_7500_10432_2310 56673) 90 4 514491 51 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 56673)
theorem av_solo_223 : AvS (bankS_12500_17387_3850 95000) 160 4 514491 51 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 95000)
theorem av_solo_224 : AvS (bankS_21000_29211_6468 160360) 280 4 514491 51 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 160360)
theorem av_solo_225 : AvS (bankS_34000_47294_10472 263428) 480 4 514491 51 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 263428)
theorem av_solo_226 : AvS (bankS_900_1251_277 30954) 4 5 643114 8 := mkAv _ _ _ _ _ [2352,2379,2448] (bankS_900_1251_277_ok 30954)
theorem av_solo_227 : AvS (bankS_1500_2086_462 43464) 10 5 643114 8 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1500_2086_462_ok 43464)
theorem av_solo_228 : AvS (bankS_2400_3338_739 65556) 20 5 643114 8 := mkAv _ _ _ _ _ [2350,2370,2433,2448] (bankS_2400_3338_739_ok 65556)
theorem av_solo_229 : AvS (bankS_4200_5842_1293 118600) 45 5 643114 8 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_4200_5842_1293_ok 118600)
theorem av_solo_230 : AvS (bankS_7500_10432_2310 214319) 90 5 643114 8 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_7500_10432_2310_ok 214319)
theorem av_solo_231 : AvS (bankS_12500_17387_3850 362962) 160 5 643114 8 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 362962)
theorem av_solo_232 : AvS (bankS_21000_29211_6468 617791) 280 5 643114 8 := mkAv _ _ _ _ _ [2349,2365,2414,2448] (bankS_21000_29211_6468_ok 617791)
theorem av_solo_233 : AvS (bankS_550_765_169 20757) 0 5 643114 13 := mkAv _ _ _ _ _ [2354,2390,2448] (bankS_550_765_169_ok 20757)
theorem av_solo_234 : AvS (bankS_900_1251_277 26254) 4 5 643114 13 := mkAv _ _ _ _ _ [2352,2379,2448] (bankS_900_1251_277_ok 26254)
theorem av_solo_235 : AvS (bankS_1500_2086_462 36934) 10 5 643114 13 := mkAv _ _ _ _ _ [2351,2374,2448] (bankS_1500_2086_462_ok 36934)
theorem av_solo_236 : AvS (bankS_2400_3338_739 55750) 20 5 643114 13 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 55750)
theorem av_solo_237 : AvS (bankS_4200_5842_1293 100834) 45 5 643114 13 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_4200_5842_1293_ok 100834)
theorem av_solo_238 : AvS (bankS_7500_10432_2310 182180) 90 5 643114 13 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_7500_10432_2310_ok 182180)
theorem av_solo_239 : AvS (bankS_12500_17387_3850 308487) 160 5 643114 13 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 308487)
theorem av_solo_240 : AvS (bankS_21000_29211_6468 525011) 280 5 643114 13 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_21000_29211_6468_ok 525011)
theorem av_solo_241 : AvS (bankS_550_765_169 12456) 0 5 643114 25 := mkAv _ _ _ _ _ [2355,2395,2448] (bankS_550_765_169_ok 12456)
theorem av_solo_242 : AvS (bankS_900_1251_277 16095) 4 5 643114 25 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_900_1251_277_ok 16095)
theorem av_solo_243 : AvS (bankS_1500_2086_462 23061) 10 5 643114 25 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 23061)
theorem av_solo_244 : AvS (bankS_2400_3338_739 35052) 20 5 643114 25 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 35052)
theorem av_solo_245 : AvS (bankS_4200_5842_1293 63183) 45 5 643114 25 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4200_5842_1293_ok 63183)
theorem av_solo_246 : AvS (bankS_7500_10432_2310 113979) 90 5 643114 25 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 113979)
theorem av_solo_247 : AvS (bankS_12500_17387_3850 192677) 160 5 643114 25 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 192677)
theorem av_solo_248 : AvS (bankS_21000_29211_6468 327477) 280 5 643114 25 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_21000_29211_6468_ok 327477)
theorem av_solo_249 : AvS (bankS_550_765_169 9634) 0 5 643114 30 := mkAv _ _ _ _ _ [2355,2395,2448] (bankS_550_765_169_ok 9634)
theorem av_solo_250 : AvS (bankS_900_1251_277 12786) 4 5 643114 30 := mkAv _ _ _ _ _ [2353,2384,2448] (bankS_900_1251_277_ok 12786)
theorem av_solo_251 : AvS (bankS_1500_2086_462 18677) 10 5 643114 30 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 18677)
theorem av_solo_252 : AvS (bankS_2400_3338_739 28581) 20 5 643114 30 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 28581)
theorem av_solo_253 : AvS (bankS_4200_5842_1293 51329) 45 5 643114 30 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_4200_5842_1293_ok 51329)
theorem av_solo_254 : AvS (bankS_7500_10432_2310 92460) 90 5 643114 30 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 92460)
theorem av_solo_255 : AvS (bankS_12500_17387_3850 156019) 160 5 643114 30 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_12500_17387_3850_ok 156019)
theorem av_solo_256 : AvS (bankS_21000_29211_6468 264788) 280 5 643114 30 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_21000_29211_6468_ok 264788)
theorem av_solo_257 : AvS (bankS_34000_47294_10472 442331) 480 5 643114 30 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_34000_47294_10472_ok 442331)
theorem av_solo_258 : AvS (bankS_550_765_169 7483) 0 5 643114 35 := mkAv _ _ _ _ _ [2356,2399,2448] (bankS_550_765_169_ok 7483)
theorem av_solo_259 : AvS (bankS_900_1251_277 10329) 4 5 643114 35 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_900_1251_277_ok 10329)
theorem av_solo_260 : AvS (bankS_1500_2086_462 15474) 10 5 643114 35 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 15474)
theorem av_solo_261 : AvS (bankS_2400_3338_739 23879) 20 5 643114 35 := mkAv _ _ _ _ _ [2351,2374,2447,2448] (bankS_2400_3338_739_ok 23879)
theorem av_solo_262 : AvS (bankS_4200_5842_1293 42679) 45 5 643114 35 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 42679)
theorem av_solo_263 : AvS (bankS_7500_10432_2310 76742) 90 5 643114 35 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 76742)
theorem av_solo_264 : AvS (bankS_12500_17387_3850 129195) 160 5 643114 35 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_12500_17387_3850_ok 129195)
theorem av_solo_265 : AvS (bankS_550_765_169 5512) 0 5 643114 43 := mkAv _ _ _ _ _ [2357,2405,2448] (bankS_550_765_169_ok 5512)
theorem av_solo_266 : AvS (bankS_900_1251_277 8081) 4 5 643114 43 := mkAv _ _ _ _ _ [2355,2392,2448] (bankS_900_1251_277_ok 8081)
theorem av_solo_267 : AvS (bankS_1500_2086_462 12536) 10 5 643114 43 := mkAv _ _ _ _ _ [2353,2382,2448] (bankS_1500_2086_462_ok 12536)
theorem av_solo_268 : AvS (bankS_2400_3338_739 19559) 20 5 643114 43 := mkAv _ _ _ _ _ [2352,2377,2448] (bankS_2400_3338_739_ok 19559)
theorem av_solo_269 : AvS (bankS_4200_5842_1293 34727) 45 5 643114 43 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 34727)
theorem av_solo_270 : AvS (bankS_7500_10432_2310 62296) 90 5 643114 43 := mkAv _ _ _ _ _ [2351,2372,2438,2448] (bankS_7500_10432_2310_ok 62296)
theorem av_solo_271 : AvS (bankS_12500_17387_3850 104540) 160 5 643114 43 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_12500_17387_3850_ok 104540)
theorem av_solo_272 : AvS (bankS_21000_29211_6468 176621) 280 5 643114 43 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_21000_29211_6468_ok 176621)
theorem av_solo_273 : AvS (bankS_34000_47294_10472 290930) 480 5 643114 43 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_34000_47294_10472_ok 290930)
theorem av_solo_274 : AvS (bankS_550_765_169 12296) 0 6 771737 7 := mkAv _ _ _ _ _ [2355,2395,2448] (bankS_550_765_169_ok 12296)
theorem av_solo_275 : AvS (bankS_900_1251_277 17662) 4 6 771737 7 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_900_1251_277_ok 17662)
theorem av_solo_276 : AvS (bankS_1500_2086_462 26803) 10 6 771737 7 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 26803)
theorem av_solo_277 : AvS (bankS_2400_3338_739 41457) 20 6 771737 7 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 41457)
theorem av_solo_278 : AvS (bankS_4200_5842_1293 73976) 45 6 771737 7 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4200_5842_1293_ok 73976)
theorem av_solo_279 : AvS (bankS_7500_10432_2310 132970) 90 6 771737 7 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_7500_10432_2310_ok 132970)
theorem av_solo_280 : AvS (bankS_12500_17387_3850 223659) 160 6 771737 7 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 223659)
theorem av_solo_281 : AvS (bankS_21000_29211_6468 378558) 280 6 771737 7 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_21000_29211_6468_ok 378558)
theorem av_solo_282 : AvS (bankS_34000_47294_10472 626999) 480 6 771737 7 := mkAv _ _ _ _ _ [2350,2368,2423,2448] (bankS_34000_47294_10472_ok 626999)
theorem av_solo_283 : AvS (bankS_550_765_169 11765) 0 6 771737 9 := mkAv _ _ _ _ _ [2355,2395,2448] (bankS_550_765_169_ok 11765)
theorem av_solo_284 : AvS (bankS_900_1251_277 16902) 4 6 771737 9 := mkAv _ _ _ _ _ [2353,2383,2448] (bankS_900_1251_277_ok 16902)
theorem av_solo_285 : AvS (bankS_1500_2086_462 25655) 10 6 771737 9 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 25655)
theorem av_solo_286 : AvS (bankS_2400_3338_739 39686) 20 6 771737 9 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 39686)
theorem av_solo_287 : AvS (bankS_4200_5842_1293 70814) 45 6 771737 9 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4200_5842_1293_ok 70814)
theorem av_solo_288 : AvS (bankS_7500_10432_2310 127283) 90 6 771737 9 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 127283)
theorem av_solo_289 : AvS (bankS_12500_17387_3850 214088) 160 6 771737 9 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 214088)
theorem av_solo_290 : AvS (bankS_550_765_169 7889) 0 6 771737 25 := mkAv _ _ _ _ _ [2356,2400,2448] (bankS_550_765_169_ok 7889)
theorem av_solo_291 : AvS (bankS_900_1251_277 11424) 4 6 771737 25 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_900_1251_277_ok 11424)
theorem av_solo_292 : AvS (bankS_1500_2086_462 17469) 10 6 771737 25 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 17469)
theorem av_solo_293 : AvS (bankS_2400_3338_739 27099) 20 6 771737 25 := mkAv _ _ _ _ _ [2351,2374,2447,2448] (bankS_2400_3338_739_ok 27099)
theorem av_solo_294 : AvS (bankS_4200_5842_1293 48282) 45 6 771737 25 := mkAv _ _ _ _ _ [2351,2373,2442,2448] (bankS_4200_5842_1293_ok 48282)
theorem av_solo_295 : AvS (bankS_7500_10432_2310 86724) 90 6 771737 25 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 86724)
theorem av_solo_296 : AvS (bankS_12500_17387_3850 145763) 160 6 771737 25 := mkAv _ _ _ _ _ [2350,2369,2427,2448] (bankS_12500_17387_3850_ok 145763)
theorem av_solo_297 : AvS (bankS_21000_29211_6468 246573) 280 6 771737 25 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_21000_29211_6468_ok 246573)
theorem av_solo_298 : AvS (bankS_34000_47294_10472 407653) 480 6 771737 25 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_34000_47294_10472_ok 407653)
theorem av_solo_299 : AvS (bankS_550_765_169 9387) 0 7 900360 3 := mkAv _ _ _ _ _ [2356,2400,2448] (bankS_550_765_169_ok 9387)
theorem av_solo_300 : AvS (bankS_900_1251_277 13992) 4 7 900360 3 := mkAv _ _ _ _ _ [2354,2388,2448] (bankS_900_1251_277_ok 13992)
theorem av_solo_301 : AvS (bankS_1500_2086_462 21778) 10 7 900360 3 := mkAv _ _ _ _ _ [2352,2378,2448] (bankS_1500_2086_462_ok 21778)
theorem av_solo_302 : AvS (bankS_2400_3338_739 33980) 20 7 900360 3 := mkAv _ _ _ _ _ [2351,2373,2443,2448] (bankS_2400_3338_739_ok 33980)
theorem av_solo_303 : AvS (bankS_4200_5842_1293 60332) 45 7 900360 3 := mkAv _ _ _ _ _ [2350,2369,2429,2448] (bankS_4200_5842_1293_ok 60332)
theorem av_solo_304 : AvS (bankS_7500_10432_2310 108245) 90 7 900360 3 := mkAv _ _ _ _ _ [2350,2369,2428,2448] (bankS_7500_10432_2310_ok 108245)
theorem av_solo_305 : AvS (bankS_12500_17387_3850 181633) 160 7 900360 3 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_12500_17387_3850_ok 181633)
theorem av_solo_306 : AvS (bankS_21000_29211_6468 306827) 280 7 900360 3 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_21000_29211_6468_ok 306827)
theorem av_solo_307 : AvS (bankS_34000_47294_10472 505137) 480 7 900360 3 := mkAv _ _ _ _ _ [2350,2368,2424,2448] (bankS_34000_47294_10472_ok 505137)

end
end Koala6978.Band78A1.RescueSrc
