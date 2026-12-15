import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid
import ProximityPrize.SubmissionLower.Band78A1_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Band window retarget (decision (a), in place): every rescue source is a `PhysicalWindowA` cover at
A = 179594 on [2400, 2500]: 113 triangle covers (`triangleCoverA`) and 95 rectangle covers
(`PhysicalWindowA.Compact.rectangleCover (A := 179594)`). The ends come from iterate5_scripts/rs594.py,
which re-validates all 208 old covers at 179604/[2381,2489]. h = 2399 is NOT covered:
25 sources (av_solo_160..172 except 165,167,168; 193..207) fail the single height 2399 at 179594. -/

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
    (hJ : req.shape.J < 131071 - 2500) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179594 2400 req.reserve)
    (hcov : Cover (Research6969.PhysicalWindowA.Triangular 179594 req) 2500 2400 ends)
    {h : ℕ} (lo : 2400 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (Research6969.PhysicalWindowA.top 179594 req h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179594 2400 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < Research6969.PhysicalWindowA.top 179594 req h := (Nat.zero_le _).trans_lt hwide
  have hpos := Research6969.PhysicalWindowA.triangle_positive 179594 req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  by_contra all
  push Not at all
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank M irr.ne_zero
    hdeg (hsl ▸ sl) hwt hseed hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr sl us hU _ P hP
      rw [RectangularHelperShift.all_axes]; exact all

private theorem avoiding_of_rect_cover (req : Request) (sh : ℕ) (ends : List ℕ)
    (hsh : sh ≤ req.shape.U)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2500) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179594 2400 req.reserve)
    (hcov : Cover (Research6969.PhysicalWindowA.Rectangle 179594 req sh) 2500 2400 ends)
    {h : ℕ} (lo : 2400 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : 2 * req.seed - 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (Research6969.PhysicalWindowA.top 179594 req h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, hrect⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179594 2400 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < Research6969.PhysicalWindowA.top 179594 req h := (Nat.zero_le _).trans_lt hwide
  have hpos := Research6969.PhysicalWindowA.rectangle_positive 179594 req sh hp ha hb (hJ.trans_le (by omega)) (by omega) hrect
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
        ∑ W ∈ range (Research6969.PhysicalWindowA.top 179594 req h),
          HelperAvoidance.debitAt req.shape h (Research6969.PhysicalWindowA.top 179594 req h) W req.jet req.slope req.weight
            (HelperAvoidance.rectSlots (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh))
              (Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed))) <
        KoalaRect.area (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh)) *
          K1_14.shapeSum req.shape (fun q j => Research6969.PhysicalWindowA.top 179594 req h + j - q * (131071 - h)) := by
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
      have hS : ∀ W, HelperAvoidance.debitAt req.shape h (Research6969.PhysicalWindowA.top 179594 req h) W req.jet req.slope req.weight
          (HelperAvoidance.rectSlots (Koala6978.RectHelper.swapBox (HelperWindowIntervals.box req.shape.U sh))
            (Koala6978.RectHelper.swapBox (HelperWindowIntervals.axis req.seed))) =
          HelperAvoidance.debitAt req.shape h (Research6969.PhysicalWindowA.top 179594 req h) W req.jet req.slope req.weight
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
  ∀ {h : ℕ}, 2400 ≤ h → h ≤ 2500 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
    a ≤ jetDegree G → wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw → sd ≤ seedDegree G →
    ∃ Q ∈ evaluated Crt word b.shape (Lower6960.HelperSource.cutoffCount b.shape 179594 h r - 1), ¬ G ∣ Q

private theorem mkAv (b : P1_7.Bank) (r a wt sd : ℕ) (ends : List ℕ) (hb : P3_7_1.BankOK b)
    (hJ : b.shape.J < 131071 - 2500 := by decide) (hU : b.shape.U < K1.p := by decide)
    (hres : 2 * r ≤ b.shape.B := by decide)
    (hw : Lower6960.HelperSource.WidthGuard b 179594 2400 r := by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (hcov : Cover (Research6969.PhysicalWindowA.Triangular 179594 ⟨b, r, a, 1, wt, sd⟩) 2500 2400 ends := by exact _root_.Opt6972FastCover.triangleCoverA (by decide +kernel)) :
    AvS b r a wt sd :=
  fun {_} lo hi {_} Crt word {_} M irr sl us hd hwt hs =>
    avoiding_of_tri_cover ⟨b, r, a, 1, wt, sd⟩ ends hb rfl hJ hU hres hw hcov lo hi Crt word M irr sl us hd hwt hs

abbrev sb82_0 (u : ℕ) : P1_7.Bank := ⟨⟨398, 552, 124, u⟩, 1961852928000, 2657282358⟩
theorem sb82_0_ok (u : ℕ) : P3_7_1.BankOK (sb82_0 u) := bank_ok 398 552 124 u 1961852928000 2657282358 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_1 (u : ℕ) : P1_7.Bank := ⟨⟨398, 552, 124, u⟩, 1961852928000, 2657282358⟩
theorem sb82_1_ok (u : ℕ) : P3_7_1.BankOK (sb82_1 u) := bank_ok 398 552 124 u 1961852928000 2657282358 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_2 (u : ℕ) : P1_7.Bank := ⟨⟨402, 558, 125, u⟩, 2018378514432, 2768333246⟩
theorem sb82_2_ok (u : ℕ) : P3_7_1.BankOK (sb82_2 u) := bank_ok 402 558 125 u 2018378514432 2768333246 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_3 (u : ℕ) : P1_7.Bank := ⟨⟨398, 552, 124, u⟩, 1961852928000, 2657282358⟩
theorem sb82_3_ok (u : ℕ) : P3_7_1.BankOK (sb82_3 u) := bank_ok 398 552 124 u 1961852928000 2657282358 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_4 (u : ℕ) : P1_7.Bank := ⟨⟨402, 558, 125, u⟩, 2018378514432, 2768333246⟩
theorem sb82_4_ok (u : ℕ) : P3_7_1.BankOK (sb82_4 u) := bank_ok 402 558 125 u 2018378514432 2768333246 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_5 (u : ℕ) : P1_7.Bank := ⟨⟨497, 690, 155, u⟩, 3814213025792, 6468159093⟩
theorem sb82_5_ok (u : ℕ) : P3_7_1.BankOK (sb82_5 u) := bank_ok 497 690 155 u 3814213025792 6468159093 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_6 (u : ℕ) : P1_7.Bank := ⟨⟨500, 694, 156, u⟩, 3884689915904, 6622323068⟩
theorem sb82_6_ok (u : ℕ) : P3_7_1.BankOK (sb82_6 u) := bank_ok 500 694 156 u 3884689915904 6622323068 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_7 (u : ℕ) : P1_7.Bank := ⟨⟨503, 698, 157, u⟩, 3956029259776, 6779224747⟩
theorem sb82_7_ok (u : ℕ) : P3_7_1.BankOK (sb82_7 u) := bank_ok 503 698 157 u 3956029259776 6779224747 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_8 (u : ℕ) : P1_7.Bank := ⟨⟨506, 702, 158, u⟩, 4028236300288, 6938896290⟩
theorem sb82_8_ok (u : ℕ) : P3_7_1.BankOK (sb82_8 u) := bank_ok 506 702 158 u 4028236300288 6938896290 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_9 (u : ℕ) : P1_7.Bank := ⟨⟨507, 704, 158, u⟩, 4046075723776, 7002680465⟩
theorem sb82_9_ok (u : ℕ) : P3_7_1.BankOK (sb82_9 u) := bank_ok 507 704 158 u 4046075723776 7002680465 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_10 (u : ℕ) : P1_7.Bank := ⟨⟨502, 697, 157, u⟩, 3938446999552, 6748035468⟩
theorem sb82_10_ok (u : ℕ) : P3_7_1.BankOK (sb82_10 u) := bank_ok 502 697 157 u 3938446999552 6748035468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_11 (u : ℕ) : P1_7.Bank := ⟨⟨502, 697, 157, u⟩, 3938446999552, 6748035468⟩
theorem sb82_11_ok (u : ℕ) : P3_7_1.BankOK (sb82_11 u) := bank_ok 502 697 157 u 3938446999552 6748035468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_12 (u : ℕ) : P1_7.Bank := ⟨⟨502, 697, 157, u⟩, 3938446999552, 6748035468⟩
theorem sb82_12_ok (u : ℕ) : P3_7_1.BankOK (sb82_12 u) := bank_ok 502 697 157 u 3938446999552 6748035468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_13 (u : ℕ) : P1_7.Bank := ⟨⟨502, 697, 157, u⟩, 3938446999552, 6748035468⟩
theorem sb82_13_ok (u : ℕ) : P3_7_1.BankOK (sb82_13 u) := bank_ok 502 697 157 u 3938446999552 6748035468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_14 (u : ℕ) : P1_7.Bank := ⟨⟨611, 849, 189, u⟩, 7031055974400, 14689415835⟩
theorem sb82_14_ok (u : ℕ) : P3_7_1.BankOK (sb82_14 u) := bank_ok 611 849 189 u 7031055974400 14689415835 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_15 (u : ℕ) : P1_7.Bank := ⟨⟨611, 849, 189, u⟩, 7031055974400, 14689415835⟩
theorem sb82_15_ok (u : ℕ) : P3_7_1.BankOK (sb82_15 u) := bank_ok 611 849 189 u 7031055974400 14689415835 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_16 (u : ℕ) : P1_7.Bank := ⟨⟨611, 849, 189, u⟩, 7031055974400, 14689415835⟩
theorem sb82_16_ok (u : ℕ) : P3_7_1.BankOK (sb82_16 u) := bank_ok 611 849 189 u 7031055974400 14689415835 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_17 (u : ℕ) : P1_7.Bank := ⟨⟨606, 842, 189, u⟩, 6902926540800, 14303350750⟩
theorem sb82_17_ok (u : ℕ) : P3_7_1.BankOK (sb82_17 u) := bank_ok 606 842 189 u 6902926540800 14303350750 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_18 (u : ℕ) : P1_7.Bank := ⟨⟨606, 842, 189, u⟩, 6902926540800, 14303350750⟩
theorem sb82_18_ok (u : ℕ) : P3_7_1.BankOK (sb82_18 u) := bank_ok 606 842 189 u 6902926540800 14303350750 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_19 (u : ℕ) : P1_7.Bank := ⟨⟨607, 844, 190, u⟩, 6956056051712, 14471847262⟩
theorem sb82_19_ok (u : ℕ) : P3_7_1.BankOK (sb82_19 u) := bank_ok 607 844 190 u 6956056051712 14471847262 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_20 (u : ℕ) : P1_7.Bank := ⟨⟨597, 829, 186, u⟩, 6595520757760, 13437747931⟩
theorem sb82_20_ok (u : ℕ) : P3_7_1.BankOK (sb82_20 u) := bank_ok 597 829 186 u 6595520757760 13437747931 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_21 (u : ℕ) : P1_7.Bank := ⟨⟨605, 840, 187, u⟩, 6822502072320, 14078056027⟩
theorem sb82_21_ok (u : ℕ) : P3_7_1.BankOK (sb82_21 u) := bank_ok 605 840 187 u 6822502072320 14078056027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_22 (u : ℕ) : P1_7.Bank := ⟨⟨612, 850, 189, u⟩, 7056831283200, 14745140650⟩
theorem sb82_22_ok (u : ℕ) : P3_7_1.BankOK (sb82_22 u) := bank_ok 612 850 189 u 7056831283200 14745140650 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_23 (u : ℕ) : P1_7.Bank := ⟨⟨607, 843, 189, u⟩, 6928452812800, 14358074740⟩
theorem sb82_23_ok (u : ℕ) : P3_7_1.BankOK (sb82_23 u) := bank_ok 607 843 189 u 6928452812800 14358074740 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_24 (u : ℕ) : P1_7.Bank := ⟨⟨600, 833, 188, u⟩, 6723913383936, 13760725006⟩
theorem sb82_24_ok (u : ℕ) : P3_7_1.BankOK (sb82_24 u) := bank_ok 600 833 188 u 6723913383936 13760725006 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_25 (u : ℕ) : P1_7.Bank := ⟨⟨600, 833, 188, u⟩, 6723913383936, 13760725006⟩
theorem sb82_25_ok (u : ℕ) : P3_7_1.BankOK (sb82_25 u) := bank_ok 600 833 188 u 6723913383936 13760725006 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_26 (u : ℕ) : P1_7.Bank := ⟨⟨604, 839, 188, u⟩, 6824688353280, 14082177151⟩
theorem sb82_26_ok (u : ℕ) : P3_7_1.BankOK (sb82_26 u) := bank_ok 604 839 188 u 6824688353280 14082177151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_27 (u : ℕ) : P1_7.Bank := ⟨⟨604, 839, 188, u⟩, 6824688353280, 14082177151⟩
theorem sb82_27_ok (u : ℕ) : P3_7_1.BankOK (sb82_27 u) := bank_ok 604 839 188 u 6824688353280 14082177151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_28 (u : ℕ) : P1_7.Bank := ⟨⟨604, 839, 188, u⟩, 6824688353280, 14082177151⟩
theorem sb82_28_ok (u : ℕ) : P3_7_1.BankOK (sb82_28 u) := bank_ok 604 839 188 u 6824688353280 14082177151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_29 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1041, 233, u⟩, 13028066328576, 33282397750⟩
theorem sb82_29_ok (u : ℕ) : P3_7_1.BankOK (sb82_29 u) := bank_ok 750 1041 233 u 13028066328576 33282397750 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_30 (u : ℕ) : P1_7.Bank := ⟨⟨764, 1062, 237, u⟩, 13754465779712, 35962463485⟩
theorem sb82_30_ok (u : ℕ) : P3_7_1.BankOK (sb82_30 u) := bank_ok 764 1062 237 u 13754465779712 35962463485 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_31 (u : ℕ) : P1_7.Bank := ⟨⟨764, 1062, 237, u⟩, 13754465779712, 35962463485⟩
theorem sb82_31_ok (u : ℕ) : P3_7_1.BankOK (sb82_31 u) := bank_ok 764 1062 237 u 13754465779712 35962463485 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_32 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1041, 234, u⟩, 13070240317440, 33392880041⟩
theorem sb82_32_ok (u : ℕ) : P3_7_1.BankOK (sb82_32 u) := bank_ok 750 1041 234 u 13070240317440 33392880041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_33 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1041, 235, u⟩, 13112340643840, 33503202962⟩
theorem sb82_33_ok (u : ℕ) : P3_7_1.BankOK (sb82_33 u) := bank_ok 750 1041 235 u 13112340643840 33503202962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_34 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1041, 235, u⟩, 13112340643840, 33503202962⟩
theorem sb82_34_ok (u : ℕ) : P3_7_1.BankOK (sb82_34 u) := bank_ok 750 1041 235 u 13112340643840 33503202962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_35 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1041, 235, u⟩, 13112340643840, 33503202962⟩
theorem sb82_35_ok (u : ℕ) : P3_7_1.BankOK (sb82_35 u) := bank_ok 750 1041 235 u 13112340643840 33503202962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_36 (u : ℕ) : P1_7.Bank := ⟨⟨940, 1308, 294, u⟩, 25747926548480, 83091864645⟩
theorem sb82_36_ok (u : ℕ) : P3_7_1.BankOK (sb82_36 u) := bank_ok 940 1308 294 u 25747926548480 83091864645 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_37 (u : ℕ) : P1_7.Bank := ⟨⟨981, 1367, 301, u⟩, 28839211696128, 97532583893⟩
theorem sb82_37_ok (u : ℕ) : P3_7_1.BankOK (sb82_37 u) := bank_ok 981 1367 301 u 28839211696128 97532583893 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_38 (u : ℕ) : P1_7.Bank := ⟨⟨934, 1299, 292, u⟩, 25250769928192, 80836883857⟩
theorem sb82_38_ok (u : ℕ) : P3_7_1.BankOK (sb82_38 u) := bank_ok 934 1299 292 u 25250769928192 80836883857 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_39 (u : ℕ) : P1_7.Bank := ⟨⟨964, 1342, 299, u⟩, 27592923545600, 91433951646⟩
theorem sb82_39_ok (u : ℕ) : P3_7_1.BankOK (sb82_39 u) := bank_ok 964 1342 299 u 27592923545600 91433951646 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_40 (u : ℕ) : P1_7.Bank := ⟨⟨946, 1316, 293, u⟩, 26050325905408, 84515449056⟩
theorem sb82_40_ok (u : ℕ) : P3_7_1.BankOK (sb82_40 u) := bank_ok 946 1316 293 u 26050325905408 84515449056 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_41 (u : ℕ) : P1_7.Bank := ⟨⟨953, 1326, 295, u⟩, 26620465250304, 87057787741⟩
theorem sb82_41_ok (u : ℕ) : P3_7_1.BankOK (sb82_41 u) := bank_ok 953 1326 295 u 26620465250304 87057787741 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_42 (u : ℕ) : P1_7.Bank := ⟨⟨953, 1326, 295, u⟩, 26620465250304, 87057787741⟩
theorem sb82_42_ok (u : ℕ) : P3_7_1.BankOK (sb82_42 u) := bank_ok 953 1326 295 u 26620465250304 87057787741 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_43 (u : ℕ) : P1_7.Bank := ⟨⟨953, 1326, 295, u⟩, 26620465250304, 87057787741⟩
theorem sb82_43_ok (u : ℕ) : P3_7_1.BankOK (sb82_43 u) := bank_ok 953 1326 295 u 26620465250304 87057787741 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_44 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1284, 289, u⟩, 24517093621760, 77249955616⟩
theorem sb82_44_ok (u : ℕ) : P3_7_1.BankOK (sb82_44 u) := bank_ok 925 1284 289 u 24517093621760 77249955616 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_45 (u : ℕ) : P1_7.Bank := ⟨⟨934, 1299, 292, u⟩, 25250769928192, 80836883857⟩
theorem sb82_45_ok (u : ℕ) : P3_7_1.BankOK (sb82_45 u) := bank_ok 934 1299 292 u 25250769928192 80836883857 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_46 (u : ℕ) : P1_7.Bank := ⟨⟨941, 1309, 294, u⟩, 25809328537600, 83296545380⟩
theorem sb82_46_ok (u : ℕ) : P3_7_1.BankOK (sb82_46 u) := bank_ok 941 1309 294 u 25809328537600 83296545380 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_47 (u : ℕ) : P1_7.Bank := ⟨⟨937, 1303, 293, u⟩, 25498540834816, 81857392655⟩
theorem sb82_47_ok (u : ℕ) : P3_7_1.BankOK (sb82_47 u) := bank_ok 937 1303 293 u 25498540834816 81857392655 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_48 (u : ℕ) : P1_7.Bank := ⟨⟨937, 1303, 293, u⟩, 25498540834816, 81857392655⟩
theorem sb82_48_ok (u : ℕ) : P3_7_1.BankOK (sb82_48 u) := bank_ok 937 1303 293 u 25498540834816 81857392655 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_49 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1284, 290, u⟩, 24581089525760, 77456779878⟩
theorem sb82_49_ok (u : ℕ) : P3_7_1.BankOK (sb82_49 u) := bank_ok 925 1284 290 u 24581089525760 77456779878 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_50 (u : ℕ) : P1_7.Bank := ⟨⟨941, 1309, 294, u⟩, 25809328537600, 83296545380⟩
theorem sb82_50_ok (u : ℕ) : P3_7_1.BankOK (sb82_50 u) := bank_ok 941 1309 294 u 25809328537600 83296545380 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_51 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1284, 290, u⟩, 24581089525760, 77456779878⟩
theorem sb82_51_ok (u : ℕ) : P3_7_1.BankOK (sb82_51 u) := bank_ok 925 1284 290 u 24581089525760 77456779878 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_52 (u : ℕ) : P1_7.Bank := ⟨⟨941, 1309, 294, u⟩, 25809328537600, 83296545380⟩
theorem sb82_52_ok (u : ℕ) : P3_7_1.BankOK (sb82_52 u) := bank_ok 941 1309 294 u 25809328537600 83296545380 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_53 (u : ℕ) : P1_7.Bank := ⟨⟨941, 1309, 294, u⟩, 25809328537600, 83296545380⟩
theorem sb82_53_ok (u : ℕ) : P3_7_1.BankOK (sb82_53 u) := bank_ok 941 1309 294 u 25809328537600 83296545380 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_54 (u : ℕ) : P1_7.Bank := ⟨⟨941, 1309, 294, u⟩, 25809328537600, 83296545380⟩
theorem sb82_54_ok (u : ℕ) : P3_7_1.BankOK (sb82_54 u) := bank_ok 941 1309 294 u 25809328537600 83296545380 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_55 (u : ℕ) : P1_7.Bank := ⟨⟨946, 1316, 296, u⟩, 26251563368448, 85185131027⟩
theorem sb82_55_ok (u : ℕ) : P3_7_1.BankOK (sb82_55 u) := bank_ok 946 1316 296 u 26251563368448 85185131027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_56 (u : ℕ) : P1_7.Bank := ⟨⟨946, 1316, 296, u⟩, 26251563368448, 85185131027⟩
theorem sb82_56_ok (u : ℕ) : P3_7_1.BankOK (sb82_56 u) := bank_ok 946 1316 296 u 26251563368448 85185131027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_57 (u : ℕ) : P1_7.Bank := ⟨⟨946, 1316, 296, u⟩, 26251563368448, 85185131027⟩
theorem sb82_57_ok (u : ℕ) : P3_7_1.BankOK (sb82_57 u) := bank_ok 946 1316 296 u 26251563368448 85185131027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_58 (u : ℕ) : P1_7.Bank := ⟨⟨1221, 1700, 378, u⟩, 55930830716928, 234772834699⟩
theorem sb82_58_ok (u : ℕ) : P3_7_1.BankOK (sb82_58 u) := bank_ok 1221 1700 378 u 55930830716928 234772834699 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_59 (u : ℕ) : P1_7.Bank := ⟨⟨1150, 1596, 361, u⟩, 47234595160064, 184876651925⟩
theorem sb82_59_ok (u : ℕ) : P3_7_1.BankOK (sb82_59 u) := bank_ok 1150 1596 361 u 47234595160064 184876651925 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_60 (u : ℕ) : P1_7.Bank := ⟨⟨1150, 1596, 361, u⟩, 47234595160064, 184876651925⟩
theorem sb82_60_ok (u : ℕ) : P3_7_1.BankOK (sb82_60 u) := bank_ok 1150 1596 361 u 47234595160064 184876651925 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_61 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1942, 437, u⟩, 84797233561600, 403283052789⟩
theorem sb82_61_ok (u : ℕ) : P3_7_1.BankOK (sb82_61 u) := bank_ok 1400 1942 437 u 84797233561600 403283052789 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_62 (u : ℕ) : P1_7.Bank := ⟨⟨1458, 2030, 451, u⟩, 95112079605760, 476661141892⟩
theorem sb82_62_ok (u : ℕ) : P3_7_1.BankOK (sb82_62 u) := bank_ok 1458 2030 451 u 95112079605760 476661141892 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_63 (u : ℕ) : P1_7.Bank := ⟨⟨1458, 2030, 451, u⟩, 95112079605760, 476661141892⟩
theorem sb82_63_ok (u : ℕ) : P3_7_1.BankOK (sb82_63 u) := bank_ok 1458 2030 451 u 95112079605760 476661141892 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_64 (u : ℕ) : P1_7.Bank := ⟨⟨1430, 1991, 448, u⟩, 90609976344576, 445484772669⟩
theorem sb82_64_ok (u : ℕ) : P3_7_1.BankOK (sb82_64 u) := bank_ok 1430 1991 448 u 90609976344576 445484772669 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_65 (u : ℕ) : P1_7.Bank := ⟨⟨1430, 1991, 449, u⟩, 90762726604800, 446255382532⟩
theorem sb82_65_ok (u : ℕ) : P3_7_1.BankOK (sb82_65 u) := bank_ok 1430 1991 449 u 90762726604800 446255382532 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_66 (u : ℕ) : P1_7.Bank := ⟨⟨1430, 1991, 449, u⟩, 90762726604800, 446255382532⟩
theorem sb82_66_ok (u : ℕ) : P3_7_1.BankOK (sb82_66 u) := bank_ok 1430 1991 449 u 90762726604800 446255382532 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_67 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 468, u⟩, 106429647421440, 554712899994⟩
theorem sb82_67_ok (u : ℕ) : P3_7_1.BankOK (sb82_67 u) := bank_ok 1514 2109 468 u 106429647421440 554712899994 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_68 (u : ℕ) : P1_7.Bank := ⟨⟨1486, 2070, 460, u⟩, 100747793137664, 515413347667⟩
theorem sb82_68_ok (u : ℕ) : P3_7_1.BankOK (sb82_68 u) := bank_ok 1486 2070 460 u 100747793137664 515413347667 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_69 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 468, u⟩, 106429647421440, 554712899994⟩
theorem sb82_69_ok (u : ℕ) : P3_7_1.BankOK (sb82_69 u) := bank_ok 1514 2109 468 u 106429647421440 554712899994 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_70 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 464, u⟩, 105739477319680, 551025534732⟩
theorem sb82_70_ok (u : ℕ) : P3_7_1.BankOK (sb82_70 u) := bank_ok 1514 2109 464 u 105739477319680 551025534732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_71 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 464, u⟩, 105739477319680, 551025534732⟩
theorem sb82_71_ok (u : ℕ) : P3_7_1.BankOK (sb82_71 u) := bank_ok 1514 2109 464 u 105739477319680 551025534732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_72 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 464, u⟩, 105739477319680, 551025534732⟩
theorem sb82_72_ok (u : ℕ) : P3_7_1.BankOK (sb82_72 u) := bank_ok 1514 2109 464 u 105739477319680 551025534732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_73 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 464, u⟩, 105739477319680, 551025534732⟩
theorem sb82_73_ok (u : ℕ) : P3_7_1.BankOK (sb82_73 u) := bank_ok 1514 2109 464 u 105739477319680 551025534732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_74 (u : ℕ) : P1_7.Bank := ⟨⟨1514, 2109, 464, u⟩, 105739477319680, 551025534732⟩
theorem sb82_74_ok (u : ℕ) : P3_7_1.BankOK (sb82_74 u) := bank_ok 1514 2109 464 u 105739477319680 551025534732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_75 (u : ℕ) : P1_7.Bank := ⟨⟨1458, 2031, 457, u⟩, 96067630923776, 482338159572⟩
theorem sb82_75_ok (u : ℕ) : P3_7_1.BankOK (sb82_75 u) := bank_ok 1458 2031 457 u 96067630923776 482338159572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_76 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 433, u⟩, 84209337368576, 401081274913⟩
theorem sb82_76_ok (u : ℕ) : P3_7_1.BankOK (sb82_76 u) := bank_ok 1400 1943 433 u 84209337368576 401081274913 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_77 (u : ℕ) : P1_7.Bank := ⟨⟨1486, 2070, 460, u⟩, 100747793137664, 515413347667⟩
theorem sb82_77_ok (u : ℕ) : P3_7_1.BankOK (sb82_77 u) := bank_ok 1486 2070 460 u 100747793137664 515413347667 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_78 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 440, u⟩, 85236708802560, 406099590988⟩
theorem sb82_78_ok (u : ℕ) : P3_7_1.BankOK (sb82_78 u) := bank_ok 1400 1943 440 u 85236708802560 406099590988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_79 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 440, u⟩, 85236708802560, 406099590988⟩
theorem sb82_79_ok (u : ℕ) : P3_7_1.BankOK (sb82_79 u) := bank_ok 1400 1943 440 u 85236708802560 406099590988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_80 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 438, u⟩, 84943862235136, 404668562780⟩
theorem sb82_80_ok (u : ℕ) : P3_7_1.BankOK (sb82_80 u) := bank_ok 1400 1943 438 u 84943862235136 404668562780 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_81 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 440, u⟩, 85236708802560, 406099590988⟩
theorem sb82_81_ok (u : ℕ) : P3_7_1.BankOK (sb82_81 u) := bank_ok 1400 1943 440 u 85236708802560 406099590988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_82 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 440, u⟩, 85236708802560, 406099590988⟩
theorem sb82_82_ok (u : ℕ) : P3_7_1.BankOK (sb82_82 u) := bank_ok 1400 1943 440 u 85236708802560 406099590988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_83 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 440, u⟩, 85236708802560, 406099590988⟩
theorem sb82_83_ok (u : ℕ) : P3_7_1.BankOK (sb82_83 u) := bank_ok 1400 1943 440 u 85236708802560 406099590988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_84 (u : ℕ) : P1_7.Bank := ⟨⟨1458, 2031, 457, u⟩, 96067630923776, 482338159572⟩
theorem sb82_84_ok (u : ℕ) : P3_7_1.BankOK (sb82_84 u) := bank_ok 1458 2031 457 u 96067630923776 482338159572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_85 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 438, u⟩, 84943862235136, 404668562780⟩
theorem sb82_85_ok (u : ℕ) : P3_7_1.BankOK (sb82_85 u) := bank_ok 1400 1943 438 u 84943862235136 404668562780 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_86 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1943, 438, u⟩, 84943862235136, 404668562780⟩
theorem sb82_86_ok (u : ℕ) : P3_7_1.BankOK (sb82_86 u) := bank_ok 1400 1943 438 u 84943862235136 404668562780 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_87 (u : ℕ) : P1_7.Bank := ⟨⟨1700, 2360, 534, u⟩, 152461294960640, 882656914708⟩
theorem sb82_87_ok (u : ℕ) : P3_7_1.BankOK (sb82_87 u) := bank_ok 1700 2360 534 u 152461294960640 882656914708 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_88 (u : ℕ) : P1_7.Bank := ⟨⟨1700, 2360, 534, u⟩, 152461294960640, 882656914708⟩
theorem sb82_88_ok (u : ℕ) : P3_7_1.BankOK (sb82_88 u) := bank_ok 1700 2360 534 u 152461294960640 882656914708 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_89 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2844, 643, u⟩, 266926432976896, 1859234324436⟩
theorem sb82_89_ok (u : ℕ) : P3_7_1.BankOK (sb82_89 u) := bank_ok 2050 2844 643 u 266926432976896 1859234324436 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_90 (u : ℕ) : P1_7.Bank := ⟨⟨2093, 2915, 656, u⟩, 283905369047040, 2044445545831⟩
theorem sb82_90_ok (u : ℕ) : P3_7_1.BankOK (sb82_90 u) := bank_ok 2093 2915 656 u 283905369047040 2044445545831 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_91 (u : ℕ) : P1_7.Bank := ⟨⟨2175, 3031, 674, u⟩, 315844145971200, 2367485063945⟩
theorem sb82_91_ok (u : ℕ) : P3_7_1.BankOK (sb82_91 u) := bank_ok 2175 3031 674 u 315844145971200 2367485063945 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_92 (u : ℕ) : P1_7.Bank := ⟨⟨2134, 2973, 661, u⟩, 298228810252288, 2191260541098⟩
theorem sb82_92_ok (u : ℕ) : P3_7_1.BankOK (sb82_92 u) := bank_ok 2134 2973 661 u 298228810252288 2191260541098 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_93 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2845, 643, u⟩, 266926432976896, 1861341293440⟩
theorem sb82_93_ok (u : ℕ) : P3_7_1.BankOK (sb82_93 u) := bank_ok 2050 2845 643 u 266926432976896 1861341293440 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_94 (u : ℕ) : P1_7.Bank := ⟨⟨2216, 3089, 679, u⟩, 331184943923200, 2530975897935⟩
theorem sb82_94_ok (u : ℕ) : P3_7_1.BankOK (sb82_94 u) := bank_ok 2216 3089 679 u 331184943923200 2530975897935 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_95 (u : ℕ) : P1_7.Bank := ⟨⟨2216, 3089, 686, u⟩, 333771206033408, 2551241600421⟩
theorem sb82_95_ok (u : ℕ) : P3_7_1.BankOK (sb82_95 u) := bank_ok 2216 3089 686 u 333771206033408 2551241600421 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_96 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2846, 643, u⟩, 266926432976896, 1863449888222⟩
theorem sb82_96_ok (u : ℕ) : P3_7_1.BankOK (sb82_96 u) := bank_ok 2050 2846 643 u 266926432976896 1863449888222 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_97 (u : ℕ) : P1_7.Bank := ⟨⟨2450, 3399, 765, u⟩, 453924150312960, 3778203526021⟩
theorem sb82_97_ok (u : ℕ) : P3_7_1.BankOK (sb82_97 u) := bank_ok 2450 3399 765 u 453924150312960 3778203526021 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_98 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4092, 908, u⟩, 783588649598976, 7846189894033⟩
theorem sb82_98_ok (u : ℕ) : P3_7_1.BankOK (sb82_98 u) := bank_ok 2950 4092 908 u 783588649598976 7846189894033 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_99 (u : ℕ) : P1_7.Bank := ⟨⟨3034, 4228, 944, u⟩, 859423620464640, 8984957588292⟩
theorem sb82_99_ok (u : ℕ) : P3_7_1.BankOK (sb82_99 u) := bank_ok 3034 4228 944 u 859423620464640 8984957588292 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_100 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4092, 921, u⟩, 792076684099584, 7933316644747⟩
theorem sb82_100_ok (u : ℕ) : P3_7_1.BankOK (sb82_100 u) := bank_ok 2950 4092 921 u 792076684099584 7933316644747 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_101 (u : ℕ) : P1_7.Bank := ⟨⟨3034, 4228, 944, u⟩, 859423620464640, 8984957588292⟩
theorem sb82_101_ok (u : ℕ) : P3_7_1.BankOK (sb82_101 u) := bank_ok 3034 4228 944 u 859423620464640 8984957588292 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_102 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4092, 921, u⟩, 792076684099584, 7933316644747⟩
theorem sb82_102_ok (u : ℕ) : P3_7_1.BankOK (sb82_102 u) := bank_ok 2950 4092 921 u 792076684099584 7933316644747 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_103 (u : ℕ) : P1_7.Bank := ⟨⟨3034, 4228, 944, u⟩, 859423620464640, 8984957588292⟩
theorem sb82_103_ok (u : ℕ) : P3_7_1.BankOK (sb82_103 u) := bank_ok 3034 4228 944 u 859423620464640 8984957588292 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_104 (u : ℕ) : P1_7.Bank := ⟨⟨3034, 4228, 944, u⟩, 859423620464640, 8984957588292⟩
theorem sb82_104_ok (u : ℕ) : P3_7_1.BankOK (sb82_104 u) := bank_ok 3034 4228 944 u 859423620464640 8984957588292 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_105 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4092, 929, u⟩, 797275640299520, 7986725719167⟩
theorem sb82_105_ok (u : ℕ) : P3_7_1.BankOK (sb82_105 u) := bank_ok 2950 4092 929 u 797275640299520 7986725719167 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_106 (u : ℕ) : P1_7.Bank := ⟨⟨3129, 4362, 973, u⟩, 942254459453440, 10171244739139⟩
theorem sb82_106_ok (u : ℕ) : P3_7_1.BankOK (sb82_106 u) := bank_ok 3129 4362 973 u 942254459453440 10171244739139 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_107 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 4995, 1124, u⟩, 1439144804352000, 17604476542607⟩
theorem sb82_107_ok (u : ℕ) : P3_7_1.BankOK (sb82_107 u) := bank_ok 3600 4995 1124 u 1439144804352000 17604476542607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_108 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 4996, 1124, u⟩, 1439144804352000, 17615834617607⟩
theorem sb82_108_ok (u : ℕ) : P3_7_1.BankOK (sb82_108 u) := bank_ok 3600 4996 1124 u 1439144804352000 17615834617607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_109 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5965, 1342, u⟩, 2451176550563840, 35787962913783⟩
theorem sb82_109_ok (u : ℕ) : P3_7_1.BankOK (sb82_109 u) := bank_ok 4300 5965 1342 u 2451176550563840 35787962913783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_110 (u : ℕ) : P1_7.Bank := ⟨⟨4422, 6163, 1375, u⟩, 2658277032722432, 40515678654738⟩
theorem sb82_110_ok (u : ℕ) : P3_7_1.BankOK (sb82_110 u) := bank_ok 4422 6163 1375 u 2658277032722432 40515678654738 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_111 (u : ℕ) : P1_7.Bank := ⟨⟨4422, 6163, 1375, u⟩, 2658277032722432, 40515678654738⟩
theorem sb82_111_ok (u : ℕ) : P3_7_1.BankOK (sb82_111 u) := bank_ok 4422 6163 1375 u 2658277032722432 40515678654738 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_112 (u : ℕ) : P1_7.Bank := ⟨⟨4422, 6163, 1375, u⟩, 2658277032722432, 40515678654738⟩
theorem sb82_112_ok (u : ℕ) : P3_7_1.BankOK (sb82_112 u) := bank_ok 4422 6163 1375 u 2658277032722432 40515678654738 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_113 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5965, 1342, u⟩, 2451176550563840, 35787962913783⟩
theorem sb82_113_ok (u : ℕ) : P3_7_1.BankOK (sb82_113 u) := bank_ok 4300 5965 1342 u 2451176550563840 35787962913783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_114 (u : ℕ) : P1_7.Bank := ⟨⟨4422, 6163, 1375, u⟩, 2658277032722432, 40515678654738⟩
theorem sb82_114_ok (u : ℕ) : P3_7_1.BankOK (sb82_114 u) := bank_ok 4422 6163 1375 u 2658277032722432 40515678654738 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_115 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5965, 1342, u⟩, 2451176550563840, 35787962913783⟩
theorem sb82_115_ok (u : ℕ) : P3_7_1.BankOK (sb82_115 u) := bank_ok 4300 5965 1342 u 2451176550563840 35787962913783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_116 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5966, 1342, u⟩, 2451176550563840, 35807297977343⟩
theorem sb82_116_ok (u : ℕ) : P3_7_1.BankOK (sb82_116 u) := bank_ok 4300 5966 1342 u 2451176550563840 35807297977343 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_117 (u : ℕ) : P1_7.Bank := ⟨⟨4422, 6164, 1387, u⟩, 2675826464653312, 40811444930940⟩
theorem sb82_117_ok (u : ℕ) : P3_7_1.BankOK (sb82_117 u) := bank_ok 4422 6164 1387 u 2675826464653312 40811444930940 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_118 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5966, 1342, u⟩, 2451176550563840, 35807297977343⟩
theorem sb82_118_ok (u : ℕ) : P3_7_1.BankOK (sb82_118 u) := bank_ok 4300 5966 1342 u 2451176550563840 35807297977343 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_119 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5966, 1342, u⟩, 2451176550563840, 35807297977343⟩
theorem sb82_119_ok (u : ℕ) : P3_7_1.BankOK (sb82_119 u) := bank_ok 4300 5966 1342 u 2451176550563840 35807297977343 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_120 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5966, 1342, u⟩, 2451176550563840, 35807297977343⟩
theorem sb82_120_ok (u : ℕ) : P3_7_1.BankOK (sb82_120 u) := bank_ok 4300 5966 1342 u 2451176550563840 35807297977343 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_121 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5966, 1354, u⟩, 2467745301790720, 36055554329411⟩
theorem sb82_121_ok (u : ℕ) : P3_7_1.BankOK (sb82_121 u) := bank_ok 4300 5966 1354 u 2467745301790720 36055554329411 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_122 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5966, 1354, u⟩, 2467745301790720, 36055554329411⟩
theorem sb82_122_ok (u : ℕ) : P3_7_1.BankOK (sb82_122 u) := bank_ok 4300 5966 1354 u 2467745301790720 36055554329411 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_123 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5967, 1343, u⟩, 2452559595831296, 35847368425310⟩
theorem sb82_123_ok (u : ℕ) : P3_7_1.BankOK (sb82_123 u) := bank_ok 4300 5967 1343 u 2452559595831296 35847368425310 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_124 (u : ℕ) : P1_7.Bank := ⟨⟨4473, 6237, 1392, u⟩, 2752995684253696, 42507872365018⟩
theorem sb82_124_ok (u : ℕ) : P3_7_1.BankOK (sb82_124 u) := bank_ok 4473 6237 1392 u 2752995684253696 42507872365018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_125 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5967, 1354, u⟩, 2467745301790720, 36075035435411⟩
theorem sb82_125_ok (u : ℕ) : P3_7_1.BankOK (sb82_125 u) := bank_ok 4300 5967 1354 u 2467745301790720 36075035435411 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_126 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5968, 1343, u⟩, 2452559595831296, 35866729315390⟩
theorem sb82_126_ok (u : ℕ) : P3_7_1.BankOK (sb82_126 u) := bank_ok 4300 5968 1343 u 2452559595831296 35866729315390 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_127 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5968, 1347, u⟩, 2458087553761280, 35949636491170⟩
theorem sb82_127_ok (u : ℕ) : P3_7_1.BankOK (sb82_127 u) := bank_ok 4300 5968 1347 u 2458087553761280 35949636491170 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_128 (u : ℕ) : P1_7.Bank := ⟨⟨5400, 7491, 1663, u⟩, 4804710640910336, 88070736591352⟩
theorem sb82_128_ok (u : ℕ) : P3_7_1.BankOK (sb82_128 u) := bank_ok 5400 7491 1663 u 4804710640910336 88070736591352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_129 (u : ℕ) : P1_7.Bank := ⟨⟨6786, 9460, 2113, u⟩, 9613500721922048, 225010039837098⟩
theorem sb82_129_ok (u : ℕ) : P3_7_1.BankOK (sb82_129 u) := bank_ok 6786 9460 2113 u 9613500721922048 225010039837098 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_130 (u : ℕ) : P1_7.Bank := ⟨⟨6733, 9386, 2112, u⟩, 9442598694158336, 219307270771341⟩
theorem sb82_130_ok (u : ℕ) : P3_7_1.BankOK (sb82_130 u) := bank_ok 6733 9386 2112 u 9442598694158336 219307270771341 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_131 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_131_ok (u : ℕ) : P3_7_1.BankOK (sb82_131 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_132 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_132_ok (u : ℕ) : P3_7_1.BankOK (sb82_132 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_133 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_133_ok (u : ℕ) : P3_7_1.BankOK (sb82_133 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_134 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_134_ok (u : ℕ) : P3_7_1.BankOK (sb82_134 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_135 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_135_ok (u : ℕ) : P3_7_1.BankOK (sb82_135 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_136 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_136_ok (u : ℕ) : P3_7_1.BankOK (sb82_136 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_137 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_137_ok (u : ℕ) : P3_7_1.BankOK (sb82_137 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_138 (u : ℕ) : P1_7.Bank := ⟨⟨6786, 9461, 2113, u⟩, 9613500721922048, 225086678791140⟩
theorem sb82_138_ok (u : ℕ) : P3_7_1.BankOK (sb82_138 u) := bank_ok 6786 9461 2113 u 9613500721922048 225086678791140 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_139 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_139_ok (u : ℕ) : P3_7_1.BankOK (sb82_139 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_140 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_140_ok (u : ℕ) : P3_7_1.BankOK (sb82_140 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_141 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2060, u⟩, 8860667506851840, 198644294525331⟩
theorem sb82_141_ok (u : ℕ) : P3_7_1.BankOK (sb82_141 u) := bank_ok 6600 9157 2060 u 8860667506851840 198644294525331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_142 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9157, 2080, u⟩, 8925705451601920, 200139838937506⟩
theorem sb82_142_ok (u : ℕ) : P3_7_1.BankOK (sb82_142 u) := bank_ok 6600 9157 2080 u 8925705451601920 200139838937506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_143 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9158, 2061, u⟩, 8863925542846464, 198789127168421⟩
theorem sb82_143_ok (u : ℕ) : P3_7_1.BankOK (sb82_143 u) := bank_ok 6600 9158 2061 u 8863925542846464 198789127168421 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_144 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9158, 2061, u⟩, 8863925542846464, 198789127168421⟩
theorem sb82_144_ok (u : ℕ) : P3_7_1.BankOK (sb82_144 u) := bank_ok 6600 9158 2061 u 8863925542846464 198789127168421 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_145 (u : ℕ) : P1_7.Bank := ⟨⟨6865, 9572, 2137, u⟩, 9950982803292160, 235767038211871⟩
theorem sb82_145_ok (u : ℕ) : P3_7_1.BankOK (sb82_145 u) := bank_ok 6865 9572 2137 u 9950982803292160 235767038211871 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_146 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9158, 2080, u⟩, 8925705451601920, 200210295814407⟩
theorem sb82_146_ok (u : ℕ) : P3_7_1.BankOK (sb82_146 u) := bank_ok 6600 9158 2080 u 8925705451601920 200210295814407 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_147 (u : ℕ) : P1_7.Bank := ⟨⟨6865, 9573, 2137, u⟩, 9950982803292160, 235846400372065⟩
theorem sb82_147_ok (u : ℕ) : P3_7_1.BankOK (sb82_147 u) := bank_ok 6865 9573 2137 u 9950982803292160 235846400372065 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_148 (u : ℕ) : P1_7.Bank := ⟨⟨6865, 9573, 2137, u⟩, 9950982803292160, 235846400372065⟩
theorem sb82_148_ok (u : ℕ) : P3_7_1.BankOK (sb82_148 u) := bank_ok 6865 9573 2137 u 9950982803292160 235846400372065 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_149 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9159, 2070, u⟩, 8893218709831680, 199533064238846⟩
theorem sb82_149_ok (u : ℕ) : P3_7_1.BankOK (sb82_149 u) := bank_ok 6600 9159 2070 u 8893218709831680 199533064238846 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_150 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9159, 2080, u⟩, 8925705451601920, 200280769586947⟩
theorem sb82_150_ok (u : ℕ) : P3_7_1.BankOK (sb82_150 u) := bank_ok 6600 9159 2080 u 8925705451601920 200280769586947 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_151 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9160, 2061, u⟩, 8863925542846464, 198929055254454⟩
theorem sb82_151_ok (u : ℕ) : P3_7_1.BankOK (sb82_151 u) := bank_ok 6600 9160 2061 u 8863925542846464 198929055254454 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_152 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9160, 2080, u⟩, 8925705451601920, 200351260257207⟩
theorem sb82_152_ok (u : ℕ) : P3_7_1.BankOK (sb82_152 u) := bank_ok 6600 9160 2080 u 8925705451601920 200351260257207 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_153 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9160, 2070, u⟩, 8893218709831680, 199603282374021⟩
theorem sb82_153_ok (u : ℕ) : P3_7_1.BankOK (sb82_153 u) := bank_ok 6600 9160 2070 u 8893218709831680 199603282374021 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_154 (u : ℕ) : P1_7.Bank := ⟨⟨8430, 11753, 2624, u⟩, 18422609379328000, 535806051580681⟩
theorem sb82_154_ok (u : ℕ) : P3_7_1.BankOK (sb82_154 u) := bank_ok 8430 11753 2624 u 18422609379328000 535806051580681 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_155 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11376, 2560, u⟩, 16993942676439040, 473206708621324⟩
theorem sb82_155_ok (u : ℕ) : P3_7_1.BankOK (sb82_155 u) := bank_ok 8200 11376 2560 u 16993942676439040 473206708621324 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_156 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11377, 2560, u⟩, 16993942676439040, 473340767119157⟩
theorem sb82_156_ok (u : ℕ) : P3_7_1.BankOK (sb82_156 u) := bank_ok 8200 11377 2560 u 16993942676439040 473340767119157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_157 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11378, 2526, u⟩, 16822486289874944, 468578970104624⟩
theorem sb82_157_ok (u : ℕ) : P3_7_1.BankOK (sb82_157 u) := bank_ok 8200 11378 2526 u 16822486289874944 468578970104624 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_158 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11380, 2560, u⟩, 16993942676439040, 473743097788768⟩
theorem sb82_158_ok (u : ℕ) : P3_7_1.BankOK (sb82_158 u) := bank_ok 8200 11380 2560 u 16993942676439040 473743097788768 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_159 (u : ℕ) : P1_7.Bank := ⟨⟨8693, 12124, 2706, u⟩, 20201645076643840, 606573442659153⟩
theorem sb82_159_ok (u : ℕ) : P3_7_1.BankOK (sb82_159 u) := bank_ok 8693 12124 2706 u 20201645076643840 606573442659153 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_160 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13873, 3080, u⟩, 30503631422750720, 1035508032565737⟩
theorem sb82_160_ok (u : ℕ) : P3_7_1.BankOK (sb82_160 u) := bank_ok 10000 13873 3080 u 30503631422750720 1035508032565737 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_161 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13873, 3121, u⟩, 30811143369129984, 1046209216293632⟩
theorem sb82_161_ok (u : ℕ) : P3_7_1.BankOK (sb82_161 u) := bank_ok 10000 13873 3121 u 30811143369129984 1046209216293632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_162 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13873, 3121, u⟩, 30811143369129984, 1046209216293632⟩
theorem sb82_162_ok (u : ℕ) : P3_7_1.BankOK (sb82_162 u) := bank_ok 10000 13873 3121 u 30811143369129984 1046209216293632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_163 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13873, 3121, u⟩, 30811143369129984, 1046209216293632⟩
theorem sb82_163_ok (u : ℕ) : P3_7_1.BankOK (sb82_163 u) := bank_ok 10000 13873 3121 u 30811143369129984 1046209216293632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_164 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13874, 3122, u⟩, 30818622831329280, 1046712725439335⟩
theorem sb82_164_ok (u : ℕ) : P3_7_1.BankOK (sb82_164 u) := bank_ok 10000 13874 3122 u 30818622831329280 1046712725439335 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_165 (u : ℕ) : P1_7.Bank := ⟨⟨10280, 14334, 3225, u⟩, 33603171009167360, 1192417954937336⟩
theorem sb82_165_ok (u : ℕ) : P3_7_1.BankOK (sb82_165 u) := bank_ok 10280 14334 3225 u 33603171009167360 1192417954937336 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_166 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13874, 3122, u⟩, 30818622831329280, 1046712725439335⟩
theorem sb82_166_ok (u : ℕ) : P3_7_1.BankOK (sb82_166 u) := bank_ok 10000 13874 3122 u 30818622831329280 1046712725439335 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_167 (u : ℕ) : P1_7.Bank := ⟨⟨10280, 14334, 3225, u⟩, 33603171009167360, 1192417954937336⟩
theorem sb82_167_ok (u : ℕ) : P3_7_1.BankOK (sb82_167 u) := bank_ok 10280 14334 3225 u 33603171009167360 1192417954937336 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_168 (u : ℕ) : P1_7.Bank := ⟨⟨10401, 14503, 3239, u⟩, 34609820545843200, 1242490666822435⟩
theorem sb82_168_ok (u : ℕ) : P3_7_1.BankOK (sb82_168 u) := bank_ok 10401 14503 3239 u 34609820545843200 1242490666822435 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_169 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13875, 3122, u⟩, 30818622831329280, 1046955867718205⟩
theorem sb82_169_ok (u : ℕ) : P3_7_1.BankOK (sb82_169 u) := bank_ok 10000 13875 3122 u 30818622831329280 1046955867718205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_170 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13875, 3122, u⟩, 30818622831329280, 1046955867718205⟩
theorem sb82_170_ok (u : ℕ) : P3_7_1.BankOK (sb82_170 u) := bank_ok 10000 13875 3122 u 30818622831329280 1046955867718205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_171 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13875, 3122, u⟩, 30818622831329280, 1046955867718205⟩
theorem sb82_171_ok (u : ℕ) : P3_7_1.BankOK (sb82_171 u) := bank_ok 10000 13875 3122 u 30818622831329280 1046955867718205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_172 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13875, 3122, u⟩, 30818622831329280, 1046955867718205⟩
theorem sb82_172_ok (u : ℕ) : P3_7_1.BankOK (sb82_172 u) := bank_ok 10000 13875 3122 u 30818622831329280 1046955867718205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_173 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13875, 3152, u⟩, 31042551330897920, 1054758690689878⟩
theorem sb82_173_ok (u : ℕ) : P3_7_1.BankOK (sb82_173 u) := bank_ok 10000 13875 3152 u 31042551330897920 1054758690689878 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_174 (u : ℕ) : P1_7.Bank := ⟨⟨10401, 14504, 3239, u⟩, 34609820545843200, 1242766710325855⟩
theorem sb82_174_ok (u : ℕ) : P3_7_1.BankOK (sb82_174 u) := bank_ok 10401 14504 3239 u 34609820545843200 1242766710325855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_175 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13876, 3152, u⟩, 31042551330897920, 1055003749028208⟩
theorem sb82_175_ok (u : ℕ) : P3_7_1.BankOK (sb82_175 u) := bank_ok 10000 13876 3152 u 31042551330897920 1055003749028208 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_176 (u : ℕ) : P1_7.Bank := ⟨⟨10401, 14505, 3239, u⟩, 34609820545843200, 1243042795578295⟩
theorem sb82_176_ok (u : ℕ) : P3_7_1.BankOK (sb82_176 u) := bank_ok 10401 14505 3239 u 34609820545843200 1243042795578295 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_177 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13877, 3136, u⟩, 30923232183844864, 1051088485317615⟩
theorem sb82_177_ok (u : ℕ) : P3_7_1.BankOK (sb82_177 u) := bank_ok 10000 13877 3136 u 30923232183844864 1051088485317615 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_178 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13877, 3152, u⟩, 31042551330897920, 1055248846151591⟩
theorem sb82_178_ok (u : ℕ) : P3_7_1.BankOK (sb82_178 u) := bank_ok 10000 13877 3152 u 31042551330897920 1055248846151591 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_179 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13878, 3114, u⟩, 30758759527874560, 1045598979620962⟩
theorem sb82_179_ok (u : ℕ) : P3_7_1.BankOK (sb82_179 u) := bank_ok 10000 13878 3114 u 30758759527874560 1045598979620962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_180 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13878, 3114, u⟩, 30758759527874560, 1045598979620962⟩
theorem sb82_180_ok (u : ℕ) : P3_7_1.BankOK (sb82_180 u) := bank_ok 10000 13878 3114 u 30758759527874560 1045598979620962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_181 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13878, 3152, u⟩, 31042551330897920, 1055493982063180⟩
theorem sb82_181_ok (u : ℕ) : P3_7_1.BankOK (sb82_181 u) := bank_ok 10000 13878 3152 u 31042551330897920 1055493982063180 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_182 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13878, 3136, u⟩, 30923232183844864, 1051332620350620⟩
theorem sb82_182_ok (u : ℕ) : P3_7_1.BankOK (sb82_182 u) := bank_ok 10000 13878 3136 u 30923232183844864 1051332620350620 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_183 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13879, 3136, u⟩, 30923232183844864, 1051576794003232⟩
theorem sb82_183_ok (u : ℕ) : P3_7_1.BankOK (sb82_183 u) := bank_ok 10000 13879 3136 u 30923232183844864 1051576794003232 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_184 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13879, 3136, u⟩, 30923232183844864, 1051576794003232⟩
theorem sb82_184_ok (u : ℕ) : P3_7_1.BankOK (sb82_184 u) := bank_ok 10000 13879 3136 u 30923232183844864 1051576794003232 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_185 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13879, 3136, u⟩, 30923232183844864, 1051576794003232⟩
theorem sb82_185_ok (u : ℕ) : P3_7_1.BankOK (sb82_185 u) := bank_ok 10000 13879 3136 u 30923232183844864 1051576794003232 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_186 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13880, 3081, u⟩, 30511151694741504, 1037454103171114⟩
theorem sb82_186_ok (u : ℕ) : P3_7_1.BankOK (sb82_186 u) := bank_ok 10000 13880 3081 u 30511151694741504 1037454103171114 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_187 (u : ℕ) : P1_7.Bank := ⟨⟨11000, 15345, 3407, u⟩, 40771298378383360, 1550007713485628⟩
theorem sb82_187_ok (u : ℕ) : P3_7_1.BankOK (sb82_187 u) := bank_ok 11000 15345 3407 u 40771298378383360 1550007713485628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_188 (u : ℕ) : P1_7.Bank := ⟨⟨11000, 15345, 3384, u⟩, 40562187609047040, 1541856396861649⟩
theorem sb82_188_ok (u : ℕ) : P3_7_1.BankOK (sb82_188 u) := bank_ok 11000 15345 3384 u 40562187609047040 1541856396861649 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_189 (u : ℕ) : P1_7.Bank := ⟨⟨11200, 15624, 3445, u⟩, 42809837196410880, 1656873275564308⟩
theorem sb82_189_ok (u : ℕ) : P3_7_1.BankOK (sb82_189 u) := bank_ok 11200 15624 3445 u 42809837196410880 1656873275564308 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_190 (u : ℕ) : P1_7.Bank := ⟨⟨10801, 15066, 3345, u⟩, 38595432888664064, 1440313387292443⟩
theorem sb82_190_ok (u : ℕ) : P3_7_1.BankOK (sb82_190 u) := bank_ok 10801 15066 3345 u 38595432888664064 1440313387292443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_191 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13880, 3136, u⟩, 30923232183844864, 1051821006278588⟩
theorem sb82_191_ok (u : ℕ) : P3_7_1.BankOK (sb82_191 u) := bank_ok 10000 13880 3136 u 30923232183844864 1051821006278588 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_192 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13880, 3136, u⟩, 30923232183844864, 1051821006278588⟩
theorem sb82_192_ok (u : ℕ) : P3_7_1.BankOK (sb82_192 u) := bank_ok 10000 13880 3136 u 30923232183844864 1051821006278588 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_193 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23584, 5306, u⟩, 151352528795336704, 8736160479486876⟩
theorem sb82_193_ok (u : ℕ) : P3_7_1.BankOK (sb82_193 u) := bank_ok 17000 23584 5306 u 151352528795336704 8736160479486876 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_194 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23588, 5307, u⟩, 151374143550914560, 8742216383821827⟩
theorem sb82_194_ok (u : ℕ) : P3_7_1.BankOK (sb82_194 u) := bank_ok 17000 23588 5307 u 151374143550914560 8742216383821827 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_195 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23589, 5360, u⟩, 152517343408291840, 8811141263620214⟩
theorem sb82_195_ok (u : ℕ) : P3_7_1.BankOK (sb82_195 u) := bank_ok 17000 23589 5360 u 152517343408291840 8811141263620214 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_196 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23591, 5360, u⟩, 152517343408291840, 8813549666356495⟩
theorem sb82_196_ok (u : ℕ) : P3_7_1.BankOK (sb82_196 u) := bank_ok 17000 23591 5360 u 152517343408291840 8813549666356495 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_197 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23592, 5295, u⟩, 151114655863930880, 8731621330921736⟩
theorem sb82_197_ok (u : ℕ) : P3_7_1.BankOK (sb82_197 u) := bank_ok 17000 23592 5295 u 151114655863930880 8731621330921736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_198 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23592, 5333, u⟩, 151935541229387776, 8780263707012362⟩
theorem sb82_198_ok (u : ℕ) : P3_7_1.BankOK (sb82_198 u) := bank_ok 17000 23592 5333 u 151935541229387776 8780263707012362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_199 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23593, 5308, u⟩, 151395756632702976, 8749470507289357⟩
theorem sb82_199_ok (u : ℕ) : P3_7_1.BankOK (sb82_199 u) := bank_ok 17000 23593 5308 u 151395756632702976 8749470507289357 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_200 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23593, 5308, u⟩, 151395756632702976, 8749470507289357⟩
theorem sb82_200_ok (u : ℕ) : P3_7_1.BankOK (sb82_200 u) := bank_ok 17000 23593 5308 u 151395756632702976 8749470507289357 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_201 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23593, 5333, u⟩, 151935541229387776, 8781463307992632⟩
theorem sb82_201_ok (u : ℕ) : P3_7_1.BankOK (sb82_201 u) := bank_ok 17000 23593 5333 u 151935541229387776 8781463307992632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_202 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23593, 5333, u⟩, 151935541229387776, 8781463307992632⟩
theorem sb82_202_ok (u : ℕ) : P3_7_1.BankOK (sb82_202 u) := bank_ok 17000 23593 5333 u 151935541229387776 8781463307992632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_203 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23594, 5333, u⟩, 151935541229387776, 8782663020600187⟩
theorem sb82_203_ok (u : ℕ) : P3_7_1.BankOK (sb82_203 u) := bank_ok 17000 23594 5333 u 151935541229387776 8782663020600187 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_204 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23596, 5333, u⟩, 151935541229387776, 8785062780718488⟩
theorem sb82_204_ok (u : ℕ) : P3_7_1.BankOK (sb82_204 u) := bank_ok 17000 23596 5333 u 151935541229387776 8785062780718488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_205 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23596, 5333, u⟩, 151935541229387776, 8785062780718488⟩
theorem sb82_205_ok (u : ℕ) : P3_7_1.BankOK (sb82_205 u) := bank_ok 17000 23596 5333 u 151935541229387776 8785062780718488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_206 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23598, 5310, u⟩, 151438977777008640, 8758010657563615⟩
theorem sb82_206_ok (u : ℕ) : P3_7_1.BankOK (sb82_206 u) := bank_ok 17000 23598 5310 u 151438977777008640 8758010657563615 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev sb82_207 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23598, 5333, u⟩, 151935541229387776, 8787462987409937⟩
theorem sb82_207_ok (u : ℕ) : P3_7_1.BankOK (sb82_207 u) := bank_ok 17000 23598 5333 u 151935541229387776 8787462987409937 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev numSolo : ℕ := 208
def soloBank (idx : Fin numSolo) : P1_7.Bank :=
  match idx.val with
  | 0 => sb82_0 4890
  | 1 => sb82_1 6450
  | 2 => sb82_2 7046
  | 3 => sb82_3 7188
  | 4 => sb82_4 10567
  | 5 => sb82_5 4971
  | 6 => sb82_6 6008
  | 7 => sb82_7 8768
  | 8 => sb82_8 11658
  | 9 => sb82_9 14213
  | 10 => sb82_10 7992
  | 11 => sb82_11 9114
  | 12 => sb82_12 10398
  | 13 => sb82_13 13093
  | 14 => sb82_14 20447
  | 15 => sb82_15 23298
  | 16 => sb82_16 28528
  | 17 => sb82_17 12414
  | 18 => sb82_18 15290
  | 19 => sb82_19 20617
  | 20 => sb82_20 7250
  | 21 => sb82_21 9729
  | 22 => sb82_22 18173
  | 23 => sb82_23 9316
  | 24 => sb82_24 15658
  | 25 => sb82_25 16215
  | 26 => sb82_26 19949
  | 27 => sb82_27 20847
  | 28 => sb82_28 21343
  | 29 => sb82_29 16570
  | 30 => sb82_30 19827
  | 31 => sb82_31 25058
  | 32 => sb82_32 7002
  | 33 => sb82_33 16518
  | 34 => sb82_34 21429
  | 35 => sb82_35 22243
  | 36 => sb82_36 32069
  | 37 => sb82_37 34325
  | 38 => sb82_38 18756
  | 39 => sb82_39 22119
  | 40 => sb82_40 21970
  | 41 => sb82_41 34514
  | 42 => sb82_42 41871
  | 43 => sb82_43 53420
  | 44 => sb82_44 12674
  | 45 => sb82_45 19256
  | 46 => sb82_46 22796
  | 47 => sb82_47 23272
  | 48 => sb82_48 24255
  | 49 => sb82_49 24673
  | 50 => sb82_50 25304
  | 51 => sb82_51 25613
  | 52 => sb82_52 31124
  | 53 => sb82_53 31409
  | 54 => sb82_54 32666
  | 55 => sb82_55 36944
  | 56 => sb82_56 37905
  | 57 => sb82_57 49953
  | 58 => sb82_58 30094
  | 59 => sb82_59 31310
  | 60 => sb82_60 32691
  | 61 => sb82_61 19414
  | 62 => sb82_62 62015
  | 63 => sb82_63 73461
  | 64 => sb82_64 30779
  | 65 => sb82_65 35152
  | 66 => sb82_66 36576
  | 67 => sb82_67 43019
  | 68 => sb82_68 50130
  | 69 => sb82_69 51620
  | 70 => sb82_70 64620
  | 71 => sb82_71 70284
  | 72 => sb82_72 82338
  | 73 => sb82_73 101361
  | 74 => sb82_74 112598
  | 75 => sb82_75 23026
  | 76 => sb82_76 35042
  | 77 => sb82_77 38195
  | 78 => sb82_78 40551
  | 79 => sb82_79 42128
  | 80 => sb82_80 44257
  | 81 => sb82_81 47121
  | 82 => sb82_82 48876
  | 83 => sb82_83 60934
  | 84 => sb82_84 68243
  | 85 => sb82_85 76572
  | 86 => sb82_86 87750
  | 87 => sb82_87 72785
  | 88 => sb82_88 81237
  | 89 => sb82_89 36344
  | 90 => sb82_90 41057
  | 91 => sb82_91 51903
  | 92 => sb82_92 97292
  | 93 => sb82_93 67592
  | 94 => sb82_94 77284
  | 95 => sb82_95 59099
  | 96 => sb82_96 89725
  | 97 => sb82_97 29454
  | 98 => sb82_98 29936
  | 99 => sb82_99 47690
  | 100 => sb82_100 52208
  | 101 => sb82_101 57458
  | 102 => sb82_102 59446
  | 103 => sb82_103 64648
  | 104 => sb82_104 86599
  | 105 => sb82_105 63900
  | 106 => sb82_106 62848
  | 107 => sb82_107 41628
  | 108 => sb82_108 36216
  | 109 => sb82_109 74342
  | 110 => sb82_110 76170
  | 111 => sb82_111 80222
  | 112 => sb82_112 82017
  | 113 => sb82_113 84171
  | 114 => sb82_114 88322
  | 115 => sb82_115 119635
  | 116 => sb82_116 43277
  | 117 => sb82_117 67177
  | 118 => sb82_118 81069
  | 119 => sb82_119 92493
  | 120 => sb82_120 124850
  | 121 => sb82_121 90403
  | 122 => sb82_122 92676
  | 123 => sb82_123 76389
  | 124 => sb82_124 122296
  | 125 => sb82_125 87508
  | 126 => sb82_126 61699
  | 127 => sb82_127 121601
  | 128 => sb82_128 55301
  | 129 => sb82_129 108159
  | 130 => sb82_130 136268
  | 131 => sb82_131 78285
  | 132 => sb82_132 90302
  | 133 => sb82_133 105661
  | 134 => sb82_134 113557
  | 135 => sb82_135 113938
  | 136 => sb82_136 121879
  | 137 => sb82_137 150405
  | 138 => sb82_138 160517
  | 139 => sb82_139 172561
  | 140 => sb82_140 171341
  | 141 => sb82_141 210670
  | 142 => sb82_142 143086
  | 143 => sb82_143 101878
  | 144 => sb82_144 126709
  | 145 => sb82_145 132044
  | 146 => sb82_146 153681
  | 147 => sb82_147 204493
  | 148 => sb82_148 258568
  | 149 => sb82_149 138515
  | 150 => sb82_150 141024
  | 151 => sb82_151 102930
  | 152 => sb82_152 142770
  | 153 => sb82_153 183777
  | 154 => sb82_154 151510
  | 155 => sb82_155 153796
  | 156 => sb82_156 163358
  | 157 => sb82_157 82374
  | 158 => sb82_158 84308
  | 159 => sb82_159 135663
  | 160 => sb82_160 105020
  | 161 => sb82_161 189465
  | 162 => sb82_162 258311
  | 163 => sb82_163 294361
  | 164 => sb82_164 161802
  | 165 => sb82_165 173210
  | 166 => sb82_166 173535
  | 167 => sb82_167 227409
  | 168 => sb82_168 186991
  | 169 => sb82_169 201526
  | 170 => sb82_170 222648
  | 171 => sb82_171 248670
  | 172 => sb82_172 303388
  | 173 => sb82_173 233485
  | 174 => sb82_174 184815
  | 175 => sb82_175 212569
  | 176 => sb82_176 293186
  | 177 => sb82_177 245873
  | 178 => sb82_178 251974
  | 179 => sb82_179 288966
  | 180 => sb82_180 366682
  | 181 => sb82_181 249395
  | 182 => sb82_182 262441
  | 183 => sb82_183 281208
  | 184 => sb82_184 293153
  | 185 => sb82_185 337619
  | 186 => sb82_186 281414
  | 187 => sb82_187 342709
  | 188 => sb82_188 411769
  | 189 => sb82_189 479167
  | 190 => sb82_190 265737
  | 191 => sb82_191 284788
  | 192 => sb82_192 356856
  | 193 => sb82_193 428936
  | 194 => sb82_194 173254
  | 195 => sb82_195 348004
  | 196 => sb82_196 406673
  | 197 => sb82_197 476677
  | 198 => sb82_198 405888
  | 199 => sb82_199 300199
  | 200 => sb82_200 194170
  | 201 => sb82_201 413080
  | 202 => sb82_202 425415
  | 203 => sb82_203 469646
  | 204 => sb82_204 567050
  | 205 => sb82_205 606664
  | 206 => sb82_206 718316
  | _ => sb82_207 791800
def soloRes (idx : Fin numSolo) : ℕ :=
  match idx.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 7
  | 15 => 6
  | 16 => 6
  | 17 => 7
  | 18 => 6
  | 19 => 6
  | 20 => 5
  | 21 => 4
  | 22 => 3
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 4
  | 27 => 3
  | 28 => 5
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 18
  | 37 => 1
  | 38 => 15
  | 39 => 0
  | 40 => 9
  | 41 => 7
  | 42 => 7
  | 43 => 7
  | 44 => 0
  | 45 => 15
  | 46 => 9
  | 47 => 13
  | 48 => 15
  | 49 => 0
  | 50 => 9
  | 51 => 0
  | 52 => 7
  | 53 => 5
  | 54 => 7
  | 55 => 4
  | 56 => 3
  | 57 => 3
  | 58 => 0
  | 59 => 0
  | 60 => 0
  | 61 => 21
  | 62 => 13
  | 63 => 15
  | 64 => 21
  | 65 => 18
  | 66 => 21
  | 67 => 0
  | 68 => 4
  | 69 => 0
  | 70 => 4
  | 71 => 0
  | 72 => 4
  | 73 => 4
  | 74 => 3
  | 75 => 7
  | 76 => 0
  | 77 => 6
  | 78 => 9
  | 79 => 9
  | 80 => 0
  | 81 => 0
  | 82 => 7
  | 83 => 5
  | 84 => 6
  | 85 => 3
  | 86 => 3
  | 87 => 0
  | 88 => 0
  | 89 => 45
  | 90 => 45
  | 91 => 13
  | 92 => 25
  | 93 => 15
  | 94 => 9
  | 95 => 9
  | 96 => 7
  | 97 => 52
  | 98 => 69
  | 99 => 60
  | 100 => 69
  | 101 => 69
  | 102 => 69
  | 103 => 60
  | 104 => 60
  | 105 => 60
  | 106 => 21
  | 107 => 79
  | 108 => 45
  | 109 => 104
  | 110 => 104
  | 111 => 119
  | 112 => 104
  | 113 => 104
  | 114 => 104
  | 115 => 104
  | 116 => 79
  | 117 => 91
  | 118 => 79
  | 119 => 91
  | 120 => 79
  | 121 => 91
  | 122 => 79
  | 123 => 69
  | 124 => 60
  | 125 => 69
  | 126 => 39
  | 127 => 39
  | 128 => 136
  | 129 => 178
  | 130 => 178
  | 131 => 156
  | 132 => 136
  | 133 => 156
  | 134 => 156
  | 135 => 156
  | 136 => 136
  | 137 => 156
  | 138 => 156
  | 139 => 136
  | 140 => 156
  | 141 => 136
  | 142 => 136
  | 143 => 119
  | 144 => 119
  | 145 => 119
  | 146 => 119
  | 147 => 91
  | 148 => 91
  | 149 => 91
  | 150 => 91
  | 151 => 69
  | 152 => 79
  | 153 => 79
  | 154 => 204
  | 155 => 204
  | 156 => 178
  | 157 => 156
  | 158 => 119
  | 159 => 91
  | 160 => 266
  | 161 => 266
  | 162 => 266
  | 163 => 266
  | 164 => 233
  | 165 => 233
  | 166 => 233
  | 167 => 233
  | 168 => 204
  | 169 => 204
  | 170 => 204
  | 171 => 204
  | 172 => 204
  | 173 => 204
  | 174 => 178
  | 175 => 178
  | 176 => 156
  | 177 => 156
  | 178 => 156
  | 179 => 136
  | 180 => 136
  | 181 => 136
  | 182 => 119
  | 183 => 104
  | 184 => 104
  | 185 => 91
  | 186 => 69
  | 187 => 69
  | 188 => 69
  | 189 => 60
  | 190 => 79
  | 191 => 79
  | 192 => 69
  | 193 => 452
  | 194 => 347
  | 195 => 304
  | 196 => 266
  | 197 => 233
  | 198 => 233
  | 199 => 204
  | 200 => 204
  | 201 => 204
  | 202 => 204
  | 203 => 178
  | 204 => 119
  | 205 => 119
  | 206 => 91
  | _ => 91
def soloReq (idx : Fin numSolo) : ℕ × ℕ × ℕ :=
  match idx.val with
  | 0 => (5,53,0)
  | 1 => (3,61,0)
  | 2 => (6,37,0)
  | 3 => (2,61,0)
  | 4 => (7,1,0)
  | 5 => (4,54,0)
  | 6 => (5,45,0)
  | 7 => (6,27,0)
  | 8 => (6,17,0)
  | 9 => (6,9,0)
  | 10 => (3,53,0)
  | 11 => (2,53,0)
  | 12 => (3,49,0)
  | 13 => (2,49,0)
  | 14 => (6,27,0)
  | 15 => (6,17,0)
  | 16 => (6,9,0)
  | 17 => (3,61,0)
  | 18 => (4,54,0)
  | 19 => (3,53,0)
  | 20 => (5,53,0)
  | 21 => (5,45,0)
  | 22 => (5,35,0)
  | 23 => (5,35,0)
  | 24 => (3,43,0)
  | 25 => (2,45,0)
  | 26 => (3,49,0)
  | 27 => (2,49,0)
  | 28 => (2,53,0)
  | 29 => (5,23,0)
  | 30 => (5,19,0)
  | 31 => (5,13,0)
  | 32 => (4,46,0)
  | 33 => (2,43,0)
  | 34 => (3,39,0)
  | 35 => (2,41,0)
  | 36 => (7,1,0)
  | 37 => (4,32,0)
  | 38 => (6,37,0)
  | 39 => (4,32,0)
  | 40 => (5,35,0)
  | 41 => (5,23,0)
  | 42 => (5,19,0)
  | 43 => (5,13,0)
  | 44 => (4,36,0)
  | 45 => (2,61,0)
  | 46 => (4,46,0)
  | 47 => (3,53,0)
  | 48 => (4,54,0)
  | 49 => (3,37,0)
  | 50 => (2,49,0)
  | 51 => (2,39,0)
  | 52 => (3,43,0)
  | 53 => (2,43,0)
  | 54 => (2,45,0)
  | 55 => (3,39,0)
  | 56 => (4,36,0)
  | 57 => (3,37,0)
  | 58 => (4,28,0)
  | 59 => (3,35,0)
  | 60 => (2,37,0)
  | 61 => (5,45,0)
  | 62 => (5,13,0)
  | 63 => (5,13,0)
  | 64 => (2,53,0)
  | 65 => (2,49,0)
  | 66 => (3,49,0)
  | 67 => (4,24,0)
  | 68 => (4,28,0)
  | 69 => (4,22,0)
  | 70 => (4,26,0)
  | 71 => (4,18,0)
  | 72 => (4,24,0)
  | 73 => (4,22,0)
  | 74 => (4,18,0)
  | 75 => (4,36,0)
  | 76 => (4,26,0)
  | 77 => (4,32,0)
  | 78 => (3,39,0)
  | 79 => (2,41,0)
  | 80 => (3,33,0)
  | 81 => (2,35,0)
  | 82 => (2,39,0)
  | 83 => (2,37,0)
  | 84 => (3,35,0)
  | 85 => (3,33,0)
  | 86 => (2,35,0)
  | 87 => (3,31,0)
  | 88 => (2,33,0)
  | 89 => (3,61,0)
  | 90 => (2,61,0)
  | 91 => (4,32,0)
  | 92 => (5,13,0)
  | 93 => (3,37,0)
  | 94 => (4,26,0)
  | 95 => (4,28,0)
  | 96 => (2,35,0)
  | 97 => (5,53,0)
  | 98 => (4,66,0)
  | 99 => (5,45,0)
  | 100 => (3,61,0)
  | 101 => (6,37,0)
  | 102 => (2,61,0)
  | 103 => (6,27,0)
  | 104 => (6,17,0)
  | 105 => (3,53,0)
  | 106 => (4,32,0)
  | 107 => (5,53,0)
  | 108 => (4,46,0)
  | 109 => (3,61,0)
  | 110 => (6,39,0)
  | 111 => (6,45,0)
  | 112 => (6,37,0)
  | 113 => (2,61,0)
  | 114 => (6,35,0)
  | 115 => (7,1,0)
  | 116 => (4,54,0)
  | 117 => (5,45,0)
  | 118 => (2,53,0)
  | 119 => (6,27,0)
  | 120 => (6,9,0)
  | 121 => (3,53,0)
  | 122 => (3,49,0)
  | 123 => (5,35,0)
  | 124 => (5,23,0)
  | 125 => (2,49,0)
  | 126 => (4,36,0)
  | 127 => (3,37,0)
  | 128 => (4,66,0)
  | 129 => (6,45,0)
  | 130 => (3,61,0)
  | 131 => (5,53,0)
  | 132 => (5,45,0)
  | 133 => (6,39,0)
  | 134 => (6,37,0)
  | 135 => (2,61,0)
  | 136 => (3,53,0)
  | 137 => (7,9,0)
  | 138 => (6,27,0)
  | 139 => (6,17,0)
  | 140 => (7,1,0)
  | 141 => (6,9,0)
  | 142 => (2,53,0)
  | 143 => (5,39,0)
  | 144 => (3,49,0)
  | 145 => (5,35,0)
  | 146 => (2,49,0)
  | 147 => (5,19,0)
  | 148 => (5,13,0)
  | 149 => (3,43,0)
  | 150 => (2,45,0)
  | 151 => (4,36,0)
  | 152 => (2,43,0)
  | 153 => (3,39,0)
  | 154 => (6,37,0)
  | 155 => (2,61,0)
  | 156 => (3,53,0)
  | 157 => (4,54,0)
  | 158 => (4,46,0)
  | 159 => (4,36,0)
  | 160 => (4,66,0)
  | 161 => (3,61,0)
  | 162 => (7,9,0)
  | 163 => (7,1,0)
  | 164 => (6,37,0)
  | 165 => (5,45,0)
  | 166 => (6,35,0)
  | 167 => (6,27,0)
  | 168 => (5,39,0)
  | 169 => (2,53,0)
  | 170 => (6,21,0)
  | 171 => (6,17,0)
  | 172 => (6,9,0)
  | 173 => (3,49,0)
  | 174 => (5,35,0)
  | 175 => (2,49,0)
  | 176 => (5,23,0)
  | 177 => (3,43,0)
  | 178 => (2,45,0)
  | 179 => (5,19,0)
  | 180 => (5,13,0)
  | 181 => (2,43,0)
  | 182 => (2,41,0)
  | 183 => (3,37,0)
  | 184 => (2,39,0)
  | 185 => (3,35,0)
  | 186 => (4,26,0)
  | 187 => (4,24,0)
  | 188 => (4,22,0)
  | 189 => (4,18,0)
  | 190 => (4,28,0)
  | 191 => (2,37,0)
  | 192 => (3,33,0)
  | 193 => (7,9,0)
  | 194 => (4,54,0)
  | 195 => (2,49,0)
  | 196 => (2,45,0)
  | 197 => (5,19,0)
  | 198 => (2,43,0)
  | 199 => (4,36,0)
  | 200 => (4,40,0)
  | 201 => (3,39,0)
  | 202 => (2,41,0)
  | 203 => (2,39,0)
  | 204 => (3,33,0)
  | 205 => (2,35,0)
  | 206 => (3,31,0)
  | _ => (2,33,0)
theorem av_solo_0 : AvS (sb82_0 4890) 0 5 642779 53 := mkAv _ _ _ _ _ [2414, 2475, 2500] (sb82_0_ok 4890)
private def reqSolo1 : Request := ⟨sb82_1 6450,0,3,1,385667,31⟩
theorem av_solo_1 : AvS (sb82_1 6450) 0 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo1 1409 [2414, 2475, 2500] (by decide) (sb82_1_ok 6450) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo1; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_2 : AvS (sb82_2 7046) 0 6 771335 37 := mkAv _ _ _ _ _ [2412, 2465, 2500] (sb82_2_ok 7046)
private def reqSolo3 : Request := ⟨sb82_3 7188,0,2,1,257111,31⟩
theorem av_solo_3 : AvS (sb82_3 7188) 0 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo3 1323 [2414, 2475, 2500] (by decide) (sb82_3_ok 7188) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo3; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_4 : AvS (sb82_4 10567) 0 7 899891 1 := mkAv _ _ _ _ _ [2412, 2465, 2500] (sb82_4_ok 10567)
theorem av_solo_5 : AvS (sb82_5 4971) 0 4 514223 54 := mkAv _ _ _ _ _ [2411, 2457, 2500] (sb82_5_ok 4971)
theorem av_solo_6 : AvS (sb82_6 6008) 0 5 642779 45 := mkAv _ _ _ _ _ [2410, 2452, 2500] (sb82_6_ok 6008)
theorem av_solo_7 : AvS (sb82_7 8768) 0 6 771335 27 := mkAv _ _ _ _ _ [2409, 2448, 2500] (sb82_7_ok 8768)
theorem av_solo_8 : AvS (sb82_8 11658) 0 6 771335 17 := mkAv _ _ _ _ _ [2409, 2448, 2500] (sb82_8_ok 11658)
theorem av_solo_9 : AvS (sb82_9 14213) 0 6 771335 9 := mkAv _ _ _ _ _ [2409, 2448, 2500] (sb82_9_ok 14213)
private def reqSolo10 : Request := ⟨sb82_10 7992,0,3,1,385667,27⟩
theorem av_solo_10 : AvS (sb82_10 7992) 0 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo10 1662 [2410, 2452, 2500] (by decide) (sb82_10_ok 7992) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo10; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo11 : Request := ⟨sb82_11 9114,0,2,1,257111,27⟩
theorem av_solo_11 : AvS (sb82_11 9114) 0 2 257111 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo11 1662 [2410, 2452, 2500] (by decide) (sb82_11_ok 9114) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo11; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo12 : Request := ⟨sb82_12 10398,0,3,1,385667,25⟩
theorem av_solo_12 : AvS (sb82_12 10398) 0 3 385667 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo12 1662 [2410, 2452, 2500] (by decide) (sb82_12_ok 10398) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo12; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo13 : Request := ⟨sb82_13 13093,0,2,1,257111,25⟩
theorem av_solo_13 : AvS (sb82_13 13093) 0 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo13 1560 [2410, 2452, 2500] (by decide) (sb82_13_ok 13093) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo13; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_14 : AvS (sb82_14 20447) 7 6 771335 27 := mkAv _ _ _ _ _ [2408, 2441, 2500] (sb82_14_ok 20447)
theorem av_solo_15 : AvS (sb82_15 23298) 6 6 771335 17 := mkAv _ _ _ _ _ [2408, 2441, 2500] (sb82_15_ok 23298)
theorem av_solo_16 : AvS (sb82_16 28528) 6 6 771335 9 := mkAv _ _ _ _ _ [2408, 2441, 2500] (sb82_16_ok 28528)
private def reqSolo17 : Request := ⟨sb82_17 12414,7,3,1,385667,31⟩
theorem av_solo_17 : AvS (sb82_17 12414) 7 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo17 2160 [2408, 2441, 2500] (by decide) (sb82_17_ok 12414) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo17; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo18 : Request := ⟨sb82_18 15290,6,4,1,514223,27⟩
theorem av_solo_18 : AvS (sb82_18 15290) 6 4 514223 54 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo18 2162 [2408, 2441, 2500] (by decide) (sb82_18_ok 15290) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo18; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo19 : Request := ⟨sb82_19 20617,6,3,1,385667,27⟩
theorem av_solo_19 : AvS (sb82_19 20617) 6 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo19 2122 [2408, 2441, 2500] (by decide) (sb82_19_ok 20617) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo19; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_20 : AvS (sb82_20 7250) 5 5 642779 53 := mkAv _ _ _ _ _ [2409, 2446, 2500] (sb82_20_ok 7250)
theorem av_solo_21 : AvS (sb82_21 9729) 4 5 642779 45 := mkAv _ _ _ _ _ [2408, 2441, 2500] (sb82_21_ok 9729)
theorem av_solo_22 : AvS (sb82_22 18173) 3 5 642779 35 := mkAv _ _ _ _ _ [2408, 2441, 2500] (sb82_22_ok 18173)
theorem av_solo_23 : AvS (sb82_23 9316) 0 5 642779 35 := mkAv _ _ _ _ _ [2408, 2441, 2500] (sb82_23_ok 9316)
private def reqSolo24 : Request := ⟨sb82_24 15658,0,3,1,385667,22⟩
theorem av_solo_24 : AvS (sb82_24 15658) 0 3 385667 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo24 1927 [2408, 2442, 2500] (by decide) (sb82_24_ok 15658) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo24; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo25 : Request := ⟨sb82_25 16215,0,2,1,257111,23⟩
theorem av_solo_25 : AvS (sb82_25 16215) 0 2 257111 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo25 1927 [2408, 2441, 2500] (by decide) (sb82_25_ok 16215) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo25; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
private def reqSolo26 : Request := ⟨sb82_26 19949,4,3,1,385667,25⟩
theorem av_solo_26 : AvS (sb82_26 19949) 4 3 385667 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo26 2057 [2408, 2442, 2500] (by decide) (sb82_26_ok 19949) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo26; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo27 : Request := ⟨sb82_27 20847,3,2,1,257111,25⟩
theorem av_solo_27 : AvS (sb82_27 20847) 3 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo27 1900 [2408, 2442, 2500] (by decide) (sb82_27_ok 20847) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo27; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo28 : Request := ⟨sb82_28 21343,5,2,1,257111,27⟩
theorem av_solo_28 : AvS (sb82_28 21343) 5 2 257111 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo28 1968 [2408, 2442, 2500] (by decide) (sb82_28_ok 21343) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo28; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_29 : AvS (sb82_29 16570) 0 5 642779 23 := mkAv _ _ _ _ _ [2406, 2432, 2500] (sb82_29_ok 16570)
theorem av_solo_30 : AvS (sb82_30 19827) 0 5 642779 19 := mkAv _ _ _ _ _ [2407, 2435, 2500] (sb82_30_ok 19827)
theorem av_solo_31 : AvS (sb82_31 25058) 0 5 642779 13 := mkAv _ _ _ _ _ [2407, 2435, 2500] (sb82_31_ok 25058)
theorem av_solo_32 : AvS (sb82_32 7002) 0 4 514223 46 := mkAv _ _ _ _ _ [2407, 2436, 2500] (sb82_32_ok 7002)
private def reqSolo33 : Request := ⟨sb82_33 16518,0,2,1,257111,22⟩
theorem av_solo_33 : AvS (sb82_33 16518) 0 2 257111 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo33 2328 [2407, 2435, 2500] (by decide) (sb82_33_ok 16518) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo33; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo34 : Request := ⟨sb82_34 21429,0,3,1,385667,20⟩
theorem av_solo_34 : AvS (sb82_34 21429) 0 3 385667 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo34 2480 [2407, 2435, 2500] (by decide) (sb82_34_ok 21429) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo34; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo35 : Request := ⟨sb82_35 22243,0,2,1,257111,21⟩
theorem av_solo_35 : AvS (sb82_35 22243) 0 2 257111 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo35 2328 [2407, 2435, 2500] (by decide) (sb82_35_ok 22243) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo35; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
theorem av_solo_36 : AvS (sb82_36 32069) 18 7 899891 1 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_36_ok 32069)
theorem av_solo_37 : AvS (sb82_37 34325) 1 4 514223 32 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_37_ok 34325)
theorem av_solo_38 : AvS (sb82_38 18756) 15 6 771335 37 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_38_ok 18756)
theorem av_solo_39 : AvS (sb82_39 22119) 0 4 514223 32 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_39_ok 22119)
theorem av_solo_40 : AvS (sb82_40 21970) 9 5 642779 35 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_40_ok 21970)
theorem av_solo_41 : AvS (sb82_41 34514) 7 5 642779 23 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_41_ok 34514)
theorem av_solo_42 : AvS (sb82_42 41871) 7 5 642779 19 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_42_ok 41871)
theorem av_solo_43 : AvS (sb82_43 53420) 7 5 642779 13 := mkAv _ _ _ _ _ [2406, 2430, 2500] (sb82_43_ok 53420)
theorem av_solo_44 : AvS (sb82_44 12674) 0 4 514223 36 := mkAv _ _ _ _ _ [2405, 2426, 2500] (sb82_44_ok 12674)
private def reqSolo45 : Request := ⟨sb82_45 19256,15,2,1,257111,31⟩
theorem av_solo_45 : AvS (sb82_45 19256) 15 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo45 3269 [2406, 2430, 2500] (by decide) (sb82_45_ok 19256) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo45; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo46 : Request := ⟨sb82_46 22796,9,4,1,514223,23⟩
theorem av_solo_46 : AvS (sb82_46 22796) 9 4 514223 46 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo46 3262 [2406, 2430, 2500] (by decide) (sb82_46_ok 22796) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo46; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
private def reqSolo47 : Request := ⟨sb82_47 23272,13,3,1,385667,27⟩
theorem av_solo_47 : AvS (sb82_47 23272) 13 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo47 3197 [2406, 2430, 2500] (by decide) (sb82_47_ok 23272) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo47; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo48 : Request := ⟨sb82_48 24255,15,4,1,514223,27⟩
theorem av_solo_48 : AvS (sb82_48 24255) 15 4 514223 54 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo48 3458 [2406, 2430, 2500] (by decide) (sb82_48_ok 24255) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo48; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo49 : Request := ⟨sb82_49 24673,0,3,1,385667,19⟩
theorem av_solo_49 : AvS (sb82_49 24673) 0 3 385667 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo49 2972 [2405, 2426, 2500] (by decide) (sb82_49_ok 24673) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo49; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo50 : Request := ⟨sb82_50 25304,9,2,1,257111,25⟩
theorem av_solo_50 : AvS (sb82_50 25304) 9 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo50 3062 [2406, 2430, 2500] (by decide) (sb82_50_ok 25304) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo50; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo51 : Request := ⟨sb82_51 25613,0,2,1,257111,20⟩
theorem av_solo_51 : AvS (sb82_51 25613) 0 2 257111 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo51 2790 [2405, 2426, 2500] (by decide) (sb82_51_ok 25613) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo51; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo52 : Request := ⟨sb82_52 31124,7,3,1,385667,22⟩
theorem av_solo_52 : AvS (sb82_52 31124) 7 3 385667 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo52 3072 [2406, 2430, 2500] (by decide) (sb82_52_ok 31124) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo52; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo53 : Request := ⟨sb82_53 31409,5,2,1,257111,22⟩
theorem av_solo_53 : AvS (sb82_53 31409) 5 2 257111 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo53 2937 [2406, 2430, 2500] (by decide) (sb82_53_ok 31409) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo53; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo54 : Request := ⟨sb82_54 32666,7,2,1,257111,23⟩
theorem av_solo_54 : AvS (sb82_54 32666) 7 2 257111 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo54 2998 [2406, 2430, 2500] (by decide) (sb82_54_ok 32666) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo54; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
private def reqSolo55 : Request := ⟨sb82_55 36944,4,3,1,385667,20⟩
theorem av_solo_55 : AvS (sb82_55 36944) 4 3 385667 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo55 2904 [2406, 2430, 2500] (by decide) (sb82_55_ok 36944) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo55; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo56 : Request := ⟨sb82_56 37905,3,4,1,514223,18⟩
theorem av_solo_56 : AvS (sb82_56 37905) 3 4 514223 36 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo56 3263 [2406, 2430, 2500] (by decide) (sb82_56_ok 37905) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo56; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo57 : Request := ⟨sb82_57 49953,3,3,1,385667,19⟩
theorem av_solo_57 : AvS (sb82_57 49953) 3 3 385667 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo57 3063 [2406, 2430, 2500] (by decide) (sb82_57_ok 49953) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo57; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_58 : AvS (sb82_58 30094) 0 4 514223 28 := mkAv _ _ _ _ _ [2405, 2425, 2493, 2500] (sb82_58_ok 30094)
private def reqSolo59 : Request := ⟨sb82_59 31310,0,3,1,385667,18⟩
theorem av_solo_59 : AvS (sb82_59 31310) 0 3 385667 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo59 3623 [2405, 2425, 2494, 2500] (by decide) (sb82_59_ok 31310) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo59; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo60 : Request := ⟨sb82_60 32691,0,2,1,257111,19⟩
theorem av_solo_60 : AvS (sb82_60 32691) 0 2 257111 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo60 3401 [2405, 2425, 2494, 2500] (by decide) (sb82_60_ok 32691) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo60; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_61 : AvS (sb82_61 19414) 21 5 642779 45 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_61_ok 19414)
theorem av_solo_62 : AvS (sb82_62 62015) 13 5 642779 13 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_62_ok 62015)
theorem av_solo_63 : AvS (sb82_63 73461) 15 5 642779 13 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_63_ok 73461)
private def reqSolo64 : Request := ⟨sb82_64 30779,21,2,1,257111,27⟩
theorem av_solo_64 : AvS (sb82_64 30779) 21 2 257111 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo64 4677 [2404, 2421, 2478, 2500] (by decide) (sb82_64_ok 30779) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo64; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo65 : Request := ⟨sb82_65 35152,18,2,1,257111,25⟩
theorem av_solo_65 : AvS (sb82_65 35152) 18 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo65 4579 [2404, 2421, 2478, 2500] (by decide) (sb82_65_ok 35152) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo65; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo66 : Request := ⟨sb82_66 36576,21,3,1,385667,25⟩
theorem av_solo_66 : AvS (sb82_66 36576) 21 3 385667 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo66 4677 [2404, 2421, 2478, 2500] (by decide) (sb82_66_ok 36576) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo66; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_67 : AvS (sb82_67 43019) 0 4 514223 24 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_67_ok 43019)
theorem av_solo_68 : AvS (sb82_68 50130) 4 4 514223 28 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_68_ok 50130)
theorem av_solo_69 : AvS (sb82_69 51620) 0 4 514223 22 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_69_ok 51620)
theorem av_solo_70 : AvS (sb82_70 64620) 4 4 514223 26 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_70_ok 64620)
theorem av_solo_71 : AvS (sb82_71 70284) 0 4 514223 18 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_71_ok 70284)
theorem av_solo_72 : AvS (sb82_72 82338) 4 4 514223 24 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_72_ok 82338)
theorem av_solo_73 : AvS (sb82_73 101361) 4 4 514223 22 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_73_ok 101361)
theorem av_solo_74 : AvS (sb82_74 112598) 3 4 514223 18 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_74_ok 112598)
theorem av_solo_75 : AvS (sb82_75 23026) 7 4 514223 36 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_75_ok 23026)
theorem av_solo_76 : AvS (sb82_76 35042) 0 4 514223 26 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_76_ok 35042)
theorem av_solo_77 : AvS (sb82_77 38195) 6 4 514223 32 := mkAv _ _ _ _ _ [2404, 2421, 2478, 2500] (sb82_77_ok 38195)
private def reqSolo78 : Request := ⟨sb82_78 40551,9,3,1,385667,20⟩
theorem av_solo_78 : AvS (sb82_78 40551) 9 3 385667 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo78 4599 [2404, 2421, 2478, 2500] (by decide) (sb82_78_ok 40551) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo78; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo79 : Request := ⟨sb82_79 42128,9,2,1,257111,21⟩
theorem av_solo_79 : AvS (sb82_79 42128) 9 2 257111 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo79 4318 [2404, 2421, 2478, 2500] (by decide) (sb82_79_ok 42128) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo79; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
private def reqSolo80 : Request := ⟨sb82_80 44257,0,3,1,385667,17⟩
theorem av_solo_80 : AvS (sb82_80 44257) 0 3 385667 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo80 4341 [2404, 2421, 2478, 2500] (by decide) (sb82_80_ok 44257) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo80; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo81 : Request := ⟨sb82_81 47121,0,2,1,257111,18⟩
theorem av_solo_81 : AvS (sb82_81 47121) 0 2 257111 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo81 4076 [2404, 2421, 2478, 2500] (by decide) (sb82_81_ok 47121) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo81; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo82 : Request := ⟨sb82_82 48876,7,2,1,257111,20⟩
theorem av_solo_82 : AvS (sb82_82 48876) 7 2 257111 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo82 4263 [2404, 2421, 2478, 2500] (by decide) (sb82_82_ok 48876) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo82; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo83 : Request := ⟨sb82_83 60934,5,2,1,257111,19⟩
theorem av_solo_83 : AvS (sb82_83 60934) 5 2 257111 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo83 4196 [2404, 2421, 2478, 2500] (by decide) (sb82_83_ok 60934) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo83; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo84 : Request := ⟨sb82_84 68243,6,3,1,385667,18⟩
theorem av_solo_84 : AvS (sb82_84 68243) 6 3 385667 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo84 4683 [2404, 2421, 2478, 2500] (by decide) (sb82_84_ok 68243) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo84; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo85 : Request := ⟨sb82_85 76572,3,3,1,385667,17⟩
theorem av_solo_85 : AvS (sb82_85 76572) 3 3 385667 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo85 4420 [2404, 2421, 2478, 2500] (by decide) (sb82_85_ok 76572) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo85; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo86 : Request := ⟨sb82_86 87750,3,2,1,257111,18⟩
theorem av_solo_86 : AvS (sb82_86 87750) 3 2 257111 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo86 4150 [2404, 2421, 2478, 2500] (by decide) (sb82_86_ok 87750) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo86; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo87 : Request := ⟨sb82_87 72785,0,3,1,385667,16⟩
theorem av_solo_87 : AvS (sb82_87 72785) 0 3 385667 31 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo87 5209 [2404, 2420, 2474, 2500] (by decide) (sb82_87_ok 72785) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo87; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 31 ≤ _; omega)
private def reqSolo88 : Request := ⟨sb82_88 81237,0,2,1,257111,17⟩
theorem av_solo_88 : AvS (sb82_88 81237) 0 2 257111 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo88 4891 [2404, 2420, 2474, 2500] (by decide) (sb82_88_ok 81237) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo88; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo89 : Request := ⟨sb82_89 36344,45,3,1,385667,31⟩
theorem av_solo_89 : AvS (sb82_89 36344) 45 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo89 7168 [2403, 2416, 2459, 2500] (by decide) (sb82_89_ok 36344) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo89; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo90 : Request := ⟨sb82_90 41057,45,2,1,257111,31⟩
theorem av_solo_90 : AvS (sb82_90 41057) 45 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo90 7168 [2403, 2417, 2463, 2500] (by decide) (sb82_90_ok 41057) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo90; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_91 : AvS (sb82_91 51903) 13 4 514223 32 := mkAv _ _ _ _ _ [2403, 2416, 2459, 2500] (sb82_91_ok 51903)
theorem av_solo_92 : AvS (sb82_92 97292) 25 5 642779 13 := mkAv _ _ _ _ _ [2403, 2417, 2463, 2500] (sb82_92_ok 97292)
private def reqSolo93 : Request := ⟨sb82_93 67592,15,3,1,385667,19⟩
theorem av_solo_93 : AvS (sb82_93 67592) 15 3 385667 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo93 6488 [2403, 2416, 2459, 2500] (by decide) (sb82_93_ok 67592) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo93; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_94 : AvS (sb82_94 77284) 9 4 514223 26 := mkAv _ _ _ _ _ [2403, 2417, 2463, 2500] (sb82_94_ok 77284)
theorem av_solo_95 : AvS (sb82_95 59099) 9 4 514223 28 := mkAv _ _ _ _ _ [2403, 2416, 2459, 2500] (sb82_95_ok 59099)
private def reqSolo96 : Request := ⟨sb82_96 89725,7,2,1,257111,18⟩
theorem av_solo_96 : AvS (sb82_96 89725) 7 2 257111 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo96 6016 [2403, 2416, 2459, 2500] (by decide) (sb82_96_ok 89725) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo96; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
theorem av_solo_97 : AvS (sb82_97 29454) 52 5 642779 53 := mkAv _ _ _ _ _ [2403, 2416, 2459, 2500] (sb82_97_ok 29454)
theorem av_solo_98 : AvS (sb82_98 29936) 69 4 514223 66 := mkAv _ _ _ _ _ [2403, 2416, 2458, 2500] (sb82_98_ok 29936)
theorem av_solo_99 : AvS (sb82_99 47690) 60 5 642779 45 := mkAv _ _ _ _ _ [2403, 2416, 2458, 2500] (sb82_99_ok 47690)
private def reqSolo100 : Request := ⟨sb82_100 52208,69,3,1,385667,31⟩
theorem av_solo_100 : AvS (sb82_100 52208) 69 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo100 10317 [2403, 2416, 2458, 2500] (by decide) (sb82_100_ok 52208) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo100; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_101 : AvS (sb82_101 57458) 69 6 771335 37 := mkAv _ _ _ _ _ [2403, 2416, 2458, 2500] (sb82_101_ok 57458)
private def reqSolo102 : Request := ⟨sb82_102 59446,69,2,1,257111,31⟩
theorem av_solo_102 : AvS (sb82_102 59446) 69 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo102 10317 [2403, 2416, 2458, 2500] (by decide) (sb82_102_ok 59446) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo102; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_103 : AvS (sb82_103 64648) 60 6 771335 27 := mkAv _ _ _ _ _ [2403, 2416, 2458, 2500] (sb82_103_ok 64648)
theorem av_solo_104 : AvS (sb82_104 86599) 60 6 771335 17 := mkAv _ _ _ _ _ [2403, 2416, 2458, 2500] (sb82_104_ok 86599)
private def reqSolo105 : Request := ⟨sb82_105 63900,60,3,1,385667,27⟩
theorem av_solo_105 : AvS (sb82_105 63900) 60 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo105 9967 [2403, 2416, 2458, 2500] (by decide) (sb82_105_ok 63900) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo105; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_106 : AvS (sb82_106 62848) 21 4 514223 32 := mkAv _ _ _ _ _ [2403, 2416, 2458, 2500] (sb82_106_ok 62848)
theorem av_solo_107 : AvS (sb82_107 41628) 79 5 642779 53 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_107_ok 41628)
theorem av_solo_108 : AvS (sb82_108 36216) 45 4 514223 46 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_108_ok 36216)
private def reqSolo109 : Request := ⟨sb82_109 74342,104,3,1,385667,31⟩
theorem av_solo_109 : AvS (sb82_109 74342) 104 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo109 14968 [2402, 2412, 2444, 2500] (by decide) (sb82_109_ok 74342) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo109; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_110 : AvS (sb82_110 76170) 104 6 771335 39 := mkAv _ _ _ _ _ [2403, 2415, 2454, 2500] (sb82_110_ok 76170)
theorem av_solo_111 : AvS (sb82_111 80222) 119 6 771335 45 := mkAv _ _ _ _ _ [2403, 2415, 2454, 2500] (sb82_111_ok 80222)
theorem av_solo_112 : AvS (sb82_112 82017) 104 6 771335 37 := mkAv _ _ _ _ _ [2403, 2415, 2454, 2500] (sb82_112_ok 82017)
private def reqSolo113 : Request := ⟨sb82_113 84171,104,2,1,257111,31⟩
theorem av_solo_113 : AvS (sb82_113 84171) 104 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo113 14968 [2402, 2412, 2444, 2500] (by decide) (sb82_113_ok 84171) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo113; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_114 : AvS (sb82_114 88322) 104 6 771335 35 := mkAv _ _ _ _ _ [2403, 2415, 2454, 2500] (sb82_114_ok 88322)
theorem av_solo_115 : AvS (sb82_115 119635) 104 7 899891 1 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_115_ok 119635)
theorem av_solo_116 : AvS (sb82_116 43277) 79 4 514223 54 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_116_ok 43277)
theorem av_solo_117 : AvS (sb82_117 67177) 91 5 642779 45 := mkAv _ _ _ _ _ [2403, 2415, 2454, 2500] (sb82_117_ok 67177)
private def reqSolo118 : Request := ⟨sb82_118 81069,79,2,1,257111,27⟩
theorem av_solo_118 : AvS (sb82_118 81069) 79 2 257111 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo118 14119 [2402, 2412, 2444, 2500] (by decide) (sb82_118_ok 81069) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo118; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_119 : AvS (sb82_119 92493) 91 6 771335 27 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_119_ok 92493)
theorem av_solo_120 : AvS (sb82_120 124850) 79 6 771335 9 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_120_ok 124850)
private def reqSolo121 : Request := ⟨sb82_121 90403,91,3,1,385667,27⟩
theorem av_solo_121 : AvS (sb82_121 90403) 91 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo121 14479 [2402, 2412, 2444, 2500] (by decide) (sb82_121_ok 90403) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo121; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo122 : Request := ⟨sb82_122 92676,79,3,1,385667,25⟩
theorem av_solo_122 : AvS (sb82_122 92676) 79 3 385667 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo122 14081 [2402, 2412, 2444, 2500] (by decide) (sb82_122_ok 92676) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo122; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_123 : AvS (sb82_123 76389) 69 5 642779 35 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_123_ok 76389)
theorem av_solo_124 : AvS (sb82_124 122296) 60 5 642779 23 := mkAv _ _ _ _ _ [2403, 2415, 2454, 2500] (sb82_124_ok 122296)
private def reqSolo125 : Request := ⟨sb82_125 87508,69,2,1,257111,25⟩
theorem av_solo_125 : AvS (sb82_125 87508) 69 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo125 13772 [2402, 2412, 2444, 2500] (by decide) (sb82_125_ok 87508) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo125; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_126 : AvS (sb82_126 61699) 39 4 514223 36 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_126_ok 61699)
private def reqSolo127 : Request := ⟨sb82_127 121601,39,3,1,385667,19⟩
theorem av_solo_127 : AvS (sb82_127 121601) 39 3 385667 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo127 13749 [2402, 2412, 2444, 2500] (by decide) (sb82_127_ok 121601) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo127; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_128 : AvS (sb82_128 55301) 136 4 514223 66 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_128_ok 55301)
theorem av_solo_129 : AvS (sb82_129 108159) 178 6 771335 45 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_129_ok 108159)
private def reqSolo130 : Request := ⟨sb82_130 136268,178,3,1,385667,31⟩
theorem av_solo_130 : AvS (sb82_130 136268) 178 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo130 23441 [2402, 2412, 2444, 2500] (by decide) (sb82_130_ok 136268) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo130; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_131 : AvS (sb82_131 78285) 156 5 642779 53 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_131_ok 78285)
theorem av_solo_132 : AvS (sb82_132 90302) 136 5 642779 45 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_132_ok 90302)
theorem av_solo_133 : AvS (sb82_133 105661) 156 6 771335 39 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_133_ok 105661)
theorem av_solo_134 : AvS (sb82_134 113557) 156 6 771335 37 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_134_ok 113557)
private def reqSolo135 : Request := ⟨sb82_135 113938,156,2,1,257111,31⟩
theorem av_solo_135 : AvS (sb82_135 113938) 156 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo135 22398 [2402, 2411, 2440, 2500] (by decide) (sb82_135_ok 113938) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo135; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo136 : Request := ⟨sb82_136 121879,136,3,1,385667,27⟩
theorem av_solo_136 : AvS (sb82_136 121879) 136 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo136 21958 [2402, 2411, 2440, 2500] (by decide) (sb82_136_ok 121879) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo136; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_137 : AvS (sb82_137 150405) 156 7 899891 9 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_137_ok 150405)
theorem av_solo_138 : AvS (sb82_138 160517) 156 6 771335 27 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_138_ok 160517)
theorem av_solo_139 : AvS (sb82_139 172561) 136 6 771335 17 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_139_ok 172561)
theorem av_solo_140 : AvS (sb82_140 171341) 156 7 899891 1 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_140_ok 171341)
theorem av_solo_141 : AvS (sb82_141 210670) 136 6 771335 9 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_141_ok 210670)
private def reqSolo142 : Request := ⟨sb82_142 143086,136,2,1,257111,27⟩
theorem av_solo_142 : AvS (sb82_142 143086) 136 2 257111 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo142 21898 [2402, 2412, 2444, 2500] (by decide) (sb82_142_ok 143086) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo142; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_143 : AvS (sb82_143 101878) 119 5 642779 39 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_143_ok 101878)
private def reqSolo144 : Request := ⟨sb82_144 126709,119,3,1,385667,25⟩
theorem av_solo_144 : AvS (sb82_144 126709) 119 3 385667 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo144 21412 [2402, 2411, 2440, 2500] (by decide) (sb82_144_ok 126709) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo144; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_145 : AvS (sb82_145 132044) 119 5 642779 35 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_145_ok 132044)
private def reqSolo146 : Request := ⟨sb82_146 153681,119,2,1,257111,25⟩
theorem av_solo_146 : AvS (sb82_146 153681) 119 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo146 21254 [2402, 2412, 2444, 2500] (by decide) (sb82_146_ok 153681) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo146; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_147 : AvS (sb82_147 204493) 91 5 642779 19 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_147_ok 204493)
theorem av_solo_148 : AvS (sb82_148 258568) 91 5 642779 13 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_148_ok 258568)
private def reqSolo149 : Request := ⟨sb82_149 138515,91,3,1,385667,22⟩
theorem av_solo_149 : AvS (sb82_149 138515) 91 3 385667 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo149 21849 [2402, 2412, 2444, 2500] (by decide) (sb82_149_ok 138515) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo149; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo150 : Request := ⟨sb82_150 141024,91,2,1,257111,23⟩
theorem av_solo_150 : AvS (sb82_150 141024) 91 2 257111 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo150 20515 [2402, 2412, 2444, 2500] (by decide) (sb82_150_ok 141024) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo150; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
theorem av_solo_151 : AvS (sb82_151 102930) 69 4 514223 36 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_151_ok 102930)
private def reqSolo152 : Request := ⟨sb82_152 142770,79,2,1,257111,22⟩
theorem av_solo_152 : AvS (sb82_152 142770) 79 2 257111 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo152 19938 [2402, 2412, 2444, 2500] (by decide) (sb82_152_ok 142770) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo152; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo153 : Request := ⟨sb82_153 183777,79,3,1,385667,20⟩
theorem av_solo_153 : AvS (sb82_153 183777) 79 3 385667 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo153 21489 [2402, 2412, 2444, 2500] (by decide) (sb82_153_ok 183777) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo153; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
theorem av_solo_154 : AvS (sb82_154 151510) 204 6 771335 37 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_154_ok 151510)
private def reqSolo155 : Request := ⟨sb82_155 153796,204,2,1,257111,31⟩
theorem av_solo_155 : AvS (sb82_155 153796) 204 2 257111 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo155 28387 [2402, 2411, 2440, 2500] (by decide) (sb82_155_ok 153796) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo155; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo156 : Request := ⟨sb82_156 163358,178,3,1,385667,27⟩
theorem av_solo_156 : AvS (sb82_156 163358) 178 3 385667 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo156 27488 [2402, 2411, 2440, 2500] (by decide) (sb82_156_ok 163358) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo156; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_157 : AvS (sb82_157 82374) 156 4 514223 54 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_157_ok 82374)
theorem av_solo_158 : AvS (sb82_158 84308) 119 4 514223 46 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_158_ok 84308)
theorem av_solo_159 : AvS (sb82_159 135663) 91 4 514223 36 := mkAv _ _ _ _ _ [2402, 2412, 2444, 2500] (sb82_159_ok 135663)
theorem av_solo_160 : AvS (sb82_160 105020) 266 4 514223 66 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_160_ok 105020)
private def reqSolo161 : Request := ⟨sb82_161 189465,266,3,1,385667,31⟩
theorem av_solo_161 : AvS (sb82_161 189465) 266 3 385667 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo161 35165 [2402, 2411, 2440, 2500] (by decide) (sb82_161_ok 189465) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo161; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_162 : AvS (sb82_162 258311) 266 7 899891 9 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_162_ok 258311)
theorem av_solo_163 : AvS (sb82_163 294361) 266 7 899891 1 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_163_ok 294361)
theorem av_solo_164 : AvS (sb82_164 161802) 233 6 771335 37 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_164_ok 161802)
theorem av_solo_165 : AvS (sb82_165 173210) 233 5 642779 45 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_165_ok 173210)
theorem av_solo_166 : AvS (sb82_166 173535) 233 6 771335 35 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_166_ok 173535)
theorem av_solo_167 : AvS (sb82_167 227409) 233 6 771335 27 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_167_ok 227409)
theorem av_solo_168 : AvS (sb82_168 186991) 204 5 642779 39 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_168_ok 186991)
private def reqSolo169 : Request := ⟨sb82_169 201526,204,2,1,257111,27⟩
theorem av_solo_169 : AvS (sb82_169 201526) 204 2 257111 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo169 33013 [2402, 2411, 2440, 2500] (by decide) (sb82_169_ok 201526) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo169; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_170 : AvS (sb82_170 222648) 204 6 771335 21 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_170_ok 222648)
theorem av_solo_171 : AvS (sb82_171 248670) 204 6 771335 17 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_171_ok 248670)
theorem av_solo_172 : AvS (sb82_172 303388) 204 6 771335 9 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_172_ok 303388)
private def reqSolo173 : Request := ⟨sb82_173 233485,204,3,1,385667,25⟩
theorem av_solo_173 : AvS (sb82_173 233485) 204 3 385667 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo173 32922 [2402, 2411, 2440, 2500] (by decide) (sb82_173_ok 233485) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo173; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_174 : AvS (sb82_174 184815) 178 5 642779 35 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_174_ok 184815)
private def reqSolo175 : Request := ⟨sb82_175 212569,178,2,1,257111,25⟩
theorem av_solo_175 : AvS (sb82_175 212569) 178 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo175 32102 [2402, 2411, 2440, 2500] (by decide) (sb82_175_ok 212569) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo175; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_176 : AvS (sb82_176 293186) 156 5 642779 23 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_176_ok 293186)
private def reqSolo177 : Request := ⟨sb82_177 245873,156,3,1,385667,22⟩
theorem av_solo_177 : AvS (sb82_177 245873) 156 3 385667 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo177 33488 [2402, 2411, 2440, 2500] (by decide) (sb82_177_ok 245873) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo177; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo178 : Request := ⟨sb82_178 251974,156,2,1,257111,23⟩
theorem av_solo_178 : AvS (sb82_178 251974) 156 2 257111 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo178 31444 [2402, 2411, 2440, 2500] (by decide) (sb82_178_ok 251974) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo178; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
theorem av_solo_179 : AvS (sb82_179 288966) 136 5 642779 19 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_179_ok 288966)
theorem av_solo_180 : AvS (sb82_180 366682) 136 5 642779 13 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_180_ok 366682)
private def reqSolo181 : Request := ⟨sb82_181 249395,136,2,1,257111,22⟩
theorem av_solo_181 : AvS (sb82_181 249395) 136 2 257111 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo181 30866 [2402, 2411, 2440, 2500] (by decide) (sb82_181_ok 249395) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo181; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo182 : Request := ⟨sb82_182 262441,119,2,1,257111,21⟩
theorem av_solo_182 : AvS (sb82_182 262441) 119 2 257111 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo182 30387 [2402, 2411, 2440, 2500] (by decide) (sb82_182_ok 262441) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo182; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
private def reqSolo183 : Request := ⟨sb82_183 281208,104,3,1,385667,19⟩
theorem av_solo_183 : AvS (sb82_183 281208) 104 3 385667 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo183 31931 [2402, 2411, 2440, 2500] (by decide) (sb82_183_ok 281208) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo183; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo184 : Request := ⟨sb82_184 293153,104,2,1,257111,20⟩
theorem av_solo_184 : AvS (sb82_184 293153) 104 2 257111 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo184 29982 [2402, 2411, 2440, 2500] (by decide) (sb82_184_ok 293153) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo184; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo185 : Request := ⟨sb82_185 337619,91,3,1,385667,18⟩
theorem av_solo_185 : AvS (sb82_185 337619) 91 3 385667 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo185 31561 [2402, 2411, 2440, 2500] (by decide) (sb82_185_ok 337619) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo185; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
theorem av_solo_186 : AvS (sb82_186 281414) 69 4 514223 26 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_186_ok 281414)
theorem av_solo_187 : AvS (sb82_187 342709) 69 4 514223 24 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_187_ok 342709)
theorem av_solo_188 : AvS (sb82_188 411769) 69 4 514223 22 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_188_ok 411769)
theorem av_solo_189 : AvS (sb82_189 479167) 60 4 514223 18 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_189_ok 479167)
theorem av_solo_190 : AvS (sb82_190 265737) 79 4 514223 28 := mkAv _ _ _ _ _ [2402, 2412, 2443, 2500] (sb82_190_ok 265737)
private def reqSolo191 : Request := ⟨sb82_191 284788,79,2,1,257111,19⟩
theorem av_solo_191 : AvS (sb82_191 284788) 79 2 257111 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo191 29330 [2402, 2411, 2440, 2500] (by decide) (sb82_191_ok 284788) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo191; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo192 : Request := ⟨sb82_192 356856,69,3,1,385667,17⟩
theorem av_solo_192 : AvS (sb82_192 356856) 69 3 385667 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo192 30963 [2402, 2411, 2440, 2500] (by decide) (sb82_192_ok 356856) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo192; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
theorem av_solo_193 : AvS (sb82_193 428936) 452 7 899891 9 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_193_ok 428936)
theorem av_solo_194 : AvS (sb82_194 173254) 347 4 514223 54 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_194_ok 173254)
private def reqSolo195 : Request := ⟨sb82_195 348004,304,2,1,257111,25⟩
theorem av_solo_195 : AvS (sb82_195 348004) 304 2 257111 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo195 54375 [2402, 2411, 2440, 2500] (by decide) (sb82_195_ok 348004) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo195; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo196 : Request := ⟨sb82_196 406673,266,2,1,257111,23⟩
theorem av_solo_196 : AvS (sb82_196 406673) 266 2 257111 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo196 53239 [2402, 2411, 2440, 2500] (by decide) (sb82_196_ok 406673) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo196; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
theorem av_solo_197 : AvS (sb82_197 476677) 233 5 642779 19 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_197_ok 476677)
private def reqSolo198 : Request := ⟨sb82_198 405888,233,2,1,257111,22⟩
theorem av_solo_198 : AvS (sb82_198 405888) 233 2 257111 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo198 52294 [2402, 2411, 2440, 2500] (by decide) (sb82_198_ok 405888) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo198; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
theorem av_solo_199 : AvS (sb82_199 300199) 204 4 514223 36 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_199_ok 300199)
theorem av_solo_200 : AvS (sb82_200 194170) 204 4 514223 40 := mkAv _ _ _ _ _ [2402, 2411, 2440, 2500] (sb82_200_ok 194170)
private def reqSolo201 : Request := ⟨sb82_201 413080,204,3,1,385667,20⟩
theorem av_solo_201 : AvS (sb82_201 413080) 204 3 385667 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo201 54833 [2402, 2411, 2440, 2500] (by decide) (sb82_201_ok 413080) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo201; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo202 : Request := ⟨sb82_202 425415,204,2,1,257111,21⟩
theorem av_solo_202 : AvS (sb82_202 425415) 204 2 257111 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo202 51486 [2402, 2411, 2440, 2500] (by decide) (sb82_202_ok 425415) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo202; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
private def reqSolo203 : Request := ⟨sb82_203 469646,178,2,1,257111,20⟩
theorem av_solo_203 : AvS (sb82_203 469646) 178 2 257111 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo203 50785 [2402, 2411, 2440, 2500] (by decide) (sb82_203_ok 469646) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo203; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo204 : Request := ⟨sb82_204 567050,119,3,1,385667,17⟩
theorem av_solo_204 : AvS (sb82_204 567050) 119 3 385667 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo204 52461 [2402, 2411, 2440, 2500] (by decide) (sb82_204_ok 567050) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo204; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo205 : Request := ⟨sb82_205 606664,119,2,1,257111,18⟩
theorem av_solo_205 : AvS (sb82_205 606664) 119 2 257111 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo205 49259 [2402, 2411, 2440, 2500] (by decide) (sb82_205_ok 606664) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo205; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo206 : Request := ⟨sb82_206 718316,91,3,1,385667,16⟩
theorem av_solo_206 : AvS (sb82_206 718316) 91 3 385667 31 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo206 55228 [2402, 2411, 2440, 2500] (by decide) (sb82_206_ok 718316) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo206; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 31 ≤ _; omega)
private def reqSolo207 : Request := ⟨sb82_207 791800,91,2,1,257111,17⟩
theorem av_solo_207 : AvS (sb82_207 791800) 91 2 257111 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo207 48576 [2402, 2411, 2440, 2500] (by decide) (sb82_207_ok 791800) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo207; decide +kernel) (Research6969.PhysicalWindowA.Compact.rectangleCover (A := 179594) (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
end
end Koala6978.Band78A1.RescueSrc
