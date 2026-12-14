import ProximityPrize.Benchmark.TargetLower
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
    (hJ : req.shape.J < 131071 - 2511) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179613 2368 req.reserve)
    (hcov : Cover (Triangular req) 2511 2368 ends)
    {h : ℕ} (lo : 2368 ≤ h) (hi : h ≤ 2511)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179613 2368 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2511) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179613 2368 req.reserve)
    (hcov : Cover (Rectangle req sh) 2511 2368 ends)
    {h : ℕ} (lo : 2368 ≤ h) (hi : h ≤ 2511)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179613 2368 h req.reserve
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
  ∀ {h : ℕ}, 2368 ≤ h → h ≤ 2511 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
    a ≤ jetDegree G → wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw → sd ≤ seedDegree G →
    ∃ Q ∈ evaluated Crt word b.shape (Lower6960.HelperSource.cutoffCount b.shape 179613 h r - 1), ¬ G ∣ Q

private theorem mkAv (b : P1_7.Bank) (r a wt sd : ℕ) (ends : List ℕ) (hb : P3_7_1.BankOK b)
    (hJ : b.shape.J < 131071 - 2511 := by decide) (hU : b.shape.U < K1.p := by decide)
    (hres : 2 * r ≤ b.shape.B := by decide)
    (hw : Lower6960.HelperSource.WidthGuard b 179613 2368 r := by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (hcov : Cover (Triangular ⟨b, r, a, 1, wt, sd⟩) 2511 2368 ends := by exact _root_.Opt6972FastCover.triangleCover (by decide +kernel)) :
    AvS b r a wt sd :=
  fun {_} lo hi {_} Crt word {_} M irr sl us hd hwt hs =>
    avoiding_of_tri_cover ⟨b, r, a, 1, wt, sd⟩ ends hb rfl hJ hU hres hw hcov lo hi Crt word M irr sl us hd hwt hs

abbrev bankS_400_558_125 (u : ℕ) : P1_7.Bank := ⟨⟨400, 558, 125, u⟩, 1995984076800, 2768333246⟩
theorem bankS_400_558_125_ok (u : ℕ) : P3_7_1.BankOK (bankS_400_558_125 u) := bank_ok 400 558 125 u 1995984076800 2768333246 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_500_697_156 (u : ℕ) : P1_7.Bank := ⟨⟨500, 697, 156, u⟩, 3884689915904, 6714830451⟩
theorem bankS_500_697_156_ok (u : ℕ) : P3_7_1.BankOK (bankS_500_697_156 u) := bank_ok 500 697 156 u 3884689915904 6714830451 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_500_697_157 (u : ℕ) : P1_7.Bank := ⟨⟨500, 697, 157, u⟩, 3903406735360, 6748035468⟩
theorem bankS_500_697_157_ok (u : ℕ) : P3_7_1.BankOK (bankS_500_697_157 u) := bank_ok 500 697 157 u 3903406735360 6748035468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_600_836_186 (u : ℕ) : P1_7.Bank := ⟨⟨600, 836, 186, u⟩, 6669934526464, 13806175144⟩
theorem bankS_600_836_186_ok (u : ℕ) : P3_7_1.BankOK (bankS_600_836_186 u) := bank_ok 600 836 186 u 6669934526464 13806175144 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_600_836_188 (u : ℕ) : P1_7.Bank := ⟨⟨600, 836, 188, u⟩, 6723913383936, 13920819157⟩
theorem bankS_600_836_188_ok (u : ℕ) : P3_7_1.BankOK (bankS_600_836_188 u) := bank_ok 600 836 188 u 6723913383936 13920819157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_600_837_186 (u : ℕ) : P1_7.Bank := ⟨⟨600, 837, 186, u⟩, 6669934526464, 13859362619⟩
theorem bankS_600_837_186_ok (u : ℕ) : P3_7_1.BankOK (bankS_600_837_186 u) := bank_ok 600 837 186 u 6669934526464 13859362619 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_600_837_188 (u : ℕ) : P1_7.Bank := ⟨⟨600, 837, 188, u⟩, 6723913383936, 13974464476⟩
theorem bankS_600_837_188_ok (u : ℕ) : P3_7_1.BankOK (bankS_600_837_188 u) := bank_ok 600 837 188 u 6723913383936 13974464476 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_750_1046_233 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1046, 233, u⟩, 13028066328576, 33799537945⟩
theorem bankS_750_1046_233_ok (u : ℕ) : P3_7_1.BankOK (bankS_750_1046_233 u) := bank_ok 750 1046 233 u 13028066328576 33799537945 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_750_1046_235 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1046, 235, u⟩, 13112340643840, 34023899792⟩
theorem bankS_750_1046_235_ok (u : ℕ) : P3_7_1.BankOK (bankS_750_1046_235 u) := bank_ok 750 1046 235 u 13112340643840 34023899792 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_925_1289_290 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1289, 290, u⟩, 24581089525760, 78432060073⟩
theorem bankS_925_1289_290_ok (u : ℕ) : P3_7_1.BankOK (bankS_925_1289_290 u) := bank_ok 925 1289 290 u 24581089525760 78432060073 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_925_1290_284 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1290, 284, u⟩, 24195743088640, 77363997763⟩
theorem bankS_925_1290_284_ok (u : ℕ) : P3_7_1.BankOK (bankS_925_1290_284 u) := bank_ok 925 1290 284 u 24195743088640 77363997763 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_925_1290_287 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1290, 287, u⟩, 24388829184000, 77997177838⟩
theorem bankS_925_1290_287_ok (u : ℕ) : P3_7_1.BankOK (bankS_925_1290_287 u) := bank_ok 925 1290 287 u 24388829184000 77997177838 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_925_1290_290 (u : ℕ) : P1_7.Bank := ⟨⟨925, 1290, 290, u⟩, 24581089525760, 78628114533⟩
theorem bankS_925_1290_290_ok (u : ℕ) : P3_7_1.BankOK (bankS_925_1290_290 u) := bank_ok 925 1290 290 u 24581089525760 78628114533 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1150_1604_357 (u : ℕ) : P1_7.Bank := ⟨⟨1150, 1604, 357, u⟩, 46838609346560, 186261579492⟩
theorem bankS_1150_1604_357_ok (u : ℕ) : P3_7_1.BankOK (bankS_1150_1604_357 u) := bank_ok 1150 1604 357 u 46838609346560 186261579492 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1150_1604_361 (u : ℕ) : P1_7.Bank := ⟨⟨1150, 1604, 361, u⟩, 47234595160064, 187877525497⟩
theorem bankS_1150_1604_361_ok (u : ℕ) : P3_7_1.BankOK (bankS_1150_1604_361 u) := bank_ok 1150 1604 361 u 47234595160064 187877525497 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1400_1952_435 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1952, 435, u⟩, 84503562813440, 408552142575⟩
theorem bankS_1400_1952_435_ok (u : ℕ) : P3_7_1.BankOK (bankS_1400_1952_435 u) := bank_ok 1400 1952 435 u 84503562813440 408552142575 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1400_1952_440 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1952, 440, u⟩, 85236708802560, 412189529332⟩
theorem bankS_1400_1952_440_ok (u : ℕ) : P3_7_1.BankOK (bankS_1400_1952_440 u) := bank_ok 1400 1952 440 u 85236708802560 412189529332 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1400_1953_430 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1953, 430, u⟩, 83766949969920, 405568523414⟩
theorem bankS_1400_1953_430_ok (u : ℕ) : P3_7_1.BankOK (bankS_1400_1953_430 u) := bank_ok 1400 1953 430 u 83766949969920 405568523414 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1400_1953_435 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1953, 435, u⟩, 84503562813440, 409226395211⟩
theorem bankS_1400_1953_435_ok (u : ℕ) : P3_7_1.BankOK (bankS_1400_1953_435 u) := bank_ok 1400 1953 435 u 84503562813440 409226395211 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1400_1953_440 (u : ℕ) : P1_7.Bank := ⟨⟨1400, 1953, 440, u⟩, 85236708802560, 412870004533⟩
theorem bankS_1400_1953_440_ok (u : ℕ) : P3_7_1.BankOK (bankS_1400_1953_440 u) := bank_ok 1400 1953 440 u 85236708802560 412870004533 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_1700_2372_534 (u : ℕ) : P1_7.Bank := ⟨⟨1700, 2372, 534, u⟩, 152461294960640, 897195876758⟩
theorem bankS_1700_2372_534_ok (u : ℕ) : P3_7_1.BankOK (bankS_1700_2372_534 u) := bank_ok 1700 2372 534 u 152461294960640 897195876758 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2050_2858_643 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2858, 643, u⟩, 266926432976896, 1888880070706⟩
theorem bankS_2050_2858_643_ok (u : ℕ) : P3_7_1.BankOK (bankS_2050_2858_643 u) := bank_ok 2050 2858 643 u 266926432976896 1888880070706 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2050_2859_636 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2859, 636, u⟩, 264724645412864, 1875007971135⟩
theorem bankS_2050_2859_636_ok (u : ℕ) : P3_7_1.BankOK (bankS_2050_2859_636 u) := bank_ok 2050 2859 636 u 264724645412864 1875007971135 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2050_2859_643 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2859, 643, u⟩, 266926432976896, 1891009859206⟩
theorem bankS_2050_2859_643_ok (u : ℕ) : P3_7_1.BankOK (bankS_2050_2859_643 u) := bank_ok 2050 2859 643 u 266926432976896 1891009859206 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2050_2860_629 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2860, 629, u⟩, 262512877240320, 1861039989592⟩
theorem bankS_2050_2860_629_ok (u : ℕ) : P3_7_1.BankOK (bankS_2050_2860_629 u) := bank_ok 2050 2860 629 u 262512877240320 1861039989592 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2050_2860_636 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2860, 636, u⟩, 264724645412864, 1877120701391⟩
theorem bankS_2050_2860_636_ok (u : ℕ) : P3_7_1.BankOK (bankS_2050_2860_636 u) := bank_ok 2050 2860 636 u 264724645412864 1877120701391 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2050_2860_643 (u : ℕ) : P1_7.Bank := ⟨⟨2050, 2860, 643, u⟩, 266926432976896, 1893141282500⟩
theorem bankS_2050_2860_643_ok (u : ℕ) : P3_7_1.BankOK (bankS_2050_2860_643 u) := bank_ok 2050 2860 643 u 266926432976896 1893141282500 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2450_3416_762 (u : ℕ) : P1_7.Bank := ⟨⟨2450, 3416, 762, u⟩, 452575913574400, 3827716055864⟩
theorem bankS_2450_3416_762_ok (u : ℕ) : P3_7_1.BankOK (bankS_2450_3416_762 u) := bank_ok 2450 3416 762 u 452575913574400 3827716055864 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2950_4113_907 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4113, 907, u⟩, 782933659484160, 7969762555856⟩
theorem bankS_2950_4113_907_ok (u : ℕ) : P3_7_1.BankOK (bankS_2950_4113_907 u) := bank_ok 2950 4113 907 u 782933659484160 7969762555856 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2950_4113_918 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4113, 918, u⟩, 790122301751296, 8044812099721⟩
theorem bankS_2950_4113_918_ok (u : ℕ) : P3_7_1.BankOK (bankS_2950_4113_918 u) := bank_ok 2950 4113 918 u 790122301751296 8044812099721 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2950_4113_929 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4113, 929, u⟩, 797275640299520, 8119556397147⟩
theorem bankS_2950_4113_929_ok (u : ℕ) : P3_7_1.BankOK (bankS_2950_4113_929 u) := bank_ok 2950 4113 929 u 797275640299520 8119556397147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_2950_4115_918 (u : ℕ) : P1_7.Bank := ⟨⟨2950, 4115, 918, u⟩, 790122301751296, 8057419158605⟩
theorem bankS_2950_4115_918_ok (u : ℕ) : P3_7_1.BankOK (bankS_2950_4115_918 u) := bank_ok 2950 4115 918 u 790122301751296 8057419158605 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3600_5020_1119 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 5020, 1119, u⟩, 1434293192622080, 17828060069834⟩
theorem bankS_3600_5020_1119_ok (u : ℕ) : P3_7_1.BankOK (bankS_3600_5020_1119 u) := bank_ok 3600 5020 1119 u 1434293192622080 17828060069834 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_3600_5021_1119 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 5021, 1119, u⟩, 1434293192622080, 17839502051434⟩
theorem bankS_3600_5021_1119_ok (u : ℕ) : P3_7_1.BankOK (bankS_3600_5021_1119 u) := bank_ok 3600 5021 1119 u 1434293192622080 17839502051434 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5995_1338 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5995, 1338, u⟩, 2445640130625536, 36286841518835⟩
theorem bankS_4300_5995_1338_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5995_1338 u) := bank_ok 4300 5995 1338 u 2445640130625536 36286841518835 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5996_1338 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5996, 1338, u⟩, 2445640130625536, 36306343589202⟩
theorem bankS_4300_5996_1338_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5996_1338 u) := bank_ok 4300 5996 1338 u 2445640130625536 36306343589202 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5996_1354 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5996, 1354, u⟩, 2467745301790720, 36643111658386⟩
theorem bankS_4300_5996_1354_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5996_1354 u) := bank_ok 4300 5996 1354 u 2467745301790720 36643111658386 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5997_1338 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5997, 1338, u⟩, 2445640130625536, 36325852793761⟩
theorem bankS_4300_5997_1338_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5997_1338 u) := bank_ok 4300 5997 1338 u 2445640130625536 36325852793761 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5997_1354 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5997, 1354, u⟩, 2467745301790720, 36662808432961⟩
theorem bankS_4300_5997_1354_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5997_1354 u) := bank_ok 4300 5997 1354 u 2467745301790720 36662808432961 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5998_1338 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5998, 1338, u⟩, 2445640130625536, 36345369133851⟩
theorem bankS_4300_5998_1338_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5998_1338 u) := bank_ok 4300 5998 1338 u 2445640130625536 36345369133851 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_4300_5998_1354 (u : ℕ) : P1_7.Bank := ⟨⟨4300, 5998, 1354, u⟩, 2467745301790720, 36682512417491⟩
theorem bankS_4300_5998_1354_ok (u : ℕ) : P3_7_1.BankOK (bankS_4300_5998_1354 u) := bank_ok 4300 5998 1354 u 2467745301790720 36682512417491 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_5400_7529_1660 (u : ℕ) : P1_7.Bank := ⟨⟨5400, 7529, 1660, u⟩, 4798128091299840, 89392057917217⟩
theorem bankS_5400_7529_1660_ok (u : ℕ) : P3_7_1.BankOK (bankS_5400_7529_1660 u) := bank_ok 5400 7529 1660 u 4798128091299840 89392057917217 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9202_2055 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9202, 2055, u⟩, 8844367568568320, 201426093731689⟩
theorem bankS_6600_9202_2055_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9202_2055 u) := bank_ok 6600 9202 2055 u 8844367568568320 201426093731689 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9203_2055 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9203, 2055, u⟩, 8844367568568320, 201496623045585⟩
theorem bankS_6600_9203_2055_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9203_2055 u) := bank_ok 6600 9203 2055 u 8844367568568320 201496623045585 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9203_2080 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9203, 2080, u⟩, 8925705451601920, 203398373850897⟩
theorem bankS_6600_9203_2080_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9203_2080 u) := bank_ok 6600 9203 2080 u 8925705451601920 203398373850897 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9204_2055 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9204, 2055, u⟩, 8844367568568320, 201567169170365⟩
theorem bankS_6600_9204_2055_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9204_2055 u) := bank_ok 6600 9204 2055 u 8844367568568320 201567169170365 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9204_2080 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9204, 2080, u⟩, 8925705451601920, 203469610081027⟩
theorem bankS_6600_9204_2080_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9204_2080 u) := bank_ok 6600 9204 2080 u 8925705451601920 203469610081027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9205_2055 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9205, 2055, u⟩, 8844367568568320, 201637732108085⟩
theorem bankS_6600_9205_2055_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9205_2055 u) := bank_ok 6600 9205 2055 u 8844367568568320 201637732108085 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9205_2080 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9205, 2080, u⟩, 8925705451601920, 203540863302522⟩
theorem bankS_6600_9205_2080_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9205_2080 u) := bank_ok 6600 9205 2080 u 8925705451601920 203540863302522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9206_2055 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9206, 2055, u⟩, 8844367568568320, 201708311860801⟩
theorem bankS_6600_9206_2055_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9206_2055 u) := bank_ok 6600 9206 2055 u 8844367568568320 201708311860801 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_6600_9206_2080 (u : ℕ) : P1_7.Bank := ⟨⟨6600, 9206, 2080, u⟩, 8925705451601920, 203612133517463⟩
theorem bankS_6600_9206_2080_ok (u : ℕ) : P3_7_1.BankOK (bankS_6600_9206_2080 u) := bank_ok 6600 9206 2080 u 8925705451601920 203612133517463 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8200_11433_2553 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11433, 2553, u⟩, 16958719784124416, 479866898481023⟩
theorem bankS_8200_11433_2553_ok (u : ℕ) : P3_7_1.BankOK (bankS_8200_11433_2553 u) := bank_ok 8200 11433 2553 u 16958719784124416 479866898481023 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8200_11434_2553 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11434, 2553, u⟩, 16958719784124416, 480002136414088⟩
theorem bankS_8200_11434_2553_ok (u : ℕ) : P3_7_1.BankOK (bankS_8200_11434_2553 u) := bank_ok 8200 11434 2553 u 16958719784124416 480002136414088 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8200_11435_2522 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11435, 2522, u⟩, 16802252651233280, 475595023938915⟩
theorem bankS_8200_11435_2522_ok (u : ℕ) : P3_7_1.BankOK (bankS_8200_11435_2522 u) := bank_ok 8200 11435 2522 u 16802252651233280 475595023938915 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8200_11437_2553 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11437, 2553, u⟩, 16958719784124416, 480408005892353⟩
theorem bankS_8200_11437_2553_ok (u : ℕ) : P3_7_1.BankOK (bankS_8200_11437_2553 u) := bank_ok 8200 11437 2553 u 16958719784124416 480408005892353 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_8200_11438_2553 (u : ℕ) : P1_7.Bank := ⟨⟨8200, 11438, 2553, u⟩, 16958719784124416, 480543347619978⟩
theorem bankS_8200_11438_2553_ok (u : ℕ) : P3_7_1.BankOK (bankS_8200_11438_2553 u) := bank_ok 8200 11438 2553 u 16958719784124416 480543347619978 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13943_3076 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13943, 3076, u⟩, 30473540265836544, 1051368141960907⟩
theorem bankS_10000_13943_3076_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13943_3076 u) := bank_ok 10000 13943 3076 u 30473540265836544 1051368141960907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13943_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13943, 3114, u⟩, 30758759527874560, 1061460570648062⟩
theorem bankS_10000_13943_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13943_3114 u) := bank_ok 10000 13943 3114 u 30758759527874560 1061460570648062 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13944_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13944, 3114, u⟩, 30758759527874560, 1061705866254107⟩
theorem bankS_10000_13944_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13944_3114 u) := bank_ok 10000 13944 3114 u 30758759527874560 1061705866254107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13945_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13945, 3114, u⟩, 30758759527874560, 1061951200448772⟩
theorem bankS_10000_13945_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13945_3114 u) := bank_ok 10000 13945 3114 u 30758759527874560 1061951200448772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13945_3152 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13945, 3152, u⟩, 31042551330897920, 1072006612871193⟩
theorem bankS_10000_13945_3152_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13945_3152 u) := bank_ok 10000 13945 3152 u 31042551330897920 1072006612871193 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13946_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13946, 3114, u⟩, 30758759527874560, 1062196573235172⟩
theorem bankS_10000_13946_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13946_3114 u) := bank_ok 10000 13946 3114 u 30758759527874560 1062196573235172 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13946_3152 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13946, 3152, u⟩, 31042551330897920, 1072254393777728⟩
theorem bankS_10000_13946_3152_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13946_3152 u) := bank_ok 10000 13946 3152 u 31042551330897920 1072254393777728 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13947_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13947, 3114, u⟩, 30758759527874560, 1062441984616422⟩
theorem bankS_10000_13947_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13947_3114 u) := bank_ok 10000 13947 3114 u 30758759527874560 1062441984616422 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13947_3152 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13947, 3152, u⟩, 31042551330897920, 1072502213690026⟩
theorem bankS_10000_13947_3152_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13947_3152 u) := bank_ok 10000 13947 3152 u 31042551330897920 1072502213690026 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13948_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13948, 3114, u⟩, 30758759527874560, 1062687434595637⟩
theorem bankS_10000_13948_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13948_3114 u) := bank_ok 10000 13948 3114 u 30758759527874560 1062687434595637 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13948_3152 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13948, 3152, u⟩, 31042551330897920, 1072750072611240⟩
theorem bankS_10000_13948_3152_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13948_3152 u) := bank_ok 10000 13948 3152 u 31042551330897920 1072750072611240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13949_3152 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13949, 3152, u⟩, 31042551330897920, 1072997970544523⟩
theorem bankS_10000_13949_3152_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13949_3152 u) := bank_ok 10000 13949 3152 u 31042551330897920 1072997970544523 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13950_3076 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13950, 3076, u⟩, 30473540265836544, 1053069083941855⟩
theorem bankS_10000_13950_3076_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13950_3076 u) := bank_ok 10000 13950 3076 u 30473540265836544 1053069083941855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13950_3114 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13950, 3114, u⟩, 30758759527874560, 1063178450360422⟩
theorem bankS_10000_13950_3114_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13950_3114 u) := bank_ok 10000 13950 3114 u 30758759527874560 1063178450360422 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_10000_13950_3152 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13950, 3152, u⟩, 31042551330897920, 1073245907493028⟩
theorem bankS_10000_13950_3152_ok (u : ℕ) : P3_7_1.BankOK (bankS_10000_13950_3152 u) := bank_ok 10000 13950 3152 u 31042551330897920 1073245907493028 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23703_5295 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23703, 5295, u⟩, 151114655863930880, 8864691217293312⟩
theorem bankS_17000_23703_5295_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23703_5295 u) := bank_ok 17000 23703 5295 u 151114655863930880 8864691217293312 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23707_5295 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23707, 5295, u⟩, 151114655863930880, 8869512133570576⟩
theorem bankS_17000_23707_5295_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23707_5295 u) := bank_ok 17000 23707 5295 u 151114655863930880 8869512133570576 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23708_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23708, 5360, u⟩, 152517343408291840, 8955223105470559⟩
theorem bankS_17000_23708_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23708_5360 u) := bank_ok 17000 23708 5360 u 152517343408291840 8955223105470559 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23710_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23710, 5360, u⟩, 152517343408291840, 8957658264845259⟩
theorem bankS_17000_23710_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23710_5360 u) := bank_ok 17000 23710 5360 u 152517343408291840 8957658264845259 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23711_5295 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23711, 5295, u⟩, 151114655863930880, 8874334834430368⟩
theorem bankS_17000_23711_5295_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23711_5295 u) := bank_ok 17000 23711 5295 u 151114655863930880 8874334834430368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23711_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23711, 5360, u⟩, 152517343408291840, 8958876013650715⟩
theorem bankS_17000_23711_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23711_5360 u) := bank_ok 17000 23711 5360 u 152517343408291840 8958876013650715 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23712_5230 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23712, 5230, u⟩, 149704869977784320, 8790633605874710⟩
theorem bankS_17000_23712_5230_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23712_5230 u) := bank_ok 17000 23712 5230 u 149704869977784320 8790633605874710 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23712_5295 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23712, 5295, u⟩, 151114655863930880, 8875540788526056⟩
theorem bankS_17000_23712_5295_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23712_5295 u) := bank_ok 17000 23712 5295 u 151114655863930880 8875540788526056 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23712_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23712, 5360, u⟩, 152517343408291840, 8960093875208723⟩
theorem bankS_17000_23712_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23712_5360 u) := bank_ok 17000 23712 5360 u 152517343408291840 8960093875208723 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23713_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23713, 5360, u⟩, 152517343408291840, 8961311849524644⟩
theorem bankS_17000_23713_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23713_5360 u) := bank_ok 17000 23713 5360 u 152517343408291840 8961311849524644 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23715_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23715, 5360, u⟩, 152517343408291840, 8963748136451669⟩
theorem bankS_17000_23715_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23715_5360 u) := bank_ok 17000 23715 5360 u 152517343408291840 8963748136451669 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23717_5295 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23717, 5295, u⟩, 151114655863930880, 8881572232553736⟩
theorem bankS_17000_23717_5295_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23717_5295 u) := bank_ok 17000 23717 5295 u 151114655863930880 8881572232553736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS_17000_23717_5360 (u : ℕ) : P1_7.Bank := ⟨⟨17000, 23717, 5360, u⟩, 152517343408291840, 8966184874474678⟩
theorem bankS_17000_23717_5360_ok (u : ℕ) : P3_7_1.BankOK (bankS_17000_23717_5360 u) := bank_ok 17000 23717 5360 u 152517343408291840 8966184874474678 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev numSolo : ℕ := 208
abbrev bankS_3886_5421_1205 (u : ℕ) : P1_7.Bank := ⟨⟨3886, 5421, 1205, u⟩, 1800555517968384, 24188346939155⟩
theorem bankS_3886_5421_1205_ok (u : ℕ) : P3_7_1.BankOK (bankS_3886_5421_1205 u) := bank_ok 3886 5421 1205 u 1800555517968384 24188346939155 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def soloBank (idx : Fin numSolo) : P1_7.Bank :=
  match idx.val with
  | 0 => bankS_400_558_125 4890
  | 1 => bankS_400_558_125 6450
  | 2 => bankS_400_558_125 7046
  | 3 => bankS_400_558_125 7188
  | 4 => bankS_400_558_125 10522
  | 5 => bankS_500_697_156 4971
  | 6 => bankS_500_697_156 5992
  | 7 => bankS_500_697_156 8698
  | 8 => bankS_500_697_156 11525
  | 9 => bankS_500_697_156 14016
  | 10 => bankS_500_697_157 7992
  | 11 => bankS_500_697_157 9114
  | 12 => bankS_500_697_157 10392
  | 13 => bankS_500_697_157 13087
  | 14 => bankS_600_836_186 20213
  | 15 => bankS_600_836_186 22921
  | 16 => bankS_600_836_186 28022
  | 17 => bankS_600_836_188 12315
  | 18 => bankS_600_836_188 15140
  | 19 => bankS_600_836_188 20440
  | 20 => bankS_600_837_186 7250
  | 21 => bankS_600_837_186 9627
  | 22 => bankS_600_837_186 17997
  | 23 => bankS_600_837_188 9265
  | 24 => bankS_600_837_188 15658
  | 25 => bankS_600_837_188 16208
  | 26 => bankS_600_837_188 19949
  | 27 => bankS_600_837_188 20847
  | 28 => bankS_600_837_188 21343
  | 29 => bankS_750_1046_233 16160
  | 30 => bankS_750_1046_233 19264
  | 31 => bankS_750_1046_233 24260
  | 32 => bankS_750_1046_235 7002
  | 33 => bankS_750_1046_235 16419
  | 34 => bankS_750_1046_235 21100
  | 35 => bankS_750_1046_235 21949
  | 36 => bankS_925_1289_290 31561
  | 37 => bankS_925_1290_284 36521
  | 38 => bankS_925_1290_287 18624
  | 39 => bankS_925_1290_287 21251
  | 40 => bankS_925_1290_287 21778
  | 41 => bankS_925_1290_287 34072
  | 42 => bankS_925_1290_287 41247
  | 43 => bankS_925_1290_287 52506
  | 44 => bankS_925_1290_290 12513
  | 45 => bankS_925_1290_290 19115
  | 46 => bankS_925_1290_290 22704
  | 47 => bankS_925_1290_290 23329
  | 48 => bankS_925_1290_290 24405
  | 49 => bankS_925_1290_290 24412
  | 50 => bankS_925_1290_290 25276
  | 51 => bankS_925_1290_290 25383
  | 52 => bankS_925_1290_290 30973
  | 53 => bankS_925_1290_290 31165
  | 54 => bankS_925_1290_290 32522
  | 55 => bankS_925_1290_290 36507
  | 56 => bankS_925_1290_290 37511
  | 57 => bankS_925_1290_290 50258
  | 58 => bankS_1150_1604_357 29193
  | 59 => bankS_1150_1604_361 31212
  | 60 => bankS_1150_1604_361 32646
  | 61 => bankS_1400_1952_435 19345
  | 62 => bankS_1400_1952_435 60606
  | 63 => bankS_1400_1952_435 73439
  | 64 => bankS_1400_1952_440 30655
  | 65 => bankS_1400_1952_440 34852
  | 66 => bankS_1400_1952_440 36261
  | 67 => bankS_1400_1953_430 40921
  | 68 => bankS_1400_1953_430 50148
  | 69 => bankS_1400_1953_430 48760
  | 70 => bankS_1400_1953_430 66220
  | 71 => bankS_1400_1953_430 65942
  | 72 => bankS_1400_1953_430 84442
  | 73 => bankS_1400_1953_430 103953
  | 74 => bankS_1400_1953_430 112664
  | 75 => bankS_1400_1953_435 22652
  | 76 => bankS_1400_1953_435 33666
  | 77 => bankS_1400_1953_435 39688
  | 78 => bankS_1400_1953_440 40199
  | 79 => bankS_1400_1953_440 42503
  | 80 => bankS_1400_1953_440 44664
  | 81 => bankS_1400_1953_440 47597
  | 82 => bankS_1400_1953_440 49059
  | 83 => bankS_1400_1953_440 60635
  | 84 => bankS_1400_1953_440 67666
  | 85 => bankS_1400_1953_440 77229
  | 86 => bankS_1400_1953_440 88121
  | 87 => bankS_1700_2372_534 72606
  | 88 => bankS_1700_2372_534 83653
  | 89 => bankS_2050_2858_643 36148
  | 90 => bankS_2050_2858_643 40906
  | 91 => bankS_2050_2859_636 51892
  | 92 => bankS_2050_2859_636 96312
  | 93 => bankS_2050_2859_643 66956
  | 94 => bankS_2050_2860_629 76213
  | 95 => bankS_2050_2860_636 58795
  | 96 => bankS_2050_2860_643 91604
  | 97 => bankS_2450_3416_762 29549
  | 98 => bankS_2950_4113_907 29985
  | 99 => bankS_2950_4113_918 47723
  | 100 => bankS_2950_4113_918 52157
  | 101 => bankS_2950_4113_918 56989
  | 102 => bankS_2950_4113_918 59027
  | 103 => bankS_2950_4113_918 63671
  | 104 => bankS_2950_4113_918 85193
  | 105 => bankS_2950_4113_929 63930
  | 106 => bankS_3886_5421_1205 76084
  | 107 => bankS_3600_5020_1119 41901
  | 108 => bankS_3600_5021_1119 36691
  | 109 => bankS_4300_5995_1338 74198
  | 110 => bankS_4300_5995_1338 75259
  | 111 => bankS_4300_5995_1338 81255
  | 112 => bankS_4300_5995_1338 81018
  | 113 => bankS_4300_5995_1338 84825
  | 114 => bankS_4300_5995_1338 88602
  | 115 => bankS_4300_5995_1338 118741
  | 116 => bankS_4300_5996_1338 43712
  | 117 => bankS_4300_5996_1338 67472
  | 118 => bankS_4300_5996_1338 82175
  | 119 => bankS_4300_5996_1338 91074
  | 120 => bankS_4300_5996_1338 122879
  | 121 => bankS_4300_5996_1354 90655
  | 122 => bankS_4300_5996_1354 92924
  | 123 => bankS_4300_5997_1338 75749
  | 124 => bankS_4300_5997_1338 119900
  | 125 => bankS_4300_5997_1354 88224
  | 126 => bankS_4300_5998_1338 61331
  | 127 => bankS_4300_5998_1354 121220
  | 128 => bankS_5400_7529_1660 55840
  | 129 => bankS_6600_9202_2055 108850
  | 130 => bankS_6600_9202_2055 136986
  | 131 => bankS_6600_9203_2055 78336
  | 132 => bankS_6600_9203_2055 90714
  | 133 => bankS_6600_9203_2055 104735
  | 134 => bankS_6600_9203_2055 112205
  | 135 => bankS_6600_9203_2055 113782
  | 136 => bankS_6600_9203_2055 123374
  | 137 => bankS_6600_9203_2055 149802
  | 138 => bankS_6600_9203_2055 160231
  | 139 => bankS_6600_9203_2055 169402
  | 140 => bankS_6600_9203_2055 170417
  | 141 => bankS_6600_9203_2055 206112
  | 142 => bankS_6600_9203_2080 142973
  | 143 => bankS_6600_9204_2055 101698
  | 144 => bankS_6600_9204_2055 128482
  | 145 => bankS_6600_9204_2055 131040
  | 146 => bankS_6600_9204_2080 153538
  | 147 => bankS_6600_9205_2055 199592
  | 148 => bankS_6600_9205_2055 252201
  | 149 => bankS_6600_9205_2080 139310
  | 150 => bankS_6600_9205_2080 141948
  | 151 => bankS_6600_9206_2055 100439
  | 152 => bankS_6600_9206_2080 144037
  | 153 => bankS_6600_9206_2080 182851
  | 154 => bankS_8200_11433_2553 151441
  | 155 => bankS_8200_11433_2553 155126
  | 156 => bankS_8200_11434_2553 164820
  | 157 => bankS_8200_11435_2522 83225
  | 158 => bankS_8200_11437_2553 85072
  | 159 => bankS_8200_11438_2553 135049
  | 160 => bankS_10000_13943_3076 105742
  | 161 => bankS_10000_13943_3114 190893
  | 162 => bankS_10000_13943_3114 255861
  | 163 => bankS_10000_13943_3114 291164
  | 164 => bankS_10000_13944_3114 160420
  | 165 => bankS_10000_13944_3114 172432
  | 166 => bankS_10000_13944_3114 171565
  | 167 => bankS_10000_13944_3114 227042
  | 168 => bankS_10000_13945_3114 187002
  | 169 => bankS_10000_13945_3114 203265
  | 170 => bankS_10000_13945_3114 219647
  | 171 => bankS_10000_13945_3114 244744
  | 172 => bankS_10000_13945_3114 297576
  | 173 => bankS_10000_13945_3152 232766
  | 174 => bankS_10000_13946_3114 182649
  | 175 => bankS_10000_13946_3152 213272
  | 176 => bankS_10000_13947_3114 286807
  | 177 => bankS_10000_13947_3152 244941
  | 178 => bankS_10000_13947_3152 251154
  | 179 => bankS_10000_13948_3114 282951
  | 180 => bankS_10000_13948_3114 356930
  | 181 => bankS_10000_13948_3152 249366
  | 182 => bankS_10000_13948_3152 261988
  | 183 => bankS_10000_13949_3152 288704
  | 184 => bankS_10000_13949_3152 300870
  | 185 => bankS_10000_13949_3152 343432
  | 186 => bankS_10000_13950_3076 270149
  | 187 => bankS_10000_13950_3076 328940
  | 188 => bankS_10000_13950_3076 394003
  | 189 => bankS_10000_13950_3076 453281
  | 190 => bankS_10000_13950_3114 257520
  | 191 => bankS_10000_13950_3152 293876
  | 192 => bankS_10000_13950_3152 363436
  | 193 => bankS_17000_23703_5295 425067
  | 194 => bankS_17000_23707_5295 174617
  | 195 => bankS_17000_23708_5360 349569
  | 196 => bankS_17000_23710_5360 406297
  | 197 => bankS_17000_23711_5295 467488
  | 198 => bankS_17000_23711_5360 406295
  | 199 => bankS_17000_23712_5230 302612
  | 200 => bankS_17000_23712_5295 194322
  | 201 => bankS_17000_23712_5360 413368
  | 202 => bankS_17000_23712_5360 425729
  | 203 => bankS_17000_23713_5360 483221
  | 204 => bankS_17000_23715_5360 579586
  | 205 => bankS_17000_23715_5360 619204
  | 206 => bankS_17000_23717_5295 720751
  | _ => bankS_17000_23717_5360 799117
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
  | 106 => 30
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
theorem av_solo_0 : AvS (bankS_400_558_125 4890) 0 5 642799 53 := mkAv _ _ _ _ _ [2373, 2397, 2493, 2511] (bankS_400_558_125_ok 4890)
private def reqSolo1 : Request := ⟨bankS_400_558_125 6450,0,3,1,385679,31⟩
theorem av_solo_1 : AvS (bankS_400_558_125 6450) 0 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo1 1409 [2372, 2392, 2473, 2511] (by decide) (bankS_400_558_125_ok 6450) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo1; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_2 : AvS (bankS_400_558_125 7046) 0 6 771359 37 := mkAv _ _ _ _ _ [2372, 2392, 2472, 2511] (bankS_400_558_125_ok 7046)
private def reqSolo3 : Request := ⟨bankS_400_558_125 7188,0,2,1,257119,31⟩
theorem av_solo_3 : AvS (bankS_400_558_125 7188) 0 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo3 1323 [2372, 2392, 2472, 2511] (by decide) (bankS_400_558_125_ok 7188) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo3; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_4 : AvS (bankS_400_558_125 10522) 0 7 899919 1 := mkAv _ _ _ _ _ [2372, 2392, 2471, 2511] (bankS_400_558_125_ok 10522)
theorem av_solo_5 : AvS (bankS_500_697_156 4971) 0 4 514239 54 := mkAv _ _ _ _ _ [2371, 2386, 2443, 2511] (bankS_500_697_156_ok 4971)
theorem av_solo_6 : AvS (bankS_500_697_156 5992) 0 5 642799 45 := mkAv _ _ _ _ _ [2370, 2382, 2427, 2511] (bankS_500_697_156_ok 5992)
theorem av_solo_7 : AvS (bankS_500_697_156 8698) 0 6 771359 27 := mkAv _ _ _ _ _ [2370, 2381, 2423, 2511] (bankS_500_697_156_ok 8698)
theorem av_solo_8 : AvS (bankS_500_697_156 11525) 0 6 771359 17 := mkAv _ _ _ _ _ [2370, 2381, 2423, 2511] (bankS_500_697_156_ok 11525)
theorem av_solo_9 : AvS (bankS_500_697_156 14016) 0 6 771359 9 := mkAv _ _ _ _ _ [2370, 2381, 2423, 2511] (bankS_500_697_156_ok 14016)
private def reqSolo10 : Request := ⟨bankS_500_697_157 7992,0,3,1,385679,27⟩
theorem av_solo_10 : AvS (bankS_500_697_157 7992) 0 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo10 1662 [2370, 2382, 2427, 2511] (by decide) (bankS_500_697_157_ok 7992) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo10; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo11 : Request := ⟨bankS_500_697_157 9114,0,2,1,257119,27⟩
theorem av_solo_11 : AvS (bankS_500_697_157 9114) 0 2 257119 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo11 1662 [2370, 2382, 2427, 2511] (by decide) (bankS_500_697_157_ok 9114) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo11; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo12 : Request := ⟨bankS_500_697_157 10392,0,3,1,385679,25⟩
theorem av_solo_12 : AvS (bankS_500_697_157 10392) 0 3 385679 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo12 1662 [2370, 2381, 2423, 2511] (by decide) (bankS_500_697_157_ok 10392) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo12; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo13 : Request := ⟨bankS_500_697_157 13087,0,2,1,257119,25⟩
theorem av_solo_13 : AvS (bankS_500_697_157 13087) 0 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo13 1560 [2370, 2381, 2423, 2511] (by decide) (bankS_500_697_157_ok 13087) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo13; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_14 : AvS (bankS_600_836_186 20213) 7 6 771359 27 := mkAv _ _ _ _ _ [2368, 2372, 2387, 2442, 2511] (bankS_600_836_186_ok 20213)
theorem av_solo_15 : AvS (bankS_600_836_186 22921) 6 6 771359 17 := mkAv _ _ _ _ _ [2368, 2372, 2387, 2442, 2511] (bankS_600_836_186_ok 22921)
theorem av_solo_16 : AvS (bankS_600_836_186 28022) 6 6 771359 9 := mkAv _ _ _ _ _ [2368, 2372, 2387, 2442, 2511] (bankS_600_836_186_ok 28022)
private def reqSolo17 : Request := ⟨bankS_600_836_188 12315,7,3,1,385679,31⟩
theorem av_solo_17 : AvS (bankS_600_836_188 12315) 7 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo17 2160 [2369, 2376, 2402, 2498, 2511] (by decide) (bankS_600_836_188_ok 12315) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo17; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo18 : Request := ⟨bankS_600_836_188 15140,6,4,1,514239,27⟩
theorem av_solo_18 : AvS (bankS_600_836_188 15140) 6 4 514239 54 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo18 2260 [2369, 2376, 2402, 2498, 2511] (by decide) (bankS_600_836_188_ok 15140) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo18; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo19 : Request := ⟨bankS_600_836_188 20440,6,3,1,385679,27⟩
theorem av_solo_19 : AvS (bankS_600_836_188 20440) 6 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo19 2122 [2369, 2376, 2402, 2498, 2511] (by decide) (bankS_600_836_188_ok 20440) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo19; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_20 : AvS (bankS_600_837_186 7250) 5 5 642799 53 := mkAv _ _ _ _ _ [2369, 2376, 2402, 2497, 2511] (bankS_600_837_186_ok 7250)
theorem av_solo_21 : AvS (bankS_600_837_186 9627) 4 5 642799 45 := mkAv _ _ _ _ _ [2369, 2376, 2401, 2493, 2511] (bankS_600_837_186_ok 9627)
theorem av_solo_22 : AvS (bankS_600_837_186 17997) 3 5 642799 35 := mkAv _ _ _ _ _ [2368, 2372, 2387, 2441, 2511] (bankS_600_837_186_ok 17997)
theorem av_solo_23 : AvS (bankS_600_837_188 9265) 0 5 642799 35 := mkAv _ _ _ _ _ [2369, 2376, 2402, 2497, 2511] (bankS_600_837_188_ok 9265)
private def reqSolo24 : Request := ⟨bankS_600_837_188 15658,0,3,1,385679,22⟩
theorem av_solo_24 : AvS (bankS_600_837_188 15658) 0 3 385679 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo24 1927 [2369, 2376, 2402, 2497, 2511] (by decide) (bankS_600_837_188_ok 15658) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo24; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo25 : Request := ⟨bankS_600_837_188 16208,0,2,1,257119,23⟩
theorem av_solo_25 : AvS (bankS_600_837_188 16208) 0 2 257119 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo25 1927 [2369, 2376, 2402, 2497, 2511] (by decide) (bankS_600_837_188_ok 16208) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo25; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
private def reqSolo26 : Request := ⟨bankS_600_837_188 19949,4,3,1,385679,25⟩
theorem av_solo_26 : AvS (bankS_600_837_188 19949) 4 3 385679 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo26 2057 [2369, 2376, 2402, 2497, 2511] (by decide) (bankS_600_837_188_ok 19949) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo26; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo27 : Request := ⟨bankS_600_837_188 20847,3,2,1,257119,25⟩
theorem av_solo_27 : AvS (bankS_600_837_188 20847) 3 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo27 1900 [2369, 2376, 2402, 2497, 2511] (by decide) (bankS_600_837_188_ok 20847) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo27; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo28 : Request := ⟨bankS_600_837_188 21343,5,2,1,257119,27⟩
theorem av_solo_28 : AvS (bankS_600_837_188 21343) 5 2 257119 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo28 1968 [2369, 2376, 2402, 2497, 2511] (by decide) (bankS_600_837_188_ok 21343) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo28; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_29 : AvS (bankS_750_1046_233 16160) 0 5 642799 23 := mkAv _ _ _ _ _ [2368, 2371, 2382, 2421, 2511] (bankS_750_1046_233_ok 16160)
theorem av_solo_30 : AvS (bankS_750_1046_233 19264) 0 5 642799 19 := mkAv _ _ _ _ _ [2368, 2371, 2382, 2421, 2511] (bankS_750_1046_233_ok 19264)
theorem av_solo_31 : AvS (bankS_750_1046_233 24260) 0 5 642799 13 := mkAv _ _ _ _ _ [2368, 2371, 2382, 2421, 2511] (bankS_750_1046_233_ok 24260)
theorem av_solo_32 : AvS (bankS_750_1046_235 7002) 0 4 514239 46 := mkAv _ _ _ _ _ [2368, 2372, 2386, 2436, 2511] (bankS_750_1046_235_ok 7002)
private def reqSolo33 : Request := ⟨bankS_750_1046_235 16419,0,2,1,257119,22⟩
theorem av_solo_33 : AvS (bankS_750_1046_235 16419) 0 2 257119 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo33 2328 [2368, 2371, 2382, 2421, 2511] (by decide) (bankS_750_1046_235_ok 16419) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo33; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo34 : Request := ⟨bankS_750_1046_235 21100,0,3,1,385679,20⟩
theorem av_solo_34 : AvS (bankS_750_1046_235 21100) 0 3 385679 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo34 2456 [2368, 2371, 2382, 2421, 2511] (by decide) (bankS_750_1046_235_ok 21100) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo34; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo35 : Request := ⟨bankS_750_1046_235 21949,0,2,1,257119,21⟩
theorem av_solo_35 : AvS (bankS_750_1046_235 21949) 0 2 257119 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo35 2305 [2368, 2371, 2382, 2421, 2511] (by decide) (bankS_750_1046_235_ok 21949) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo35; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
theorem av_solo_36 : AvS (bankS_925_1289_290 31561) 18 7 899919 1 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2416, 2511] (bankS_925_1289_290_ok 31561)
theorem av_solo_37 : AvS (bankS_925_1290_284 36521) 1 4 514239 32 := mkAv _ _ _ _ _ [2368, 2371, 2382, 2420, 2511] (bankS_925_1290_284_ok 36521)
theorem av_solo_38 : AvS (bankS_925_1290_287 18624) 15 6 771359 37 := mkAv _ _ _ _ _ [2368, 2372, 2386, 2434, 2511] (bankS_925_1290_287_ok 18624)
theorem av_solo_39 : AvS (bankS_925_1290_287 21251) 0 4 514239 32 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2416, 2511] (bankS_925_1290_287_ok 21251)
theorem av_solo_40 : AvS (bankS_925_1290_287 21778) 9 5 642799 35 := mkAv _ _ _ _ _ [2368, 2372, 2386, 2434, 2511] (bankS_925_1290_287_ok 21778)
theorem av_solo_41 : AvS (bankS_925_1290_287 34072) 7 5 642799 23 := mkAv _ _ _ _ _ [2369, 2375, 2396, 2469, 2511] (bankS_925_1290_287_ok 34072)
theorem av_solo_42 : AvS (bankS_925_1290_287 41247) 7 5 642799 19 := mkAv _ _ _ _ _ [2369, 2375, 2396, 2469, 2511] (bankS_925_1290_287_ok 41247)
theorem av_solo_43 : AvS (bankS_925_1290_287 52506) 7 5 642799 13 := mkAv _ _ _ _ _ [2368, 2372, 2386, 2434, 2511] (bankS_925_1290_287_ok 52506)
theorem av_solo_44 : AvS (bankS_925_1290_290 12513) 0 4 514239 36 := mkAv _ _ _ _ _ [2368, 2372, 2386, 2434, 2511] (bankS_925_1290_290_ok 12513)
private def reqSolo45 : Request := ⟨bankS_925_1290_290 19115,15,2,1,257119,31⟩
theorem av_solo_45 : AvS (bankS_925_1290_290 19115) 15 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo45 3204 [2368, 2371, 2381, 2416, 2511] (by decide) (bankS_925_1290_290_ok 19115) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo45; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo46 : Request := ⟨bankS_925_1290_290 22704,9,4,1,514239,23⟩
theorem av_solo_46 : AvS (bankS_925_1290_290 22704) 9 4 514239 46 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo46 3262 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 22704) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo46; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
private def reqSolo47 : Request := ⟨bankS_925_1290_290 23329,13,3,1,385679,27⟩
theorem av_solo_47 : AvS (bankS_925_1290_290 23329) 13 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo47 3197 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 23329) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo47; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo48 : Request := ⟨bankS_925_1290_290 24405,15,4,1,514239,27⟩
theorem av_solo_48 : AvS (bankS_925_1290_290 24405) 15 4 514239 54 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo48 3482 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 24405) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo48; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo49 : Request := ⟨bankS_925_1290_290 24412,0,3,1,385679,19⟩
theorem av_solo_49 : AvS (bankS_925_1290_290 24412) 0 3 385679 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo49 2972 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 24412) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo49; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo50 : Request := ⟨bankS_925_1290_290 25276,9,2,1,257119,25⟩
theorem av_solo_50 : AvS (bankS_925_1290_290 25276) 9 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo50 3001 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 25276) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo50; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo51 : Request := ⟨bankS_925_1290_290 25383,0,2,1,257119,20⟩
theorem av_solo_51 : AvS (bankS_925_1290_290 25383) 0 2 257119 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo51 2790 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 25383) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo51; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo52 : Request := ⟨bankS_925_1290_290 30973,7,3,1,385679,22⟩
theorem av_solo_52 : AvS (bankS_925_1290_290 30973) 7 3 385679 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo52 3027 [2368, 2371, 2381, 2416, 2511] (by decide) (bankS_925_1290_290_ok 30973) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo52; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo53 : Request := ⟨bankS_925_1290_290 31165,5,2,1,257119,22⟩
theorem av_solo_53 : AvS (bankS_925_1290_290 31165) 5 2 257119 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo53 2908 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 31165) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo53; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo54 : Request := ⟨bankS_925_1290_290 32522,7,2,1,257119,23⟩
theorem av_solo_54 : AvS (bankS_925_1290_290 32522) 7 2 257119 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo54 2939 [2368, 2371, 2381, 2416, 2511] (by decide) (bankS_925_1290_290_ok 32522) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo54; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
private def reqSolo55 : Request := ⟨bankS_925_1290_290 36507,4,3,1,385679,20⟩
theorem av_solo_55 : AvS (bankS_925_1290_290 36507) 4 3 385679 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo55 2933 [2368, 2371, 2381, 2416, 2511] (by decide) (bankS_925_1290_290_ok 36507) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo55; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo56 : Request := ⟨bankS_925_1290_290 37511,3,4,1,514239,18⟩
theorem av_solo_56 : AvS (bankS_925_1290_290 37511) 3 4 514239 36 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo56 3263 [2368, 2371, 2382, 2420, 2511] (by decide) (bankS_925_1290_290_ok 37511) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo56; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo57 : Request := ⟨bankS_925_1290_290 50258,3,3,1,385679,19⟩
theorem av_solo_57 : AvS (bankS_925_1290_290 50258) 3 3 385679 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo57 3063 [2368, 2371, 2381, 2416, 2511] (by decide) (bankS_925_1290_290_ok 50258) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo57; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_58 : AvS (bankS_1150_1604_357 29193) 0 4 514239 28 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2477, 2511] (bankS_1150_1604_357_ok 29193)
private def reqSolo59 : Request := ⟨bankS_1150_1604_361 31212,0,3,1,385679,18⟩
theorem av_solo_59 : AvS (bankS_1150_1604_361 31212) 0 3 385679 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo59 3623 [2368, 2371, 2382, 2419, 2511] (by decide) (bankS_1150_1604_361_ok 31212) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo59; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo60 : Request := ⟨bankS_1150_1604_361 32646,0,2,1,257119,19⟩
theorem av_solo_60 : AvS (bankS_1150_1604_361 32646) 0 2 257119 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo60 3401 [2368, 2371, 2382, 2419, 2511] (by decide) (bankS_1150_1604_361_ok 32646) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo60; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_61 : AvS (bankS_1400_1952_435 19345) 21 5 642799 45 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2476, 2511] (bankS_1400_1952_435_ok 19345)
theorem av_solo_62 : AvS (bankS_1400_1952_435 60606) 13 5 642799 13 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2415, 2511] (bankS_1400_1952_435_ok 60606)
theorem av_solo_63 : AvS (bankS_1400_1952_435 73439) 15 5 642799 13 := mkAv _ _ _ _ _ [2370, 2380, 2413, 2511] (bankS_1400_1952_435_ok 73439)
private def reqSolo64 : Request := ⟨bankS_1400_1952_440 30655,21,2,1,257119,27⟩
theorem av_solo_64 : AvS (bankS_1400_1952_440 30655) 21 2 257119 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo64 4677 [2368, 2372, 2385, 2429, 2511] (by decide) (bankS_1400_1952_440_ok 30655) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo64; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo65 : Request := ⟨bankS_1400_1952_440 34852,18,2,1,257119,25⟩
theorem av_solo_65 : AvS (bankS_1400_1952_440 34852) 18 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo65 4579 [2368, 2371, 2381, 2415, 2511] (by decide) (bankS_1400_1952_440_ok 34852) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo65; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo66 : Request := ⟨bankS_1400_1952_440 36261,21,3,1,385679,25⟩
theorem av_solo_66 : AvS (bankS_1400_1952_440 36261) 21 3 385679 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo66 4677 [2368, 2371, 2381, 2415, 2511] (by decide) (bankS_1400_1952_440_ok 36261) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo66; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_67 : AvS (bankS_1400_1953_430 40921) 0 4 514239 24 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2476, 2511] (bankS_1400_1953_430_ok 40921)
theorem av_solo_68 : AvS (bankS_1400_1953_430 50148) 4 4 514239 28 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2476, 2511] (bankS_1400_1953_430_ok 50148)
theorem av_solo_69 : AvS (bankS_1400_1953_430 48760) 0 4 514239 22 := mkAv _ _ _ _ _ [2369, 2375, 2396, 2466, 2511] (bankS_1400_1953_430_ok 48760)
theorem av_solo_70 : AvS (bankS_1400_1953_430 66220) 4 4 514239 26 := mkAv _ _ _ _ _ [2369, 2375, 2395, 2462, 2511] (bankS_1400_1953_430_ok 66220)
theorem av_solo_71 : AvS (bankS_1400_1953_430 65942) 0 4 514239 18 := mkAv _ _ _ _ _ [2369, 2375, 2395, 2462, 2511] (bankS_1400_1953_430_ok 65942)
theorem av_solo_72 : AvS (bankS_1400_1953_430 84442) 4 4 514239 24 := mkAv _ _ _ _ _ [2368, 2372, 2385, 2428, 2511] (bankS_1400_1953_430_ok 84442)
theorem av_solo_73 : AvS (bankS_1400_1953_430 103953) 4 4 514239 22 := mkAv _ _ _ _ _ [2368, 2372, 2385, 2428, 2511] (bankS_1400_1953_430_ok 103953)
theorem av_solo_74 : AvS (bankS_1400_1953_430 112664) 3 4 514239 18 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2476, 2511] (bankS_1400_1953_430_ok 112664)
theorem av_solo_75 : AvS (bankS_1400_1953_435 22652) 7 4 514239 36 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2476, 2511] (bankS_1400_1953_435_ok 22652)
theorem av_solo_76 : AvS (bankS_1400_1953_435 33666) 0 4 514239 26 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2476, 2511] (bankS_1400_1953_435_ok 33666)
theorem av_solo_77 : AvS (bankS_1400_1953_435 39688) 6 4 514239 32 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2415, 2511] (bankS_1400_1953_435_ok 39688)
private def reqSolo78 : Request := ⟨bankS_1400_1953_440 40199,9,3,1,385679,20⟩
theorem av_solo_78 : AvS (bankS_1400_1953_440 40199) 9 3 385679 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo78 4554 [2368, 2371, 2381, 2414, 2511] (by decide) (bankS_1400_1953_440_ok 40199) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo78; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo79 : Request := ⟨bankS_1400_1953_440 42503,9,2,1,257119,21⟩
theorem av_solo_79 : AvS (bankS_1400_1953_440 42503) 9 2 257119 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo79 4318 [2369, 2376, 2399, 2476, 2511] (by decide) (bankS_1400_1953_440_ok 42503) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo79; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
private def reqSolo80 : Request := ⟨bankS_1400_1953_440 44664,0,3,1,385679,17⟩
theorem av_solo_80 : AvS (bankS_1400_1953_440 44664) 0 3 385679 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo80 4341 [2369, 2376, 2399, 2476, 2511] (by decide) (bankS_1400_1953_440_ok 44664) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo80; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo81 : Request := ⟨bankS_1400_1953_440 47597,0,2,1,257119,18⟩
theorem av_solo_81 : AvS (bankS_1400_1953_440 47597) 0 2 257119 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo81 4076 [2369, 2375, 2395, 2462, 2511] (by decide) (bankS_1400_1953_440_ok 47597) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo81; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo82 : Request := ⟨bankS_1400_1953_440 49059,7,2,1,257119,20⟩
theorem av_solo_82 : AvS (bankS_1400_1953_440 49059) 7 2 257119 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo82 4263 [2369, 2375, 2395, 2462, 2511] (by decide) (bankS_1400_1953_440_ok 49059) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo82; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo83 : Request := ⟨bankS_1400_1953_440 60635,5,2,1,257119,19⟩
theorem av_solo_83 : AvS (bankS_1400_1953_440 60635) 5 2 257119 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo83 4205 [2368, 2371, 2381, 2415, 2511] (by decide) (bankS_1400_1953_440_ok 60635) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo83; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo84 : Request := ⟨bankS_1400_1953_440 67666,6,3,1,385679,18⟩
theorem av_solo_84 : AvS (bankS_1400_1953_440 67666) 6 3 385679 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo84 4508 [2368, 2371, 2381, 2414, 2511] (by decide) (bankS_1400_1953_440_ok 67666) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo84; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo85 : Request := ⟨bankS_1400_1953_440 77229,3,3,1,385679,17⟩
theorem av_solo_85 : AvS (bankS_1400_1953_440 77229) 3 3 385679 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo85 4420 [2369, 2376, 2399, 2476, 2511] (by decide) (bankS_1400_1953_440_ok 77229) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo85; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo86 : Request := ⟨bankS_1400_1953_440 88121,3,2,1,257119,18⟩
theorem av_solo_86 : AvS (bankS_1400_1953_440 88121) 3 2 257119 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo86 4150 [2369, 2375, 2395, 2462, 2511] (by decide) (bankS_1400_1953_440_ok 88121) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo86; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo87 : Request := ⟨bankS_1700_2372_534 72606,0,3,1,385679,16⟩
theorem av_solo_87 : AvS (bankS_1700_2372_534 72606) 0 3 385679 31 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo87 5261 [2368, 2371, 2381, 2414, 2511] (by decide) (bankS_1700_2372_534_ok 72606) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo87; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 31 ≤ _; omega)
private def reqSolo88 : Request := ⟨bankS_1700_2372_534 83653,0,2,1,257119,17⟩
theorem av_solo_88 : AvS (bankS_1700_2372_534 83653) 0 2 257119 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo88 4891 [2369, 2376, 2399, 2475, 2511] (by decide) (bankS_1700_2372_534_ok 83653) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo88; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo89 : Request := ⟨bankS_2050_2858_643 36148,45,3,1,385679,31⟩
theorem av_solo_89 : AvS (bankS_2050_2858_643 36148) 45 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo89 7168 [2369, 2375, 2395, 2461, 2511] (by decide) (bankS_2050_2858_643_ok 36148) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo89; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo90 : Request := ⟨bankS_2050_2858_643 40906,45,2,1,257119,31⟩
theorem av_solo_90 : AvS (bankS_2050_2858_643 40906) 45 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo90 7168 [2368, 2371, 2381, 2414, 2511] (by decide) (bankS_2050_2858_643_ok 40906) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo90; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_91 : AvS (bankS_2050_2859_636 51892) 13 4 514239 32 := mkAv _ _ _ _ _ [2368, 2372, 2385, 2427, 2511] (bankS_2050_2859_636_ok 51892)
theorem av_solo_92 : AvS (bankS_2050_2859_636 96312) 25 5 642799 13 := mkAv _ _ _ _ _ [2370, 2379, 2409, 2507, 2511] (bankS_2050_2859_636_ok 96312)
private def reqSolo93 : Request := ⟨bankS_2050_2859_643 66956,15,3,1,385679,19⟩
theorem av_solo_93 : AvS (bankS_2050_2859_643 66956) 15 3 385679 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo93 6629 [2368, 2371, 2381, 2414, 2511] (by decide) (bankS_2050_2859_643_ok 66956) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo93; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_94 : AvS (bankS_2050_2860_629 76213) 9 4 514239 26 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2474, 2511] (bankS_2050_2860_629_ok 76213)
theorem av_solo_95 : AvS (bankS_2050_2860_636 58795) 9 4 514239 28 := mkAv _ _ _ _ _ [2370, 2379, 2409, 2507, 2511] (bankS_2050_2860_636_ok 58795)
private def reqSolo96 : Request := ⟨bankS_2050_2860_643 91604,7,2,1,257119,18⟩
theorem av_solo_96 : AvS (bankS_2050_2860_643 91604) 7 2 257119 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo96 6016 [2369, 2376, 2399, 2474, 2511] (by decide) (bankS_2050_2860_643_ok 91604) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo96; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
theorem av_solo_97 : AvS (bankS_2450_3416_762 29549) 52 5 642799 53 := mkAv _ _ _ _ _ [2369, 2376, 2399, 2474, 2511] (bankS_2450_3416_762_ok 29549)
theorem av_solo_98 : AvS (bankS_2950_4113_907 29985) 69 4 514239 66 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2414, 2511] (bankS_2950_4113_907_ok 29985)
theorem av_solo_99 : AvS (bankS_2950_4113_918 47723) 60 5 642799 45 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2470, 2511] (bankS_2950_4113_918_ok 47723)
private def reqSolo100 : Request := ⟨bankS_2950_4113_918 52157,69,3,1,385679,31⟩
theorem av_solo_100 : AvS (bankS_2950_4113_918 52157) 69 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo100 10317 [2368, 2371, 2381, 2413, 2511] (by decide) (bankS_2950_4113_918_ok 52157) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo100; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_101 : AvS (bankS_2950_4113_918 56989) 69 6 771359 37 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2413, 2511] (bankS_2950_4113_918_ok 56989)
private def reqSolo102 : Request := ⟨bankS_2950_4113_918 59027,69,2,1,257119,31⟩
theorem av_solo_102 : AvS (bankS_2950_4113_918 59027) 69 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo102 10214 [2368, 2371, 2381, 2413, 2511] (by decide) (bankS_2950_4113_918_ok 59027) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo102; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_103 : AvS (bankS_2950_4113_918 63671) 60 6 771359 27 := mkAv _ _ _ _ _ [2368, 2372, 2385, 2427, 2511] (bankS_2950_4113_918_ok 63671)
theorem av_solo_104 : AvS (bankS_2950_4113_918 85193) 60 6 771359 17 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2413, 2511] (bankS_2950_4113_918_ok 85193)
private def reqSolo105 : Request := ⟨bankS_2950_4113_929 63930,60,3,1,385679,27⟩
theorem av_solo_105 : AvS (bankS_2950_4113_929 63930) 60 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo105 9967 [2370, 2380, 2412, 2511] (by decide) (bankS_2950_4113_929_ok 63930) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo105; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_106 : AvS (bankS_3886_5421_1205 76084) 30 4 514239 32 := mkAv _ _ _ _ _ [2368, 2371, 2380, 2409, 2502, 2511] (bankS_3886_5421_1205_ok 76084)
theorem av_solo_107 : AvS (bankS_3600_5020_1119 41901) 79 5 642799 53 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2470, 2511] (bankS_3600_5020_1119_ok 41901)
theorem av_solo_108 : AvS (bankS_3600_5021_1119 36691) 45 4 514239 46 := mkAv _ _ _ _ _ [2370, 2380, 2412, 2511] (bankS_3600_5021_1119_ok 36691)
private def reqSolo109 : Request := ⟨bankS_4300_5995_1338 74198,104,3,1,385679,31⟩
theorem av_solo_109 : AvS (bankS_4300_5995_1338 74198) 104 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo109 14968 [2368, 2371, 2381, 2413, 2511] (by decide) (bankS_4300_5995_1338_ok 74198) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo109; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_110 : AvS (bankS_4300_5995_1338 75259) 104 6 771359 39 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2413, 2511] (bankS_4300_5995_1338_ok 75259)
theorem av_solo_111 : AvS (bankS_4300_5995_1338 81255) 119 6 771359 45 := mkAv _ _ _ _ _ [2370, 2380, 2412, 2511] (bankS_4300_5995_1338_ok 81255)
theorem av_solo_112 : AvS (bankS_4300_5995_1338 81018) 104 6 771359 37 := mkAv _ _ _ _ _ [2368, 2371, 2380, 2409, 2502, 2511] (bankS_4300_5995_1338_ok 81018)
private def reqSolo113 : Request := ⟨bankS_4300_5995_1338 84825,104,2,1,257119,31⟩
theorem av_solo_113 : AvS (bankS_4300_5995_1338 84825) 104 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo113 14968 [2370, 2380, 2412, 2511] (by decide) (bankS_4300_5995_1338_ok 84825) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo113; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_114 : AvS (bankS_4300_5995_1338 88602) 104 6 771359 35 := mkAv _ _ _ _ _ [2371, 2384, 2426, 2511] (bankS_4300_5995_1338_ok 88602)
theorem av_solo_115 : AvS (bankS_4300_5995_1338 118741) 104 7 899919 1 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2501, 2511] (bankS_4300_5995_1338_ok 118741)
theorem av_solo_116 : AvS (bankS_4300_5996_1338 43712) 79 4 514239 54 := mkAv _ _ _ _ _ [2371, 2384, 2425, 2511] (bankS_4300_5996_1338_ok 43712)
theorem av_solo_117 : AvS (bankS_4300_5996_1338 67472) 91 5 642799 45 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2469, 2511] (bankS_4300_5996_1338_ok 67472)
private def reqSolo118 : Request := ⟨bankS_4300_5996_1338 82175,79,2,1,257119,27⟩
theorem av_solo_118 : AvS (bankS_4300_5996_1338 82175) 79 2 257119 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo118 14119 [2371, 2383, 2422, 2511] (by decide) (bankS_4300_5996_1338_ok 82175) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo118; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_119 : AvS (bankS_4300_5996_1338 91074) 91 6 771359 27 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2413, 2511] (bankS_4300_5996_1338_ok 91074)
theorem av_solo_120 : AvS (bankS_4300_5996_1338 122879) 79 6 771359 9 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2455, 2511] (bankS_4300_5996_1338_ok 122879)
private def reqSolo121 : Request := ⟨bankS_4300_5996_1354 90655,91,3,1,385679,27⟩
theorem av_solo_121 : AvS (bankS_4300_5996_1354 90655) 91 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo121 14479 [2370, 2379, 2408, 2502, 2511] (by decide) (bankS_4300_5996_1354_ok 90655) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo121; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
private def reqSolo122 : Request := ⟨bankS_4300_5996_1354 92924,79,3,1,385679,25⟩
theorem av_solo_122 : AvS (bankS_4300_5996_1354 92924) 79 3 385679 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo122 14081 [2370, 2379, 2408, 2501, 2511] (by decide) (bankS_4300_5996_1354_ok 92924) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo122; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_123 : AvS (bankS_4300_5997_1338 75749) 69 5 642799 35 := mkAv _ _ _ _ _ [2370, 2380, 2412, 2511] (bankS_4300_5997_1338_ok 75749)
theorem av_solo_124 : AvS (bankS_4300_5997_1338 119900) 60 5 642799 23 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2501, 2511] (bankS_4300_5997_1338_ok 119900)
private def reqSolo125 : Request := ⟨bankS_4300_5997_1354 88224,69,2,1,257119,25⟩
theorem av_solo_125 : AvS (bankS_4300_5997_1354 88224) 69 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo125 13772 [2370, 2380, 2412, 2511] (by decide) (bankS_4300_5997_1354_ok 88224) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo125; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_126 : AvS (bankS_4300_5998_1338 61331) 39 4 514239 36 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2469, 2511] (bankS_4300_5998_1338_ok 61331)
private def reqSolo127 : Request := ⟨bankS_4300_5998_1354 121220,39,3,1,385679,19⟩
theorem av_solo_127 : AvS (bankS_4300_5998_1354 121220) 39 3 385679 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo127 13749 [2368, 2371, 2381, 2413, 2511] (by decide) (bankS_4300_5998_1354_ok 121220) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo127; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
theorem av_solo_128 : AvS (bankS_5400_7529_1660 55840) 136 4 514239 66 := mkAv _ _ _ _ _ [2371, 2384, 2426, 2511] (bankS_5400_7529_1660_ok 55840)
theorem av_solo_129 : AvS (bankS_6600_9202_2055 108850) 178 6 771359 45 := mkAv _ _ _ _ _ [2371, 2384, 2425, 2511] (bankS_6600_9202_2055_ok 108850)
private def reqSolo130 : Request := ⟨bankS_6600_9202_2055 136986,178,3,1,385679,31⟩
theorem av_solo_130 : AvS (bankS_6600_9202_2055 136986) 178 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo130 23441 [2370, 2379, 2408, 2501, 2511] (by decide) (bankS_6600_9202_2055_ok 136986) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo130; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_131 : AvS (bankS_6600_9203_2055 78336) 156 5 642799 53 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2455, 2511] (bankS_6600_9203_2055_ok 78336)
theorem av_solo_132 : AvS (bankS_6600_9203_2055 90714) 136 5 642799 45 := mkAv _ _ _ _ _ [2371, 2384, 2425, 2511] (bankS_6600_9203_2055_ok 90714)
theorem av_solo_133 : AvS (bankS_6600_9203_2055 104735) 156 6 771359 39 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2413, 2511] (bankS_6600_9203_2055_ok 104735)
theorem av_solo_134 : AvS (bankS_6600_9203_2055 112205) 156 6 771359 37 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_6600_9203_2055_ok 112205)
private def reqSolo135 : Request := ⟨bankS_6600_9203_2055 113782,156,2,1,257119,31⟩
theorem av_solo_135 : AvS (bankS_6600_9203_2055 113782) 156 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo135 22638 [2368, 2371, 2380, 2409, 2502, 2511] (by decide) (bankS_6600_9203_2055_ok 113782) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo135; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo136 : Request := ⟨bankS_6600_9203_2055 123374,136,3,1,385679,27⟩
theorem av_solo_136 : AvS (bankS_6600_9203_2055 123374) 136 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo136 21958 [2371, 2383, 2422, 2511] (by decide) (bankS_6600_9203_2055_ok 123374) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo136; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_137 : AvS (bankS_6600_9203_2055 149802) 156 7 899919 9 := mkAv _ _ _ _ _ [2370, 2380, 2411, 2510, 2511] (bankS_6600_9203_2055_ok 149802)
theorem av_solo_138 : AvS (bankS_6600_9203_2055 160231) 156 6 771359 27 := mkAv _ _ _ _ _ [2371, 2384, 2425, 2511] (bankS_6600_9203_2055_ok 160231)
theorem av_solo_139 : AvS (bankS_6600_9203_2055 169402) 136 6 771359 17 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2413, 2511] (bankS_6600_9203_2055_ok 169402)
theorem av_solo_140 : AvS (bankS_6600_9203_2055 170417) 156 7 899919 1 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_6600_9203_2055_ok 170417)
theorem av_solo_141 : AvS (bankS_6600_9203_2055 206112) 136 6 771359 9 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_6600_9203_2055_ok 206112)
private def reqSolo142 : Request := ⟨bankS_6600_9203_2080 142973,136,2,1,257119,27⟩
theorem av_solo_142 : AvS (bankS_6600_9203_2080 142973) 136 2 257119 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo142 21898 [2369, 2376, 2398, 2468, 2511] (by decide) (bankS_6600_9203_2080_ok 142973) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo142; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_143 : AvS (bankS_6600_9204_2055 101698) 119 5 642799 39 := mkAv _ _ _ _ _ [2370, 2380, 2412, 2511] (bankS_6600_9204_2055_ok 101698)
private def reqSolo144 : Request := ⟨bankS_6600_9204_2055 128482,119,3,1,385679,25⟩
theorem av_solo_144 : AvS (bankS_6600_9204_2055 128482) 119 3 385679 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo144 21412 [2370, 2380, 2412, 2511] (by decide) (bankS_6600_9204_2055_ok 128482) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo144; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_145 : AvS (bankS_6600_9204_2055 131040) 119 5 642799 35 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2454, 2511] (bankS_6600_9204_2055_ok 131040)
private def reqSolo146 : Request := ⟨bankS_6600_9204_2080 153538,119,2,1,257119,25⟩
theorem av_solo_146 : AvS (bankS_6600_9204_2080 153538) 119 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo146 21357 [2369, 2375, 2394, 2455, 2511] (by decide) (bankS_6600_9204_2080_ok 153538) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo146; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_147 : AvS (bankS_6600_9205_2055 199592) 91 5 642799 19 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_6600_9205_2055_ok 199592)
theorem av_solo_148 : AvS (bankS_6600_9205_2055 252201) 91 5 642799 13 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_6600_9205_2055_ok 252201)
private def reqSolo149 : Request := ⟨bankS_6600_9205_2080 139310,91,3,1,385679,22⟩
theorem av_solo_149 : AvS (bankS_6600_9205_2080 139310) 91 3 385679 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo149 21849 [2369, 2376, 2398, 2468, 2511] (by decide) (bankS_6600_9205_2080_ok 139310) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo149; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo150 : Request := ⟨bankS_6600_9205_2080 141948,91,2,1,257119,23⟩
theorem av_solo_150 : AvS (bankS_6600_9205_2080 141948) 91 2 257119 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo150 20515 [2369, 2376, 2398, 2468, 2511] (by decide) (bankS_6600_9205_2080_ok 141948) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo150; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
theorem av_solo_151 : AvS (bankS_6600_9206_2055 100439) 69 4 514239 36 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_6600_9206_2055_ok 100439)
private def reqSolo152 : Request := ⟨bankS_6600_9206_2080 144037,79,2,1,257119,22⟩
theorem av_solo_152 : AvS (bankS_6600_9206_2080 144037) 79 2 257119 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo152 20177 [2369, 2375, 2395, 2458, 2511] (by decide) (bankS_6600_9206_2080_ok 144037) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo152; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo153 : Request := ⟨bankS_6600_9206_2080 182851,79,3,1,385679,20⟩
theorem av_solo_153 : AvS (bankS_6600_9206_2080 182851) 79 3 385679 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo153 21489 [2368, 2371, 2380, 2409, 2502, 2511] (by decide) (bankS_6600_9206_2080_ok 182851) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo153; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
theorem av_solo_154 : AvS (bankS_8200_11433_2553 151441) 204 6 771359 37 := mkAv _ _ _ _ _ [2371, 2384, 2425, 2511] (bankS_8200_11433_2553_ok 151441)
private def reqSolo155 : Request := ⟨bankS_8200_11433_2553 155126,204,2,1,257119,31⟩
theorem av_solo_155 : AvS (bankS_8200_11433_2553 155126) 204 2 257119 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo155 28387 [2370, 2380, 2412, 2511] (by decide) (bankS_8200_11433_2553_ok 155126) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo155; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
private def reqSolo156 : Request := ⟨bankS_8200_11434_2553 164820,178,3,1,385679,27⟩
theorem av_solo_156 : AvS (bankS_8200_11434_2553 164820) 178 3 385679 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo156 27488 [2370, 2379, 2408, 2500, 2511] (by decide) (bankS_8200_11434_2553_ok 164820) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo156; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_157 : AvS (bankS_8200_11435_2522 83225) 156 4 514239 54 := mkAv _ _ _ _ _ [2370, 2380, 2412, 2511] (bankS_8200_11435_2522_ok 83225)
theorem av_solo_158 : AvS (bankS_8200_11437_2553 85072) 119 4 514239 46 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_8200_11437_2553_ok 85072)
theorem av_solo_159 : AvS (bankS_8200_11438_2553 135049) 91 4 514239 36 := mkAv _ _ _ _ _ [2371, 2383, 2421, 2511] (bankS_8200_11438_2553_ok 135049)
theorem av_solo_160 : AvS (bankS_10000_13943_3076 105742) 266 4 514239 66 := mkAv _ _ _ _ _ [2370, 2380, 2412, 2511] (bankS_10000_13943_3076_ok 105742)
private def reqSolo161 : Request := ⟨bankS_10000_13943_3114 190893,266,3,1,385679,31⟩
theorem av_solo_161 : AvS (bankS_10000_13943_3114 190893) 266 3 385679 61 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo161 35165 [2370, 2380, 2412, 2511] (by decide) (bankS_10000_13943_3114_ok 190893) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo161; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 61 ≤ _; omega)
theorem av_solo_162 : AvS (bankS_10000_13943_3114 255861) 266 7 899919 9 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2455, 2511] (bankS_10000_13943_3114_ok 255861)
theorem av_solo_163 : AvS (bankS_10000_13943_3114 291164) 266 7 899919 1 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2454, 2511] (bankS_10000_13943_3114_ok 291164)
theorem av_solo_164 : AvS (bankS_10000_13944_3114 160420) 233 6 771359 37 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_10000_13944_3114_ok 160420)
theorem av_solo_165 : AvS (bankS_10000_13944_3114 172432) 233 5 642799 45 := mkAv _ _ _ _ _ [2368, 2371, 2380, 2409, 2501, 2511] (bankS_10000_13944_3114_ok 172432)
theorem av_solo_166 : AvS (bankS_10000_13944_3114 171565) 233 6 771359 35 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_10000_13944_3114_ok 171565)
theorem av_solo_167 : AvS (bankS_10000_13944_3114 227042) 233 6 771359 27 := mkAv _ _ _ _ _ [2371, 2384, 2425, 2511] (bankS_10000_13944_3114_ok 227042)
theorem av_solo_168 : AvS (bankS_10000_13945_3114 187002) 204 5 642799 39 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_10000_13945_3114_ok 187002)
private def reqSolo169 : Request := ⟨bankS_10000_13945_3114 203265,204,2,1,257119,27⟩
theorem av_solo_169 : AvS (bankS_10000_13945_3114 203265) 204 2 257119 53 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo169 33013 [2370, 2379, 2408, 2500, 2511] (by decide) (bankS_10000_13945_3114_ok 203265) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo169; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 53 ≤ _; omega)
theorem av_solo_170 : AvS (bankS_10000_13945_3114 219647) 204 6 771359 21 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_10000_13945_3114_ok 219647)
theorem av_solo_171 : AvS (bankS_10000_13945_3114 244744) 204 6 771359 17 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2511] (bankS_10000_13945_3114_ok 244744)
theorem av_solo_172 : AvS (bankS_10000_13945_3114 297576) 204 6 771359 9 := mkAv _ _ _ _ _ [2368, 2371, 2381, 2412, 2510, 2511] (bankS_10000_13945_3114_ok 297576)
private def reqSolo173 : Request := ⟨bankS_10000_13945_3152 232766,204,3,1,385679,25⟩
theorem av_solo_173 : AvS (bankS_10000_13945_3152 232766) 204 3 385679 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo173 32922 [2369, 2375, 2394, 2454, 2511] (by decide) (bankS_10000_13945_3152_ok 232766) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo173; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_174 : AvS (bankS_10000_13946_3114 182649) 178 5 642799 35 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2467, 2511] (bankS_10000_13946_3114_ok 182649)
private def reqSolo175 : Request := ⟨bankS_10000_13946_3152 213272,178,2,1,257119,25⟩
theorem av_solo_175 : AvS (bankS_10000_13946_3152 213272) 178 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo175 32102 [2369, 2376, 2398, 2468, 2511] (by decide) (bankS_10000_13946_3152_ok 213272) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo175; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
theorem av_solo_176 : AvS (bankS_10000_13947_3114 286807) 156 5 642799 23 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2454, 2511] (bankS_10000_13947_3114_ok 286807)
private def reqSolo177 : Request := ⟨bankS_10000_13947_3152 244941,156,3,1,385679,22⟩
theorem av_solo_177 : AvS (bankS_10000_13947_3152 244941) 156 3 385679 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo177 33488 [2368, 2371, 2381, 2413, 2511] (by decide) (bankS_10000_13947_3152_ok 244941) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo177; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo178 : Request := ⟨bankS_10000_13947_3152 251154,156,2,1,257119,23⟩
theorem av_solo_178 : AvS (bankS_10000_13947_3152 251154) 156 2 257119 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo178 31444 [2368, 2371, 2381, 2412, 2511] (by decide) (bankS_10000_13947_3152_ok 251154) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo178; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
theorem av_solo_179 : AvS (bankS_10000_13948_3114 282951) 136 5 642799 19 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_10000_13948_3114_ok 282951)
theorem av_solo_180 : AvS (bankS_10000_13948_3114 356930) 136 5 642799 13 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2499, 2511] (bankS_10000_13948_3114_ok 356930)
private def reqSolo181 : Request := ⟨bankS_10000_13948_3152 249366,136,2,1,257119,22⟩
theorem av_solo_181 : AvS (bankS_10000_13948_3152 249366) 136 2 257119 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo181 30866 [2368, 2371, 2381, 2412, 2511] (by decide) (bankS_10000_13948_3152_ok 249366) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo181; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
private def reqSolo182 : Request := ⟨bankS_10000_13948_3152 261988,119,2,1,257119,21⟩
theorem av_solo_182 : AvS (bankS_10000_13948_3152 261988) 119 2 257119 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo182 30387 [2368, 2371, 2380, 2409, 2501, 2511] (by decide) (bankS_10000_13948_3152_ok 261988) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo182; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
private def reqSolo183 : Request := ⟨bankS_10000_13949_3152 288704,104,3,1,385679,19⟩
theorem av_solo_183 : AvS (bankS_10000_13949_3152 288704) 104 3 385679 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo183 31931 [2371, 2384, 2425, 2511] (by decide) (bankS_10000_13949_3152_ok 288704) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo183; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo184 : Request := ⟨bankS_10000_13949_3152 300870,104,2,1,257119,20⟩
theorem av_solo_184 : AvS (bankS_10000_13949_3152 300870) 104 2 257119 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo184 29982 [2371, 2383, 2421, 2511] (by decide) (bankS_10000_13949_3152_ok 300870) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo184; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo185 : Request := ⟨bankS_10000_13949_3152 343432,91,3,1,385679,18⟩
theorem av_solo_185 : AvS (bankS_10000_13949_3152 343432) 91 3 385679 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo185 31561 [2370, 2379, 2408, 2500, 2511] (by decide) (bankS_10000_13949_3152_ok 343432) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo185; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
theorem av_solo_186 : AvS (bankS_10000_13950_3076 270149) 69 4 514239 26 := mkAv _ _ _ _ _ [2370, 2380, 2411, 2510, 2511] (bankS_10000_13950_3076_ok 270149)
theorem av_solo_187 : AvS (bankS_10000_13950_3076 328940) 69 4 514239 24 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_10000_13950_3076_ok 328940)
theorem av_solo_188 : AvS (bankS_10000_13950_3076 394003) 69 4 514239 22 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2467, 2511] (bankS_10000_13950_3076_ok 394003)
theorem av_solo_189 : AvS (bankS_10000_13950_3076 453281) 60 4 514239 18 := mkAv _ _ _ _ _ [2370, 2380, 2411, 2510, 2511] (bankS_10000_13950_3076_ok 453281)
theorem av_solo_190 : AvS (bankS_10000_13950_3114 257520) 79 4 514239 28 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2467, 2511] (bankS_10000_13950_3114_ok 257520)
private def reqSolo191 : Request := ⟨bankS_10000_13950_3152 293876,79,2,1,257119,19⟩
theorem av_solo_191 : AvS (bankS_10000_13950_3152 293876) 79 2 257119 37 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo191 29330 [2371, 2384, 2425, 2511] (by decide) (bankS_10000_13950_3152_ok 293876) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo191; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 37 ≤ _; omega)
private def reqSolo192 : Request := ⟨bankS_10000_13950_3152 363436,69,3,1,385679,17⟩
theorem av_solo_192 : AvS (bankS_10000_13950_3152 363436) 69 3 385679 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo192 30963 [2369, 2376, 2398, 2468, 2511] (by decide) (bankS_10000_13950_3152_ok 363436) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo192; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
theorem av_solo_193 : AvS (bankS_17000_23703_5295 425067) 452 7 899919 9 := mkAv _ _ _ _ _ [2369, 2375, 2394, 2454, 2511] (bankS_17000_23703_5295_ok 425067)
theorem av_solo_194 : AvS (bankS_17000_23707_5295 174617) 347 4 514239 54 := mkAv _ _ _ _ _ [2370, 2379, 2408, 2500, 2511] (bankS_17000_23707_5295_ok 174617)
private def reqSolo195 : Request := ⟨bankS_17000_23708_5360 349569,304,2,1,257119,25⟩
theorem av_solo_195 : AvS (bankS_17000_23708_5360 349569) 304 2 257119 49 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo195 54375 [2369, 2376, 2398, 2467, 2511] (by decide) (bankS_17000_23708_5360_ok 349569) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo195; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 49 ≤ _; omega)
private def reqSolo196 : Request := ⟨bankS_17000_23710_5360 406297,266,2,1,257119,23⟩
theorem av_solo_196 : AvS (bankS_17000_23710_5360 406297) 266 2 257119 45 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo196 53239 [2368, 2371, 2381, 2412, 2511] (by decide) (bankS_17000_23710_5360_ok 406297) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo196; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 45 ≤ _; omega)
theorem av_solo_197 : AvS (bankS_17000_23711_5295 467488) 233 5 642799 19 := mkAv _ _ _ _ _ [2370, 2380, 2411, 2509, 2511] (bankS_17000_23711_5295_ok 467488)
private def reqSolo198 : Request := ⟨bankS_17000_23711_5360 406295,233,2,1,257119,22⟩
theorem av_solo_198 : AvS (bankS_17000_23711_5360 406295) 233 2 257119 43 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo198 52294 [2368, 2371, 2381, 2412, 2511] (by decide) (bankS_17000_23711_5360_ok 406295) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo198; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 43 ≤ _; omega)
theorem av_solo_199 : AvS (bankS_17000_23712_5230 302612) 204 4 514239 36 := mkAv _ _ _ _ _ [2369, 2376, 2398, 2467, 2511] (bankS_17000_23712_5230_ok 302612)
theorem av_solo_200 : AvS (bankS_17000_23712_5295 194322) 204 4 514239 40 := mkAv _ _ _ _ _ [2368, 2371, 2380, 2409, 2501, 2511] (bankS_17000_23712_5295_ok 194322)
private def reqSolo201 : Request := ⟨bankS_17000_23712_5360 413368,204,3,1,385679,20⟩
theorem av_solo_201 : AvS (bankS_17000_23712_5360 413368) 204 3 385679 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo201 54833 [2368, 2371, 2381, 2412, 2510, 2511] (by decide) (bankS_17000_23712_5360_ok 413368) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo201; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo202 : Request := ⟨bankS_17000_23712_5360 425729,204,2,1,257119,21⟩
theorem av_solo_202 : AvS (bankS_17000_23712_5360 425729) 204 2 257119 41 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo202 51486 [2368, 2371, 2381, 2412, 2510, 2511] (by decide) (bankS_17000_23712_5360_ok 425729) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo202; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 41 ≤ _; omega)
private def reqSolo203 : Request := ⟨bankS_17000_23713_5360 483221,178,2,1,257119,20⟩
theorem av_solo_203 : AvS (bankS_17000_23713_5360 483221) 178 2 257119 39 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo203 50785 [2371, 2384, 2425, 2511] (by decide) (bankS_17000_23713_5360_ok 483221) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo203; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 39 ≤ _; omega)
private def reqSolo204 : Request := ⟨bankS_17000_23715_5360 579586,119,3,1,385679,17⟩
theorem av_solo_204 : AvS (bankS_17000_23715_5360 579586) 119 3 385679 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo204 52461 [2370, 2379, 2407, 2496, 2511] (by decide) (bankS_17000_23715_5360_ok 579586) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo204; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
private def reqSolo205 : Request := ⟨bankS_17000_23715_5360 619204,119,2,1,257119,18⟩
theorem av_solo_205 : AvS (bankS_17000_23715_5360 619204) 119 2 257119 35 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo205 49259 [2369, 2375, 2394, 2454, 2511] (by decide) (bankS_17000_23715_5360_ok 619204) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo205; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 35 ≤ _; omega)
private def reqSolo206 : Request := ⟨bankS_17000_23717_5295 720751,91,3,1,385679,16⟩
theorem av_solo_206 : AvS (bankS_17000_23717_5295 720751) 91 3 385679 31 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo206 55228 [2368, 2371, 2381, 2412, 2510, 2511] (by decide) (bankS_17000_23717_5295_ok 720751) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo206; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 31 ≤ _; omega)
private def reqSolo207 : Request := ⟨bankS_17000_23717_5360 799117,91,2,1,257119,17⟩
theorem av_solo_207 : AvS (bankS_17000_23717_5360 799117) 91 2 257119 33 := fun {_} lo hi {_} Crt word {_} M irr sl us hd hw hs =>
  avoiding_of_rect_cover reqSolo207 48576 [2368, 2371, 2380, 2409, 2500, 2511] (by decide) (bankS_17000_23717_5360_ok 799117) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard reqSolo207; decide +kernel) (rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by change 33 ≤ _; omega)
end
end Koala6978.Band78A1.RescueSrc
