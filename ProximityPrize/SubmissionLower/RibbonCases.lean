import ProximityPrize.SubmissionLower.QuinticCut1N0
import ProximityPrize.SubmissionLower.QuinticCut1N1
import ProximityPrize.SubmissionLower.QuinticCut1N2
import ProximityPrize.SubmissionLower.QuinticCut2N0
import ProximityPrize.SubmissionLower.QuinticCut2N1
import ProximityPrize.SubmissionLower.QuinticCut3N0
import ProximityPrize.SubmissionLower.QuinticCut3N1
import ProximityPrize.SubmissionLower.QuinticCut3N2
import ProximityPrize.SubmissionLower.QuinticCut4N0
import ProximityPrize.SubmissionLower.RevisedWave
import ProximityPrize.SubmissionLower.PriceAtlas7112

section PackQuinticSequence
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record1 (i : Bin) : Docket :=
  if i.lo = 2500 then record1_1 else
  if i.lo = 3700 then record1_2 else
  if i.lo = 4500 then record1_3 else
  if i.lo = 5000 then record1_4 else
  if i.lo = 5400 then record1_5 else
  if i.lo = 5700 then record1_6 else
  if i.lo = 6000 then record1_7 else
  if i.lo = 6300 then record1_8 else
  if i.lo = 6600 then record1_9 else
  if i.lo = 6900 then record1_10 else
  if i.lo = 7200 then record1_11 else
  if i.lo = 7500 then record1_12 else
  record1_0
def record2 (i : Bin) : Docket :=
  if i.lo = 2500 then record2_1 else
  if i.lo = 3700 then record2_2 else
  if i.lo = 4500 then record2_3 else
  if i.lo = 5000 then record2_4 else
  if i.lo = 5400 then record2_5 else
  if i.lo = 5700 then record2_6 else
  if i.lo = 6000 then record2_7 else
  if i.lo = 6300 then record2_8 else
  if i.lo = 6600 then record2_9 else
  if i.lo = 6900 then record2_10 else
  record2_0
def record3 (i : Bin) : Docket :=
  if i.lo = 2500 then record3_1 else
  if i.lo = 3700 then record3_2 else
  if i.lo = 4500 then record3_3 else
  if i.lo = 5000 then record3_4 else
  if i.lo = 5400 then record3_5 else
  if i.lo = 5700 then record3_6 else
  if i.lo = 6000 then record3_7 else
  if i.lo = 6300 then record3_8 else
  if i.lo = 6600 then record3_9 else
  if i.lo = 6900 then record3_10 else
  if i.lo = 7200 then record3_11 else
  if i.lo = 7500 then record3_12 else
  record3_0
def record4 (_ : Bin) : Docket := record4_0
def book72 (k : ℕ) := match k with
  | 0 => record1
  | 1 => record1
  | 2 => record2
  | 3 => record3
  | _ => record4
theorem ordered0 : ∀ i ∈ Settlement.lane 0, (book72 0 i).ok 0 11912438 i Interval.bill0 = true :=
  fun _ h => by simp [Settlement.lane] at h
theorem ordered1 : ∀ i ∈ Settlement.lane 1, (book72 1 i).ok 1 12176043 i Interval.bill1 = true :=
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_0) aligned1_0 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_1) aligned1_1 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_2) aligned1_2 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_3) aligned1_3 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_4) aligned1_4 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_5) aligned1_5 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_6) aligned1_6 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_7) aligned1_7 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_8) aligned1_8 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_9) aligned1_9 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_10) aligned1_10 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_11) aligned1_11 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_12) aligned1_12 <|
  (by simp)
theorem ordered2 : ∀ i ∈ Settlement.lane 2, (book72 2 i).ok 2 12559854 i Interval.bill2 = true :=
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_0) aligned2_0 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_1) aligned2_1 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_2) aligned2_2 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_3) aligned2_3 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_4) aligned2_4 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_5) aligned2_5 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_6) aligned2_6 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_7) aligned2_7 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_8) aligned2_8 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_9) aligned2_9 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_10) aligned2_10 <|
  (by simp)
theorem ordered3 : ∀ i ∈ Settlement.lane 3, (book72 3 i).ok 3 12096628 i Interval.bill3 = true :=
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_0) aligned3_0 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_1) aligned3_1 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_2) aligned3_2 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_3) aligned3_3 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_4) aligned3_4 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_5) aligned3_5 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_6) aligned3_6 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_7) aligned3_7 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_8) aligned3_8 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_9) aligned3_9 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_10) aligned3_10 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_11) aligned3_11 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_12) aligned3_12 <|
  (by simp)
theorem ordered4 : ∀ i ∈ Settlement.lane 4, (book72 4 i).ok 4 13706000 i Interval.bill4 = true :=
  Docket.push (k:=4) (M:=13706000) (D:=Interval.bill4) (y:=book72 4) (i:=b4_0) aligned4_0 <|
  (by simp [lane4])
end Iris71.Certificate.Corridor.Auction
end PackQuinticSequence

section PackRibbonCases
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 58000
set_option maxHeartbeats 300000000
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Iris71.Certificate.Data
variable {M G C k : ℕ} {E : ℚ} {D D' : Interval.Terms E} {L : Layers (value M)} {i j : Bin}
variable {F : Motion} {mode d limit : ℕ} {xx rt pt : ℕ → ℕ} {cut : ℚ} {r : Sequence72} {cfg : DualRate}
variable {ι : Type} {I : Finset ι} {w t N' : ι → ℚ}

theorem span_limits (hi : i.check = true) :
    0 < i.gap ∧ 0 < i.stop - 215000 ∧ i.stop - 215000 ≤ i.gap := by
  obtain ⟨hs,hδ,ht,hu⟩ := clock_range hi
  refine ⟨?_,?_,Dual.val_le.mp (ht.trans hu)⟩
  · by_contra! h
    rw [show i.gap = 0 by omega] at hs
    norm_num [value,rat] at hs
  by_contra! h
  rw [show i.stop - 215000 = 0 by omega] at hδ
  norm_num [value,rat] at hδ

theorem expanded {p : WindowRows} {N : Net Ω (Fin 5)} {cost : ℕ → ℕ → Prop} {l : List Bin}
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : p.clock i M = true) : PayTable L 8192 100000000 (maxClock i (p.cap i)) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,hδs⟩ := span_limits loc.valid
  unfold WindowRows.clock at hc
  unfold maxClock WindowRows.cap
  by_cases hlo : i.lo = 0
  · rw [ite_eq_left hlo] at hc ⊢
    have ha : M ≤ 100000000 := of_decide_eq_true hc
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  simp only [hlo,if_false] at hc ⊢
  apply Ribbon.Store.stretch_table
  · simp only [clockTable,Bool.and_eq_true] at hc
    exact hc.1
  intro a ha
  have e := clockTable.sound fourthRoots twoThirdsValid hs hδ hδs
    (by decide) (by decide) hc ha
  have w := hq.width (rat_nonneg _ _) (rat_pos (by decide) hs)
    (rat_pos (by decide) hδ) ((rat_le (by decide)).mpr hδs) (rat_pos (by decide) (by decide))
    (rat_pos (by decide) (Nat.pos_of_ne_zero hlo)) le_rfl (strip_nonneg _ _) e
  rw [add_sub_cancel] at w
  exact w

theorem Trail.ready {v : Trail} {p : Sheet} {u : Span → ℕ} {factor : ℕ}
    (H : F.Timed cut mode L I w t N' (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hD : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hX : PayTable L 8192 100000000 (maxClock i xx))
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (ok : r.checked i cfg = true) (cap : (∑ l ∈ I, w l) ≤ value limit)
    (audit : v.test i M d u factor cfg rt pt xx p = true)
    (paths : v.timed cfg r limit = true) : r.toRows.Ready 100000000 215000 i.stop I w t := by
  have hs₀ : 0 < 100000000 := by decide
  apply Rows.ready hs₀ ok
  intro b hb _
  by_cases hh : r.w b ≤ limit
  · have h := allN_eq.mp paths b (Nat.lt_succ_of_le hb)
    rw [ite_eq_left hh] at h
    obtain ⟨hs,hδ,hδs⟩ := span_limits hi
    simp only [Trail.test,Bool.and_eq_true] at audit
    exact Ribbon.Store.pay (m:=config i d) H hD hs hδ hδs hR hX hC audit.1 h
  intro J hJ _ hw
  have hu : (∑ l ∈ J, w l) ≤ ∑ l ∈ I, w l :=
    sum_le_sum_of_subset_of_nonneg hJ (fun l hl _ => H.nonneg l hl)
  exact (hh ((rat_le hs₀).mp (hw.trans (hu.trans cap)))).elim

variable {N : Net Ω (Fin 5)} {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {cost : ℕ → ℕ → Prop} {l : List Bin} {d₀ : Docket}

theorem Stamped.receipt {sheet : Sheet} (h : Stamped k M i sheet D D' d₀) (ok : d₀.ok k M i D = true)
    (cert : Limits M k D) (hi : i ∈ Settlement.lane k)
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (src : FourSources D N C L i pool row) (reg : Register N C E i pool b row)
    (a : Lot) (ha : a ∈ (fees k i).lots) (hs : WindowRows.serves k i a.slot = false) :
    GridBound pool row a := by
  obtain ⟨u,hu⟩ := h
  simp only [Bundle72.test,Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,g⟩,h⟩,_⟩,tg⟩,th⟩ := hu
  simp only [Docket.ok,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hc,hg⟩,hh⟩,hfees⟩ := ok
  have cap := total_gh cert hi sv src reg
  have paid := expanded (p:=d₀.parcel) sv loc hc
  have good : a.affords (d₀.get a.slot).toRows = true := by
    have he := List.all_eq_true.mp hfees a ha
    simpa only [hs,Bool.false_eq_true,if_false] using he
  have need : Docket.needed k i a.slot = true := by
    unfold Docket.needed
    rw [hs,Bool.and_eq_true,List.any_eq_true]
    exact ⟨rfl,a,ha,by simp⟩
  refine ⟨(d₀.get a.slot).last,fun j => value ((d₀.get a.slot).w j),
    fun j => value ((d₀.get a.slot).z j),value 215000,value i.stop,?_,?_,Lot.cost good⟩
  · match he : a.slot with
    | 0 =>
      rw [he] at need
      rw [ite_eq_left need] at hg
      rw [ite_eq_left need] at tg
      exact Trail.ready src.jet rfl Ribbon.Store.cubic paid loc.valid D.gv hg cap.1 g tg
    | 1 =>
      rw [he] at need
      rw [ite_eq_left need] at hh
      rw [ite_eq_left need] at th
      exact Trail.ready src.plane rfl Ribbon.Store.quartic paid loc.valid D.hv hh cap.2 h th
    | s+2 =>
      rw [he] at hs
      contradiction
  refine ⟨?_,reg.time,reg.stop⟩
  match a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | _+3 => exact src.J.nonneg

def Bundle72.Lane (k M : ℕ) {E : ℚ} (a b : Interval.Terms E) (l : List Bin) :=
  ∀ i ∈ l, Stamped k M i (venue k i).sheet a b (book72 k i)
theorem Bundle72.cons (h : Stamped k M i (venue k i).sheet D D' (book72 k i))
    (t : Lane k M D D' l) : Lane k M D D' (i::l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact h
  exact t u hu

set_option maxHeartbeats 40000000
theorem bills0 : Bundle72.Lane 0 11912438 Interval.bill0 Interval.highBill0 (Settlement.lane 0) :=
  fun _ h => by simp [Settlement.lane] at h
theorem bills1 : Bundle72.Lane 1 12176043 Interval.bill1 Interval.highBill1 (Settlement.lane 1) :=
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_0) paid1_0 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_1) paid1_1 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_2) paid1_2 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_3) paid1_3 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_4) paid1_4 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_5) paid1_5 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_6) paid1_6 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_7) paid1_7 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_8) paid1_8 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_9) paid1_9 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_10) paid1_10 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_11) paid1_11 <|
  Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_12) paid1_12 <|
  fun u hu => by simp at hu
theorem bills2 : Bundle72.Lane 2 12559854 Interval.bill2 Interval.highBill2 (Settlement.lane 2) :=
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_0) paid2_0 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_1) paid2_1 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_2) paid2_2 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_3) paid2_3 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_4) paid2_4 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_5) paid2_5 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_6) paid2_6 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_7) paid2_7 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_8) paid2_8 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_9) paid2_9 <|
  Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_10) paid2_10 <|
  fun u hu => by simp at hu
theorem bills3 : Bundle72.Lane 3 12096628 Interval.bill3 Interval.highBill3 (Settlement.lane 3) :=
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_0) paid3_0 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_1) paid3_1 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_2) paid3_2 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_3) paid3_3 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_4) paid3_4 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_5) paid3_5 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_6) paid3_6 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_7) paid3_7 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_8) paid3_8 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_9) paid3_9 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_10) paid3_10 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_11) paid3_11 <|
  Bundle72.cons (k:=3) (M:=12096628) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_12) paid3_12 <|
  fun u hu => by simp at hu
theorem bills4 : Bundle72.Lane 4 13706000 Interval.bill4 Interval.highBill4 (Settlement.lane 4) :=
  Bundle72.cons (k:=4) (M:=13706000) (D:=Interval.bill4) (D':=Interval.highBill4) (i:=b4_0) paid4_0 <|
  fun u hu => by simp [lane4] at hu
end Iris71.Certificate.Corridor.Auction
end PackRibbonCases
