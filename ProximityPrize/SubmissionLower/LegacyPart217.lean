-- Pure-Nat direct-primitive kernel evaluators over iwantaname21's 71.12 submission
-- be9d010b (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart216
import ArkLib.Data.Finset.WeightedSimplex
import Mathlib.RingTheory.Nilpotent.Basic
import ArkLib.ToMathlib.MvPolynomial.SupportWeight
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowPrefix
namespace Research6966.HelperWindowPrefix
open Finset
open K1_14 (Shape shapeSum)
open PadeFiltered (physicalWindow)
set_option maxHeartbeats 1100000
private theorem grade_sum (stop B J w : ℕ) (hw : 0 < w) :
    (∑ W ∈ range stop, (physicalWindow B J w W).card) =
      ∑ q ∈ range (B+1), ∑ j ∈ range (min q J+1), (stop+j-w*q) := by
  let s : Shape := ⟨0,B,J,0⟩
  have point (t : ℕ × ℕ) :
      (∑ W ∈ range stop, if w*t.2+(w-1)*t.1 ≤ W then 1 else 0) =
        stop+t.1-w*(t.1+t.2) := by
    have hj : t.1 ≤ w*(t.1+t.2) := by
      have h := Nat.mul_le_mul_right (t.1+t.2) (show 1 ≤ w from hw)
      omega
    have eq := K1_14_4.sum_interval stop t.1 (w*(t.1+t.2)) 0 1 hj
    rw [Nat.sub_zero, Nat.one_mul] at eq
    rw [← eq]
    apply sum_congr rfl
    intro W hW
    simp only [Nat.add_zero, mem_range.mp hW, and_true]
    have rel : w*(t.1+t.2) = w*t.2+(w-1)*t.1+t.1 := by
      rw [Nat.mul_add]
      have exp := congrArg (fun v => v*t.1) (Nat.sub_add_cancel hw : w-1+1=w)
      rw [Nat.add_mul, Nat.one_mul] at exp
      omega
    simp only [rel, Nat.add_le_add_iff_right]
  calc
    _ = ∑ W ∈ range stop, ∑ t ∈ PadeRank.positions (B+1) (J+1),
          if w*t.2+(w-1)*t.1 ≤ W then 1 else 0 := by
      apply sum_congr rfl
      intro W _
      rw [physicalWindow, card_filter]
    _ = ∑ t ∈ PadeRank.positions (B+1) (J+1), (stop+t.1-w*(t.1+t.2)) := by
      rw [sum_comm]; exact sum_congr rfl (fun t _ => point t)
    _ = ∑ j ∈ range (J+1), ∑ q ∈ Ico j (B+1), (stop+j-w*q) := by
      rw [PadeRank.positions, sum_filter, sum_product]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      have range_eq : (range (B+1)).filter (fun i => j+i < B+1) = range (B+1-j) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [range_eq, sum_Ico_eq_sum_range]
    _ = _ := K1_14_4.shapeSum_swap s (fun q j => stop+j-w*q)
private def mnN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
private theorem nat_div_eq_217 (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem mnN_eq (a b : ℕ) : mnN a b = min a b := by
  unfold mnN
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, min_eq_left h]
  · have hf : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    rw [hf, cond_false, min_eq_right (le_of_not_ge h)]
private theorem cond_beq_217 {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [Nat.beq_eq.mpr h, cond_true, if_pos h]
  · have hf : Nat.beq a b = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h
    rw [hf, cond_false, if_neg h]
private theorem cond_blt_217 {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · rw [Nat.blt_eq.mpr h, cond_true, if_pos h]
  · have hf : Nat.blt a b = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    rw [hf, cond_false, if_neg h]
private def trianglePart (stop n w : ℕ) : ℕ :=
  let n1 := Nat.add n 1
  let n2 := Nat.add n 2
  let moment := Nat.mul (Nat.mul n n1) n2
  Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 stop) n1) n2) moment)
    (Nat.mul (Nat.mul 2 w) moment)) 6
private def tailPart (stop n r J w : ℕ) : ℕ :=
  let length := Nat.sub r n
  let j1 := Nat.add J 1
  Nat.div (Nat.sub (Nat.mul length (Nat.add (Nat.mul (Nat.mul 2 stop) j1) (Nat.mul J j1)))
    (Nat.mul (Nat.mul (Nat.mul w j1) (Nat.add (Nat.add r n) 1)) length)) 2
def volume (stop B J w : ℕ) : ℕ :=
  cond (Nat.beq stop 0) 0
    (let last := mnN B (Nat.div (Nat.sub stop 1) w)
     let n := mnN last J
     let base := Nat.add (trianglePart stop n w) (tailPart stop n last J w)
     cond (Nat.blt last B)
       (let l1 := Nat.add last 1
        let length := Nat.sub (mnN l1 J) (Nat.sub (Nat.mul w l1) stop)
        Nat.add base (Nat.div (Nat.mul length (Nat.add length 1)) 2))
       base)
private theorem volume_spec (stop B J w : ℕ) :
    volume stop B J w =
      if stop = 0 then 0 else
        let last := min B ((stop-1)/w)
        let n := min last J
        let length := min (last+1) J - (w*(last+1)-stop)
        trianglePart stop n w + tailPart stop n last J w +
          if last < B then length*(length+1)/2 else 0 := by
  unfold volume
  rw [cond_beq_217]
  split_ifs with hz
  · rfl
  · dsimp only
    simp only [mnN_eq, cond_blt_217, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_217]
    split_ifs <;> simp
private theorem row_scaled (stop q J w : ℕ) (live : w*q ≤ stop) :
    2*(∑ j ∈ range (J+1), (stop+j-w*q))+2*w*q*(J+1) =
      2*stop*(J+1)+J*(J+1) := by
  have move (j : ℕ) : stop+j-w*q = (stop-w*q)+j := by omega
  simp_rw [move]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hs := sum_range_id_mul_two (J+1)
  rw [Nat.add_sub_cancel] at hs
  have ht := Nat.sub_add_cancel live
  nlinarith only [hs, congrArg (fun x => 2*(J+1)*x) ht]
private theorem triangle_scaled (stop n w : ℕ) (live : w*n ≤ stop) :
    6*(∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q))+2*w*n*(n+1)*(n+2) =
      3*stop*(n+1)*(n+2)+n*(n+1)*(n+2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.le_succ n)).trans live)
    have row := row_scaled stop (n+1) (n+1) w live
    nlinarith only [prev, congrArg (3*·) row]
private theorem triangle_eq (stop n w : ℕ) (live : w*n ≤ stop) :
    (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q)) = trianglePart stop n w := by
  have eq := triangle_scaled stop n w live
  unfold trianglePart
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_217]
  rw [show 2*w*(n*(n+1)*(n+2)) = 2*w*n*(n+1)*(n+2) by ring, ← eq,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
private theorem tail_scaled (stop n count J w : ℕ) (live : w*(n+count) ≤ stop) :
    2*(∑ i ∈ range count, ∑ j ∈ range (J+1), (stop+j-w*(n+1+i)))+
      w*(J+1)*(2*n+count+1)*count = count*(2*stop*(J+1)+J*(J+1)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.add_le_add_left (Nat.le_succ count) n)).trans live)
    have flip : n+(count+1)=n+1+count := by omega
    have row := row_scaled stop (n+1+count) J w (flip ▸ live)
    nlinarith only [prev,row]
private theorem tail_eq (stop n r J w : ℕ) (nr : n ≤ r) (live : w*r ≤ stop) :
    (∑ q ∈ Ico (n+1) (r+1), ∑ j ∈ range (J+1), (stop+j-w*q)) =
      tailPart stop n r J w := by
  rw [sum_Ico_eq_sum_range, show r+1-(n+1)=r-n by omega]
  have live' : w*(n+(r-n)) ≤ stop := by rwa [Nat.add_sub_of_le nr]
  have eq := tail_scaled stop n (r-n) J w live'
  have h := (show 2*n+(r-n)+1=r+n+1 by omega)
  rw [h] at eq
  unfold tailPart
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_217]
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
private theorem partial_scaled (J gap : ℕ) :
    2*(∑ j ∈ range (J+1), (j-gap)) = (J-gap)*(J-gap+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    by_cases h : gap ≤ J
    · rw [show J+1-gap = J-gap+1 by omega]
      ring
    · rw [show J-gap=0 by omega, show J+1-gap=0 by omega]
private theorem partial_eq (stop q J w : ℕ) (dead : stop ≤ w*q) :
    (∑ j ∈ range (J+1), (stop+j-w*q)) =
      (J-(w*q-stop))*(J-(w*q-stop)+1)/2 := by
  have move (j : ℕ) : stop+j-w*q = j-(w*q-stop) := by omega
  simp_rw [move]
  rw [← partial_scaled, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
theorem volume_eq_sum (stop B J w : ℕ) (narrow : J < w) :
    volume stop B J w = ∑ W ∈ range stop, (physicalWindow B J w W).card := by
  classical
  have hw : 0 < w := by omega
  rw [grade_sum stop B J w hw]
  by_cases z : stop = 0
  · subst stop
    rw [volume_spec, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro q _
    apply sum_eq_zero
    intro j hj
    have jle : j ≤ q := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
    have qle := Nat.mul_le_mul_right q (show 1 ≤ w from hw)
    omega
  rw [volume_spec, ite_eq_right z]
  dsimp only
  let last := min B ((stop-1)/w)
  let n := min last J
  let grade (q : ℕ) := ∑ j ∈ range (min q J+1), (stop+j-w*q)
  have lB : last ≤ B := min_le_left _ _
  have nl : n ≤ last := min_le_left _ _
  have nJ : n ≤ J := min_le_right _ _
  have live : w*last ≤ stop := by
    have h := (Nat.le_div_iff_mul_le hw).mp (show last ≤ (stop-1)/w from min_le_right _ _)
    rw [Nat.mul_comm last w] at h
    omega
  have complete : (∑ q ∈ range (last+1), grade q) =
      trianglePart stop n w+tailPart stop n last J w := by
    rw [← sum_range_add_sum_Ico grade (Nat.succ_le_succ nl)]
    congr 1
    · rw [← triangle_eq stop n w ((Nat.mul_le_mul_left w nl).trans live)]
      apply sum_congr rfl
      intro q hq
      unfold grade
      rw [min_eq_left ((Nat.lt_succ_iff.mp (mem_range.mp hq)).trans nJ)]
    · rw [← tail_eq stop n last J w nl live]
      apply sum_congr rfl
      intro q hq
      have jle : J ≤ q := by
        have lo := (mem_Ico.mp hq).1
        have hi := (mem_Ico.mp hq).2
        dsimp only [n] at lo
        omega
      unfold grade
      rw [min_eq_right jle]
  change trianglePart stop n w+tailPart stop n last J w+
    (if last < B then
      (min (last+1) J-(w*(last+1)-stop))*(min (last+1) J-(w*(last+1)-stop)+1)/2
    else 0) = ∑ q ∈ range (B+1), grade q
  rw [← sum_range_add_sum_Ico grade (Nat.succ_le_succ lB), complete]
  congr 1
  by_cases more : last < B
  · rw [ite_eq_left more]
    have exactLast : last = (stop-1)/w := by
      dsimp only [last] at more ⊢
      omega
    have dead : stop ≤ w*(last+1) := by
      have h := (Nat.div_lt_iff_lt_mul hw).mp (show (stop-1)/w < last+1 by omega)
      rw [Nat.mul_comm (last+1) w] at h
      omega
    rw [sum_eq_single (last+1)]
    · exact (partial_eq _ _ _ _ dead).symm
    · intro q hq ne
      have lo := (mem_Ico.mp hq).1
      have paid := Nat.mul_le_mul_left w (show last+2 ≤ q by omega)
      rw [show last+2=(last+1)+1 by omega, Nat.mul_add, Nat.mul_one] at paid
      apply sum_eq_zero
      intro j hj
      have jle := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right q J)
      omega
    · intro notMem
      exact (notMem (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ more⟩)).elim
  · rw [ite_eq_right more, show last=B by omega, Ico_self, sum_empty]
theorem volume_eq_shapeSum (s : Shape) (stop w : ℕ) (narrow : s.J < w) :
    volume stop s.B s.J w = shapeSum s (fun q j => stop+j-w*q) := by
  exact (volume_eq_sum stop s.B s.J w narrow).trans (grade_sum stop s.B s.J w (by omega))
end Research6966.HelperWindowPrefix
end Merged_R6966ProofHelperWindowPrefix
end Merged_R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowCertificate
section Merged_R6966ProofHelperWindowGrouping
namespace Research6966.HelperWindowGrouping
open Finset
open K1_14 (Shape)
open HelperWindowPrefix (volume)
open PadeFiltered (physicalWindow)
set_option maxHeartbeats 850000
def sumCount (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n
theorem sumCount_eq (f : ℕ → ℕ) (n : ℕ) :
    sumCount f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [sumCount]
  | succ n ih =>
    change Nat.add (sumCount f n) (f n) = _
    rw [Nat.add_eq, ih, sum_range_succ]
end Research6966.HelperWindowGrouping
end Merged_R6966ProofHelperWindowGrouping
end Merged_R6966ProofHelperWindowCertificate
section Merged_R6960FreeSource6960
section Merged_R6960FreeSource
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FreeSource
open Finset
open K1_14 (Shape FX L shapeSum triangle slots)
open K1_14_1 (PoleData CRTLift evaluated)
open P1_7 (Bank debit)
open P1_7_5 (kept)
open HelperSource (cutoffCount WidthGuard)
def rawGain (s : Shape) (A h r : ℕ) : ℕ :=
  triangle s.U * shapeSum s (fun q j => cutoffCount s A h r+j-q*(131071-h))
theorem gain_eq_raw (s : Shape) (A h r : ℕ) (hk : 1≤131071-h) :
    HelperSource.gain s A h r (s.J+1) 0 0 = rawGain s A h r := by
  unfold HelperSource.gain rawGain shapeSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjs : j<s.J+1 := Nat.lt_succ_of_le (hj'.trans (min_le_right _ _))
  have hjq : j≤q := hj'.trans (min_le_left _ _)
  have hweight : j≤q*(131071-h) := hjq.trans (by
    simpa using Nat.mul_le_mul_left q hk)
  have hwidth : s.m*A+j-q*(131071-h)-2*h*r = cutoffCount s A h r+j-q*(131071-h) := by
    unfold cutoffCount
    omega
  simp [HelperSource.coordinateGain, HelperSource.orderCap, Nat.div_eq_of_lt hjs,
    kept, slots, hwidth]
theorem buffered_fit (t : Bank) (A h r : ℕ) (width : WidthGuard t A h r) :
    (cutoffCount t.shape A h r-1)+2*h*r < t.shape.m*A := by
  change t.shape.B * (131071-h) < t.shape.m*A-2*h*r at width
  unfold cutoffCount
  omega
theorem nonzero_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (A r : ℕ) (hh : 0<h) (hk : h≤131070) (checked : P3_7_1.BankOK t)
    (width : WidthGuard t A h r) (positive : debit h t < rawGain t.shape A h r) :
    ∃ P ∈ evaluated Crt word t.shape (cutoffCount t.shape A h r-1), P≠0 := by
  let N := cutoffCount t.shape A h r
  have hw : t.shape.B*(131071-h)<N := width
  have hs : N-1+1=N := by omega
  have floor := HelperSource.crt_rank_floor Crt word t hh hk checked.nodes checked.moment.1
    checked.moment.2 (N-1) (by
      intro q hq j _
      rw [hs]
      exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
  unfold K1_14_1.rawVolumeAt at floor
  rw [hs] at floor
  have hf : rawGain t.shape A h r ≤ debit h t +
      ∑ W ∈ range N, Module.finrank FX (evaluated Crt word t.shape W) := floor
  exact HelperSource.nonzero_of_supply Crt word t.shape N (by omega)
end Lower6960.FreeSource
end Merged_R6960FreeSource
end Merged_R6960FreeSource6960
section Merged_R6966ProofFarSourceArithmetic
namespace Research6966.FarSourceArithmetic
open Finset
open K1_14 (Shape slots)
open K1_14_4 (shapeSum_swap)
open Lower6960.HelperSource (phaseLayer compressedPhase column_eq gain_eq_compressed surplus WidthGuard)
open HelperWindowPrefix (volume volume_eq_shapeSum)
open HelperWindowGrouping (sumCount sumCount_eq)
set_option maxHeartbeats 1000000
private theorem nat_div_eq_fl (a b : ℕ) : Nat.div a b = a / b := rfl
private def slotsF (U spent : ℕ) : ℕ :=
  cond (Nat.ble spent U)
    (let u := Nat.sub U spent
     Nat.div (Nat.mul (Nat.add u 1) (Nat.add u 2)) 2)
    0
private theorem slotsF_eq (U spent : ℕ) : slotsF U spent = slots U spent := by
  unfold slotsF slots K1_14.triangle
  by_cases h : spent ≤ U
  · rw [Nat.ble_eq.mpr h, cond_true, if_pos h]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_fl]
  · have hf : Nat.ble spent U = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    rw [hf, cond_false, if_neg h]
def fastLayer (s : Shape) (A h r d c v δ i : ℕ) : ℕ :=
  let id := Nat.add i δ
  let j := Nat.mul id d
  let used := Nat.mul id c
  let sp := Nat.mul id v
  cond (Nat.ble j s.J && Nat.ble (Nat.add used j) s.B && Nat.ble sp s.U)
    (let u := Nat.sub s.U sp
     let sl := Nat.div (Nat.mul (Nat.add u 1) (Nat.add u 2)) 2
     let step := Nat.sub 131071 h
     Nat.mul sl
       (volume (Nat.sub (Nat.sub (Nat.mul s.m A) (Nat.mul (Nat.mul 2 h) (Nat.add r i)))
         (Nat.mul (Nat.sub step 1) j)) (Nat.sub (Nat.sub s.B used) j) (Nat.sub s.J j) step))
    0
private theorem fastLayer_spec (s : Shape) (A h r d c v δ i : ℕ) :
    fastLayer s A h r d c v δ i =
      let j := (i+δ)*d
      let used := (i+δ)*c
      let step := 131071-h
      if j≤s.J ∧ used+j≤s.B then
        slots s.U ((i+δ)*v)*
          volume (s.m*A-2*h*(r+i)-(step-1)*j) (s.B-used-j) (s.J-j) step
      else 0 := by
  unfold fastLayer
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_fl]
  by_cases h1 : (i+δ)*d ≤ s.J ∧ (i+δ)*c + (i+δ)*d ≤ s.B
  · rw [if_pos h1, Nat.ble_eq.mpr h1.1, Nat.ble_eq.mpr h1.2, Bool.true_and, Bool.true_and]
    by_cases h2 : (i+δ)*v ≤ s.U
    · rw [Nat.ble_eq.mpr h2, cond_true]
      unfold slots K1_14.triangle; rw [if_pos h2]
    · have hf : Nat.ble ((i+δ)*v) s.U = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h2
      rw [hf, cond_false]; unfold slots; rw [if_neg h2, zero_mul]
  · rw [if_neg h1]
    have hf : (Nat.ble ((i+δ)*d) s.J && Nat.ble ((i+δ)*c + (i+δ)*d) s.B && Nat.ble ((i+δ)*v) s.U) = false := by
      cases hb : (Nat.ble ((i+δ)*d) s.J && Nat.ble ((i+δ)*c + (i+δ)*d) s.B && Nat.ble ((i+δ)*v) s.U)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Nat.ble_eq] at hb
        exact h1 ⟨hb.1.1, hb.1.2⟩
    rw [hf, cond_false]
theorem fastLayer_eq (s : Shape) (A h r d c v δ i : ℕ) (narrow : s.J<131071-h) :
    fastLayer s A h r d c v δ i = phaseLayer s A h r d c v δ i := by
  rw [fastLayer_spec]
  unfold phaseLayer
  dsimp only
  rw [P1_7_1_3.evaluate_eq]
  simp_rw [column_eq]
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 131071-h
  let stop := s.m*A-2*h*(r+i)-(step-1)*j
  let B := s.B-used-j
  let J := s.J-j
  let box : Shape := ⟨s.m,B,J,s.U⟩
  change (if j≤s.J ∧ used+j≤s.B then slots s.U ((i+δ)*v)*volume stop B J step else 0) =
    slots s.U ((i+δ)*v)*
      ∑ a ∈ range (s.J+1-j), ∑ q ∈ Ico (j+a) (s.B+1-used),
        (s.m*A+(j+a)-q*step-2*h*(r+i))
  by_cases room : j≤s.J ∧ used+j≤s.B
  · rw [ite_eq_left room]
    have nw : box.J<step := (Nat.sub_le _ _).trans_lt narrow
    rw [show volume stop B J step = _ from volume_eq_shapeSum box stop step nw,
      ← shapeSum_swap box, show s.J+1-j=J+1 by dsimp only [J];omega]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    have lengths : s.B+1-used-(j+a)=B+1-a := by dsimp only [B];omega
    rw [lengths]
    apply sum_congr rfl
    intro t _
    have pos : 1≤step := (Nat.zero_le _).trans_lt narrow
    have fixed : (step-1)*j+j=j*step := by
      have eq := congrArg (·*j) (Nat.sub_add_cancel pos : step-1+1=step)
      rwa [Nat.add_mul,Nat.one_mul,Nat.mul_comm step j] at eq
    have pays : a≤(a+t)*step := by
      exact (Nat.le_add_right a t).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a+t) pos)
    have product : (j+a+t)*step=j*step+(a+t)*step := by
      rw [Nat.add_assoc,Nat.add_mul]
    change stop+a-step*(a+t) = s.m*A+(j+a)-(j+a+t)*step-2*h*(r+i)
    rw [Nat.mul_comm step (a+t), product]
    dsimp only [stop]
    omega
  · rw [ite_eq_right room]
    symm
    apply mul_eq_zero.mpr
    right
    by_cases enough : j≤s.J
    · have large : s.B+1-used≤j := by omega
      apply sum_eq_zero
      intro a _
      rw [sum_Ico_eq_sum_range, show s.B+1-used-(j+a)=0 by omega, range_zero, sum_empty]
    · rw [show s.J+1-j=0 by omega,range_zero,sum_empty]
def fastPhase (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  sumCount (fastLayer s A h r d c v δ) (s.J/d+1)
theorem fastPhase_eq (s : Shape) (A h r d c v δ : ℕ) (narrow : s.J<131071-h) :
    fastPhase s A h r d c v δ = compressedPhase s A h r d c v δ := by
  unfold fastPhase compressedPhase
  rw [sumCount_eq,P1_7_1_3.evaluate_eq]
  exact sum_congr rfl (fun i _=>fastLayer_eq s A h r d c v δ i narrow)
structure Request where
  bank : P1_7.Bank
  reserve : ℕ
  slope : ℕ
  excess : ℕ
  seed : ℕ
end Research6966.FarSourceArithmetic
end Merged_R6966ProofFarSourceArithmetic
end
