-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart215
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace MiscMom
open P1_7_1_3
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
def mn (x y : ℕ) : ℕ := cond (Nat.ble x y) x y
def mx (x y : ℕ) : ℕ := cond (Nat.ble x y) y x
theorem mn_eq (x y : ℕ) : mn x y = min x y := by
  unfold mn
  by_cases h : x ≤ y
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble x y = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, Nat.min_def, h]
theorem mx_eq (x y : ℕ) : mx x y = max x y := by
  unfold mx
  by_cases h : x ≤ y
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble x y = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, Nat.max_def, h]
theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h]
theorem cond_blt {α : Type} (a b : ℕ) (x y : α) : cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · simp [Nat.blt_eq.mpr h, h]
  · have : Nat.blt a b = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    simp [this, h]
def psF (n a b : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 n) a) b) (Nat.mul (Nat.mul (Nat.mul 3 (Nat.add a b)) n) (Nat.sub n 1)))
    (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.add (Nat.mul 2 (Nat.sub n 1)) 1))
theorem psF_eq (n a b : ℕ) : psF n a b = productSum6 n a b := by
  unfold psF productSum6; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
def rcF (N a : ℕ) : ℕ := Nat.mul (Nat.mul 3 (Nat.sub N a)) (Nat.add (Nat.sub N a) 1)
theorem rcF_eq (N a : ℕ) : rcF N a = rampCount6 N a := by
  unfold rcF rampCount6; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
def rwF (N a : ℕ) : ℕ := psF (Nat.sub N a) a 1
theorem rwF_eq (N a : ℕ) : rwF N a = rampWeight6 N a := by
  unfold rwF rampWeight6; simp only [psF_eq, Nat.sub_eq]
def reF (N k a : ℕ) : ℕ := psF (Nat.sub N (mx (Nat.add k 1) a)) (Nat.sub (mx (Nat.add k 1) a) k)
  (Nat.sub (Nat.add (mx (Nat.add k 1) a) 1) a)
theorem reF_eq (N k a : ℕ) : reF N k a = rampExcess6 N k a := by
  unfold reF rampExcess6; simp only [psF_eq, Nat.sub_eq, Nat.add_eq, mx_eq]
def lowF (J t : ℕ) : ℕ := Nat.sub J t
def highF (B J t : ℕ) : ℕ := mn J (Nat.sub (Nat.sub (Nat.add B (Nat.mul 2 J)) 1) t)
def edgeF (B J t : ℕ) : ℕ := Nat.sub (Nat.add B (Nat.mul 2 J)) t
def widthF (B J t : ℕ) : ℕ := Nat.sub (Nat.add (highF B J t) 1) (lowF J t)
def peakF (B J t : ℕ) : ℕ :=
  mn (widthF B J t) (Nat.div (Nat.add (Nat.sub (edgeF B J t) (lowF J t)) 1) 2)
theorem lowF_eq (J t : ℕ) : lowF J t = low J t := rfl
theorem highF_eq (B J t : ℕ) : highF B J t = high B J t := by
  unfold highF high; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mn_eq]
theorem edgeF_eq (B J t : ℕ) : edgeF B J t = edge B J t := by
  unfold edgeF edge; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
theorem widthF_eq (B J t : ℕ) : widthF B J t = width B J t := by
  unfold widthF width; simp only [Nat.add_eq, Nat.sub_eq, highF_eq, lowF_eq]
theorem peakF_eq (B J t : ℕ) : peakF B J t = peak B J t := by
  unfold peakF peak; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq, widthF_eq, edgeF_eq, lowF_eq]
def pvF (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (stat (lowF J t)) (stat (Nat.add (edgeF B J t) 1)))
    (Nat.add (stat (Nat.add (lowF J t) (peakF B J t))) (stat (Nat.sub (Nat.add (edgeF B J t) 1) (peakF B J t))))
theorem pvF_eq (B J t : ℕ) (stat : ℕ → ℕ) : pvF B J t stat = pivotVolume6 B J t stat := by
  unfold pvF pivotVolume6; simp only [Nat.add_eq, Nat.sub_eq, lowF_eq, edgeF_eq, peakF_eq]
def cvF (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  Nat.sub (stat (lowF J t)) (stat (Nat.add (lowF J t) (widthF B J t)))
theorem cvF_eq (B J t : ℕ) (stat : ℕ → ℕ) : cvF B J t stat = columnVolume6 B J t stat := by
  unfold cvF columnVolume6; simp only [Nat.add_eq, Nat.sub_eq, lowF_eq, widthF_eq]
def tcF (omitted : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun lo _ => lo)
    (fun _ ih lo hi =>
      cond (Nat.blt (Nat.add lo 1) hi)
        (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
          (ih (Nat.div (Nat.add lo hi) 2) hi) (ih lo (Nat.div (Nat.add lo hi) 2)))
        lo) fuel
theorem tcF_succ (omitted n lo hi : ℕ) : tcF omitted (n+1) lo hi =
    cond (Nat.blt (Nat.add lo 1) hi)
      (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
        (tcF omitted n (Nat.div (Nat.add lo hi) 2) hi) (tcF omitted n lo (Nat.div (Nat.add lo hi) 2)))
      lo := rfl
theorem tcF_eq (omitted fuel lo hi : ℕ) : tcF omitted fuel lo hi = triangularCut omitted fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    rw [tcF_succ]
    simp only [triangularCut, cond_ble, cond_blt, Nat.add_eq, Nat.mul_eq, nat_div_eq]
    by_cases h : lo + 1 < hi
    · simp only [h, ite_true]
      by_cases h2 : (lo+hi)/2 * ((lo+hi)/2+1) ≤ 2*omitted
      · simp only [h2, ite_true]; exact ih _ _
      · simp only [h2, ite_false]; exact ih _ _
    · simp [h]
def thrF (B J t : ℕ) : ℕ :=
  cond (Nat.ble (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) (Nat.mul (widthF B J t) (Nat.sub (Nat.add B 1) (highF B J t))))
    (Nat.sub B (Nat.div (Nat.sub (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) 1) (widthF B J t)))
    (mn B (Nat.add (lowF J t)
      (tcF (Nat.sub (Nat.div (cvF B J t (rcF (Nat.add B 1))) 6) (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6)) 16 0
        (Nat.add (widthF B J t) 1))))
theorem rcF_fun : rcF = rampCount6 := funext fun N => funext fun a => rcF_eq N a
theorem rwF_fun : rwF = rampWeight6 := funext fun N => funext fun a => rwF_eq N a
theorem reF_fun (N k : ℕ) : reF N k = rampExcess6 N k := funext fun a => reF_eq N k a
theorem thrF_eq (B J t : ℕ) : thrF B J t = threshold B J t := by
  unfold thrF threshold
  simp only [cond_ble, Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq, pvF_eq, cvF_eq, rcF_fun, widthF_eq, highF_eq,
    lowF_eq, tcF_eq, pivotRank6, columnVolume6, Nat.mul_eq]
  rfl
def offF (B J t : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.mul (pvF B J t (rcF (Nat.add B 1))) (thrF B J t))
      (cvF B J t (reF (Nat.add B 1) (thrF B J t))))
    (pvF B J t (rwF (Nat.add B 1)))) 6
theorem offF_eq (B J t : ℕ) : offF B J t = offsetEstimate B J t := by
  unfold offF offsetEstimate
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, thrF_eq, pvF_eq, cvF_eq, rcF_fun, rwF_fun, reF_fun,
    pivotRank6, pivotWeight6, excess6]
def lp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n
theorem lp_eq (g : ℕ → ℕ) (f : ℕ → ℕ) (h : ∀ k, g k = f k) (n : ℕ) : lp g n = evaluate f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add _ _ = evaluate f n + f n
    rw [← h n]; exact congrArg (· + g n) ih
def momF (B J : ℕ) : ℕ := lp (fun i => offF B J (Nat.add J i)) (Nat.add B J)
theorem momF_eq (B J : ℕ) : momF B J = momentEstimate B J := by
  unfold momF momentEstimate blockEstimate
  exact lp_eq _ _ (fun i => offF_eq B J (J + i)) _
theorem moment_of_fast (B J total : ℕ) (h : Nat.beq (momF B J) total = true) : momentEstimate B J = total := by
  rw [← momF_eq]; exact Nat.eq_of_beq_eq_true h
end MiscMom
end
