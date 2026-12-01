import ProximityPrize.SubmissionLower.R6966ProofSpreadInterval
import ProximityPrize.SubmissionLower.Z6969Pack0642
set_option Elab.async false
set_option autoImplicit false

/-! Kernel-fast evaluator for `Research6966.SpreadInterval.costSum`.  Only explicit `Nat.*`
constants, `cond` and `Nat.rec`; proved equal to the original definition. -/

namespace ZSpreadFast
open Research6966
open Research6969.PhysicalWindow.Fast (mn mn_eq lp)

def mx (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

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

theorem cond_beq {α : Type} (a b : ℕ) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · subst h; simp
  · have : Nat.beq a b = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h
    simp [this, h]

theorem cond_blt {α : Type} (a b : ℕ) (x y : α) : cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · simp [Nat.blt_eq.mpr h, h]
  · have : Nat.blt a b = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    simp [this, h]

theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

def affF (b s n : ℕ) : ℕ := Nat.sub (Nat.mul n b) (Nat.mul s (Nat.div (Nat.mul n (Nat.sub n 1)) 2))

def segF (b s c t n : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul s (Nat.sub n 1)) b)
    (cond (Nat.ble (Nat.mul t (Nat.sub n 1)) c)
      (cond (Nat.ble b c)
        (cond (Nat.ble (Nat.add b (Nat.mul t (Nat.sub n 1))) (Nat.add c (Nat.mul s (Nat.sub n 1))))
          (affF b s n) 0) 0) 0) 0

theorem segF_eq (b s c t n : ℕ) : segF b s c t n = SpreadLines.segment b s c t n := by
  unfold segF SpreadLines.segment affF SpreadLines.affine
  simp only [cond_ble, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h1 : s*(n-1) ≤ b <;> by_cases h2 : t*(n-1) ≤ c <;> by_cases h3 : b ≤ c <;>
    by_cases h4 : b+t*(n-1) ≤ c+s*(n-1) <;> simp [h1, h2, h3, h4]

def splitF (b s c t n pivot : ℕ) : ℕ :=
  Nat.add (segF c t b s (mn n pivot))
    (segF (Nat.sub b (Nat.mul s (mn n pivot))) s (Nat.sub c (Nat.mul t (mn n pivot))) t (Nat.sub n (mn n pivot)))

theorem splitF_eq (b s c t n pivot : ℕ) : splitF b s c t n pivot = SpreadLines.splitLower b s c t n pivot := by
  unfold splitF SpreadLines.splitLower
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mn_eq, segF_eq]

def minSumF (b s c t n : ℕ) : ℕ :=
  cond (Nat.beq s t) (segF (mn b c) s (mx b c) t n)
    (cond (Nat.blt t s)
      (splitF b s c t n (Nat.div (Nat.sub (Nat.add (Nat.sub b c) (Nat.sub s t)) 1) (Nat.sub s t)))
      (splitF c t b s n (Nat.div (Nat.sub (Nat.add (Nat.sub c b) (Nat.sub t s)) 1) (Nat.sub t s))))

theorem minSumF_eq (b s c t n : ℕ) : minSumF b s c t n = SpreadLines.minSum b s c t n := by
  unfold minSumF SpreadLines.minSum
  simp only [cond_beq, cond_blt, Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq, mx_eq, segF_eq, splitF_eq]

def countF (a B J k : ℕ) : ℕ := mn k (mn (Nat.add J 1) (Nat.add (Nat.div B a) 1))
def fullF (a B J m : ℕ) : ℕ := mn m (Nat.div (Nat.sub B J) (Nat.sub a 1))
def pivotF (a B J m : ℕ) : ℕ :=
  cond (Nat.ble J B) (mn m (Nat.add (Nat.div (Nat.sub B J) (Nat.sub a 1)) 1)) 0
def lossF (a : ℕ) : ℕ := Nat.div (Nat.mul (Nat.sub a 1) (Nat.sub a 2)) 2

theorem countF_eq (a B J k : ℕ) : countF a B J k = SpreadGain.count a B J k := by
  unfold countF SpreadGain.count; simp only [Nat.add_eq, nat_div_eq, mn_eq]
theorem fullF_eq (a B J m : ℕ) : fullF a B J m = SpreadGain.full a B J m := by
  unfold fullF SpreadGain.full; simp only [Nat.sub_eq, nat_div_eq, mn_eq]
theorem pivotF_eq (a B J m : ℕ) : pivotF a B J m = SpreadGain.pivot a B J m := by
  unfold pivotF SpreadGain.pivot; simp only [cond_ble, Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq]
theorem lossF_eq (a : ℕ) : lossF a = SpreadGain.loss a := by
  unfold lossF SpreadGain.loss; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]

def lowerF (B J a n k : ℕ) : ℕ :=
  cond (Nat.beq a 1) (minSumF (Nat.add B 1) 1 (Nat.mul n k) n (countF a B J k))
    (Nat.sub
      (Nat.add (minSumF (Nat.add (Nat.add B (Nat.mul (Nat.sub a 1) J)) 1) (Nat.sub (Nat.mul 2 a) 1) (Nat.mul n k) n
          (pivotF a B J (countF a B J k)))
        (Nat.sub (minSumF (Nat.add (Nat.mul a (Nat.sub B (Nat.mul a (pivotF a B J (countF a B J k))))) 1) (Nat.mul a a)
            (Nat.mul n (Nat.sub k (pivotF a B J (countF a B J k)))) n
            (Nat.sub (countF a B J k) (pivotF a B J (countF a B J k))))
          (Nat.mul (Nat.sub (countF a B J k) (pivotF a B J (countF a B J k))) (lossF a))))
      (Nat.mul (Nat.sub (pivotF a B J (countF a B J k)) (fullF a B J (countF a B J k))) (lossF a)))

theorem lowerF_eq (B J a n k : ℕ) : lowerF B J a n k = SpreadGain.lower B J a n k := by
  unfold lowerF SpreadGain.lower
  simp only [cond_beq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, minSumF_eq, countF_eq, pivotF_eq, fullF_eq, lossF_eq]

def sizeF (B J : ℕ) : ℕ :=
  Nat.sub (Nat.mul (Nat.add (mn B J) 1) (Nat.add B 1)) (Nat.div (Nat.mul (mn B J) (Nat.add (mn B J) 1)) 2)

theorem sizeF_eq (B J : ℕ) : sizeF B J = SpreadWindow.size B J := by
  unfold sizeF SpreadWindow.size
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq]

def boundaryF (B J step W : ℕ) : ℕ :=
  Nat.add (sizeF (mn B (Nat.div W step)) J)
    (cond (Nat.blt (mn B (Nat.div W step)) B)
      (Nat.sub (Nat.add (mn J (Nat.add (mn B (Nat.div W step)) 1)) 1)
        (Nat.sub (Nat.mul (Nat.add (mn B (Nat.div W step)) 1) step) W)) 0)

theorem boundaryF_eq (B J step W : ℕ) : boundaryF B J step W = SpreadWindow.boundary B J step W := by
  unfold boundaryF SpreadWindow.boundary
  simp only [cond_blt, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq, sizeF_eq]

def lexF (B J e k : ℕ) : ℕ :=
  Nat.sub (sizeF B J) (minSumF (Nat.add B 1) 1 (Nat.mul k e) e (mn k (mn (Nat.add J 1) (Nat.add B 1))))

theorem lexF_eq (B J e k : ℕ) : lexF B J e k = SpreadWindow.lex B J e k := by
  unfold lexF SpreadWindow.lex
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mn_eq, minSumF_eq, sizeF_eq]

def upF (N h k : ℕ) : ℕ := Nat.sub (Nat.sub N (Nat.mul (Nat.mul 2 h) (Nat.sub k 1))) 1

def costF (m B J A e a n lo hi k : ℕ) : ℕ :=
  mn (lexF (mn B (Nat.div (Nat.add (upF (Nat.mul m A) hi k) J) (Nat.sub 131071 hi))) J e k)
    (Nat.sub (boundaryF B J (Nat.sub 131071 hi) (upF (Nat.mul m A) hi k))
      (lowerF (mn B (Nat.div (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) k)) (Nat.sub 131071 lo))) J a n k))

theorem costF_eq (s : K1_14.Shape) (A e a n lo hi k : ℕ) :
    costF s.m s.B s.J A e a n lo hi k = SpreadInterval.cost s A e a n lo hi k := by
  unfold costF SpreadInterval.cost SpreadInterval.upperBox SpreadInterval.lowerBox SpreadInterval.upperCut upF
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq, lexF_eq, boundaryF_eq, lowerF_eq,
    SpreadInterval.D]

def costSumF (m B J A e a n lo hi : ℕ) : ℕ :=
  lp (fun r => costF m B J A e a n lo hi (Nat.add r 1)) (Nat.add (Nat.add J (Nat.div B e)) 1)

theorem costSumF_eq (s : K1_14.Shape) (A e a n lo hi : ℕ) :
    costSumF s.m s.B s.J A e a n lo hi = SpreadInterval.costSum s A e a n lo hi := by
  unfold costSumF SpreadInterval.costSum SpreadInterval.maxOrder
  have := Research6969.PhysicalWindow.Fast.rec_eq (fun r => costF s.m s.B s.J A e a n lo hi (Nat.add r 1))
    (fun r => SpreadInterval.cost s A e a n lo hi (r+1)) (fun k => costF_eq s A e a n lo hi (k+1))
    (s.J + s.B / e + 1)
  exact this

theorem costSum_le_of_fast {s : K1_14.Shape} {A e a n lo hi N : ℕ}
    (h : Nat.ble (costSumF s.m s.B s.J A e a n lo hi) N = true) :
    SpreadInterval.costSum s A e a n lo hi ≤ N := by
  rw [← costSumF_eq]; exact Nat.ble_eq.mp h

end ZSpreadFast
