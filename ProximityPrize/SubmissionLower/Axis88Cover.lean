import ProximityPrize.SubmissionLower.Axis88Base
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Axis88
open Oct86

open Research6969.PhysicalWindow
open Research6969.PhysicalWindow.Fast
open Research6966.HelperWindowIntervals

def diffF (n:ℕ) : ℕ := Nat.div (Nat.mul n (Nat.add n 1)) 2
def areaF (u x y:ℕ) : ℕ :=
  Nat.sub (Nat.add (diffF (Nat.add u 1)) (diffF (Nat.sub (Nat.sub (Nat.sub u y) x) 1)))
     (Nat.add (diffF (Nat.sub u x)) (diffF (Nat.sub u y)))
def shortF (u x y d k : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul k d) u && Nat.ble (Nat.mul k d) (Nat.add x y))
    (let s:=Nat.sub (Nat.add x y) (Nat.mul k d)
     let a:=Nat.sub x (Nat.sub x (Nat.div s 2))
     areaF (Nat.sub u (Nat.mul k d)) a (Nat.sub s a)) 0

def evalF (r:Request) (x y lo hi:ℕ) : Bool :=
  let u := r.shape.U
  let s := areaF u x y
  Nat.blt
    (Nat.add (Nat.add (Nat.mul s r.bank.nodeRows) (Nat.mul (Nat.mul hi (Nat.add (Nat.add x y) 2)) r.bank.poleMoment))
       (boundG (shortF u x y r.seed) r.shape.m r.shape.B r.shape.J r.reserve lo hi r.jet r.slope r.weight
         (limF r.shape.J u r.seed)))
    (Nat.mul s (volF (Nat.sub (Nat.mul r.shape.m 179497) (Nat.mul (Nat.mul 2 hi) r.reserve))
         r.shape.B r.shape.J (Nat.sub 131071 lo)))

def test (r:Request) (x y last:ℕ) : ℕ → List ℕ → Bool
  | lo, [] => Nat.beq lo (Nat.add last 1)
  | lo, hi::ends => Nat.ble lo hi && Nat.ble hi last && evalF r x y lo hi &&
      test r x y last (Nat.add hi 1) ends

lemma short_eq (u x y d k:ℕ) : shortF u x y d k = short88 u x y d k := by
  by_cases h : k*d ≤ u <;> by_cases h' : k*d ≤ x+y <;>
    have e : x-(x-(x+y-k*d)/2)=min x ((x+y-k*d)/2):=by omega
  all_goals simp [shortF,short88,e,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,nat_div_eq,h,h'] <;> rfl

theorem eval_ok (r:Request) (x y lo hi:ℕ) (h:evalF r x y lo hi = true) : Check r x y lo hi := by
  unfold evalF at h
  dsimp only at h
  rw [Nat.blt_eq, Nat.add_eq, Nat.mul_eq, limF_eq r.shape,
    boundG_eq r.shape _ _ (fun j => short_eq _ _ _ _ (j+1)), volF_eq] at h
  exact h

theorem cover {r:Request} {x y last first:ℕ} {ends:List ℕ}
    (h:test r x y last first ends = true) : Cover (Check r x y) last first ends := by
  induction ends generalizing first with
  | nil => simpa [test,Nat.beq_eq,Cover] using h
  | cons hi ends ih =>
    simp only [test,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,eval_ok r x y first hi h.1.2,ih h.2⟩
end Axis88
