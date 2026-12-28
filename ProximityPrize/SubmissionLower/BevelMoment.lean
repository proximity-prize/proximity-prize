-- Pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
import ProximityPrize.SubmissionLower.BevelPower
import ProximityPrize.SubmissionLower.BevelLine
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelMoment
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item (c d h e n g : ℕ) := c+d*n+h*g+e*(n-g+1).choose 2

theorem pole_twice (n : ℕ) : 2*(((n+1).choose 2:ℕ):ℤ) = (n:ℤ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
    push_cast;ring

def budgetPoly (a c d h e g x M : ℤ) :=
  6*c + 3*d*(2*a+1-M) + 6*h*g + e*(3*x^2+6*x+2-3*(x+1)*M+M^2)

theorem item_row {g : ℕ} (ha : g+n ≤ a) (c d h e : ℕ) :
    6*((∑ i ∈ range n,item c d h e (a-i) g : ℕ):ℤ) =
      (n:ℤ)*budgetPoly a c d h e g ((a:ℤ)-g) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
    have he := pole_twice (a-n-g)
    rw [Nat.cast_sub (by omega : g≤a-n),Nat.cast_sub (by omega : n≤a)] at he
    rw [item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : n≤a)]
    rw [Nat.cast_succ]
    unfold budgetPoly
    linear_combination (3*(e:ℤ))*he

def stepPoly (d h e x M : ℤ) := 6*d-12*h+e*(18*x+18-10*M)

theorem shift_poly (a c d h e g x M i : ℤ) :
    budgetPoly a c d h e (g-2*i) (x+2*i) (M-2*i) =
    budgetPoly a c d h e g x M + stepPoly d h e x M*i + 28*e*i^2 := by
  unfold budgetPoly stepPoly
  ring

def quinticSum (r M A B C n : ℤ) :=
  quadraticSum ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
    2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
      5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)

theorem quintic_sum (r M A B C : ℤ) (n : ℕ) :
    60*(∑ i ∈ range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
      quinticSum r M A B C n := by
  induction n with
  | zero => simp [quinticSum,quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quinticSum quadraticSum
    ring

end Aster71.Bevel
end
end
end BevelMoment

section BevelTotals
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

def edgeMoment (a w Y₀ c d h e r : ℕ) :=
  let M : ℤ := (Y₀:ℤ)-r
  let G : ℤ := (w:ℤ)-r
  let x₀ : ℤ := (a:ℤ)-G
  quinticSum r M (budgetPoly a c d h e G x₀ M)
    (stepPoly d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))

def edgeItem (a w Y₀ c d h e j : ℕ) :=
  weightRow j * ∑ i ∈ range (Y₀-j), item c d h e (a-i) (w-j)

theorem moment_sum (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (hr : r ≤ 1) (c d h e : ℕ) :
    360*((∑ k ∈ range ((Y₀+1-r)/2), edgeItem a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
      edgeMoment a w Y₀ c d h e r := by
  unfold edgeMoment
  dsimp only
  rw [←quintic_sum,Nat.cast_sum,show (360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have he : 2*j+r<Y₀ := by omega
  have hn : w-(2*j+r)+(Y₀-(2*j+r)) ≤ a := by omega
  rw [edgeItem,Nat.cast_mul,mul_left_comm,item_row hn,weightRow,
    show (2*j+r)/2=j by omega,show (2*j+r+1)/2=j+r by omega,
    Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega : 2*j+r ≤ w)]
  push_cast
  rw [show (Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
      show (w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
      show (a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
      shift_poly]
  ring

def sumByParity (a w Y₀ c d h e : ℕ) :=
  (edgeMoment a w Y₀ c d h e 0 + edgeMoment a w Y₀ c d h e 1).toNat / 360

theorem sumByParity_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    sumByParity a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [sumByParity,←moment_sum ha hw (by decide : 0≤1),←moment_sum ha hw (by decide : 1≤1),
    Nat.sub_zero,Nat.add_sub_cancel]
  change _ = ∑ j ∈ range Y₀,edgeItem a w Y₀ c d h e j
  rw [twos (edgeItem a w Y₀ c d h e) Y₀]
  simp only [add_zero]
  omega

/-- The weight of a row contributes only its first three binomial moments. -/
def μOne (r M n : ℤ) := quinticSum r M 3 0 0 n
def μTwo (r M n : ℤ) := quinticSum r M (3*(M-1)) (-6) 0 n
def μThree (r M n : ℤ) := quinticSum r M ((M-1)*(M-2)) (6-4*M) 4 n

theorem splitTier (r M n A B C : ℤ) :
    quinticSum r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
    A*μOne r M n + B*μTwo r M n + C*μThree r M n := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  ring

def leadTier (a w Y₀ c d h e : ℤ) :=
  2*(c+d*a+h*(w+1-Y₀)) + e*(a+Y₀-w)*(a+Y₀-w-1)
def midTier (a w Y₀ d h e : ℤ) := 2*h+4*e-d-3*e*(a+Y₀-w)

theorem tier_formula (r Y₀ n a w c d h e : ℤ) :
    quinticSum r (Y₀-r) (budgetPoly a c d h e (w-r) (a-(w-r)) (Y₀-r))
      (stepPoly d h e (a-(w-r)) (Y₀-r)) (28*e) n =
      leadTier a w Y₀ c d h e * μOne r (Y₀-r) n +
      midTier a w Y₀ d h e * μTwo r (Y₀-r) n + (7*e)*μThree r (Y₀-r) n := by
  rw [←splitTier]
  unfold budgetPoly stepPoly leadTier midTier
  congr 1 <;> ring

theorem evenTiers (n : ℤ) :
    μOne 0 (2*n) n + μOne 1 (2*n-1) n = 60*n*(n+1)^2*(n+2) ∧
    μTwo 0 (2*n) n + μTwo 1 (2*n-1) n = 12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
    μThree 0 (2*n) n + μThree 1 (2*n-1) n = 2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

theorem oddTiers (n : ℤ) :
    μOne 0 (2*n+1) (n+1) + μOne 1 (2*n) n = 30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
    μTwo 0 (2*n+1) (n+1) + μTwo 1 (2*n) n = 12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
    μThree 0 (2*n+1) (n+1) + μThree 1 (2*n) n = 2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

def binomialTotals (y : ℕ) : ℕ × ℕ × ℕ :=
  let n := y/2
  if y%2=0 then
    (60*n*(n+1)^2*(n+2),12*n*(n+1)*(n+2)*(4*n^2+3*n-2),
     2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3))
  else
    (30*(n+1)*(n+2)*(2*n^2+6*n+3),12*n*(n+1)*(n+2)*(4*n^2+13*n+8),
     2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9))

theorem binomialTotals_eq (y : ℕ) :
    μOne 0 y ((↑((y+1)/2:ℕ))) + μOne 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).1 ∧
    μTwo 0 y ((↑((y+1)/2:ℕ))) + μTwo 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.1 ∧
    μThree 0 y ((↑((y+1)/2:ℕ))) + μThree 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.2 := by
  unfold binomialTotals
  generalize hn : y/2=n
  by_cases he : y%2=0
  · rw [if_pos he,show (y+1)/2=n by omega,show (y:ℤ)=2*(n:ℤ) by omega]
    obtain ⟨h₁,h₂,h₃⟩ := evenTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_sub (show 1≤n+1 by omega),
        Nat.cast_sub (show 2≤4*(n+1)^2+3*(n+1) by omega),
        Nat.cast_sub (show 3≤8*(n+1)^2+8*(n+1) by omega)]
      push_cast
      simp
  · rw [if_neg he,show (y+1)/2=n+1 by omega,show (y:ℤ)=2*(n:ℤ)+1 by omega,
      Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    obtain ⟨h₁,h₂,h₃⟩ := oddTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_sub (show 9≤8*(n+1)^2+16*(n+1) by omega)]
      push_cast
      simp

def fastRows (a w y c d h e : ℕ) :=
  if y=0 then 0 else
  let x := a+y-w
  let (u,v,t) := binomialTotals y
  ((2*(c+d*a+h*(w+1))+e*x*x)*u + (2*h+4*e)*v + 7*e*t -
    ((2*h*y+e*x)*u + (d+3*e*x)*v))/360

theorem tier_sum (a w y c d h e : ℕ) :
    edgeMoment a w y c d h e 0 + edgeMoment a w y c d h e 1 =
    leadTier a w y c d h e * ↑(binomialTotals y).1 +
    midTier a w y d h e * ↑(binomialTotals y).2.1 + (7*(e:ℤ))*↑(binomialTotals y).2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := binomialTotals_eq y
  unfold edgeMoment
  dsimp only
  rw [tier_formula,tier_formula,←h₁,←h₂,←h₃]
  rw [Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
  ring

theorem packed_eq {a w : ℕ} (ha : w≤a) (y c d h e : ℕ) :
    fastRows a w y c d h e = sumByParity a w y c d h e := by
  unfold fastRows sumByParity
  rw [tier_sum]
  split
  · subst y
    norm_num [binomialTotals]
  · dsimp only
    have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
    rw [sub]
    congr 2
    unfold leadTier midTier
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
    push_cast
    ring

theorem fastRows_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    fastRows a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [packed_eq (by omega : w≤a),sumByParity_eq ha hw]


-- Specialized zero-pow direct-Nat row moments avoiding unused terms and HAdd/HMul dispatch.
private theorem nat_div_eq_bm (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq_bm (a b : ℕ) : Nat.mod a b = a % b := rfl

def fastRowsC (y : ℕ) : ℕ :=
  cond (Nat.beq y 0) 0
    (let n := Nat.div y 2
     let n1 := Nat.add n 1
     let n2 := Nat.add n 2
     cond (Nat.beq (Nat.mod y 2) 0)
       (Nat.div (Nat.mul (Nat.mul (Nat.mul n n1) n1) n2) 3)
       (Nat.div (Nat.mul (Nat.mul n1 n2) (Nat.add (Nat.add (Nat.mul (Nat.mul 2 n) n) (Nat.mul 6 n)) 3)) 6))

def fastRowsDeg (a y : ℕ) : ℕ :=
  cond (Nat.beq y 0) 0
    (let n := Nat.div y 2
     let n1 := Nat.add n 1
     let n2 := Nat.add n 2
     let nn := Nat.mul n n
     cond (Nat.beq (Nat.mod y 2) 0)
       (let u := Nat.mul (Nat.mul (Nat.mul 60 n) (Nat.mul n1 n1)) n2
        let v := Nat.mul (Nat.mul (Nat.mul (Nat.mul 12 n) n1) n2) (Nat.sub (Nat.add (Nat.mul 4 nn) (Nat.mul 3 n)) 2)
        Nat.div (Nat.sub (Nat.mul (Nat.mul 2 a) u) v) 360)
       (let u := Nat.mul (Nat.mul (Nat.mul 30 n1) n2) (Nat.add (Nat.add (Nat.mul 2 nn) (Nat.mul 6 n)) 3)
        let v := Nat.mul (Nat.mul (Nat.mul (Nat.mul 12 n) n1) n2) (Nat.add (Nat.add (Nat.mul 4 nn) (Nat.mul 13 n)) 8)
        Nat.div (Nat.sub (Nat.mul (Nat.mul 2 a) u) v) 360))

def fastRowsDep (w y : ℕ) : ℕ :=
  cond (Nat.beq y 0) 0
    (let n := Nat.div y 2
     let n1 := Nat.add n 1
     let n2 := Nat.add n 2
     let nn := Nat.mul n n
     cond (Nat.beq (Nat.mod y 2) 0)
       (let u := Nat.mul (Nat.mul (Nat.mul 60 n) (Nat.mul n1 n1)) n2
        let v := Nat.mul (Nat.mul (Nat.mul (Nat.mul 12 n) n1) n2) (Nat.sub (Nat.add (Nat.mul 4 nn) (Nat.mul 3 n)) 2)
        Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 2 (Nat.add w 1)) u) (Nat.mul 2 v)) (Nat.mul (Nat.mul 2 y) u)) 360)
       (let u := Nat.mul (Nat.mul (Nat.mul 30 n1) n2) (Nat.add (Nat.add (Nat.mul 2 nn) (Nat.mul 6 n)) 3)
        let v := Nat.mul (Nat.mul (Nat.mul (Nat.mul 12 n) n1) n2) (Nat.add (Nat.add (Nat.mul 4 nn) (Nat.mul 13 n)) 8)
        Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 2 (Nat.add w 1)) u) (Nat.mul 2 v)) (Nat.mul (Nat.mul 2 y) u)) 360))

def fastRowsPol (a w y : ℕ) : ℕ :=
  cond (Nat.beq y 0) 0
    (let x := Nat.sub (Nat.add a y) w
     let n := Nat.div y 2
     let n1 := Nat.add n 1
     let n2 := Nat.add n 2
     let nn := Nat.mul n n
     let n1sq := Nat.mul n1 n1
     cond (Nat.beq (Nat.mod y 2) 0)
       (let u := Nat.mul (Nat.mul (Nat.mul 60 n) n1sq) n2
        let v := Nat.mul (Nat.mul (Nat.mul (Nat.mul 12 n) n1) n2) (Nat.sub (Nat.add (Nat.mul 4 nn) (Nat.mul 3 n)) 2)
        let t := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 n) (Nat.sub n 1)) n1) n2)
          (Nat.sub (Nat.add (Nat.mul 8 nn) (Nat.mul 8 n)) 3)
        Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul x x) u) (Nat.mul 4 v)) (Nat.mul 7 t))
          (Nat.add (Nat.mul x u) (Nat.mul (Nat.mul 3 x) v))) 360)
       (let u := Nat.mul (Nat.mul (Nat.mul 30 n1) n2) (Nat.add (Nat.add (Nat.mul 2 nn) (Nat.mul 6 n)) 3)
        let v := Nat.mul (Nat.mul (Nat.mul (Nat.mul 12 n) n1) n2) (Nat.add (Nat.add (Nat.mul 4 nn) (Nat.mul 13 n)) 8)
        let t := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 n) n1sq) n2)
          (Nat.sub (Nat.add (Nat.mul 8 nn) (Nat.mul 16 n)) 9)
        Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul x x) u) (Nat.mul 4 v)) (Nat.mul 7 t))
          (Nat.add (Nat.mul x u) (Nat.mul (Nat.mul 3 x) v))) 360))

private theorem cond_beq_eq {α : Type} (x y : ℕ) (t f : α) :
    cond (Nat.beq x y) t f = if x = y then t else f := by
  by_cases h : x = y
  · rw [if_pos h, Nat.beq_eq.mpr h, cond_true]
  · rw [if_neg h]
    have hf : Nat.beq x y = false := by
      cases hb : Nat.beq x y
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
    rw [hf, cond_false]

theorem fastRowsC_eq (a w y : ℕ) : fastRowsC y = fastRows a w y 1 0 0 0 := by
  unfold fastRowsC fastRows binomialTotals
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_bm, nat_mod_eq_bm]
  rw [cond_beq_eq]
  split_ifs with hy he
  · rfl
  · rw [cond_beq_eq, if_pos he]
    dsimp only
    simp only [zero_mul, add_zero, mul_zero, Nat.sub_zero, sq]
    rw [show 2 * 1 * (60 * (y / 2) * ((y / 2 + 1) * (y / 2 + 1)) * (y / 2 + 2)) =
        120 * ((y / 2) * (y / 2 + 1) * (y / 2 + 1) * (y / 2 + 2)) by ring,
        show (360 : ℕ) = 120 * 3 by rfl]
    exact (Nat.mul_div_mul_left _ _ (by decide : 0 < 120)).symm
  · rw [cond_beq_eq, if_neg he]
    dsimp only
    simp only [zero_mul, add_zero, mul_zero, Nat.sub_zero, sq]
    rw [show 2 * 1 * (30 * (y / 2 + 1) * (y / 2 + 2) * (2 * ((y / 2) * (y / 2)) + 6 * (y / 2) + 3)) =
        60 * ((y / 2 + 1) * (y / 2 + 2) * (2 * (y / 2) * (y / 2) + 6 * (y / 2) + 3)) by ring,
        show (360 : ℕ) = 60 * 6 by rfl]
    exact (Nat.mul_div_mul_left _ _ (by decide : 0 < 60)).symm

theorem fastRowsDeg_eq (a w y : ℕ) : fastRowsDeg a y = fastRows a w y 0 1 0 0 := by
  unfold fastRowsDeg fastRows binomialTotals
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_bm, nat_mod_eq_bm]
  rw [cond_beq_eq]
  split_ifs with hy he
  · rfl
  · rw [cond_beq_eq, if_pos he]; dsimp only
    simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, sq, mul_assoc]
  · rw [cond_beq_eq, if_neg he]; dsimp only
    simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, sq, mul_assoc]

theorem fastRowsDep_eq (a w y : ℕ) : fastRowsDep w y = fastRows a w y 0 0 1 0 := by
  unfold fastRowsDep fastRows binomialTotals
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_bm, nat_mod_eq_bm]
  rw [cond_beq_eq]
  split_ifs with hy he
  · rfl
  · rw [cond_beq_eq, if_pos he]; dsimp only
    simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, sq, mul_assoc]
  · rw [cond_beq_eq, if_neg he]; dsimp only
    simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, sq, mul_assoc]

theorem fastRowsPol_eq (a w y : ℕ) : fastRowsPol a w y = fastRows a w y 0 0 0 1 := by
  unfold fastRowsPol fastRows binomialTotals
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_bm, nat_mod_eq_bm]
  rw [cond_beq_eq]
  split_ifs with hy he
  · rfl
  · rw [cond_beq_eq, if_pos he]; dsimp only
    simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, sq, mul_assoc]
  · rw [cond_beq_eq, if_neg he]; dsimp only
    simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, sq, mul_assoc]

end Aster71.Bevel
end
end
end BevelTotals
