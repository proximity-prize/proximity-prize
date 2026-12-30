import ProximityPrize.SubmissionLower.P16HingeStack
set_option Elab.async false
set_option linter.all false

section
section
set_option autoImplicit false

section BevelMoment
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Bevel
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
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Bevel
end
end
end BevelTotals
end

section
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


theorem chunk_zero {f : ℕ → ℕ} (n l : ℕ) (he : ∀ k, l ≤ k → f k = 0) :
    (∑ k ∈ range n,f k) = ∑ k ∈ range (min n l), f k := by
  symm
  apply sum_subset (range_mono (min_le_left ..))
  intro i hi h
  rw [mem_range] at hi h
  exact he i (by omega)

theorem pen_poly {k₀ : ℕ} (h : v*k₀ ≤ t/4) :
    (pen (t-4*(v*k₀)):ℤ) = ((t/4:ℕ)+1 : ℤ)*↑(t-2*(t/4)) +
      (-↑v*(↑(t-2*(t/4))+2*((t/4:ℕ)+1 : ℤ)))*(k₀:ℤ) + (2*(v:ℤ)^2)*(k₀:ℤ)^2 := by
  unfold pen
  rw [show (t-4*(v*k₀))/4=t/4-v*k₀ by omega]
  have hq : 2*(v*k₀) ≤ t-2*(t/4) := by omega
  rw [show t-4*(v*k₀)-2*(t/4-v*k₀)=t-2*(t/4)-2*(v*k₀) by omega,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_sub hq]
  simp only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem weight_poly (r k₀ : ℕ) :
    (weightRow (4*k₀+r):ℤ) =
      ↑(r/2+1)*↑((r+1)/2+1) + (2*(↑(r/2+1)+↑((r+1)/2+1)))*(k₀:ℤ) + 4*(k₀:ℤ)^2 := by
  unfold weightRow
  rw [show (4*k₀+r)/2=2*k₀+r/2 by omega,show (4*k₀+r+1)/2=2*k₀+(r+1)/2 by omega]
  push_cast
  ring

def polyRow (n v x r : ℕ) :=
  let t := x-v*r
  let q : ℤ := ↑(t/4)
  let a : ℤ := ↑(r/2+1)
  let b : ℤ := ↑((r+1)/2+1)
  let d : ℤ := ↑(t-2*(t/4))
  quadraticSum (a*b) (2*(a+b)) 4 ((q+1)*d) (-↑v*(d+2*(q+1))) (2*(v:ℤ)^2)
    (↑(min ((n+3-r)/4) (t/4/v+1)))

theorem chunk_exact (hv : 0<v) (n x r : ℕ) :
    60*(chunk (fun j => weightRow j*pen (x-v*j)) n r:ℤ) = polyRow n v x r := by
  let t := x-v*r
  have step (i : ℕ) : x-v*(4*i+r)=t-4*(v*i) := by
    unfold t
    rw [Nat.sub_sub,show v*r+4*(v*i)=v*(4*i+r) by ring]
  unfold chunk
  rw [chunk_zero _ (t/4/v+1)]
  · unfold polyRow
    dsimp only
    rw [←quadratic_sum,Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have ht : i*v ≤ t/4 := (Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (lt_min_iff.mp hi).2)
    rw [mul_comm] at ht
    rw [Nat.cast_mul,weight_poly,step,pen_poly ht]
  · intro i hi
    have ht : t/4 < i*v := (Nat.div_lt_iff_lt_mul hv).mp (by omega)
    rw [mul_comm] at ht
    dsimp only
    rw [step,show t-4*(v*i)=0 by omega]
    simp [pen]

/-- In this row only the linear coefficient of the second quadratic is negative.
Separate its contribution so all operations inside a ticket reduce on natural numbers. -/
def rowNumerator (a b c d e f n : ℕ) : ℕ :=
  let s := n*(n-1)
  let p := s*(2*n-1)
  let g := 15*s*s
  60*n*a*d + 30*s*b*d + 10*p*(a*f+c*d) + g*b*f + 2*p*(3*s-1)*c*f
    - e*(30*s*a + 10*p*b + g*c)

theorem rowNumerator_eq (a b c d e f n : ℕ) :
    rowNumerator a b c d e f n =
    (quadraticSum a b c d (-(e:ℤ)) f n).toNat := by
  have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
  unfold rowNumerator
  dsimp only
  rw [sub]
  congr 1
  unfold quadraticSum
  match n with
  | 0 => simp
  | 1 => push_cast; ring
  | n+2 =>
    have hp : 1≤3*((n+2)*(n+2-1)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (show 1≤2*(n+2) by omega),
      Nat.cast_sub (show 1≤n+2 by omega)]
    push_cast
    ring

def ticketRow (n v x r : ℕ) :=
  let t := x-v*r
  let q := t/4
  let a := r/2+1
  let b := (r+1)/2+1
  let d := t-2*q
  rowNumerator (a*b) (2*(a+b)) 4 ((q+1)*d) (v*(d+2*(q+1))) (2*v^2)
    (min ((n+3-r)/4) (q/v+1))

theorem ticketRow_eq (n v x r : ℕ) : ticketRow n v x r = (polyRow n v x r).toNat := by
  unfold ticketRow polyRow
  dsimp only
  rw [rowNumerator_eq]
  push_cast
  rw [neg_mul]

def fastSpan (n v x : ℕ) :=
  ((ticketRow n v x 0 + ticketRow n v x 2) + (ticketRow n v x 1 + ticketRow n v x 3)) / 60

theorem fastSpan_eq (hv : 0<v) (n x : ℕ) : fastSpan n v x = spanCharge n v x := by
  unfold fastSpan spanCharge
  simp only [ticketRow_eq,←chunk_exact hv]
  rw [fours]
  omega

private def leastN (a b : ℕ) := match Nat.ble a b with
  | true => a
  | false => b

private theorem leastN_eq (x y : ℕ) : leastN x y = min x y := by
  by_cases h : x≤y
  · rw [leastN,Nat.ble_eq.mpr h,min_eq_left h]
  · have hh : Nat.ble x y=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [leastN,hh,min_eq_right (by omega)]


private def numN (a b c d e f n : ℕ) :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  let t1 := Nat.mul (Nat.mul (Nat.mul 60 n) a) d
  let t2 := Nat.mul (Nat.mul (Nat.mul 30 s) b) d
  let t3 := Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))
  let t4 := Nat.mul (Nat.mul g b) f
  let t5 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c)
  Nat.sub (Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5) (Nat.mul e neg)

private theorem numN_eq (a b c d e f n : ℕ) :
    numN a b c d e f n = rowNumerator a b c d e f n := rfl
private def ticketN (n v x r : ℕ) :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let a := Nat.add (Nat.div r 2) 1
  let b := Nat.add (Nat.div (Nat.add r 1) 2) 1
  let d := Nat.sub t (Nat.mul 2 q)
  numN (Nat.mul a b) (Nat.mul 2 (Nat.add a b)) 4 (Nat.mul (Nat.add q 1) d)
    (Nat.mul v (Nat.add d (Nat.mul 2 (Nat.add q 1)))) (Nat.mul 2 (Nat.mul v v))
    (leastN (Nat.div (Nat.sub (Nat.add n 3) r) 4) (Nat.add (Nat.div q v) 1))
private theorem ticketN_eq (n v x r : ℕ) : ticketN n v x r = ticketRow n v x r := by
  simp only [ticketN,leastN_eq,numN_eq,ticketRow,sq]
  <;> rfl
private def spanN (n v x : ℕ) :=
  Nat.div (Nat.add (Nat.add (ticketN n v x 0) (ticketN n v x 2))
    (Nat.add (ticketN n v x 1) (ticketN n v x 3))) 60
private theorem spanN_eq (n v x : ℕ) : spanN n v x = fastSpan n v x := by
  simp only [spanN,ticketN_eq,fastSpan]
  <;> rfl

def fastLine (a w y m : ℕ) :=
  Nat.sub (spanN y 2 (Nat.sub (Nat.add (Nat.add m w) y) (Nat.add a 1)))
    (spanN y 1 (Nat.sub (Nat.add m w) (Nat.add a 1)))

theorem fastLine_eq (a w y m : ℕ) : fastLine a w y m = baseLine a w y m := by
  change spanN y 2 (m+w+y-(a+1)) - spanN y 1 (m+w-(a+1)) = _
  rw [spanN_eq,spanN_eq,fastSpan_eq (by decide : 0<2),fastSpan_eq (by decide : 0<1),←line_eq,
    Nat.add_sub_cancel]

end Pine71.Bevel
end
end
end
end

section
section UnitDoubleTangent
set_option autoImplicit false

section DoubleTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ cell k 1 0 0 0 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [Hinge.inside,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _


theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [Hinge.inside] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨Hinge.inside.mpr ⟨hy.1,hy.2.1,by omega,by omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) : stock k a w z q₀ 0 h ≤ stock k b w z q₀ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (by omega) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ h ∧ (a < b → P=0) := by
  induction b generalizing l a with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    rw [Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (a w z q₀ : ℕ) :
    stack k l a w z q₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _


end Pine71.DoubleCut
end
end
end DoubleTangent

section DoubleDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg (D : Polynomial k) (l a w z q₀ b : ℕ) :=
  (shelf k l a w z q₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ b : ℕ) :=
  (stack k l a w z q₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ b : ℕ) :=
  (shelf k l a w z q₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ b : ℕ) :
    poleImg D l a w z q₀ b=topImg D l a w z q₀ b ⊔ endImg D l a w z q₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ b) (endImg D l a w z q₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ b)) :
    Module.Finite k (endImg D l a w z q₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ (b+1))=finrank k (poleImg D l a w z q₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ : ℕ) : poleImg D l a w z q₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ (b+1)) (endImg D l a w z q₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ (b+1))=
      finrank k (topImg D l a w z q₀ (b+1))+finrank k (poleImg D l a w z q₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ (b+1)) (endImg D l a w z q₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ (b+1)) + ·) (end_rank hn l a w z q₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (a w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ b)+D.natDegree*deficit l a w z q₀ b =
      D.natDegree*((l+1)*count a w z q₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ b)+finrank k (remainderCell k l a w z q₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (a w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb,ih (by omega)]
    ring


end Pine71.DoubleCut
end
end
end DoubleDepth

section DoubleExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p : ℕ) := ∑ x ∈ Hinge.pool a w z p,x.degree
def depth (a w z p : ℕ) := ∑ x ∈ Hinge.pool a w z p,(x 1+x 2+x 3)
def poles (a w z p : ℕ) := ∑ x ∈ Hinge.pool a w z p,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p : ℕ) :
    raise0 v x ∈ Hinge.pool (a+v) w z p ↔ x ∈ Hinge.pool a w z p := by
  rw [Hinge.inside,Hinge.inside,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p) ↔ _
  omega

theorem deficit_sum (hj : j<l) (a w z p : ℕ) :
    deficit l a w z p (j+1) = ∑ x ∈ Hinge.pool a w z p,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ Hinge.pool (a-(j+1)) w z p
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (Hinge.pool a w z p).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (Hinge.inside.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p (j+1))+poles a w z p+(l+1)*depth a w z p =
    (l+1)*degree a w z p := by
  have hh : (∑ j ∈ range b,deficit l a w z p (j+1)) =
      ∑ x ∈ Hinge.pool a w z p,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=Hinge.pool a w z p)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) a w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (Hinge.inside.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (w z p : ℕ) :
    finrank k (poleImg D l a w z p b)+D.natDegree*((l+1)*degree a w z p)=
    D.natDegree*((l+1)*(b*count a w z p+depth a w z p)+poles a w z p) := by
  rw [←total_loss ha hb,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb]
  ring

end Pine71.DoubleCut
end
end
end DoubleExact
end UnitDoubleTangent

section UnitDoubleBand
set_option autoImplicit false

section DoubleBand
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem core_count (a w z : ℕ) : count a w z (w/2)=Clipped.mass a w z := by
  rw [count,Hinge.pool_full,Clipped.mass]

theorem core_degree (a w z : ℕ) : degree a w z (w/2)=Clipped.degC a w z := by
  rw [degree,Hinge.pool_full,Clipped.degC]

theorem core_depth (a w z : ℕ) : depth a w z (w/2)=Clipped.derC a w z := by
  rw [depth,Hinge.pool_full,Clipped.derC]

theorem core_poles (h : Clipped.Fits a w z) : poles a w z (w/2)=Clipped.poleC a w z := by
  let D₀ := (Polynomial.X : Polynomial ℚ)
  have hd : D₀.natDegree=1 := Polynomial.natDegree_X
  have hd' : 0<D₀.natDegree := hd.symm ▸ Nat.zero_lt_one
  have h₀ := exact_rank hd' (show a≤a from le_rfl) le_rfl w z (w/2)
  have h₁ := Clipped.rankC hd' h (show a≤a from le_rfl) le_rfl
  have he : cell ℚ a w z (w/2)=box ℚ a w z := by
    rw [cell,Hinge.pool_full];rfl
  have hr : poleImg D₀ a a w z (w/2) a=Clipped.shortPole D₀ a a w z a := by
    rw [poleImg,shelf,he];rfl
  rw [hr,core_degree,core_depth,core_count,hd] at h₀
  rw [hd] at h₁
  omega

def agg (a w z p : ℕ) (f : Shape → ℕ) := ∑ x ∈ Hinge.pool a w z p,f x

theorem restore (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (ha : w≤a)
    (f : Shape → ℕ) :
    agg a w z (w/2) f = agg a w z p f +
      ∑ i ∈ range (w/2-p), Hinge.band a (p+1+i) (w-2*(p+1+i)) f := by
  have h : ∀ n≤w/2-p, agg a w z (p+n) f = agg a w z p f +
      ∑ i ∈ range n, Hinge.band a (p+1+i) (w-2*(p+1+i)) f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hu := Hinge.pool_step (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
        (by omega : w=_) ha (by omega) (by constructor <;> omega) f
      rw [show p+1+n-1=p+n by omega] at hu
      rw [sum_range_succ,←Nat.add_assoc (agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
      exact hu
  specialize h (w/2-p) le_rfl
  rwa [Nat.add_sub_of_le (by omega : p≤w/2)] at h

def vertex (v : ℤ → ℤ) (r : ℤ) := v r - v (r-1)

theorem along_row (v : ℤ → ℤ) (f : ℕ → ℤ) (h₀ : v (-1)=0) (h₁ : v (-2)=0)
    (h : ∀ b≤n, f b=vertex v b - vertex v ((b:ℤ)-1)) :
    ∑ b ∈ range (n+1), f b = vertex v n := by
  induction n with
  | zero =>
    rw [sum_range_one,h 0 le_rfl]
    simp [vertex,h₀,h₁]
  | succ n ih =>
    rw [sum_range_succ,ih (fun b hb => h b (by omega)),h _ le_rfl,Nat.cast_succ,
      add_sub_cancel_right]
    ring

theorem strips (v : ℤ → ℤ) (h₀ : v (-1)=0) (n : ℕ) :
    ∑ d ∈ range (n+1), vertex v (n-d:ℕ) = v n := by
  induction n with
  | zero => simp [vertex,h₀]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    rw [vertex,Nat.cast_succ,add_sub_cancel_right]
    ring

theorem cross_section (v : ℤ → ℤ) (f : Shape → ℕ) (a p r : ℕ) (M : ℤ)
    (h₀ : v (-1)=0) (h₁ : v (-2)=0)
    (h : ∀ d b, d+b≤r →
      M*((∑ i ∈ range (a-b-p+1), f (vec i b (p-d) d)):ℕ) =
        vertex v b - vertex v ((b:ℤ)-1)) :
    M*(Hinge.band a p r f:ℤ) = v r := by
  rw [Hinge.band,Nat.cast_sum,mul_sum,←strips v h₀ r]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [Nat.cast_sum,mul_sum]
  exact along_row _ _ h₀ h₁ fun b hb => h d b (by omega)

def removed (w p : ℕ) (g : ℤ → ℤ) (M : ℤ) := (Hinge.atEnd w p g / M).toNat

theorem layer_count (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (ha : w≤a)
    (f : Shape → ℕ) (g : ℤ → ℤ) (M : ℤ) (hM : 0<M)
    (h : ∀ P R : ℕ, w=2*P+R → p<P → M*(Hinge.band a P R f:ℤ)=g R-g ((R:ℤ)-2)) :
    agg a w z p f = agg a w z (w/2) f - removed w p g M := by
  rw [restore hp hk hw ha]
  have H : ∀ n≤w/2-p, M*(∑ i ∈ range n,(Hinge.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize H (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
  rw [removed,Hinge.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
    Nat.add_sub_cancel]

end Pine71.DoubleCut
end
end
end DoubleBand

section DoubleSums
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem sum_first (n : ℕ) :
    2*((∑ i ∈ range (n+1),i : ℕ):ℤ)=(n:ℤ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih]
    push_cast;ring

theorem sum_second (n : ℕ) :
    6*((∑ i ∈ range (n+1),(i+1).choose 2 : ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih,←sum_choose2 (n+1),show (6:ℤ)=3*2 by rfl,
      mul_assoc (3:ℤ) 2,sum_first]
    push_cast;ring

def faceCount (_x : Shape) : ℕ := 1
def faceDegree (x : Shape) := x.degree
def faceDepth (x : Shape) := x 1+x 2+x 3
def facePoles (x : Shape) := (x 0+1).choose 2

theorem innerCount (b d p n : ℕ) (hd : d≤p) :
    ((∑ i ∈ range (n+1),faceCount (vec i b (p-d) d) : ℕ):ℤ) = (n:ℤ)+1 := by
  simp [faceCount]

theorem innerDegree (b d p n : ℕ) (hd : d≤p) :
    2*((∑ i ∈ range (n+1),faceDegree (vec i b (p-d) d) : ℕ):ℤ) =
      ((n:ℤ)+1)*(n+2*(b+p)) := by
  have he (i : ℕ) : faceDegree (vec i b (p-d) d)=i+(b+p) := by
    rw [faceDegree,deg_eq]
    change i+b+(p-d)+d=i+(b+p)
    omega
  simp only [he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rw [Nat.cast_add,mul_add,sum_first]
  push_cast;ring

theorem innerDepth (b d p n : ℕ) (hd : d≤p) :
    ((∑ i ∈ range (n+1),faceDepth (vec i b (p-d) d) : ℕ):ℤ) = ((n:ℤ)+1)*(b+p) := by
  have he (i : ℕ) : faceDepth (vec i b (p-d) d) = b+p := by
    change b+(p-d)+d=b+p
    omega
  simp only [he,sum_const,card_range,smul_eq_mul]
  push_cast;rfl

theorem innerPoles (b d p n : ℕ) (hd : d≤p) :
    6*((∑ i ∈ range (n+1),facePoles (vec i b (p-d) d) : ℕ):ℤ) = (n:ℤ)*(n+1)*(n+2) :=
  sum_second n

end Pine71.DoubleCut
end
end
end DoubleSums
end UnitDoubleBand

section UnitDoubleMomentCount
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneCount (a p r : ℤ) :=
  let q := a-p
  16*(r + 1)*(r + 2)*(3*q - r + 3)

def arcCount (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(4*q*r + 6*q + r^2 + 2*r)

theorem zoneCount_eq (ha : 2*p+r≤a) (hr : r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) = zoneCount a p r := by
  refine cross_section (zoneCount a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneCount] <;> ring
  · simp [zoneCount] <;> ring
  intro d b hd
  rw [innerCount _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneCount
  ring

theorem arcCount_eq (ha : 2*p+r≤a) (hr : r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) =
      arcCount a (2*p+r:ℕ) r - arcCount a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneCount_eq ha hr]
  push_cast
  unfold zoneCount arcCount
  ring

def fastCount (a w z p : ℕ) :=
  Clipped.massC a w z - removed w p (arcCount a w) 96

theorem fastCount_eq (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    count a w z p=fastCount a w z p := by
  have he (p : ℕ) : count a w z p = agg a w z p faceCount := by
    simp [agg,faceCount,count]
  rw [he,layer_count hp hk hw hf.tall faceCount (arcCount a w) 96 (by decide) ?_,
    ←he,(core_count a w z),hf.massC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcCount_eq (by omega) (by omega)

end Pine71.DoubleCut
end
end
end UnitDoubleMomentCount

section UnitDoubleMomentDegree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneDegree (a p r : ℤ) :=
  let q := a-p
  80*(r + 1)*(r + 2)*(12*p*q - 4*p*r + 12*p + 6*q^2 + 6*q - r^2 + r)

def arcDegree (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(20*q^2*r + 30*q^2 + 40*q*r*w - 40*q*r + 60*q*w - 60*q - 4*r^3 + 10*r^2*w - 31*r^2 + 20*r*w - 42*r)

theorem zoneDegree_eq (ha : 2*p+r≤a) (hr : r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) = zoneDegree a p r := by
  refine cross_section (zoneDegree a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDegree] <;> ring
  · simp [zoneDegree] <;> ring
  intro d b hd
  rw [show (1920:ℤ)=960*2 by rfl,mul_assoc,innerDegree _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneDegree
  ring

theorem arcDegree_eq (ha : 2*p+r≤a) (hr : r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) =
      arcDegree a (2*p+r:ℕ) r - arcDegree a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneDegree_eq ha hr]
  push_cast
  unfold zoneDegree arcDegree
  ring

def fastDegree (a w z p : ℕ) :=
  Clipped.fullC a w z - removed w p (arcDegree a w) 1920

theorem fastDegree_eq (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    degree a w z p=fastDegree a w z p := by
  have he (p : ℕ) : degree a w z p = agg a w z p faceDegree := by
    rfl
  rw [he,layer_count hp hk hw hf.tall faceDegree (arcDegree a w) 1920 (by decide) ?_,
    ←he,(core_degree a w z),hf.fullC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcDegree_eq (by omega) (by omega)

end Pine71.DoubleCut
end
end
end UnitDoubleMomentDegree

section UnitDoubleMomentDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneDepth (a p r : ℤ) :=
  let q := a-p
  80*(r + 1)*(r + 2)*(6*p*q - 2*p*r + 6*p + 2*q*r - r^2 + r)

def arcDepth (a w r : ℤ) :=
  let q := 2*a-w+2
  (-(r + 2)*(r + 4)*(5*q*r^2 - 20*q*r*w + 10*q*r - 30*q*w + 4*r^3 - 5*r^2*w + 21*r^2 - 10*r*w + 22*r))

theorem zoneDepth_eq (ha : 2*p+r≤a) (hr : r≤p) :
    960*(Hinge.band a p r faceDepth:ℤ) = zoneDepth a p r := by
  refine cross_section (zoneDepth a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDepth] <;> ring
  · simp [zoneDepth] <;> ring
  intro d b hd
  rw [innerDepth _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneDepth
  ring

theorem arcDepth_eq (ha : 2*p+r≤a) (hr : r≤p) :
    960*(Hinge.band a p r faceDepth:ℤ) =
      arcDepth a (2*p+r:ℕ) r - arcDepth a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneDepth_eq ha hr]
  push_cast
  unfold zoneDepth arcDepth
  ring

def fastDepth (a w z p : ℕ) :=
  Clipped.partC a w z - removed w p (arcDepth a w) 960

theorem fastDepth_eq (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    depth a w z p=fastDepth a w z p := by
  have he (p : ℕ) : depth a w z p = agg a w z p faceDepth := by
    rfl
  rw [he,layer_count hp hk hw hf.tall faceDepth (arcDepth a w) 960 (by decide) ?_,
    ←he,(core_depth a w z),hf.partC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcDepth_eq (by omega) (by omega)

end Pine71.DoubleCut
end
end
end UnitDoubleMomentDepth

section UnitDoubleMomentPoles
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zonePoles (a p r : ℤ) :=
  let q := a-p
  96*(r + 1)*(r + 2)*(10*q^3 - 10*q^2*r + 30*q^2 + 5*q*r^2 - 15*q*r + 20*q - r^3 + 3*r^2 - 2*r)

def arcPoles (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(20*q^3*r + 30*q^3 + 15*q^2*r^2 + 30*q^2*r + 12*q*r^3 + 63*q*r^2 - 14*q*r - 120*q + 2*r^4 + 12*r^3 - 8*r^2 - 48*r)

theorem zonePoles_eq (ha : 2*p+r≤a) (hr : r≤p) :
    11520*(Hinge.band a p r facePoles:ℤ) = zonePoles a p r := by
  refine cross_section (zonePoles a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zonePoles] <;> ring
  · simp [zonePoles] <;> ring
  intro d b hd
  rw [show (11520:ℤ)=1920*6 by rfl,mul_assoc,innerPoles _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zonePoles
  ring

theorem arcPoles_eq (ha : 2*p+r≤a) (hr : r≤p) :
    11520*(Hinge.band a p r facePoles:ℤ) =
      arcPoles a (2*p+r:ℕ) r - arcPoles a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zonePoles_eq ha hr]
  push_cast
  unfold zonePoles arcPoles
  ring

def fastPoles (a w z p : ℕ) :=
  Clipped.extraC a w z - removed w p (arcPoles a w) 11520

theorem fastPoles_eq (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    poles a w z p=fastPoles a w z p := by
  have he (p : ℕ) : poles a w z p = agg a w z p facePoles := by
    rfl
  rw [he,layer_count hp hk hw hf.tall facePoles (arcPoles a w) 11520 (by decide) ?_,
    ←he,(core_poles hf),hf.extraC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcPoles_eq (by omega) (by omega)

end Pine71.DoubleCut
end
end
end UnitDoubleMomentPoles

section UnitDoubleStore
set_option autoImplicit false

section DoubleStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ cell k a w z q₀) : LC F ∈ shelf k 0 a w z q₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀) : P*LV ∈ shelf k (l+1) a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ ≤ shelf k (l+1) a w z q₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀) :
    A.swap l P ∈ shelf k l a w z q₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ d n : ℕ) :
    n*count a w z q₀ ≤ Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ : ℕ) :
    n*count a w z q₀ = Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Hinge.inside.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ cell k c u 2 r₀) (hc : c≤a) (hu : u≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-2) (q₀-r₀)) : LC H*P ∈ shelf k l a w z q₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ r₀ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ r₀ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ r₀ d n ≤ Banner.palette l (stock k a w z q₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ r₀ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ r₀ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) a) ≤
      finrank k (poleImg D l a w z q₀ a)+finrank k (store pin msg μ H D π l a w z q₀ r₀ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Pine71.DoubleCut
end
end
end DoubleStore

section DoubleCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ r₀ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
    h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*poles (a-b) (w-u) (z-2) (q₀-r₀)

def debitC (l a w z q₀ r₀ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*poles a w z q₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ =
      Hinge.space (a-b) w z q₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀+L*count (a-b) w z q₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ r₀ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ r₀ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ r₀ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-2) (q₀-r₀) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl (w-u) (z-2) (q₀-r₀)
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀) (count (a-b) (w-u) (z-2) (q₀-r₀))
    (degree a w z q₀) (degree (a-b) (w-u) (z-2) (q₀-r₀)) (depth a w z q₀) (depth (a-b) (w-u) (z-2) (q₀-r₀))
    (poles a w z q₀) (poles (a-b) (w-u) (z-2) (q₀-r₀)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Pine71.DoubleCut
end
end
end DoubleCash
end UnitDoubleStore

section UnitDoubleSieve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ cell k a w z q₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ := by
  rw [caps,Clipped.clipped_box,topPair,weightedTotalDegree,Finset.sup_le_iff]
  tauto

def multipleC (H : Form k) (a w z q₀ r₀ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ r₀ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ r₀ d n : ℕ) :
    finrank k (multipleC H a w z q₀ r₀ d n) ≤
      Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = 2) (hp : topPair H = r₀) (hF : F ∈ stock k a w z q₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ r₀ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,ht,pair_mul h₁ h₂,hp] at hb
  rw [altitude_mul h₁ h₂] at hh
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = 2) (hp₀ : topPair H = r₀) (hv : V≤Banner.palette l (stock k a w z q₀ d n))
    (hh : ∀ P ∈ layer V H l a w d n r,LC H ∣ P) :
    finrank k (layer V H l a w d n r) ≤ (l+1)*Hinge.space (a-H.totalDegree)
      (w-Raw.index H) (z-2) (q₀-r₀) d (n-Raw.altitude d H) := by
  have he : layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ r₀ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = 2) (hp₀ : topPair H = r₀) (hv : V≤Banner.palette l (stock k a w z q₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H)
      (z-2) (q₀-r₀) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hv hs)))



end Pine71.DoubleCut
end
end
end UnitDoubleSieve

section UnitDoubleStrip
set_option autoImplicit false

section DoubleStrip
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rate (r₀ : ℕ) (i : Coord) := if r₀=2 then 2*tag i else Banner.scale i
def mark (r₀ : ℕ) (x : Shape) := Finsupp.weight (rate r₀) x
def spanIndex (r₀ : ℕ) (F : MvPolynomial Coord E) := weightedTotalDegree (rate r₀) F

theorem mark_eq (r₀ : ℕ) (x : Shape) :
    mark r₀ x = 2*x 2+(if r₀=2 then 2 else 3)*x 3 := by
  by_cases he : r₀=2
  · rw [mark,Finsupp.weight_eq_sum]
    simp [Fin.sum_univ_succ,smul_eq_mul,rate,he,tag];ring
  · have hr : rate r₀=Banner.scale := by funext i;simp [rate,he]
    simpa only [mark,hr,he,ite_false,Banner.tail] using Banner.tail_eq x

def stripC (a w z q₀ r₀ r : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark r₀ x<r)

def tailBoxC (E : Type) [Field E] (a w z q₀ r₀ r : ℕ) :=
  restrictSupport E (↑(stripC a w z q₀ r₀ r) : Set Shape)

theorem strip_memC : x∈stripC a w z q₀ r₀ r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ x 2+x 3≤q₀ ∧ mark r₀ x<r := by
  rw [stripC,mem_filter,Hinge.inside,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z q₀ r₀ r ↔ ∀ x∈F.support,x∈stripC a w z q₀ r₀ r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z q₀ r₀ : ℕ) : Monotone (tailBoxC E a w z q₀ r₀) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,hj,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z q₀ r₀ r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ spanIndex r₀ F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight (rate r₀) y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_,?_⟩
    · exact Finset.sup_le fun x hx => (Clipped.tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.2.1
    rw [spanIndex,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2.2
  rintro ⟨ha,hw,hz,hq,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (Clipped.tag_eq x).symm.le.trans ((highest Clipped.tag F _ hx).trans hz),
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hq),
    (highest (rate r₀) F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z q₀ r₀ r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z q₀ r₀ r : ℕ) :
    finrank E (tailBoxC E a w z q₀ r₀ r)=(stripC a w z q₀ r₀ r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Pine71.DoubleCut
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z q₀ r₀ r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ r : ℕ) :=
  (tailBoxC E a w z q₀ r₀ r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z q₀ r₀ r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) :
    H*F ∈ tailBoxC E a w z q₀ r₀ r ↔ F ∈ residualTailC H a w z q₀ r₀ r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,spanIndex,topPair,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,spanIndex,topPair,Clipped.endWeight] at ht hu hq ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : tailBoxC E a w z q₀ r₀ r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z q₀ r₀ r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z q₀ r₀ r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz hq hv).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : finrank E (tailViewC φ a w z q₀ r₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)).card =
      (stripC a w z q₀ r₀ r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz hq hv,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Pine71.DoubleCut
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q₀ r₀ q t : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark r₀ x+q=t)

theorem row_splitC (a w z q₀ r₀ q t : ℕ) :
    (stripC a w z q₀ r₀ (t+1-q)).card=(stripC a w z q₀ r₀ (t-q)).card+(rowC a w z q₀ r₀ q t).card := by
  have he : stripC a w z q₀ r₀ (t+1-q)=stripC a w z q₀ r₀ (t-q) ∪ rowC a w z q₀ r₀ q t := by
    ext x
    by_cases hx : x ∈ Hinge.pool a w z q₀ <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ : ℕ) :
    Monotone (tailViewC φ a w z q₀ r₀) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z q₀ r₀ hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ : ℕ) :
    tailViewC φ a w z q₀ r₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z q₀ r₀ b u q t : ℕ) := (rowC a w z q₀ r₀ 0 t).card-(rowC (a-b) (w-u) (z-2) (q₀-r₀) r₀ q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (t : ℕ) :
    finrank E (tailViewC φ a w z q₀ r₀ (t+1)) = finrank E (tailViewC φ a w z q₀ r₀ t)+
      incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (spanIndex r₀ H) t).card≤(rowC a w z q₀ r₀ 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z q₀ r₀ (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz hq hv t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz hq hv (t+1)
  have he := row_splitC a w z q₀ r₀ 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ t : ℕ) :=
  Banner.palette l (tailViewC φ a w z q₀ r₀ t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ : ℕ) :
    Monotone (roofC φ l a w z q₀ r₀) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z q₀ r₀ ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ : ℕ) : roofC φ l a w z q₀ r₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z q₀ r₀ t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (l t : ℕ) :
    finrank E (roofC φ l a w z q₀ r₀ (t+1)) = finrank E (roofC φ l a w z q₀ r₀ t)+
      (l+1)*incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz hq hv t).1,mul_add]

end Pine71.DoubleCut
end
end
end DoubleStrip

section DoubleInterpolation
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


theorem base_top (H : Form k) : Clipped.endWeight (toE H) = Clipped.endWeight H := by
  unfold Clipped.endWeight weightedTotalDegree
  rw [base_support]

theorem base_pair (H : Form k) : topPair (toE H) = topPair H := by
  unfold topPair weightedTotalDegree
  rw [base_support]

theorem span_width (ht : Clipped.endWeight H=2) (hu : Raw.index H=6) (hq : topPair H=r₀) :
    spanIndex r₀ (toE H) = 2*r₀ := by
  have h₁ : Clipped.endWeight (toE H)=2 := (base_top H).trans ht
  have h₂ : topPair (toE H)=r₀ := (base_pair H).trans hq
  have h₃ : idx (toE H)=6 := (base_index H).trans hu
  have hm : ∀ x ∈ (toE H).support, x 2+x 3≤r₀ := by
    intro x hx
    rw [←tag_eq]
    exact (highest tag _ _ hx).trans h₂.le
  have hu' : ∀ x ∈ (toE H).support, 2*x 2+3*x 3 ≤ 6 := by
    intro x hx
    have he : ord x≤6 := (highest Fin.val _ _ hx).trans h₃.le
    rw [ord_eq] at he
    omega
  have he : 2≤r₀ := by
    rw [←h₁]
    exact Finset.sup_le fun x hx => by rw [Clipped.tag_eq];have := hm x hx;omega
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    change mark r₀ x ≤ _
    rw [mark_eq];have := hm x hx;have := hu' x hx;split <;> omega
  have hz : topPair (toE H) ≤ spanIndex r₀ (toE H)/2 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hx' : mark r₀ x ≤ spanIndex r₀ (toE H) := highest _ _ _ hx
    rw [mark_eq] at hx'
    split at hx' <;> omega
  omega

theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ shelf k l a w z q₀) :
    Banner.project k φ P ∈ roofC φ l a w z q₀ r₀ (w+1) := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz,hq⟩ := Hinge.inside.mp (member.mp (hf i) _ hx)
  refine strip_memC.mpr ⟨ha,hw,hz,hq,?_⟩
  rw [mark_eq];rw [ord_eq] at hw;split <;> omega

structure Funded (b u L h l a w z q₀ r₀ m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z q₀ r₀ m e δ
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ r₀ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ from ⟨le_rfl,le_rfl,hZ.le,hQ.le⟩)
  have h₁ := archive_surplusC hh hD hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap ((base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ hQ store_le
    (roof_startC φ l a w z q₀ r₀) (roof_monoC φ l a w z q₀ r₀)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


end Pine71.DoubleCut
end
end
end DoubleInterpolation
end UnitDoubleStrip

section UnitDoubleRowThree
set_option autoImplicit false

section DoubleRowThree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open Biv
def markAt (r c d : ℕ) := 2*c+(if r=2 then 2 else 3)*d
def plate (w z p r t : ℕ) := (sheets w).filter fun x =>
  x.2.2.1≤z ∧ x.2.1+x.2.2.1≤p ∧ markAt r x.2.1 x.2.2.1=t

theorem plate_mem : (b,c,d,s) ∈ plate w z p r t ↔
    b+2*c+3*d+s=w ∧ d≤z ∧ c+d≤p ∧ markAt r c d=t := by
  rw [plate,mem_filter,sheet_mem]

def weight (a w z p r t : ℕ) := ∑ x ∈ plate w z p r t, (a+1-prefixDegree x)

theorem row_eq (a w z p r q t : ℕ) :
    (rowC a w z p r q t).card = if q≤t then weight a w z p r (t-q) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ mark r x+q=t then 1 else 0
    have he : (rowC a w z p r q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      have he : rowC a w z p r q t=(Contact.entries a w w).filter
          (fun x => x 3≤z ∧ x 2+x 3≤p ∧ mark r x+q=t) := by
        ext x
        simp only [rowC,mem_filter,Hinge.inside,entry,ord_eq]
        omega
      rw [he];simp [f]
    rw [he,weight,plate,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    have hw (i : ℕ) : mark r (vec i b c d)=markAt r c d := by rw [mark_eq];rfl
    simp only [f,hw]
    change (∑ _ ∈ range (a+1-(b+c+d)),if d≤z ∧ c+d≤p ∧ markAt r c d+q=t then 1 else 0) =
      if d≤z ∧ c+d≤p ∧ markAt r c d=t-q then a+1-(b+c+d) else 0
    simp [show (markAt r c d+q=t)=(markAt r c d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {k : ℕ} {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he

theorem ascending (m k : ℕ) :
    ∑ i ∈ range m,(k+1+2*i)=m*(k+m) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
    mul_comm 2 (∑ i ∈ range m,i),sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one];ring


def start (p t : ℕ) := max (t%2) (t-2*p)
def length (z p t : ℕ) := (min z (t/3)+2-start p t)/2
def last3 (p t i : ℕ) := start p t+2*i
def prev3 (p t i : ℕ) := (t-3*last3 p t i)/2
def plot3 (w p t : ℕ) (x : ℕ×ℕ) : Cell :=
  (x.2,prev3 p t x.1,last3 p t x.1,w-t-x.2)

theorem start_parity (p t : ℕ) : (start p t)%2=t%2 := by
  unfold start;omega

theorem three_data (hi : i<length z p t) :
    last3 p t i ≤ z ∧ prev3 p t i+last3 p t i≤p ∧ 2*prev3 p t i+3*last3 p t i=t := by
  unfold length at hi
  have hh : t≤start p t+2*p := by unfold start;omega
  have := start_parity p t
  unfold prev3 last3
  omega

theorem three_back (hd : d≤z) (hp : c+d≤p) (ht : 2*c+3*d=t) :
    (d-start p t)/2 < length z p t ∧ last3 p t ((d-start p t)/2)=d ∧
    prev3 p t ((d-start p t)/2)=c := by
  have hs : start p t≤d := by unfold start;omega
  have := start_parity p t
  unfold length prev3 last3
  omega

theorem three_sum (a w z p t : ℕ) :
    weight a w z p 3 t =
      ∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t), (a+1-(j+prev3 p t i+last3 p t i)) := by
  symm
  rw [←sum_product',weight]
  refine sum_bij' (fun x _ => plot3 w p t x) (fun y _ => ((y.2.2.1-start p t)/2,y.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hij
    simp only [mem_product,mem_range] at hij
    rw [plot3,plate_mem]
    have he := three_data hij.1
    exact ⟨by simp only;omega,he⟩
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    obtain ⟨he,hz,hp,ht⟩ := h
    change 2*c+3*d=t at ht
    exact mem_product.mpr ⟨mem_range.mpr (three_back hz hp ht).1,mem_range.mpr (by omega)⟩
  · rintro ⟨i,j⟩ _
    simp only [plot3,last3,Prod.mk.injEq,and_true];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    obtain ⟨he,hz,hp,ht⟩ := h
    change 2*c+3*d=t at ht
    obtain ⟨_,hh,hg⟩ := three_back hz hp ht
    simp only [plot3,hh,hg,Prod.mk.injEq,true_and];omega

def vol3 (a w z p t : ℕ) :=
  (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w)/2

theorem three_closed (ha : w≤a) (z p t : ℕ) :
    weight a w z p 3 t = vol3 a w z p t := by
  rw [three_sum]
  have hs : ∀ i<length z p t,
      2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*(2*a+1+start p t-w+1+2*i) := by
    intro i hi
    refine descending fun j hj => ?_
    have h := three_data hi
    have he : last3 p t i=start p t+2*i := rfl
    omega
  have he :
      2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,ascending,
      mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
  rw [vol3,←he,Nat.mul_div_cancel_left _ (by decide)]

end Pine71.DoubleCut
end
end
end DoubleRowThree

section DoubleRowTwo
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open Biv
def choices (w z t : ℕ) := min (w-t) (min z (t/2))+1
def plot2 (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t/2-x.1,x.1,w-t-x.1-x.2)

theorem two_sum (ht : t≤w) (he : t%2=0) (hp : t≤2*p) (a z : ℕ) :
    weight a w z p 2 t =
      ∑ i ∈ range (choices w z t),∑ j ∈ range (w-t-i+1), (a+1-(j+t/2)) := by
  symm
  rw [sum_sigma',weight]
  refine sum_bij' (fun x _ => plot2 w t x) (fun y _ => ⟨y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,choices] at hij
    rw [plot2,plate_mem]
    simp only [markAt,ite_true];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    simp only [markAt,ite_true] at h
    simp only [mem_sigma,mem_range,choices];omega
  · rintro ⟨i,j⟩ _
    rfl
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    simp only [markAt,ite_true] at h
    simp only [plot2,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,choices] at hij
    change a+1-(j+t/2)=a+1-(j+(t/2-i)+i)
    omega

def integrated (m t n : ℤ) :=
  n*(6*t*m+9*t+7+3*n*m-n^2-3*n*t-3*m^2)

def vol2 (a w z p t : ℕ) :=
  if t≤w ∧ t%2=0 ∧ t≤2*p then
    (integrated (w-t:ℕ) (a-t/2:ℕ) (choices w z t)/6).toNat
  else 0

theorem fiber2 (ha : w≤a) (ht : t≤w) (he : t%2=0) (hi : i≤w-t) :
    2*∑ j ∈ range (w-t-i+1),(a+1-(j+t/2)) =
      (w-t-i+1)*(2*(a-t/2)+2-(w-t-i)) := by
  refine descending fun j hj => ?_
  omega

theorem families (ha : w≤a) (ht : t≤w) (he : t%2=0) (hn : n≤w-t+1) :
    6*((∑ i ∈ range n,∑ j ∈ range (w-t-i+1),(a+1-(j+t/2)) : ℕ):ℤ) =
      integrated (w-t:ℕ) (a-t/2:ℕ) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hg : (2:ℤ)*((∑ j ∈ range (w-t-n+1),(a+1-(j+t/2)) : ℕ):ℤ) =
        ((w-t-n:ℕ)+1:ℤ)*(2*(a-t/2:ℕ)+2-(w-t-n:ℕ):ℤ) := by
      have h := congrArg (fun y : ℕ => (y:ℤ)) (fiber2 ha ht he (i:=n) (by omega))
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Nat.cast_sub (by omega : w-t-n≤2*(a-t/2)+2),
        Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
      exact h
    rw [Nat.cast_sub (show n≤w-t by omega)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 3*hg

theorem two_closed (ha : w≤a) (z p t : ℕ) :
    weight a w z p 2 t = vol2 a w z p t := by
  unfold vol2
  split
  · rename_i h
    obtain ⟨ht,he,hp⟩ := h
    rw [two_sum ht he hp,←families ha ht he (n:=choices w z t) (by unfold choices;omega)]
    omega
  · rename_i h
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨b,c,d,s⟩ := x
    rw [plate_mem] at hx
    simp only [markAt,ite_true] at hx
    omega

def volume (a w z p r q t : ℕ) :=
  if q≤t then if r=2 then vol2 a w z p (t-q) else vol3 a w z p (t-q) else 0

theorem volume_eq (ha : w≤a) (hr : r=2 ∨ r=3) (z p q t : ℕ) :
    (rowC a w z p r q t).card = volume a w z p r q t := by
  rw [row_eq,volume]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,two_closed ha]
  · rw [if_neg (by decide : ¬ (3:ℕ)=2),three_closed ha]

end Pine71.DoubleCut
end
end
end DoubleRowTwo
end UnitDoubleRowThree
end

section
set_option autoImplicit false

section UnitInsetFrame
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Pine71.Hinge.Inset
open Finset
variable {C R E f B J i j t b : Nat}

structure Phase (C R E f J : Nat) : Prop where
  bound : R ≤ C
  less : E ≤ C
  set : f ≤ C
  pos : 0 < f
  first : f + min E (f-1) ≤ J
  last : J ≤ f + min E f


theorem advance (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b j) (hp : ¬ Seat C R E f (J-1) i b j) :
    f+J ≤ j := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs hp
  apply Classical.byContradiction
  intro h
  apply hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.steps (h : Phase C R E f J) :
    0 < J ∧ f ≤ J ∧ J ≤ 2*f ∧ f+min E (f-1) ≤ J ∧ f = max ((J+1)/2) (J-E) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  omega

theorem Phase.lower (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b (f+J+t)) :
    t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t := by
  have hx := h.steps
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  unfold brim
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Phase.accept (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t ≤ i) (hu : b ≤ brim R f J t) :
    Seat C R E f J i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.previous (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t < i) (hu : b < brim R f J t) :
    Seat C R E f (J-1) i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem edge (h : Phase C R E f J) (hb : b ≤ R+2*f) :
    Seat C R E f J i b j ∧ ¬ Seat C R E f (J-1) i b j ↔
      ∃ t, j=f+J+t ∧ t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t ∧
        (b = brim R f J t ∨ i=f+t) := by
  constructor
  · rintro ⟨hs,hp⟩
    have he := advance h hb hs hp
    obtain ⟨t,rfl⟩ : ∃ t, j=f+J+t := ⟨j-(f+J),by omega⟩
    obtain ⟨ht,hz,hi,hu⟩ := h.lower hb hs
    refine ⟨t,rfl,ht,hz,hi,hu,?_⟩
    apply Classical.byContradiction
    intro hn
    exact hp (h.previous ht hz (by omega) (by omega))
  · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
    refine ⟨h.accept ht hz hi hu,?_⟩
    intro hp
    have hx := h.steps
    simp only [Seat] at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hp
    unfold brim at he
    omega

theorem Phase.width (h : Phase C R E f J) (ht : t ≤ R) :
    brim R f J t ≤ R+2*f ∧
    brim R f J t + 2*t + 2*J = min (R+f+t+2*J) (2*R+2*f+J) := by
  have hx := h.steps
  unfold brim
  omega


theorem Phase.count {d : ℕ} (hr : R≤2*E+9*d) (hC : 2 ≤ C) (h : Phase C R E f J) (ht : t ≤ R) (hz : J+t ≤ C+R) :
    2*(2*f+J+2*t) ≤ 3*(2*C+R+3*d) ∧
    brim R f J t + (C-f) + (f+t) ≤ 2*(2*C+R) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim
  omega



def low (R E t : ℕ) := min R (E+t)
def pad (R E t : ℕ) := R-(E+t)

theorem tally (h : Phase C R E f J) (ht : t≤R) {m : ℕ} (hm : 2*f+J+2*t≤m) :
    brim R f J t + (m-(f+J+t)+1)-(f+t) =
      gross (m+pad R E t) (low R E t) t J := by
  have hh := h.steps
  unfold brim gross pad low
  omega

variable {a d m : ℕ}
theorem cap_tally (hr : R≤2*E+9*d) (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R) (ha : 2*(2*C+R+3*d) ≤ a)
    (hm : 3*(2*C+R+3*d) ≤ 2*m) (hC : 2 ≤ C) :
    brim R f J t +
        ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1) - (f+t)) =
      payout a (m+pad R E t) (C+d) (low R E t) J t := by
  have hy := h.count hr hC ht hz
  have h₁ : 2*f+J+2*t ≤ m := by omega
  have h₂ : brim R f J t+(C-f)+d+(f+t) ≤ a := by omega
  rw [tally_two C d a f J m t _ h.set h₂ h₁,
    tally h ht h₁]
  rfl

section
variable {a m C R E d f B J i j t b : ℕ}


theorem in_wedge (hr : R≤2*E+9*d) (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (⟨t,b,i⟩ : Point) ∈ wedge a m C R d f J ↔
      t≤R ∧ J+t≤C+R ∧ b ≤ brim R f J t ∧ f+t ≤ i ∧
      (b = brim R f J t ∨ i=f+t) ∧ i ≤ a-b-(C-f)-d ∧ i+(f+J+t)≤m := by
  simp only [wedge,stair,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,rowTop]
  by_cases ht : t≤R
  · by_cases hz : J+t≤C+R
    · have hx := h.count hr hC ht hz
      generalize brim R f J t = B at *
      split <;> omega
    · simp [hz]
  · simp [ht]


theorem steps_wedge (hr₀ : R≤2*E+9*d) (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (stepsAt a m C R E d f J).card = (wedge a m C R d f J).card := by
  symm
  refine card_nbij' (toPoint f J) (fromPoint f J) ?_ ?_ ?_ ?_
  · rintro ⟨t,b,i⟩ hx
    obtain ⟨ht,hz,hb,hi,he,h₁,h₂⟩ := (in_wedge hr₀ h hC ha hm).mp hx
    have hb' := hb.trans (h.width ht).1
    exact in_steps.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,hi,hx,hj⟩ := in_steps.mp hx
    obtain ⟨t,rfl,ht,hz,hr,hu,he⟩ := (edge h hb).mp hx
    simp only [fromPoint,Nat.add_sub_cancel_left]
    have hpos := h.pos
    exact (in_wedge hr₀ h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
  · rintro ⟨t,b,i⟩ _
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,_,hx,_⟩ := in_steps.mp hx
    obtain ⟨t,rfl,_⟩ := (edge h hb).mp hx
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]


def saving (a m P C R E J : ℕ) :=
  ∑ t ∈ (range (R+1)).filter (fun t => J+t≤C+R), payout a (m+pad R E t) P (low R E t) J t

theorem slice_fee (hr₀ : R≤2*E+9*d) (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    slice a m C R E d f (J-1) =
      slice a m C R E d f J + saving a m (C+d) C R E J := by
  rw [slice_step,steps_wedge hr₀ h hC ha hm,wedge,card_sigma,saving]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hr,hz⟩ := mem_filter.mp ht
  rw [stair_card]
  exact cap_tally hr₀ h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC


end

section
variable {a m C R E d f B J i j t b : ℕ}

def before (a m P C R E J : ℕ) :=
  ∑ j ∈ range J, saving a m P C R E (j+1)

theorem bump_total (hC : 2≤C) (hr : R≤2*E+9*d) (he : E≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (hf : f<C) :
    slice a m (C-1) (R+2) E d f (budget E f) + before a m (C+d) C R E (budget E f) =
    slice a m C R E d (f+1) (budget E (f+1)) + before a m (C+d) C R E (budget E (f+1)) := by
  rw [bump hf]
  have hj : ∀ j, budget E f≤j → j<budget E (f+1) →
      slice a m C R E d (f+1) j =
      slice a m C R E d (f+1) (j+1) + saving a m (C+d) C R E (j+1) := by
    intro j hl hu
    have phase : Phase C R E (f+1) (j+1) := by
      unfold budget at hl hu
      exact ⟨he.2,he.1,by omega,by omega,by omega,by omega⟩
    have hg := slice_fee hr phase hC ha hm
    rw [Nat.add_sub_cancel] at hg
    exact hg
  have hx := hj _ le_rfl (by unfold budget;omega)
  have hp : ∀ j, before a m (C+d) C R E (j+1) =
      before a m (C+d) C R E j + saving a m (C+d) C R E (j+1) := fun j => sum_range_succ _ _
  have h₀ : budget E (f+1)=budget E f+1 ∨ budget E (f+1)=budget E f+2 := by
    unfold budget;omega
  rcases h₀ with h | h
  · rw [h,hp,hx];omega
  · have hy := hj (budget E f+1) (by omega) (by omega)
    rw [h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega

theorem total_step (hC : 2≤C) (hr : R≤2*E+9*d) (he : E≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    total a m C R E d + before a m (C+d) C R E (budget E C) =
      total a m (C-1) (R+2) E d + slice a m C R E d 0 0 := by
  let G := fun j => before a m (C+d) C R E (budget E j)
  let B := fun j => slice a m (C-1) (R+2) E d j (budget E j)
  let F := fun j => slice a m C R E d j (budget E j)
  have aux : ∀ n≤C, (∑ i ∈ range n, F (i+1)) + G n = ∑ i ∈ range n, B i := by
    intro n
    induction n with
    | zero => intro _;simp [G,budget,before]
    | succ n ih =>
      intro hn
      have hi : B n + G n = F (n+1) + G (n+1) := bump_total hC hr he ha hm hn
      specialize ih (by omega)
      rw [sum_range_succ,sum_range_succ]
      omega
  have h := aux C le_rfl
  have h0 : budget E 0=0 := by simp [budget]
  unfold total
  rw [sum_range_succ',show C-1+1=C by omega,h0]
  change (∑ i ∈ range C,F (i+1)) + _ + G C = (∑ i ∈ range C,B i) + _
  omega

theorem before_formula (he : E ≤ C) (a m P : ℕ) :
    before a m P C R E (budget E C) =
      ∑ t ∈ range (R+1), ∑ x ∈ range (C+low R E t-t), payout a (m+pad R E t) P (low R E t) (x+1) t := by
  unfold before saving
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t ht
  rw [←sum_filter]
  have h : (range (budget E C)).filter (fun j => j+1+t ≤ C+R) = range (C+low R E t-t) := by
    ext j
    simp only [mem_filter,mem_range,budget,low]
    omega
  rw [h]
end

section
variable {a m C R E d f B J i j t b n v P : ℕ}

def countAt (a m C R E d : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+low R E t-t), payout a (m+pad R E t) (C+d) (low R E t) (i+1) t

def unsigned (m C R E : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+low R E t-t), gross (m+pad R E t) (low R E t) t (i+1)

def tailLoss (a m P R E : ℕ) := ∑ t ∈ range (R+1), loss (low R E t-t) (m+P+R-(a+2*t))

theorem low_change (hC : 2 ≤ C) (hr : R≤2*E+9*d) (he : E≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (h₀ : m+d+(R-E)≤a+C) :
    total a m C R E d + unsigned m C R E + tailLoss a m (C+d) R E =
      total a m (C-1) (R+2) E d + whole m R := by
  have h := total_step hC hr he ha hm
  rw [before_formula he.1,origin_total] at h
  let O := fun t => triangle (m+(C+d)+R-(a+2*t)-1)
  have h₁ : countAt a m C R E d + (∑ t ∈ range (R+1),O t) =
      unsigned m C R E + tailLoss a m (C+d) R E := by
    unfold countAt unsigned tailLoss O
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have hg : m+pad R E t+(C+d)+low R E t=m+(C+d)+R := by unfold pad low;omega
    rw [←hg]
    apply row_adjust <;> simp only [pad,low] at * <;> omega
  have h₂ : (∑ t ∈ range (R+1),head a m (C+d) R t) + (∑ t ∈ range (R+1),O t) =
      whole m R := by
    rw [←sum_add_distrib,whole]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact first_row (by omega) (by omega) (by omega)
  unfold countAt at h₁
  rw [Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end

section
variable {m C E R n U : ℕ}

theorem correct_sum (A B : ℤ) (n : ℕ) :
    6 * ∑ t ∈ range n, (B-(t:ℤ))*(A-2*t) =
      (n:ℤ)*(6*B*A-3*(A+2*B)*(n-1)+2*(n-1)*(2*(n:ℤ)-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem signed_inset (hm : 3*(2*C+R)≤2*m) (hc : R≤C) (hU : U=R-E) :
    6*((whole m R:ℤ)-unsigned m C R E) = sumPoly m C R (R+1) +
      (U:ℤ)*(U+1)*(3*((m:ℤ)-C-E)-2*((U:ℤ)-1)) := by
  have hh : (Hinge.unsigned m C R:ℤ) - unsigned m C R E =
      ∑ t ∈ range U, ((U:ℤ)-t)*(m-(C:ℤ)-E-2*t) := by
    let f := fun (t:ℕ) => quad m C R t - quad (m+pad R E t:ℕ) C (low R E t) t
    have hu : U ≤ R+1 := by omega
    have hs : ∑ t ∈ range U,f t = ∑ t ∈ range (R+1),f t := by
      refine sum_subset (range_mono hu) ?_
      intro t _ ht
      rw [mem_range] at ht
      have hv : low R E t=R := by unfold low;omega
      have hw : pad R E t=0 := by unfold pad;omega
      simp [f,hv,hw]
    rw [show (Hinge.unsigned m C R:ℤ) - unsigned m C R E =
        ∑ t ∈ range (R+1),f t by
      unfold unsigned Hinge.unsigned
      rw [Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      dsimp only [f]
      rw [Nat.cast_sum,Nat.cast_sum,gross_sum hm hc (by omega),
        gross_sum (by unfold low pad;omega) (by unfold low;omega) (by unfold low;omega)],←hs]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have hv : low R E t=E+t := by unfold low;omega
    have hw : pad R E t=U-t := by unfold pad;omega
    dsimp only [f]
    rw [hv,hw,Nat.cast_add,Nat.cast_add,Nat.cast_sub (le_of_lt ht),hU,Nat.cast_sub (by omega : E≤R)]
    unfold quad
    ring
  have hg := signed_layer hm hc
  rw [show (whole m R:ℤ)-unsigned m C R E=(whole m R:ℤ)-Hinge.unsigned m C R+
      ((Hinge.unsigned m C R:ℤ)-unsigned m C R E) by ring,mul_add,hg,hh,correct_sum]
  ring
end


end Pine71.Hinge.Inset
end
end UnitInsetFrame

section UnitInsetStack
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
namespace Pine71.Hinge.Inset
open Finset Contact
variable {a w k p m d n R P : ℕ}

def tail (a m P R k : ℕ) := ∑ d ∈ range (min R k+1),tailLoss a m P (R-d) (k-d)

def added (m P k U d : ℤ) := U*(U+1)*(3*(m-P-k+2*d)-2*(U-1))

theorem change_d (hw : w = 2*P+R) (hk : R≤P ∧ 2*k+2≤P) (hr : R≤2*k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m+k+R≤a+P ∧ m≤a) (hd : d≤min R k) :
    6*((face a w k P m d:ℤ) - face a w k (P-1) m d + tailLoss a m P (R-d) (k-d)) =
      sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ) + added m P k (R-k:ℕ) d := by
  have h := low_change (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h
  have hx := signed_inset (C:=P-d) (R:=R-d) (E:=k-d) (m:=m) (U:=R-k)
    (by omega) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : d≤k),Nat.cast_sub (by omega : d≤P),
    show (m:ℤ)-(P-d)-(k-d)=m-(P:ℤ)-k+2*d by ring] at hx
  rw [Nat.cast_sub (by omega : d≤P),added]
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg]
  omega

theorem added_sum (m P k U n : ℕ) :
    (∑ d ∈ range n, added m P k U d) =
      (n:ℤ)*U*(U+1)*(3*((m:ℤ)-P-k+(n-1))-2*((U:ℤ)-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,added]
    ring

def extraStep (m P k U : ℤ) :=
  2*(k+1)*U*(U+1)*(3*(m-P)-2*(U-1)) - stepPoly m (P-k-1) (U-1)

theorem change_p (hw : w = 2*P+R) (hk : R≤P ∧ 2*k+2≤P) (hr : R≤2*k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m+k+R≤a+P ∧ m≤a) :
    12*((bill a w k P m:ℤ)-bill a w k (P-1) m+tail a m P R k) =
      stepPoly m P R + extraStep m P k (R-k:ℕ) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (min R k+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (min R k+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  rw [hu,tail,Nat.cast_sum,←sum_add_distrib,show (12:ℤ)=2*6 by rfl,
    mul_assoc,mul_sum (range (min R k+1)) _ (6:ℤ)]
  unfold g
  rw [sum_congr rfl fun d hd => change_d hw hk hr ha hm hm' (Nat.le_of_lt_succ (mem_range.mp hd)),
    sum_add_distrib,mul_add,series_step hk.1 (by omega),added_sum,partialPoly,extraStep]
  by_cases ht : R≤k
  · rw [min_eq_left ht,Nat.sub_eq_zero_of_le ht,Nat.cast_zero,Nat.cast_succ]
    unfold stepPoly
    ring
  rw [min_eq_right (by omega : k≤R),Nat.cast_sub (by omega : k≤R),Nat.cast_succ]
  unfold stepPoly
  ring

def primitive (w m k r : ℤ) :=
  let v := w-3*k-2
  let c₀ := -6*m^2+6*m*v-10*m-3*v^2+2*(k+1)*(6*m-3*w+3*k+4)
  let c₁ := -2*m+6*w-20*k-10
  r*(r+2)*(30*c₀+20*(r+1)*(c₀+c₁)+15*r*(r+2)*(c₁-7)-28*(r+1)*(3*r^2+6*r-4))

def change (w p k m : ℕ) :=
  if 2*p≤w-k then atEnd (w-k) p (primitive w m k) / 240 else 0

def extraRun (w p k m : ℕ) :=
  ∑ i ∈ range (w/2-p),extraStep m (p+1+i:ℕ) k (w-2*(p+1+i)-k:ℕ)

theorem change_eq (hk : k≤w) (m p : ℕ) : change w p k m = extraRun w p k m := by
  have hh : extraRun w p k m =
      ∑ i ∈ range ((w-k)/2-p),extraStep m (p+1+i:ℕ) k (w-k-2*(p+1+i):ℕ) := by
    unfold extraRun
    simp_rw [show ∀ i, w-2*(p+1+i)-k=w-k-2*(p+1+i) from fun i => by omega]
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [Nat.sub_eq_zero_of_le (by omega : w-k≤2*(p+1+i)),Nat.cast_zero]
    unfold extraStep stepPoly
    ring
  rw [hh,change]
  split
  · rename_i hp
    have hg := boundary (w:=w-k) (fun P R => extraStep m P k R)
      (primitive w m k) 240 (by
        intro P R h
        have he : (w:ℤ)=2*P+R+k := by omega
        unfold primitive extraStep stepPoly
        rw [he]
        ring) hp
    rw [←hg]
    omega
  rw [show (w-k)/2-p=0 by omega,range_zero,sum_empty]

def correction (a w k p m : ℕ) :=
  ∑ i ∈ range (w/2-p), tail a m (p+1+i) (w-2*(p+1+i)) k

structure Scope (a w k p m : ℕ) : Prop where
  size : 2*w≤a
  lo : 3*w≤2*m
  hi : m≤a
  room : w≤3*p ∧ 2*k+2≤p
  cut : 2*p≤w
  depth : w≤2*p+2*k
  narrow : m+k+w≤a+3*p

theorem bill_run (h : Scope a w k p m) (hn : n≤w/2-p) :
    12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
        ∑ i ∈ range n,(tail a m (p+1+i) (w-2*(p+1+i)) k:ℤ)) =
      (∑ i ∈ range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)) +
      ∑ i ∈ range n,extraStep m (p+1+i:ℕ) k (w-2*(p+1+i)-k:ℕ) := by
  rcases h with ⟨ha,hm,hm',hk,hp,hr,hl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    have h := change_p (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
      (by omega : w=_) (by omega) (by omega) ha hm (by omega)
    rw [show p+1+n-1=p+n by omega] at h
    rw [sum_range_succ,sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
    omega

theorem bill_closed (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) = 12*cost a w k m - (rebate w p m + change w p k m) + 12*correction a w k p m := by
  have he := bill_run h (n:=w/2-p) le_rfl
  rcases h with ⟨ha,hm,hm',hk,hp,hr,hl⟩
  rw [show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
  rw [rebate_eq hp,change_eq (by omega : k≤w)]
  unfold refund extraRun correction
  rw [Nat.cast_sum]
  omega

variable {v y j b : ℕ}

theorem loss_dec (h : v≤y) (n : ℕ) : loss y n ≤ loss v n := by
  apply sum_le_sum
  intro i _
  unfold pulse drop
  omega

theorem tail_change (hv : m+P+R≤a+v) (hy : m+P+R+1≤a+k+y)
    (hp : 3≤P) (hk : 2≤k) (hb : b≤a) (hj : j≤m) :
    tail a m P R k ≤ tail (a-b) (m-j) (P-3) R (k-2) +
      (triangle (R+1)*(v*(j+3-b)) + (2*(R+1))*triangle (y-1)) := by
  let f := fun d t => loss (low (R-d) (k-d) t-t) (m+P+(R-d)-(a+2*t))
  let g := fun d t => loss (low (R-d) (k-2-d) t-t) (m-j+(P-3)+(R-d)-(a-b+2*t))
  let X₀ := min R (k-2)+1
  let Y₀ := min R k+1-X₀
  have he : tail a m P R k = (∑ d ∈ range X₀,∑ t ∈ range (R-d+1),f d t)+
      (∑ i ∈ range Y₀,∑ t ∈ range (R-(X₀+i)+1),f (X₀+i) t) := by
    unfold tail tailLoss
    rw [show min R k+1=X₀+Y₀ by unfold Y₀ X₀;omega,sum_range_add]
  have h₀ : (∑ d ∈ range X₀,∑ t ∈ range (R-d+1),f d t) ≤
      tail (a-b) (m-j) (P-3) R (k-2)+triangle (R+1)*(v*(j+3-b)) := by
    have hc : ∑ d ∈ range X₀,(R-d+1)*(v*(j+3-b)) ≤ triangle (R+1)*(v*(j+3-b)) := by
      rw [triangle,sum_mul]
      apply le_trans _ (sum_le_sum_of_subset (f:=fun d => (R+1-d)*(v*(j+3-b)))
        (range_mono (by unfold X₀;omega : X₀≤R+1)))
      exact sum_le_sum fun d hd => by rw [mem_range] at hd; unfold X₀ at hd; rw [show R-d+1=R+1-d by omega]
    apply le_trans _ (Nat.add_le_add_left hc _)
    change _ ≤ (∑ d ∈ range X₀, ∑ t ∈ range (R-d+1),g d t) + _
    rw [←sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have ht : (R-d+1)*(v*(j+3-b))=∑ _t ∈ range (R-d+1),v*(j+3-b) := by simp
    rw [ht,←sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    unfold f g
    apply le_trans (loss_dec (v:=low (R-d) (k-2-d) t-t) (by unfold low;omega) _)
    apply le_trans (loss_lip _ _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  have h₁ : (∑ i ∈ range Y₀,∑ t ∈ range (R-(X₀+i)+1),f (X₀+i) t) ≤
      (2*(R+1))*triangle (y-1) := by
    rw [mul_assoc]
    have h : Y₀≤2 := by unfold Y₀ X₀;omega
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [show Y₀*((R+1)*triangle (y-1))=∑ _i ∈ range Y₀,(R+1)*triangle (y-1) by simp]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have hh : k ≤ X₀+i+1 := by unfold Y₀ X₀ at *;omega
    apply le_trans _ (Nat.mul_le_mul_right _ (show R-(X₀+i)+1≤R+1 by omega))
    rw [show (R-(X₀+i)+1)*triangle (y-1)=∑ _ ∈ range (R-(X₀+i)+1),triangle (y-1) by simp]
    refine sum_le_sum fun t ht => ?_
    rw [mem_range] at ht
    unfold f
    exact (loss_mono _ (by omega : m+P+(R-(X₀+i))-(a+2*t)≤y)).trans (budget_loss ..)
  rw [he,←Nat.add_assoc]
  exact Nat.add_le_add h₀ h₁

def budgetTail (a w k p m b j : ℕ) :=
  rows w p * (peak a w p m*(j+3-b)) +
  (w/2-p)*(2*(w-2*(p+1)+1)*tri (m+w-(a+k+p)-1))

theorem shift_tail (hp : 3≤p) (hk : 2≤k) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w k p m ≤ correction (a-b) (w-6) (k-2) (p-3) (m-j) +
      budgetTail a w k p m b j := by
  let L := 2*(w-2*(p+1)+1)*triangle (m+w-(a+k+p)-1)
  have he : (w/2-p)*L=∑ _i ∈ range (w/2-p),L := by simp
  rw [correction,correction,budgetTail,tri_eq,rows_eq (by omega),tower,show (w-6)/2-(p-3)=w/2-p by omega,he,sum_mul,
    ←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
    show p-3+1+i=p+1+i-3 by omega]
  apply le_trans (tail_change (y:=m+w-(a+k+p)) (v:=peak a w p m)
    (by unfold peak;omega) (by omega) (by omega) hk hb hj)
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right _ (by omega)

def allowed (a w k p m : ℕ) : Bool :=
  decide (2*w≤a ∧ 3*w≤2*m ∧ m≤a ∧ (w≤3*p ∧ 2*k+2≤p) ∧ 2*p≤w ∧ w≤2*p+2*k ∧ m+k+w≤a+3*p)

theorem allowed_scope (h : allowed a w k p m=true) : Scope a w k p m := by
  simp only [allowed,decide_eq_true_eq] at h
  obtain ⟨ha,hm,hu,hk,hp,hr,hl⟩ := h
  exact ⟨ha,hm,hu,hk,hp,hr,hl⟩

def value (a w k p m : ℕ) := 12*Trim.price a w k m - (rebate w p m + change w p k m)

theorem bill_value (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) =
    value a w k p m + 12*correction a w k p m - 12*Trim.errorFix a w k m := by
  rw [bill_closed h,value]
  rcases h with ⟨ha,hm,hu,hk,hp,hr,hl⟩
  rw [Trim.price_eq ha (by omega) (by omega) (by omega)]
  ring

def approved (a w k p b m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-3) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 2≤k ∧ 3≤p ∧ 2*(p+1)≤w ∧
      value a w k p m + 12*(penalty a w k m b j + budgetTail a w k p m b j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-6) (k-2) (p-3) (m-j))

theorem approved_le {δ : ℕ} (h : approved a w k p b m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-6) (k-2) (p-3) (m-j) := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have u := shift_tail hp hk hw hb hj
  have v := error_shift b j (by omega : 6≤w) hk a m
  omega

end Pine71.Hinge.Inset
end
end UnitInsetStack

section UnitInsetCrest
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
namespace Pine71.Hinge.Inset
open Finset Contact Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.Loom Koala73.PinePivot16
open scoped Classical
variable {a w k p m d c b i R P : ℕ} {x : Shape}

variable {C U : ℕ}

def returnFee (a P U : ℤ) := U*(U+1)*(3*a+4-3*P-U)

theorem return_eq (hc : R≤C) (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m)
    (hu : U=R-k) :
    6*((Hinge.countAt a m C R d:ℤ)-countAt a m C R k d) = returnFee a (C+d:ℕ) U := by
  let f := fun t : ℕ => ((U:ℤ)-t)*(2*((a:ℤ)+1-(C+d:ℕ))-2*t)
  have he : 2*((Hinge.countAt a m C R d:ℤ)-countAt a m C R k d) = ∑ t ∈ range U,f t := by
    let g := fun t => (pad R k t:ℤ)*(2*((a:ℤ)+1-(C+d:ℕ))-2*t)
    have h : ∑ t ∈ range U,f t = ∑ t ∈ range (R+1),g t := by
      refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
      · intro t ht
        have hn := (mem_sdiff.mp ht).2
        rw [mem_range] at hn
        simp [g,show pad R k t=0 by unfold pad;omega]
      · intro t ht
        rw [mem_range] at ht
        simp [g,f,show pad R k t=U-t by unfold pad;omega,Nat.cast_sub (le_of_lt ht)]
    rw [h,Hinge.countAt,countAt,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have hh (v u : ℕ) (hv : v≤R) (hv' : t≤v) (hu' : m≤u) :
        (∑ i ∈ range (C+v-t),payout a u (C+d) v (i+1) t) = (C+v-t)*(a+1-(C+d)-t) := by
      rw [show (C+v-t)*(a+1-(C+d)-t) = ∑ _i ∈ range (C+v-t),(a+1-(C+d)-t) by simp]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      unfold payout
      omega
    rw [hh R m le_rfl (by omega) le_rfl,hh (low R k t) (m+pad R k t) (by unfold low;omega)
      (by unfold low;omega) (by omega)]
    have hl : pad R k t = R-low R k t := by unfold pad low;omega
    have hv : low R k t ≤ R := by unfold low;omega
    unfold g
    rw [hl,Nat.cast_sub hv]
    push_cast [Nat.cast_sub (show t≤C+R by omega),Nat.cast_sub (show C+d≤a+1 by omega),
      Nat.cast_sub (show t≤a+1-(C+d) by omega),Nat.cast_sub (show t≤C+low R k t by omega)]
    ring
  have hh := correct_sum (2*((a:ℤ)+1-(C+d:ℕ))) U U
  unfold f at he
  rw [←he] at hh
  unfold returnFee
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination hh

theorem high_change (hc : 2≤C) (hr : R≤2*k+9*d) (he : k≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m) :
    6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d - ridge a m (C+d) R) =
      strip a (C+d:ℕ) R d + returnFee a (C+d:ℕ) (R-k:ℕ) := by
  have h := total_step hc hr he ha (by omega : 3*(2*C+R+3*d)≤2*m)
  rw [before_formula he.1,origin_total] at h
  have hs := spread_sum a (C+d) R d (R+1)
  have hs' : piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d := by
    rw [Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
  rw [hs'] at hs
  have ht : 2*((∑ t ∈ range (R+1),head a m (C+d) R t : ℕ) -
      (ridge a m (C+d) R:ℤ) - (Hinge.countAt a m C R d:ℤ)) =
      ∑ t ∈ range (R+1),spread a (C+d:ℕ) R d t := by
    rw [ridge_eq,Hinge.countAt]
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t th => ?_
    rw [mem_range] at th
    simpa only [Nat.cast_sum] using high_row he.2 ha hm (t:=t) (by omega)
  have hi := return_eq (k:=k) he.2 ha hm (U:=R-k) rfl
  unfold Hinge.countAt countAt at *

  omega

noncomputable def band (a P R k : ℕ) (f : Shape → ℕ) :=
  ∑ d ∈ range (min R k+1), ∑ b ∈ range (R-d+1), ∑ i ∈ range (a-b-P+1),
    f (vec i b (P-d) d)

theorem pool_step (hw : w=2*P+R) (ha : w≤a) (hk : 3*k≤w ∧ k<P) (f : Shape → ℕ) :
    (∑ x ∈ pool a w k P,f x) =
      (∑ x ∈ pool a w k (P-1), f x) + band a P R k f := by
  let s := (Contact.entries a w k).filter fun x => x 2+x 3=P
  have hs : pool a w k P=pool a w k (P-1) ∪ s := by
    ext x
    by_cases hx : x ∈ Contact.entries a w k <;> simp only [s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self] <;> omega
  have hd : Disjoint (pool a w k (P-1)) s := by
    rw [disjoint_left]
    intro x hx hy
    have hx' := (inside.mp hx).2.2.2
    have hy' := (mem_filter.mp hy).2
    omega
  rw [hs,sum_union hd]
  congr 1
  let g := fun b c d => if c+d=P then ∑ i ∈ range (a+1-(b+c+d)), f (vec i b c d) else 0
  have h : Contact.rows w k g = ∑ x ∈ s,f x := by
    rw [show s=(Contact.entries a w k).filter (fun x => x 2+x 3=P) from rfl,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    split <;> simp_all only [ite_true,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,band]
  let F := fun d => ∑ c ∈ range ((w-3*d)/2+1),∑ b ∈ range (w-3*d-2*c+1),g b c d
  have hh : (∑ d ∈ range (min R k+1),F d) = ∑ d ∈ range (k+1),F d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd' he
    rw [mem_range] at hd'
    simp only [mem_range] at he
    refine sum_eq_zero fun c hc => sum_eq_zero fun b _ => ?_
    rw [mem_range] at hc
    exact if_neg (by omega : ¬ c+d=P)
  rw [←hh]
  refine sum_congr rfl fun d hd' => ?_
  rw [mem_range] at hd'
  unfold F
  rw [sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
    intro c _ hc
    exact sum_eq_zero fun b _ => if_neg (by omega : ¬ c+d=P))]
  rw [show w-3*d-2*(P-d)=R-d by omega]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  simp only [g,if_pos (by omega : P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]

theorem space_step (hw : w=2*P+R) (ha : w≤a) (hk : 3*k≤w ∧ k<P) (m : ℕ) :
    space a w k P 1 m = space a w k (P-1) 1 m +
      ∑ d ∈ range (min R k+1),ridge a m P (R-d) := by
  rw [space,space,pool_step hw ha hk,band]
  refine congrArg (_+·) (sum_congr rfl fun d hd =>
    sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_)
  rw [mem_range] at hd
  rw [one_mul,deg_eq]
  change m-(i+b+(P-d)+d) = m-(i+b+P)
  omega

theorem high_d (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤2*k) (hk : R≤P ∧ 2*k+2≤P)
    (hd : d≤min R k) :
    6*((face a w k P m d:ℤ)-face a w k (P-1) m d - ridge a m P (R-d)) =
      strip a P (R-d:ℕ) d + returnFee a P (R-k:ℕ) := by
  have h := high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,h,show R-d-(k-d)=R-k by omega]

theorem high_p (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤2*k) (hk : R≤P ∧ 2*k+2≤P) :
    bill a w k P m = bill a w k (P-1) m + ∑ d ∈ range (min R k+1),ridge a m P (R-d) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (min R k+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (min R k+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  have hv : 6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
      (∑ d ∈ range (min R k+1),ridge a m P (R-d) : ℕ))=0 := by
    rw [hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,
      sum_congr rfl fun d hd => high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd)),
      sum_add_distrib,strip_sum (by omega),sum_const,card_range,nsmul_eq_mul]
    unfold Hinge.primitive returnFee
    by_cases hz : R≤k
    · rw [min_eq_left hz,Nat.cast_succ,Nat.sub_eq_zero_of_le hz,Nat.cast_zero]
      ring
    rw [min_eq_right (by omega : k≤R),Nat.cast_succ,Nat.cast_sub (by omega : k≤R)]
    ring
  omega

theorem balanced (ha : 2*w≤a) (hm : a+2*w≤m) (hk : (w≤3*p ∧ 2*k+2≤p))
    (hp : 2*p≤w) (hr : w≤2*p+2*k) (h : cost a w k m ≤ columns a w k 1 m) :
    bill a w k p m ≤ space a w k p 1 m := by
  have aux : ∀ n, p≤n → 2*n≤w →
      (bill a w k n m≤space a w k n 1 m ↔ bill a w k p m≤space a w k p 1 m) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ n hn ih =>
      intro he
      have hw : w=2*(n+1)+(w-2*(n+1)) := by omega
      have h₁ := high_p (k:=k) hw ha hm (by omega) (by omega)
      have h₂ := space_step (a:=a) (k:=k) hw (by omega) (by omega) m
      rw [h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
      exact ih (by omega)
  apply (aux (w/2) (by omega) (by omega)).mp
  rw [last_bill (by omega),space,pool_full]
  exact h


end Pine71.Hinge.Inset
end
end UnitInsetCrest

section UnitInsetMoment
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
namespace Pine71.DoubleCut
open Finset Contact Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.Loom Koala73.PinePivot16
open scoped Classical
variable {a w k p m d c b i R P z : ℕ} {x : Shape}

theorem split_pool (hk : k≤R) (hw : 3*k≤w) (ha : k≤a) (hp : k≤p) (hz : z+1=k)
    (f : Shape → ℕ) :
    (∑ x ∈ Hinge.pool a w R p, f x) =
     (∑ x ∈ Hinge.pool a w z p, f x) +
      (∑ x ∈ Hinge.pool (a-k) (w-3*k) (R-k) (p-k), f (Trim.add3 k x)) := by
  let G := (Hinge.pool a w R p).filter (fun x => k≤x 3)
  have he : Hinge.pool a w R p=Hinge.pool a w z p ∪ G := by
    ext x
    simp only [G,mem_union,mem_filter,Hinge.inside]
    omega
  have hd : Disjoint (Hinge.pool a w z p) G := by
    rw [disjoint_left]
    intro x h h'
    have := (Hinge.inside.mp h).2.2.1
    have := (mem_filter.mp h').2
    omega
  have hb (x : Shape) : Trim.add3 k x ∈ G ↔ x ∈ Hinge.pool (a-k) (w-3*k) (R-k) (p-k) := by
    have h : Trim.add3 k x 2=x 2 := by simp [Trim.add3]
    simp only [G,mem_filter,Hinge.inside,Trim.slot3,Trim.add3_degree,Trim.add3_order,h]
    omega
  rw [he,sum_union hd]
  congr 1
  symm
  refine sum_nbij' (Trim.add3 k) (Trim.sub3 k) (fun x hx => (hb x).mpr hx) ?_
    (fun x _ => Trim.sub3_add3 x k) (fun x hx => Trim.add3_sub3 x (mem_filter.mp hx).2) (fun _ _ => rfl)
  intro x hx
  rw [←hb,Trim.add3_sub3 x (mem_filter.mp hx).2]
  exact hx

structure InsetFit (a w z p : ℕ) : Prop where
  edge : 2*p+z<w
  limit : 3*(w-2*p)+3≤2*p
  full : Clipped.Fits a w (w-2*p)
  cut : Clipped.Fits (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1))

def insetCount (a w z p : ℕ) :=
  fastCount a w (w-2*p) p -
  (fastCount (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)))

theorem insetCount_eq (h : InsetFit a w z p) :
    insetCount a w z p = count a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetCount,←fastCount_eq (by omega) hp (by omega) hf,
    ←fastCount_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl faceCount
  simp only [faceCount,sum_const,smul_eq_mul,mul_one] at h
  unfold count
  rw [h,Nat.add_sub_cancel]


def insetDegree (a w z p : ℕ) :=
  fastDegree a w (w-2*p) p -
  (fastDegree (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) + fastCount (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) * (z+1))

theorem insetDegree_eq (h : InsetFit a w z p) :
    insetDegree a w z p = degree a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetDegree,←fastDegree_eq (by omega) hp (by omega) hf,
    ←fastDegree_eq (by omega) (by omega) (by omega) hc,←fastCount_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl faceDegree
  simp only [faceDegree,Trim.add3_degree] at h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  unfold degree count
  rw [h,Nat.add_sub_cancel]


def insetDepth (a w z p : ℕ) :=
  fastDepth a w (w-2*p) p -
  (fastDepth (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) + fastCount (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) * (z+1))

theorem insetDepth_eq (h : InsetFit a w z p) :
    insetDepth a w z p = depth a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetDepth,←fastDepth_eq (by omega) hp (by omega) hf,
    ←fastDepth_eq (by omega) (by omega) (by omega) hc,←fastCount_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl faceDepth
  have hf (x : Shape) : faceDepth (Trim.add3 (z+1) x)=faceDepth x+(z+1) := by
    simp [faceDepth,Trim.add3,Nat.add_assoc]
  simp only [hf] at h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  unfold faceDepth at h
  unfold depth count
  rw [h,Nat.add_sub_cancel]


def insetPoles (a w z p : ℕ) :=
  fastPoles a w (w-2*p) p -
  (fastPoles (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)))

theorem insetPoles_eq (h : InsetFit a w z p) :
    insetPoles a w z p = poles a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetPoles,←fastPoles_eq (by omega) hp (by omega) hf,
    ←fastPoles_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl facePoles
  have hf (x : Shape) : facePoles (Trim.add3 (z+1) x)=facePoles x := by
    simp [facePoles,Trim.add3]
  simp only [hf] at h
  unfold facePoles at h
  unfold poles
  rw [h,Nat.add_sub_cancel]

end Pine71.DoubleCut
end
end UnitInsetMoment
end

section
section UnitBevelRank
set_option autoImplicit false

section BevelRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def liftJet (β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-cc (Polynomial.C β),xx 1,cc s₀.A*xx 2,cc s₀.B*xx 3]

theorem lift_stable (β : k) (s₀ : Scales k) : Contact.Stable (liftJet β s₀) := by
  intro i
  rw [liftJet,aeval_X]
  fin_cases i
  · exact Submodule.sub_mem _ (var_box 0) (const_box _)
  · exact var_box 1
  · exact coeff_box _ (var_box 2)
  · exact coeff_box _ (var_box 3)

theorem lift_form (α β : k) (s₀ : Scales k) (x : Shape) (i : ℕ) :
    tube α β (liftJet β s₀ (monomial x (localX α^i))) = colForm α x i := by
  rw [mono_eq]
  simp only [liftJet,map_mul,map_pow,aeval_X,algHom_C,Matrix.cons_val,tube_X,tube_C,
    map_sub,algebraMap_eq,colForm,unitJet,Jet.raw,lineX]
  rw [show cc s₀.A * (-2*xx 1) = -xx 1 by linear_combination -(xx 1)*s₀.two,
      show cc s₀.B * (6*xx 2) = xx 2 by linear_combination (xx 2)*s₀.six]
  ring

theorem area_eq [CharP k 2130706433] (α β : k) (a w z q₀ L m : ℕ) :
    area α β a w z q₀ L m = targets α a w z q₀ L m := by
  apply le_antisymm (area_le ..)
  obtain ⟨s₀⟩ := scales_exist k
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,_⟩ := mem_sigma.mp j.property
  refine ⟨_,stable_cap (lift_stable β s₀) (F:=monomial j.val.1 (localX α ^ j.val.2)) ?_,
    congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
  exact member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸ hx

def drop (i : ℕ) (x : Shape) := vec (x 0-i) (x 1) (x 2) (x 3)

theorem drop_ok (hx : x ∈ tiles a w z q₀ L) : offset L x.degree ≤ x 0 := by
  have h := (mem_filter.mp hx).2
  rw [slope_eq,deg_eq] at h
  rw [offset,deg_eq]
  omega

theorem drop_inj (hx : i ≤ x 0) (hy : i ≤ y 0) (he : drop i x = drop i y) : x = y := by
  have h (j : Coord) := DFunLike.congr_fun he j
  have h₀ : x 0-i = y 0-i := h 0
  ext j
  fin_cases j
  · change x 0 = y 0
    omega
  · exact h 1
  · exact h 2
  · exact h 3

theorem drop_form (α : k) (j : ℕ) (hx : i ≤ x 0) :
    colForm α x j = lead α ^ i * colForm α (drop i x) j := by
  change (unitJet α).raw j (x 0) (x 1) (x 2) (x 3) =
    lead α ^ i * (unitJet α).raw j (x 0-i) (x 1) (x 2) (x 3)
  simp only [Jet.raw,unitJet]
  conv => lhs; rw [←Nat.add_sub_of_le hx,pow_add]
  ring

theorem lead_cancel (h : lineX α ^ m ∣ lead α ^ i * F) : lineX α ^ (m-i) ∣ F := by
  let U := xx 0 + lineX α*xx 1 + lineX α^2*xx 2 + lineX α^3*xx 3
  have eu : lead α = lineX α * U := by unfold U lead;ring
  have hn : ¬lineX α ∣ U := by
    intro hd
    have h₀ : lineX α ∣ xx 0 := by
      have he : U = xx 0 + lineX α*(xx 1 + lineX α*xx 2 + lineX α^2*xx 3) := by
        unfold U; ring
      rw [he] at hd
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd
    have ht := map_dvd (MvPolynomial.eval (fun _ : Coord => (1 : Polynomial k))) h₀
    rw [lineX,MvPolynomial.eval_C,MvPolynomial.eval_X] at ht
    exact (Polynomial.prime_X_sub_C α).not_isUnit (isUnit_of_dvd_one ht)
  rw [eu,mul_pow,mul_assoc] at h
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun hh => hn ((line_prime α).dvd_of_dvd_pow hh))
    (cancel_line h)

end Pine71.Bevel
end
end
end BevelRank

section BevelFree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev Idx (a w z q₀ L m : ℕ) := ↥(keys a w z q₀ L m)
def layer (a w z q₀ L m q : ℕ) := Finset.univ.filter fun j : Idx a w z q₀ L m =>
  q = j.val.1.degree

theorem degree_at (j : ↥(layer a w z q₀ L m q)) : q = j.val.val.1.degree :=
  (mem_filter.mp j.property).2

theorem enough (j : ↥(layer a w z q₀ L m q)) : offset L q ≤ j.val.val.1 0 := by
  rw [congrArg (offset L) (degree_at j)]
  exact drop_ok (mem_sigma.mp j.val.property).1

def smaller (j : ↥(layer a w z q₀ L m q)) :
    ↥(DoubleCut.marks a w z q₀ (m-offset L q)) :=
  ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.val.property
    obtain ⟨ha,hw,hd,hc,_⟩ := tile.mp hx
    refine mem_sigma.mpr ⟨Hinge.inside.mpr ⟨?_,?_,hd,hc⟩,?_⟩
    · rw [deg_eq] at ha ⊢
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
    · rw [ord_eq] at hw ⊢
      exact hw
    rw [congrArg (offset L) (degree_at j)]
    exact hi⟩

theorem smaller_inj : Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (L:=L) (m:=m) (q:=q)) := by
  intro i j he
  have hx := drop_inj (enough i) (enough j) (congrArg (fun u => u.val.1) he)
  have ht : i.val.val.2 = j.val.val.2 := congrArg (fun u => u.val.2) he
  exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))

theorem cut_rows {ι : Type} [Fintype ι] (f : ι → Form k) (d : ι → ℕ) (c : ι → k)
    (hf : ∀ j, IsHomogeneous (f j) (d j)) (hr : lineX α ^ m ∣ ∑ j, c j • f j) (q : ℕ) :
    lineX α ^ m ∣ ∑ j : ↥(univ.filter (fun j => q = d j)), c j.val • f j.val := by
  let B := (homogeneousComponent (σ:=Coord) (R:=Polynomial k) q).restrictScalars k
  have he : lineX α ^ m ∣ B (∑ j, c j • f j) := by
    rw [line_coeff] at hr ⊢
    intro x
    rw [LinearMap.restrictScalars_apply,coeff_homogeneousComponent]
    split
    · exact hr x
    exact dvd_zero _
  rw [map_sum] at he
  rw [sum_coe_sort _ (fun j => c j • f j),sum_filter]
  refine Eq.mp (congrArg (fun v => lineX α ^ m ∣ v) (sum_congr rfl ?_)) he
  intro i _
  rw [map_smul,LinearMap.restrictScalars_apply,homogeneousComponent_of_mem (hf i)]
  split <;> simp

variable [CharP k 2130706433]

theorem independent (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) (L : ℕ) :
    LinearIndependent k (fun j : Idx a w z q₀ L m => col α m j.val.1 j.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f (i : Idx a w z q₀ L m) := colForm α i.val.1 i.val.2
  let d (i : Idx a w z q₀ L m) := i.val.1.degree
  have hf (i) : IsHomogeneous (f i) (d i) := by
    rw [show d i = _ from deg_eq i.val.1]
    exact raw_hom ..
  let q := d j
  let I := layer a w z q₀ L m q
  let v (i : ↥I) := colForm α (smaller i).val.1 (smaller i).val.2
  let b (i : ↥I) := c i.val
  have hs : lineX α ^ m ∣ ∑ i : ↥I, b i • f i.val :=
    cut_rows f d c hf ((project_rows α m c f).mp hc) q
  have hh (i : ↥I) : f i.val = lead α ^ offset L q * v i := drop_form α _ (enough i)
  simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
  have h₀ : lineX α ^ (m-offset L q) ∣ ∑ i, b i • v i := lead_cancel hs
  have hl : LinearIndependent k (fun i : ↥I =>
      DoubleCut.columnListC α a w z q₀ (m-offset L q) (smaller i)) :=
    (h.independent ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
  exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem rank (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) (L : ℕ) :
    finrank k (area α β a w z q₀ L m) = bill a w z q₀ L m := by
  rw [area_eq]
  have he := finrank_span_eq_card (independent h hm α L)
  rw [Fintype.card_coe,keys_card] at he
  exact he

end Pine71.Bevel
end
end
end BevelFree
end UnitBevelRank

section UnitBevelShadow
set_option autoImplicit false

section BevelShadow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
def shadowC (H : Form k) (α β : k) (a w z q₀ L₀ m : ℕ) : Submodule k (Image α m) :=
  (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ L₀ m : ℕ) :=
  (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ frame k b u t₀ r₀ L₁) (ha : b ≤ a) (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hL : L₁≤L₀) :
    shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m ≤ area α β a w z q₀ L₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ L₀ m F = 0 ↔
    ∃ G ∈ frame k a w z q₀ L₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ L₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ L₀ m) = finrank k (area α β a w z q₀ L₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ frame k b u t₀ r₀ L₁) (ha : b ≤ a)
    (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hL : L₁≤L₀) (hp : Precision α β H j) (hB : DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ frame k a w z q₀ L₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m)) + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
      ≤ bill a w z q₀ L₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
  have hl : V ≤ (frame k a w z q₀ L₀).map f := shadow_leC hb ha hw hz hr hL
  have h₁ : Module.Finite k ((frame k a w z q₀ L₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
    (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
  have h₂ : Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)


end Pine71.Bevel
end
end
end BevelShadow

section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
def volume (a w z q₀ L₀ d n : ℕ) :=
  ∑ x ∈ tiles a w z q₀ L₀, (n-d*x.degree)

def stock (k : Type) [Field k] (a w l q₀ L₀ d n : ℕ) :=
  seriesSpace k (tiles a w l q₀ L₀) (fun x => n-d*x.degree)

instance stock_finite : Module.Finite k (stock k a w l q₀ L₀ d n) := space_finite

theorem stock_dim (k : Type) [Field k] (a w l q₀ L₀ d n : ℕ) :
    finrank k (stock k a w l q₀ L₀ d n) = volume a w l q₀ L₀ d n := series_dim ..

theorem stock_mem : F ∈ stock k a w l q₀ L₀ d n ↔
    ∀ x ∈ F.support,x ∈ tiles a w l q₀ L₀ ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [stock,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem stock_le : stock k a w l q₀ L₀ d n ≤ frame k a w l q₀ L₀ :=
  fun _ hF => member.mpr fun x hx => (stock_mem.mp hF x hx).1

theorem stock_iff (hn : 0<n) :
    F ∈ stock k a w z q₀ L₀ d n ↔ F ∈ frame k a w z q₀ L₀ ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
structure MeterC (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
  localFee : ∀ j ≤ b+u, ∃ U, L₀ ≤ U ∧
    bill a w z q₀ U (m-e*j) ≤ δ + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)

variable {δ : ℕ}

theorem MeterC.fee [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  obtain ⟨U,hu,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z q₀ U := by
    intro F hF
    obtain ⟨hs,hx⟩ := caps.mp (stock_le hF)
    exact caps.mpr ⟨hs,WeightCap.mono hx hu⟩
  refine ⟨U-L₁,?_⟩
  have hh := modTest_boundC (H:=H) hh
    h.size h.width h.cap h.joint (h.sloped.trans hu) hp hb (show m-e*j-j ≤ t by omega)
    (stock k a w z q₀ L₀ d n) he
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z q₀ L₀ d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ stock k a w z q₀ L₀ d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z q₀ L₀ d n ↔
    F ∈ stock k a w z q₀ L₀ d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z q₀ L₀ d n ≤ stock k a w z q₀ L₀ d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

variable [Fintype ι]

theorem reserve_boundC [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  choose B hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => hB i

end


end Pine71.Bevel
end
end
end BevelReserve
end UnitBevelShadow

section UnitBevelPile
set_option autoImplicit false

section BevelPile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ L₀ : ℕ) := (tiles a w z q₀ L₀).card
def shelf (k : Type) [Field k] (l a w z q₀ L₀ : ℕ) := Banner.palette l (frame k a w z q₀ L₀)
def stack (k : Type) [Field k] (l a w z q₀ L₀ h : ℕ) := Banner.palette l (stock k a w z q₀ L₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ L₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ frame k a w z q₀ L₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ L₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ L₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ L₀ h ≤ shelf k l a w z q₀ L₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ L₀ d n ≤ physical k a w w d n := by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx => ⟨?_,(series_mem.mp hf x hx).2⟩)
  exact (mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full : stack k l a w z q₀ L₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ L₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ L₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ L₀ h : ℕ) :
    finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀) := by
  rw [stack,palette_dim,stock_dim,volume]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) (hs : L₀≤L₁) :
    frame k a w z q₀ L₀ ≤ frame k b w z q₀ L₁ := by
  intro F hF
  refine member.mpr fun x hx => ?_
  have h := member.mp hF x hx
  rw [tile] at h ⊢
  omega

theorem shelf_product (hF : F ∈ frame k b u r r₀ L₁) (hP : P ∈ shelf k l a w z q₀ L₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀ L₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ L₀ := by
  have hc : cc D ∈ frame k 0 0 0 0 0 := caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ L₀ 0 h ↔ F ∈ frame k a w z q₀ L₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨stock_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ frame k a w z q₀ L₀) : repaint f F ∈ frame k a w z q₀ L₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ frame k a w z q₀ L₀) :
    ∃ G ∈ stock k a w z q₀ L₀ 0 D.natDegree,∃ R ∈ frame k a w z q₀ L₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀ L₀) :
    ∃ Q ∈ stack k l a w z q₀ L₀ D.natDegree,∃ S ∈ shelf k l a w z q₀ L₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ L₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : frame k a w z q₀ L₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


end Pine71.Bevel
end
end
end BevelPile

section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ frame k 1 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _


theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [tile,deg_eq] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ L₀ 0 h ≤ stock k b w z q₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ (L₀-1) h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ (L₀-b) h ∧ (a < b → P=0) := by
  induction b generalizing l a L₀ with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    simp only [Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _


end Pine71.Bevel
end
end
end BevelTangent

section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ L₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ L₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    poleImg D l a w z q₀ L₀ b=topImg D l a w z q₀ L₀ b ⊔ endImg D l a w z q₀ L₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ L₀ b) (endImg D l a w z q₀ L₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ L₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ L₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ L₀ b)) :
    Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ L₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ L₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ L₀ : ℕ) : poleImg D l a w z q₀ L₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ L₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ L₀ (b+1))=
      finrank k (topImg D l a w z q₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ L₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ L₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ L₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ L₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ L₀ b)+D.natDegree*deficit l a w z q₀ L₀ b =
      D.natDegree*((l+1)*count a w z q₀ L₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ L₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ L₀ b)+finrank k (remainderCell k l a w z q₀ L₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ L₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ L₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀ L₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb hs,ih (by omega)]
    ring


end Pine71.Bevel
end
end
end BevelDepth

section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,x.degree
def depth (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,(x 1+x 2+x 3)
def poles (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p L₀ : ℕ) :
    raise0 v x ∈ tiles (a+v) w z p (L₀+v) ↔ x ∈ tiles a w z p L₀ := by
  rw [tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p ∧
    x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v) ↔ _
  omega

theorem deficit_sum (hj : j<l) (hs : a≤L₀) (w z p : ℕ) :
    deficit l a w z p L₀ (j+1) = ∑ x ∈ tiles a w z p L₀,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ tiles (a-(j+1)) w z p (L₀-(j+1))
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (tiles a w z p L₀).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (tile.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p L₀ (j+1))+poles a w z p L₀+(l+1)*depth a w z p L₀ =
    (l+1)*degree a w z p L₀ := by
  have hh : (∑ j ∈ range b,deficit l a w z p L₀ (j+1)) =
      ∑ x ∈ tiles a w z p L₀,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=tiles a w z p L₀)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (tile.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    finrank k (poleImg D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
    D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+poles a w z p L₀) := by
  rw [←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
  ring

end Pine71.Bevel
end
end
end BevelExact
end UnitBevelPile

section UnitBevelLoose
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def bulk (a w z p m : ℕ) := ∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x

theorem wide_pool (hp : w≤2*p+1) (a z : ℕ) : Hinge.pool a w z p = Contact.entries a w z := by
  ext x
  rw [Hinge.inside,entry,ord_eq]
  omega

theorem wide_bulk (hp : w≤2*p+1) (a z m : ℕ) : bulk a w z p m = cost a w z m := by
  rw [bulk,wide_pool hp,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
  rw [Hinge.saturation (by omega : w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]

theorem wide_entries (hz : w≤z) (a : ℕ) : Contact.entries a w z = Contact.entries a w w := by
  ext x
  rw [entry,entry,ord_eq]
  omega

theorem saved_wide (hz : w≤z) (hw : b+2*c+3*d≤w) (a : ℕ) :
    Tickets.saved w z a b c d = Tickets.saved w w a b c d := by
  apply le_antisymm
  · rw [Tickets.unbounded hw,Tickets.saved]
    apply Nat.add_le_add_left
    exact le_min (le_trans (min_le_left ..) (min_le_left ..))
      (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
        (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..))))
          (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
  · unfold Tickets.saved Tickets.gain Tickets.limit
    gcongr

theorem full_bulk (hp : w≤2*p+1) (hz : w≤z) (a m : ℕ) :
    bulk a w z p m = cost a w w m := by
  rw [wide_bulk hp,cost,wide_entries hz,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Contact.loss Tickets.fee
  rw [saved_wide hz hw]

theorem crop_balance (hp : w≤2*p+1) (h : Clipped.BalancedC a w z n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [wide_bulk hp,Hinge.space,wide_pool hp]
  exact h.2

theorem full_balance (hp : w≤2*p+1) (hz : w≤z) (h : Balanced a w n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
  exact h.2

end Pine71.Bevel
end
end
end UnitBevelLoose

section UnitBevelLedger
set_option autoImplicit false

section BevelLedger
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Biv Banner
variable {Y₀ : ℕ}

theorem edge_area (hp : w≤2*p+1) (hz : w≤z) (a : ℕ) :
    Hinge.pool a w z p = Contact.entries a w w := by
  rw [wide_pool hp,wide_entries hz]

theorem poles_full (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z) :
    DoubleCut.poles a w z p = poleBox a w := by
  let D₀ := (Polynomial.X : Polynomial ℚ)
  have hd : D₀.natDegree=1 := Polynomial.natDegree_X
  have hd' : 0<D₀.natDegree := hd.symm ▸ Nat.zero_lt_one
  have h₀ := DoubleCut.exact_rank hd' (show a≤a from le_rfl) le_rfl w z p
  have h₁ := Banner.full_rank hd' ha (show a≤a from le_rfl) le_rfl
  have he : DoubleCut.cell ℚ a w z p=box ℚ a w w := by
    rw [DoubleCut.cell,edge_area hp hz];rfl
  have hr : DoubleCut.poleImg D₀ a a w z p a=Banner.poleImage D₀ a a w a := by
    rw [DoubleCut.poleImg,DoubleCut.shelf,he];rfl
  rw [hr,DoubleCut.degree,DoubleCut.depth,DoubleCut.count,edge_area hp hz,hd] at h₀
  rw [degBox,derBox,sizeBox,hd] at h₁
  omega

inductive Model (a w z p : ℕ) : Prop
  | plain (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z)
  | cropped (hp : w≤2*p+1) (hf : Clipped.Fits a w z)
  | inset (hw : 2*p+1<w) (h : DoubleCut.InsetFit a w z p)
  | both (hp : 2*p≤w) (hk : 3*z+3≤2*p) (hw : w≤2*p+z) (hf : Clipped.Fits a w z)

def baseCount (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then massFast a w else Clipped.massC a w z
  else if w≤2*p+z then DoubleCut.fastCount a w z p else DoubleCut.insetCount a w z p

theorem baseCount_eq (h : Model a w z p) : baseCount a w z p = DoubleCut.count a w z p := by
  unfold baseCount
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.count,edge_area hp hz,←mass_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.massC,←DoubleCut.core_count,
      DoubleCut.count,DoubleCut.count,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_count,hf.massC]
    rw [if_neg he,if_pos hw,DoubleCut.fastCount_eq hp hk hw hf]
  | inset hw h =>
    rw [if_neg (by omega : ¬w≤2*p+1),if_neg (not_le_of_gt h.edge),DoubleCut.insetCount_eq h]

def baseDegree (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then degFast a w else Clipped.fullC a w z
  else if w≤2*p+z then DoubleCut.fastDegree a w z p else DoubleCut.insetDegree a w z p

theorem baseDegree_eq (h : Model a w z p) : baseDegree a w z p = DoubleCut.degree a w z p := by
  unfold baseDegree
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.degree,edge_area hp hz,←deg_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.fullC,←DoubleCut.core_degree,
      DoubleCut.degree,DoubleCut.degree,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_degree,hf.fullC]
    rw [if_neg he,if_pos hw,DoubleCut.fastDegree_eq hp hk hw hf]
  | inset hw h =>
    rw [if_neg (by omega : ¬w≤2*p+1),if_neg (not_le_of_gt h.edge),DoubleCut.insetDegree_eq h]

def baseDepth (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then derFast a w else Clipped.partC a w z
  else if w≤2*p+z then DoubleCut.fastDepth a w z p else DoubleCut.insetDepth a w z p

theorem baseDepth_eq (h : Model a w z p) : baseDepth a w z p = DoubleCut.depth a w z p := by
  unfold baseDepth
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.depth,edge_area hp hz,←der_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.partC,←DoubleCut.core_depth,
      DoubleCut.depth,DoubleCut.depth,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_depth,hf.partC]
    rw [if_neg he,if_pos hw,DoubleCut.fastDepth_eq hp hk hw hf]
  | inset hw h =>
    rw [if_neg (by omega : ¬w≤2*p+1),if_neg (not_le_of_gt h.edge),DoubleCut.insetDepth_eq h]

def basePoles (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then poleFast a w else Clipped.extraC a w z
  else if w≤2*p+z then DoubleCut.fastPoles a w z p else DoubleCut.insetPoles a w z p

theorem basePoles_eq (h : Model a w z p) : basePoles a w z p = DoubleCut.poles a w z p := by
  unfold basePoles
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [poles_full ha hp hz,pole_fast ha]
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.extraC,←DoubleCut.core_poles hf,
      DoubleCut.poles,DoubleCut.poles,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_poles hf,hf.extraC]
    rw [if_neg he,if_pos hw,DoubleCut.fastPoles_eq hp hk hw hf]
  | inset hw h =>
    rw [if_neg (by omega : ¬w≤2*p+1),if_neg (not_le_of_gt h.edge),DoubleCut.insetPoles_eq h]


end Pine71.Bevel
end
end
end BevelLedger

section BevelActual
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

theorem tiles_eq (a w z p L : ℕ) :
    tiles a w z p L = tiles a w z p (a+w-(a+w-L)) := by
  ext x
  rw [tile,tile,ord_eq]
  omega

theorem first_eq (x : Shape) : x.degree-(x 1+x 2+x 3) = x 0 := by
  rw [deg_eq]
  omega

def valueCount (a w z p L : ℕ) :=
  baseCount a w z p - fastRows a w (a+w-L) 1 0 0 0

theorem valueCount_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueCount a w z p L = count a w z p L := by
  have he := loss_eq hf (item 1 0 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueCount,baseCount_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 1 0 0 0)
  omega

def valueDegree (a w z p L : ℕ) :=
  baseDegree a w z p - fastRows a w (a+w-L) 0 1 0 0

theorem valueDegree_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDegree a w z p L = degree a w z p L := by
  have he := loss_eq hf (item 0 1 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDegree,baseDegree_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 1 0 0)
  omega

def valueDepth (a w z p L : ℕ) :=
  baseDepth a w z p - fastRows a w (a+w-L) 0 0 1 0

theorem valueDepth_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDepth a w z p L = depth a w z p L := by
  have he := loss_eq hf (item 0 0 1 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDepth,baseDepth_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.depth,depth,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 1 0)
  omega

def valuePoles (a w z p L : ℕ) :=
  basePoles a w z p - fastRows a w (a+w-L) 0 0 0 1

theorem valuePoles_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valuePoles a w z p L = poles a w z p L := by
  have he := loss_eq hf (item 0 0 0 1)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valuePoles,basePoles_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.poles,poles,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 0 1)
  omega


end Pine71.Bevel
end
end
end BevelActual
end UnitBevelLedger

section UnitBevelStore
set_option autoImplicit false

section BevelStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ frame k a w z q₀ L₀) : LC F ∈ shelf k 0 a w z q₀ L₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀ L₀) : P*LV ∈ shelf k (l+1) a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀ L₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ L₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ L₀ ≤ shelf k (l+1) a w z q₀ L₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀ L₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ L₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀ L₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀ L₀) :
    A.swap l P ∈ shelf k l a w z q₀ L₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ L₀ d n : ℕ) :
    n*count a w z q₀ L₀ ≤ volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ L₀ : ℕ) :
    n*count a w z q₀ L₀ = volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ frame k c u t₀ r₀ L₁) (hc : c≤a) (hu : u≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hL : L₁≤L₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) : LC H*P ∈ shelf k l a w z q₀ L₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ≤ Banner.palette l (stock k a w z q₀ L₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hL : L₁≤L₀)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ L₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) a) ≤
      finrank k (poleImg D l a w z q₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ L₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hL hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Pine71.Bevel
end
end
end BevelStore

section BevelCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ L₀ t₀ r₀ L₁ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)

def debitC (l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree a w z q₀ L₀+h*depth a w z q₀ L₀+262144*δ+c)+h*poles a w z q₀ L₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ L₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ L₀ =
      volume (a-b) w z q₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ L₀+L*count (a-b) w z q₀ L₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Pine71.Bevel
end
end
end BevelCash
end UnitBevelStore

section UnitBevelSieve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree DoubleCut.tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

def topSlope {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree slope F

theorem slope_mul (hf : F≠0) (hg : G≠0) : topSlope (F*G)=topSlope F+topSlope G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topSlope (φ T) = topSlope T := by
    unfold topSlope weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topSlope,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topSlope F≤L₀ := by
  rw [caps,DoubleCut.caps,Clipped.clipped_box,topPair,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem index_caps (H : Form k) :
    Clipped.endWeight H ≤ Raw.index H ∧ topPair H ≤ Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [DoubleCut.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega

theorem slope_range (H : Form k) : H.totalDegree ≤ topSlope H ∧
    topSlope H ≤ H.totalDegree+Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    have he : Finsupp.weight slope x ≤ topSlope H := Finset.le_sup (f:=fun x : Shape => Finsupp.weight slope x) hx
    rw [slope_eq] at he
    change x.degree ≤ topSlope H
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [slope_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have ht : x.degree ≤ H.totalDegree := le_totalDegree hx
    rw [ord_eq] at he
    omega

def multipleC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))



end Pine71.Bevel
end
end
end UnitBevelSieve

section UnitBevelInterpolation
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


structure Funded (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateDouble (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem interpolateCrop (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem interpolateFull (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Pine71.Bevel
end
end
end UnitBevelInterpolation

section UnitBevelBend
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : topPair H=r₀ ∨ w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementLin a w H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementLin hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hz₀ hp₀ hs store_le
    (roof_startLin φ l a w) (roof_monoLin φ l a w)
    (fun _ => roof_finiteLin) (fun t _ => hr t)
    (fun P hP => project_capLin φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Pine71.Bevel
end
end
end UnitBevelBend

section UnitSlateord7_17
-- SpotReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

/-- For the sloped rows the lower bound also uses the top coefficient. -/
def quota (b _s M : ℕ) : ℕ :=
  if M≤7 then (M-1)*178315+2*131071
  else if M=8 ∧ b≤10 then 1441783
  else 0

def threshold (b u a w L₀ L₁ : ℕ) : ℕ :=
  if a-b+(w-u)≤L₀-L₁ then 0 else L₁

def Balance [Fintype ι] (b s L : ℕ) (μ : ι → ℕ) :=
  ∀ M, quota b s M ≤ (∑ i, (M-μ i)) + L

structure Sliding (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  localFee : ∃ M v r, 262144*r ≤ v*(quota b (threshold b u a w L₀ L₁) M-L) ∧
    ∀ j ≤ b+u,
    bill a w z q₀ L₀ (m-e*j) + v*(M-j) ≤ δ + r +
      bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-(e+1)*j)

variable [Fintype ι] {δ L : ℕ}
theorem reserve_sliding [CharP k 2130706433] (h : Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L) (bal : Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) L μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  obtain ⟨M,v,r,cap,fee⟩ := h.localFee
  obtain ⟨u,hu,hb⟩ := h.high
  have hf (i : ι) : finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
      v*(M-μ i) ≤ δ+r := by
    have hh' := modTest_boundC (H:=H) hh
      h.size h.width h.cap h.joint h.sloped (hp i) hb (show m-e*μ i-μ i ≤ u by omega)
      (stock k a w z q₀ L₀ d n) stock_le
    have hl := fee (μ i) (contact_bound hH (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  have bound := cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (bal M)))
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Pine71.Bevel.Spot
end
end UnitSlateord7_17

section UnitSlateord7_11
-- SpotCarry
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable [Fintype ι] [CharP k 2130706433]

theorem archive_sliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H))
    (bal : Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) (altitude (131071+D.natDegree) H) μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end Pine71.Bevel.Spot
end
noncomputable section
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


structure Flexible (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : Sliding b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateSliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : ∀ s≤topSlope H, Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have hs' : threshold H.totalDegree (Raw.index H) a w L₀ L₁ ≤ topSlope H := by
    unfold threshold
    split
    · exact Nat.zero_le _
    · omega
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter (bal _ hs') hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Pine71.Bevel.Spot
end
end UnitSlateord7_11

section UnitBrookRoof
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.DoubleCut
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {j₀ a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailBrook (j₀ : ℕ) (H : MvPolynomial Coord E) (a w z q₀ r₀ r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-j₀) (q₀-r₀) r₀ (r-spanIndex r₀ H)

theorem tail_productBrook (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=j₀) (hz : j₀≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) :
    H*F ∈ tailBoxC E a w z q₀ r₀ r ↔ F ∈ residualTailBrook j₀ H a w z q₀ r₀ r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailBrook,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,spanIndex,topPair,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,spanIndex,topPair,Clipped.endWeight] at ht hu hq ⊢
  omega

theorem tail_kernelBrook (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=j₀) (hz : j₀≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : tailBoxC E a w z q₀ r₀ r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailBrook j₀ H a w z q₀ r₀ r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z q₀ r₀ r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productBrook hh hb hu ht hz hq hv).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productBrook hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumBrook (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=j₀) (hz : j₀≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : finrank E (tailViewC φ a w z q₀ r₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-j₀) (q₀-r₀) r₀ (r-spanIndex r₀ H)).card =
      (stripC a w z q₀ r₀ r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelBrook hp hh hb hu ht hz hq hv,inj_map_dim _ hx,
    residualTailBrook,tail_sizeC,tail_sizeC] at hg
  exact hg
def incrementBrook (j₀ a w z q₀ r₀ b u q t : ℕ) := (rowC a w z q₀ r₀ 0 t).card-(rowC (a-b) (w-u) (z-j₀) (q₀-r₀) r₀ q t).card

theorem view_incrementBrook (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=j₀) (hz : j₀≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (t : ℕ) :
    finrank E (tailViewC φ a w z q₀ r₀ (t+1)) = finrank E (tailViewC φ a w z q₀ r₀ t)+
      incrementBrook j₀ a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-j₀) (q₀-r₀) r₀ (spanIndex r₀ H) t).card≤(rowC a w z q₀ r₀ 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z q₀ r₀ (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumBrook hp hh hb hu ht hz hq hv t
  have h₂ := tail_rank_sumBrook hp hh hb hu ht hz hq hv (t+1)
  have he := row_splitC a w z q₀ r₀ 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementBrook
  omega
theorem roof_incrementBrook (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=j₀) (hz : j₀≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (l t : ℕ) :
    finrank E (roofC φ l a w z q₀ r₀ (t+1)) = finrank E (roofC φ l a w z q₀ r₀ t)+
      (l+1)*incrementBrook j₀ a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementBrook hp hh hb hu ht hz hq hv t).1,mul_add]


theorem roof_brook (φ : MvPolynomial Coord E →ₐ[E] L) (hr : r₀≠2) :
    roofC φ l a w z q₀ r₀ t ≤ roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro P hP
  refine tail_mem.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,_,ht⟩ := strip_memC.mp (tail_memC.mp hP _ hx)
  rw [mark_eq,if_neg hr] at ht
  exact strip_mem.mpr ⟨hd,hw,by rwa [tail_eq]⟩

theorem span_brook (hr : r₀≠2) (P : MvPolynomial Coord E) :
    spanIndex r₀ P = width P := by
  have he : rate r₀=Banner.scale := by funext i;simp [rate,hr]
  rw [spanIndex,he]
  rfl
end Pine71.DoubleCut
end
end

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]

theorem interpolateBrook (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementBrook t₀ a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementBrook hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


end Pine71.Bevel
end
end
end UnitBrookRoof

section UnitRillRoof
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {j₀ a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailR (j₀ : ℕ) (H : MvPolynomial Coord E) (a w z r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-j₀) (r-width H)

theorem tail_productR (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=j₀) (hz : j₀≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailR j₀ H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailR,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,width,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,width,endWeight] at ht hu ⊢
  omega

theorem tail_kernelR (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=j₀) (hz : j₀≤z)
    (r : ℕ) : tailBoxC E a w z r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailR j₀ H a w z r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productR hh hb hu ht hz).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productR hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumR (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=j₀) (hz : j₀≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-j₀) (r-width H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelR hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailR,tail_sizeC,tail_sizeC] at hg
  exact hg

def incrementR (j₀ a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-j₀) q t).card

theorem view_incrementR (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=j₀) (hz : j₀≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementR j₀ a w z H.totalDegree (idx H) (width H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-j₀) (width H) t).card≤(rowC a w z 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumR hp hh hb hu ht hz t
  have h₂ := tail_rank_sumR hp hh hb hu ht hz (t+1)
  have he := row_splitC a w z 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementR
  omega

theorem roof_incrementR (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=j₀) (hz : j₀≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementR j₀ a w z H.totalDegree (idx H) (width H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementR hp hh hb hu ht hz t).1,mul_add]

end Pine71.Clipped
end
end

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]

theorem interpolateR (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel
end
end
end UnitRillRoof
end
