import ProximityPrize.SubmissionLower.BevelLine
import ProximityPrize.SubmissionLower.BevelPower
set_option linter.all false
set_option Elab.async false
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

-- [ag1 esp_fastline_nat: fastLine]
private theorem fl_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fl_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fl_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fl_div (a b : ℕ) : Nat.div a b = a / b := rfl

private def flRowNum (a b c d e f n : ℕ) : ℕ :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  let t1 := Nat.mul (Nat.mul (Nat.mul 60 n) a) d
  let t2 := Nat.mul (Nat.mul (Nat.mul 30 s) b) d
  let t3 := Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))
  let t4 := Nat.mul (Nat.mul g b) f
  let t5 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f
  let pos := Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5
  let neg := Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c))
  Nat.sub pos neg

private theorem flRowNum_eq (a b c d e f n : ℕ) :
    flRowNum a b c d e f n = rowNumerator a b c d e f n := rfl

private def flTicketRow (n v f2 a b x r : ℕ) : ℕ :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let d := Nat.sub t (Nat.mul 2 q)
  let q1 := Nat.add q 1
  let m1 := Nat.div (Nat.sub (Nat.add n 3) r) 4
  let m2 := Nat.add (Nat.div q v) 1
  let k := match Nat.ble m1 m2 with | true => m1 | false => m2
  flRowNum a b 4 (Nat.mul q1 d) (Nat.mul v (Nat.add d (Nat.mul 2 q1))) f2 k

private theorem flTicketRow_eq (n v x r : ℕ) :
    flTicketRow n v (2 * v ^ 2) ((r / 2 + 1) * ((r + 1) / 2 + 1)) (2 * (r / 2 + 1 + ((r + 1) / 2 + 1))) x r =
    ticketRow n v x r := by
  unfold flTicketRow ticketRow
  dsimp only
  rw [flRowNum_eq]
  simp only [fl_add, fl_mul, fl_sub, fl_div]
  congr 1
  cases hq : Nat.ble ((n + 3 - r) / 4) ((x - v * r) / 4 / v + 1)
  · have hlt : ¬ (n + 3 - r) / 4 ≤ (x - v * r) / 4 / v + 1 := fun h => by
      rw [Nat.ble_eq.mpr h] at hq; exact Bool.false_ne_true hq.symm
    exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp hq)).symm

private def flSpan (n v f2 x : ℕ) : ℕ :=
  Nat.div
    (Nat.add
      (Nat.add (flTicketRow n v f2 1 4 x 0) (flTicketRow n v f2 4 8 x 2))
      (Nat.add (flTicketRow n v f2 2 6 x 1) (flTicketRow n v f2 6 10 x 3)))
    60

private theorem flSpan_eq2 (n x : ℕ) : flSpan n 2 8 x = fastSpan n 2 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 2 x 0, ← flTicketRow_eq n 2 x 1, ← flTicketRow_eq n 2 x 2, ← flTicketRow_eq n 2 x 3]
  rfl

private theorem flSpan_eq1 (n x : ℕ) : flSpan n 1 2 x = fastSpan n 1 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 1 x 0, ← flTicketRow_eq n 1 x 1, ← flTicketRow_eq n 1 x 2, ← flTicketRow_eq n 1 x 3]
  rfl

def fastLine (a w y m : ℕ) :=
  let base := Nat.add m w
  let a1 := Nat.add a 1
  Nat.sub (flSpan y 2 8 (Nat.sub (Nat.add base y) a1)) (flSpan y 1 2 (Nat.sub base a1))

theorem fastLine_eq (a w y m : ℕ) : fastLine a w y m = baseLine a w y m := by
  unfold fastLine
  dsimp only
  simp only [fl_add, fl_sub, flSpan_eq2, flSpan_eq1]
  rw [fastSpan_eq (by decide : 0<2), fastSpan_eq (by decide : 0<1), ← line_eq,
    Nat.add_sub_cancel]

end Aster71.Bevel
end
end
