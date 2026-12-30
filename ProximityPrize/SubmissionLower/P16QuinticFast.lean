import ProximityPrize.SubmissionLower.P16QuinticCount

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000
section

namespace Pine71.Contact.JointSeed.Quintic.Fast
open Koala73.Geometry Koala73.Geometry.HalyardP16
private def leastN (a b : ℕ) := match Nat.ble a b with
  | true => a
  | false => b

private theorem leastN_eq (x y : ℕ) : leastN x y = min x y := by
  by_cases h : x≤y
  · rw [leastN,Nat.ble_eq.mpr h,min_eq_left h]
  · have hh : Nat.ble x y=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [leastN,hh,min_eq_right (by omega)]


private def mostN (a b : ℕ) := match Nat.ble a b with
  | true => b
  | false => a
private theorem mostN_eq (x y : ℕ) : mostN x y = max x y := by
  by_cases h : x≤y
  · rw [mostN,Nat.ble_eq.mpr h,max_eq_right h]
  · have hh : Nat.ble x y=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [mostN,hh,max_eq_left (by omega)]

private def lineN (m s n : ℕ) :=
  let j := leastN n (Nat.add (Nat.div m s) 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2
private theorem lineN_eq (m s n : ℕ) : lineN m s n = ramp m s n := by
  simp only [lineN,leastN_eq,ramp]
  <;> rfl
private def firstN (m n r f u : ℕ) :=
  let l := leastN n (Nat.add (leastN r (Nat.div u 3)) 1)
  let h := leastN n (mostN l (Nat.add (leastN f (Nat.div (Nat.sub u r) 2)) 1))
  let j := leastN n (mostN h (Nat.add (Nat.sub u (Nat.add f r)) 1))
  Nat.add (Nat.add (Nat.add (lineN m 4 l)
    (lineN (Nat.sub (Nat.sub m r) (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (lineN (Nat.sub (Nat.sub m (Nat.add f r)) (Nat.mul 2 h)) 2 (Nat.sub j h)))
    (lineN (Nat.sub (Nat.sub m u) j) 1 (Nat.sub n j))
private theorem firstN_eq (m n r f u : ℕ) : firstN m n r f u = clippedRamp m n r f u := by
  simp only [firstN,lineN_eq,leastN_eq,mostN_eq,clippedRamp]
  <;> rfl

private def revN (m z n r f u : ℕ) :=
  let l := leastN n (Nat.add (leastN r (Nat.div u 3)) 1)
  let h := leastN n (mostN l (Nat.add (leastN f (Nat.div (Nat.sub u r) 2)) 1))
  let j := leastN n (mostN h (Nat.add (Nat.sub u (Nat.add f r)) 1))
  Nat.add (Nat.add (Nat.add (lineN (Nat.sub m z) 2 l)
    (lineN (Nat.sub (Nat.sub (Nat.sub m z) r) l) 1 (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub (Nat.sub m z) (Nat.add f r))))
    (lineN (Nat.sub (Nat.sub (Nat.sub (Nat.add m n) 1) z) u) 1 (Nat.sub n j))
private theorem revN_eq (m z n r f u : ℕ) : revN m z n r f u = reverseRamp m z n r f u := by
  simp only [revN,lineN_eq,leastN_eq,mostN_eq,reverseRamp]
  <;> rfl
private theorem rev_zero (m z n r f u : ℕ) (hm : m≤z) (hn : m+n≤z+u+1) :
    reverseRamp m z n r f u = 0 := by
  have h (s n : ℕ) : ramp 0 s n = 0 := by simp [ramp]
  simp [reverseRamp, Nat.sub_eq_zero_of_le hm, show m+n-1-z-u=0 by omega,h]

private def backN (m z n r f u : ℕ) :=
  match Nat.ble m z && Nat.ble (Nat.add m n) (Nat.add (Nat.add z u) 1) with
  | true => 0
  | false => revN m z n r f u

private theorem backN_eq (m z n r f u : ℕ) : backN m z n r f u = reverseRamp m z n r f u := by
  unfold backN
  split
  next h =>
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    exact (rev_zero m z n r f u h.1 h.2).symm
  exact revN_eq ..

private def limN (b c s e : ℕ) :=
  leastN (leastN (leastN (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) e))
    (leastN (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) e)))
    (leastN (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
      (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) e) 3))
private theorem limN_eq (b c s e : ℕ) : limN b c s e = Tickets.limit b c s e := by
  simp only [limN,leastN_eq,Tickets.limit]
  <;> rfl

private def billN (i m b c d : ℕ) :=
  let g := Nat.add (Nat.add b c) d
  let s := Nat.sub (wt i) (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))
  let f := Nat.sub (lastTwo i) (Nat.add c d)
  let r := leastN (Nat.sub (third i) d) f
  let u := leastN (limN b c s r)
    (leastN (Nat.add (Nat.add s f) r) (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))
  let k := Nat.add m (Nat.mul 2 g)
  let n := Nat.sub (half i) g
  let l := leastN (Nat.sub (deg i) (half i)) n
  Nat.add (firstN m (Nat.sub (Nat.add (half i) 1) g) r f u)
    (Nat.sub (backN k (cap i) n r f u) (backN k (cap i) (Nat.sub n l) r f u))

private theorem billN_eq (i m b c d : ℕ) : billN i m b c d = rowBill i m b c d := by
  simp only [billN,firstN_eq,backN_eq,leastN_eq,limN_eq,rowBill,edgeFee,baseFee,tailLen]
  <;> rfl

def costN (i m d : ℕ) := subtotal i (clipped i (billN i m)) d
theorem cost_eq (i m d : ℕ) : costN i m d = subtotal i (demand i m) d := by
  rw [costN,show billN i m = rowBill i m by funext b c d;exact billN_eq ..];rfl
end Pine71.Contact.JointSeed.Quintic.Fast
end
