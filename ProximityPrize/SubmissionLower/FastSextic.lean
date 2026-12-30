import ProximityPrize.SubmissionLower.SexticPage

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000

namespace Iris71.Geo.Radial.Sextic.Page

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

private theorem ltN (x y : ℕ) : Nat.ble (Nat.add x 1) y = decide (x<y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.ble_eq,decide_eq_true_iff];rfl
private theorem leN (x y : ℕ) : Nat.ble x y = decide (x≤y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.ble_eq,decide_eq_true_iff]

private theorem eqN (x y : ℕ) : Nat.beq x y = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,decide_eq_true_iff]

private def branchN (p : Bool) (x y : ℕ) : ℕ := match p with
  | true => x
  | false => y

private theorem branchN_eq (p : Bool) (x y : ℕ) :
    branchN p x y = if p then x else y := by cases p <;> rfl

private def upN (x y : ℕ) := Nat.div (Nat.sub (Nat.add x y) 1) y

private def stampN (a : Page) (D T m l : ℕ) : Bool :=
  let q := upN (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add 9861 a.top) 1000) D)
    (Nat.sub (Nat.pow 1024 2) (Nat.pow l 2))) 10000)
    (Nat.mul (Nat.mul (Nat.mul 129 2130706433) m) (Nat.pow 1024 2))
  let y := Nat.sub 10000 q
  let K := mostN 8900 (upN (Nat.mul 10000 (Nat.add (Nat.mul 4000 10000) (Nat.mul 4001 y))) (Nat.pow y 2))
  let target := Nat.mul (Nat.mul (Nat.mul (Nat.mul a.M m) m) 1000) (Nat.pow 1024 2)
  let cross := Nat.mul (Nat.mul D T) (Nat.sub 1024 l)
  let edge := Nat.mul (Nat.mul (Nat.mul (Nat.add T 1) m) 1000) (Nat.pow 1024 2)
  Nat.ble (Nat.add D 1) 2130706433 && Nat.ble l 1024 && Nat.ble (Nat.add q 1) 10000 &&
    ((Nat.ble (Nat.add (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 2000 l))) edge) 1) target ||
      Nat.ble (Nat.add (Nat.add (Nat.mul cross (Nat.add (Nat.mul K 1024) (Nat.mul 1127 l))) (Nat.mul 3 edge)) 1) target) ||
     (Nat.ble q 680 && (Nat.ble (Nat.add 0 1) l &&
       Nat.ble (Nat.add (Nat.add (Nat.mul cross (Nat.add (Nat.mul 8900 (Nat.pow 1024 4))
         (Nat.mul (Nat.mul 4300 (Nat.pow l 3)) 1024))) (Nat.mul (Nat.mul 3 edge) (Nat.pow 1024 3))) 1)
         (Nat.add (Nat.mul target (Nat.pow 1024 3))
           (Nat.mul cross (Nat.add (Nat.add (Nat.mul (Nat.mul 5200 l) (Nat.pow 1024 3))
             (Nat.mul (Nat.mul 2100 (Nat.pow l 2)) (Nat.pow 1024 2))) (Nat.mul 1200 (Nat.pow l 4))))))))

private theorem andN (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_iff]

private theorem stampN_eq (a : Page) (D T m l : ℕ) :
    stampN a D T m l = a.stampTest D T m l := by
  unfold stampN stampTest
  simp only [mostN_eq,ltN,leN,andN] <;> rfl

private def slotN (a : Page) (i j m δ l : ℕ) : ℕ :=
  let x := Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j
  let y := Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)
  let g := leastN (Nat.add y (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))
  let D := Nat.add x (Nat.mul 5 g)
  let T := Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub g i))) (Nat.mul a.lo (Nat.sub i g))
  branchN (stampN a D T (Nat.add (Nat.add a.cut m) 1) l)
    (branchN (Nat.beq l 0) 0 (Nat.add (Nat.mul (Nat.mul (Nat.mul D T) l) l)
      (Nat.mul (Nat.add T 1) (Nat.pow 1024 2)))) reject

private theorem slotN_eq (a : Page) (i j m δ l : ℕ) :
    slotN a i j m δ l = a.slot i j m δ l := by
  simp only [slotN,slot,leastN_eq,branchN_eq,eqN,decide_eq_true_eq,stampN_eq] <;> rfl

private def jumpN (z p : ℕ) :=
  let w := Nat.div z 2048
  let u := Nat.mod w 8
  branchN (Nat.beq w 1) 1 (branchN (Nat.beq u 7) (Nat.div w 8)
    (Nat.add (Nat.mul (Nat.div w 8) 2048) (branchN (Nat.beq u 6) 0
      (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 (Nat.mod z 2048)) 1) p) u))))

private theorem jumpN_eq (z p : ℕ) : jumpN z p = advance z p := by
  simp only [jumpN,advance,eqN,branchN_eq,decide_eq_true_eq] <;> rfl

private def capN (a : Page) (i : ℕ) := leastN (Nat.sub a.D (Nat.mul 6 i)) (Nat.div (Nat.sub a.W i) 2)
private theorem capN_eq (a : Page) (i : ℕ) : capN a i = min (a.D-6*i) ((a.W-i)/2) := by
  rw [capN,leastN_eq];rfl
private def scanN (a : Page) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,p =>
    let cap := Nat.sub (capN a i) j
    let δ := leastN cap (Nat.div (Nat.sub (Nat.mul a.τ (Nat.add m a.step)) 1) a.c)
    branchN (Nat.beq z 1) (slotN a i j m cap 0)
      (Nat.add (Nat.mul a.step (slotN a i j m δ (Nat.mod z 2048)))
        (scanN a i j n (Nat.add m a.step) (jumpN z p) (Nat.mod z 2048)))

private theorem scanN_eq (a : Page) (i j n m z p : ℕ) :
    scanN a i j n m z p = a.scan i j n m z p := by
  induction n generalizing m z p with
  | zero => rfl
  | succ n ih =>
    simp only [scanN,scan,capN_eq,leastN_eq,branchN_eq,eqN,decide_eq_true_eq,
      slotN_eq,ih,jumpN_eq] <;> rfl

private def rowN (a : Page) (i : ℕ) : ℕ → List ℕ → ℕ
  | j,[] => branchN (Nat.ble (Nat.add (capN a i) 1) j) 0 reject
  | j,z::zs =>
    let nx := leastN a.di (Nat.sub a.stop i)
    let ny := leastN a.dj (Nat.sub (Nat.add (capN a i) 1) j)
    Nat.add (Nat.mul (Nat.mul (scanN a i j 144 0 z 0) nx) ny)
      (rowN a i (Nat.add j a.dj) zs)

private theorem rowN_eq (a : Page) (i j : ℕ) (w : List ℕ) :
    rowN a i j w = a.row i j w := by
  induction w generalizing j with
  | nil => simp only [rowN,row,capN_eq,ltN,branchN_eq,decide_eq_true_eq]
  | cons z zs ih =>
    simp only [rowN,row,leastN_eq,capN_eq,scanN_eq,ih] <;> rfl

def rowsN (a : Page) : ℕ → List (List ℕ) → ℕ
  | _,[] => 0
  | i,z::zs => Nat.add (rowN a i 0 z) (rowsN a (Nat.add i a.di) zs)

private theorem rowsN_eq (a : Page) (i : ℕ) (w : List (List ℕ)) :
    rowsN a i w = a.rows i w := by
  induction w generalizing i with
  | nil => rfl
  | cons z zs ih => simp only [rowsN,rows,rowN_eq,ih] <;> rfl

theorem gatherN {a : Page} {i j v : ℕ} (w : List (List ℕ))
    (ht : a.rowsN i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
    a.Stamped i j v := by
  rw [rowsN_eq] at ht
  exact Stamped.gather w ht

end Iris71.Geo.Radial.Sextic.Page
