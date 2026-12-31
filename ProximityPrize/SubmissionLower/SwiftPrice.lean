import ProximityPrize.SubmissionLower.PriceKernel7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace PriceSprint

private theorem eq_add (x y : Nat) : Nat.add x y = x+y := rfl
private theorem eq_sub (x y : Nat) : Nat.sub x y = x-y := rfl
private theorem eq_mul (x y : Nat) : Nat.mul x y = x*y := rfl
private theorem eq_div (x y : Nat) : Nat.div x y = x/y := rfl
private theorem eq_mod (x y : Nat) : Nat.mod x y = x%y := rfl
private theorem eq_ble (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact iff_of_eq Nat.ble_eq
private theorem eq_beq (x y : Nat) : Nat.beq x y = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact iff_of_eq Nat.beq_eq

def earnN (x : Quote) (a : Lot) :=
  let dt := Nat.sub a.stop x.time
  match Nat.beq a.steps 0 with
  | true => Nat.mul (Nat.div (Nat.mul a.weight dt) 100000000) (x.rate a.slot)
  | false =>
    let z := x.one a.slot
    match Nat.beq z 0 with
    | true => 0
    | false =>
      let y := Nat.div (Nat.sub (Nat.mul z (Nat.mul (Nat.add a.steps 1) dt)) 1) a.denom
      let r := match Nat.ble a.steps y with | true => a.steps | false => y
      Nat.div (Nat.mul (Nat.mul x.size a.weight) r) a.steps
theorem earn_eq (x : Quote) (a : Lot) : earnN x a = x.earned a := by
  unfold earnN Quote.earned Quote.steps
  simp only [eq_mul,eq_sub,eq_add,eq_div,eq_beq,eq_ble]
  by_cases h : a.steps = 0
  · simp [h]
  by_cases hz : x.one a.slot = 0
  · simp [hz,h]
  simp only [h,hz,decide_false,↓reduceIte]
  split
  next ht =>
    rw [decide_eq_true_eq] at ht
    rw [Nat.min_eq_left ht]
  next ht =>
    rw [decide_eq_false_iff_not] at ht
    rw [Nat.min_eq_right (by omega)]

def pay (x : Quote) : List Lot → Nat → Bool
  | [],q => Nat.ble 10000000000000000 q
  | a::r,q =>
    match Nat.ble 10000000000000000 q with
    | true => true
    | false => match Nat.ble a.stop x.time with
      | true => pay x r q
      | false => pay x r (Nat.add q (earnN x a))

theorem pay_eq (x : Quote) (r : List Lot) (q : Nat) :
    pay x r q = decide (10000000000000000 ≤ q+(r.map (Quote.earned x)).sum) := by
  induction r generalizing q with
  | nil => simp [pay,eq_ble]
  | cons a r ih =>
    rw [pay,List.map_cons,List.sum_cons,←Nat.add_assoc,eq_ble,eq_ble]
    by_cases h : 10000000000000000 ≤ q
    · simp [h,show 10000000000000000 ≤ q+Quote.earned x a + (r.map (Quote.earned x)).sum by omega]
    by_cases ht : a.stop ≤ x.time
    · have he : Quote.earned x a = 0 := by
        simp [Quote.earned,Quote.steps,Nat.sub_eq_zero_of_le ht]
      simp [ht,h,he,ih]
    simp [ht,h,eq_add,earn_eq,ih]


def leaf (m : Sheet) (p : Part) (k v y : Nat) : Bool :=
  m.vacant p k || (m.legal p k v y &&
    let x := (m.ticket p k v y).quote m.law.hi
    pay x m.rate.lots (Nat.mul m.rate.main x.q))

theorem leaf_eq (m : Sheet) (p : Part) (k v y : Nat) :
    leaf m p k v y = m.leaf p k v y := by
  simp only [leaf,Sheet.leaf,pay_eq,Sheet.earned,Quote.score,eq_mul]
  rfl

def run (m : Sheet) (s : Script) : Nat → Part → Nat → Bool
  | 0,_,_ => false
  | n+1,p,i =>
    let c := s.op i
    let t := Nat.mod c 4
    match Nat.beq t 0 with
    | true => leaf m p s.kind (SheetLimit m.book p.tag s.kind (Nat.div c 4)) (s.root i)
    | false =>
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) &&
        run m s n (m.child p s.kind t false) (Nat.add i 1)) &&
        run m s n (m.child p s.kind t true) (Nat.add i (Nat.div c 4))

theorem run_eq (m : Sheet) (s : Script) (n : Nat) (p : Part) (i : Nat) :
    run m s n p i = s.check m n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [run,Script.check]
    simp only [eq_beq,eq_mod,eq_div,eq_add,leaf_eq,ih]
    by_cases h : s.op i%4=0 <;> simp [h]

def good (m : Sheet) (s : Script) := run m s 30 (m.beginAt s) 0
theorem fits (m : Sheet) (s : Script) : good m s = s.fits m := run_eq .. 
def branch (s : Script) (m : Sheet) : List Bool → Nat → Part → Nat → Bool
  | [], n, p, i => run m s n p i
  | _::_, 0, _, _ => false
  | r::rs, n+1, p, i =>
    let c := s.op i
    let t := c%4
    if t=0 then r || run m s (n+1) p i
    else decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) &&
      branch s m rs n (m.child p s.kind t r) (if r then i+c/4 else i+1)


theorem branch_eq (s : Script) (m : Sheet) (rs : List Bool) (n : Nat) (p : Part) (i : Nat) :
    branch s m rs n p i = s.branch m rs n p i := by
  induction rs generalizing n p i with
  | nil => exact run_eq ..
  | cons r rs ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [branch,Script.branch,run_eq,ih]
end PriceSprint
end Iris71.Certificate.Corridor.Auction
