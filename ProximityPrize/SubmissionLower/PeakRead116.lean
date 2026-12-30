import ProximityPrize.SubmissionLower.PeakKernel7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
namespace Program
private def bind115 (x : Nat) (f : Nat → Bool) : Bool :=
  Nat.casesOn x (f 0) (fun n => f n.succ)

private theorem bind115_eq (x : Nat) (f : Nat → Bool) : bind115 x f = f x := by
  cases x <;> rfl

private def earn116 (x : Quote) (a : Lot) : Nat :=
  let unpaid := Nat.sub a.stop x.time
  let segment := Nat.mul (x.one a.slot) unpaid
  if a.steps < 100 then
    if a.steps = 0 then Nat.mul (Nat.div (Nat.mul a.weight unpaid) 100000000) (x.rate a.slot)
    else
      let n := Nat.sub (Nat.mul (x.one a.slot) (Nat.mul (Nat.add a.steps 1) unpaid)) 1
      Nat.div (Nat.mul (Nat.mul x.size a.weight) (min a.steps (Nat.div n a.denom))) a.steps
  else
    let t := Nat.sub a.steps 100
    let amount :=
      if Nat.mul (Nat.sub 100 t) a.denom < Nat.mul 100 segment then a.denom
      else if Nat.mul t a.denom < Nat.mul 100 segment then segment else 0
    Nat.div (Nat.mul (Nat.mul x.size a.weight) amount) a.denom

private theorem earn116_eq (x : Quote) (a : Lot) : earn116 x a = earned x a := by rfl

private def total115 (x : Quote) : List Lot → Nat
  | [] => 0
  | a::l => Nat.add (earn116 x a) (total115 x l)

private theorem total115_eq (x : Quote) (l : List Lot) :
    total115 x l = (l.map (earned x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total115, earn116_eq, ih, List.map_cons, List.sum_cons];rfl

private def leaf115 (m : Program) (p : Part) (k v y : Nat) : Bool :=
  m.vacant p k || (m.sheet.legal p k v y &&
    let x := m.bid p k v y
    Nat.ble 10000000000000000 (Nat.add (Nat.mul m.sheet.rate.main x.q) (total115 x m.sheet.rate.lots)))

private theorem leaf115_eq (m : Program) (p : Part) (k v y : Nat) :
    m.leaf115 p k v y = m.leaf p k v y := by
  simp only [leaf115, leaf, score, total115_eq]
  rfl

def run115 (m : Program) (s : Script) : Nat → Part → Nat → Bool
  | 0, _, _ => false
  | n+1,p,i =>
    bind115 p.i fun a => bind115 p.j fun b =>
    bind115 p.lo fun l => bind115 p.hi fun h => bind115 p.tag fun g =>
    let p : Part := ⟨a,b,l,h,g⟩
    bind115 i fun i => bind115 (s.op i) fun c =>
    let t := c%4
    if t=0 then m.leaf115 p s.kind (c/4) (s.root i)
    else
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.sheet.book p.tag).l ≠ 0) &&
        m.run115 s n (m.sheet.child p s.kind t false) (i+1)) &&
        m.run115 s n (m.sheet.child p s.kind t true) (i+c/4)

theorem run115_eq (m : Program) (s : Script) (n : Nat) (p : Part) (i : Nat) :
    m.run115 s n p i = m.run s n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    simp only [run115, bind115_eq, run, leaf115_eq, ih]

def fits115 (m : Program) (s : Script) := m.run115 s 30 (m.sheet.beginAt s) 0

theorem via115 {m : Program} {s : Script} (h : m.fits115 s = true) : m.fits s = true := by
  unfold fits115 at h
  rw [run115_eq] at h
  exact h

end Program
end Iris71.Certificate.Corridor.Auction.Peak
