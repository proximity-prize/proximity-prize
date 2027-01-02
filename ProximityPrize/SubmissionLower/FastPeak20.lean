import ProximityPrize.SubmissionLower.RouteFixed20
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual

private def foldPeak20 (v : Nat) (f : Nat → Bool) : Bool := Nat.casesOn (Nat.add v 1) (f 0) f
private theorem foldPeak20_eq (v : Nat) (f : Nat → Bool) : foldPeak20 v f = f v := rfl

private def law20 (p : af2) (w : Span) (b : Bounds) (v : Nat) :=
  decide ((v % 16 = 0 ∧ v/16=0) ∨
      (0 < v % 16 ∧ v % 16 ≤ 10 ∧
       b.first^2 ≤ 4*p.tax.A 0*b.z ∧ (v/16)^2 ≤ 4*p.tax.A (v%16)*b.z ∧
       w.r*b.tick ≤ p.tax.C))

namespace aAy.hHR
private def spot20 (m : hHR) (x y z v : Nat) : Bool :=
  let w := {m.ag9.row y with start := m.ag9.tick x, time := m.ag9.tick y}
  let b := m.ag9.dQN z
  let c := m.flags z
  let p := m.ag9.law
  let u := p.hi
  let a := p.ga8 w b (v%16) (v/16)
  let q := extend (a.quote u) (max b.g («over» (times b.G a.q) (u*500000))) b.G
  (!b.possible w ||
    (decide (w.time < c / 16) ||
     (c.testBit 3 && m.hL6 && decide (w.time ≤ 900001)) ||
     (c.testBit 1 && decide (w.J < b.J)) ||
     (c.testBit 2 && decide (w.J < b.H)))) ||
      (law20 p w b v && decide (10000000000000000 ≤ score q m.ag9.rate))

private theorem spot20_eq (m : hHR) (p : Part) (k v y : Nat) (hk : 3 < k ∧ k < 9) :
    spot20 m p.i p.j p.tag v = m.leaf p k v y := by
  have hn : ¬(9 ≤ k ∧ k ≤ 11) := fun h => Nat.not_le.mpr hk.2 h.1
  have hl : ¬ k ≤ 3 := Nat.not_le.mpr hk.1
  have hb : decide (3 < k ∧ k < 9) = true := decide_eq_true hk
  simp only [spot20,leaf,aA8,avX.aA8,avX.a7W,bid,agx,avX.ticket,
    if_neg hl,if_pos hk.2,if_pos hk,if_neg hn,hb,Bool.true_and]
  rfl

private def fastLoop20 (m : hHR) (s : Script) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | n+1,x,y,z,i =>
    foldPeak20 (s.op i) fun c =>
    let t := c%4
    if t=0 then spot20 m x y z (c/4)
    else
      let middle := (x+y)/2
      let b := m.ag9.dQN z
      let check := decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ b.l ≠ 0)
      let left := if t=1 then foldPeak20 middle (fun j => fastLoop20 m s n x j z (i+1))
                  else foldPeak20 b.l (fun u => fastLoop20 m s n x y u (i+1))
      let right := if t=1 then foldPeak20 middle (fun j => fastLoop20 m s n j y z (i+c/4))
                   else foldPeak20 b.r (fun u => fastLoop20 m s n x y u (i+c/4))
      (check && left) && right

private theorem fastLoop20_eq (m : hHR) (s : Script) (hk : 3 < s.kind ∧ s.kind < 9)
    (n : Nat) (p : Part) (i : Nat) :
    fastLoop20 m s n p.i p.j p.tag i = run m s n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [fastLoop20,run,foldPeak20_eq,← ih,← ih,
      ← spot20_eq m p s.kind _ _ hk]
    simp only [avX.child,if_pos hk.2,foldPeak20_eq]
    by_cases ht : s.op i%4=1
    · simp only [if_pos ht] <;> rfl
    · simp only [if_neg ht] <;> rfl

theorem peakFits20 {m : hHR} {s : Script}
    (hk : 3 < s.kind ∧ s.kind < 9)
    (h : fastLoop20 m s 30 0 m.ag9.n s.first 0 = true) : m.fits s = true := by
  rw [fits,← fastLoop20_eq m s hk]
  exact h

end aAy.hHR
end ahk.Certificate.a9e.a9c
end
