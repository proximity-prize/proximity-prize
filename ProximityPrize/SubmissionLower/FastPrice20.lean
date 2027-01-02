import ProximityPrize.SubmissionLower.TwinSoftRule20

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000

namespace ahk.Certificate.a9e.a9c
namespace FastPrice20

private def bindNat (v : Nat) (f : Nat → Bool) : Bool :=
  Nat.casesOn (Nat.add v 1) (f 0) f

private theorem bindNat_eq (v : Nat) (f : Nat → Bool) : bindNat v f = f v := rfl

private def axisLegal (law : af2) (w : Span) (b : Bounds) (v : Nat) : Bool :=
  decide ((v % 16 = 0 ∧ v/16=0) ∨
    (0 < v % 16 ∧ v % 16 ≤ 10 ∧
     b.first^2 ≤ 4*law.tax.A 0*b.z ∧ (v/16)^2 ≤ 4*law.tax.A (v%16)*b.z ∧
     w.r*b.tick ≤ law.tax.C))

private def leaf (test : bGG → Bool) (m : avX) (k x y lo hi z v root : Nat) : Bool :=
  let w := {m.row y with start := m.tick x, time := m.tick y}
  let b := m.dQN z
  if k ≤ 3 then test (m.law.fixed k w)
  else if k < 9 then
    !b.possible w || (axisLegal m.law w b v && test (m.law.ga8 w b (v%16) (v/16)))
  else
    let top := min hi (w.cap k)
    decide (top < lo) || (m.law.roots w k lo top v root &&
      test (m.law.nVs w k lo top v root))

private theorem leaf_eq (test : bGG → Bool) (m : avX)
    (ht : ∀ x, test x = m.j4o x) (p : Part) (k v root : Nat) :
    leaf test m k p.i p.j p.lo p.hi p.tag v root = m.leaf p k v root := by
  by_cases h₁ : k ≤ 3
  · simp only [leaf, avX.leaf, avX.aA8, avX.a7W, avX.ticket,
      if_pos h₁, Bool.false_or, Bool.true_and, avX.aEe, ht]
  by_cases h₂ : k < 9
  · simp only [leaf, avX.leaf, avX.aA8, avX.a7W, avX.ticket,
      if_neg h₁, if_pos h₂, avX.aEe, axisLegal, ht] <;> rfl
  · simp only [leaf, avX.leaf, avX.aA8, avX.a7W, avX.ticket,
      if_neg h₁, if_neg h₂, avX.aEe, avX.top, ht] <;> rfl

private def run (test : bGG → Bool) (m : avX) (s : Script) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, x, y, lo, hi, z, i =>
    bindNat (s.op i) fun c =>
    let t := c % 4
    let k := s.kind
    if t = 0 then leaf test m k x y lo hi z (pPY m.dQN z k (c/4)) (s.root i)
    else if t = 1 then
      bindNat ((x+y)/2) fun j =>
        run test m s n x j lo hi z (i+1) && run test m s n j y lo hi z (i+c/4)
    else if k < 9 then
      let b := m.dQN z
      (decide (3 < k ∧ b.l ≠ 0) &&
        bindNat b.l (fun l => run test m s n x y lo hi l (i+1))) &&
        bindNat b.r (fun r => run test m s n x y lo hi r (i+c/4))
    else
      let top := min hi ((m.row y).cap k)
      bindNat top fun top =>
      bindNat ((lo+top)/2) fun a =>
        run test m s n x y lo a z (i+1) && run test m s n x y a top z (i+c/4)

private theorem span_cap (w : Span) (x y k : Nat) :
    ({w with start := x, time := y} : Span).cap k = w.cap k := by
  cases w
  rfl

private theorem run_eq (test : bGG → Bool) (m : avX) (s : Script)
    (ht : ∀ x, test x = m.j4o x) (n : Nat) (p : Part) (i : Nat) :
    run test m s n p.i p.j p.lo p.hi p.tag i = s.check m n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [run, bindNat_eq, Script.check]
    by_cases h₀ : s.op i % 4 = 0
    · simpa only [if_pos h₀] using leaf_eq test m ht p s.kind
        (pPY m.dQN p.tag s.kind (s.op i/4)) (s.root i)
    simp only [if_neg h₀]
    by_cases h₁ : s.op i % 4 = 1
    · simp only [if_pos h₁, bindNat_eq, ← ih, avX.child, h₁, true_or,
        decide_true, Bool.true_and, Bool.false_eq_true, if_false, if_true] <;> rfl
    simp only [if_neg h₁, false_or]
    by_cases hk : s.kind < 9
    · have nk : ¬ 9 ≤ s.kind := Nat.not_le.mpr hk
      simp only [if_pos hk, nk, false_or, bindNat_eq, ← ih, avX.child,
        if_neg h₁, h₁, Bool.false_eq_true, if_false, if_true] <;> rfl
    · have nk : 9 ≤ s.kind := Nat.le_of_not_lt hk
      simp only [if_neg hk, bindNat_eq, ← ih, avX.child, if_neg h₁, h₁, nk, true_or,
        decide_true, Bool.true_and, Bool.false_eq_true, if_true, if_false, avX.top, avX.aEe, span_cap] <;> rfl

theorem fits {s : Script} {m : avX}
    (h : run m.j4o m s 30 0 m.n 15000000 (2*(m.row m.n).C) s.first 0 = true) :
    s.fits m = true :=
  (run_eq m.j4o m s (fun _ => rfl) 30 (m.hHU s) 0).symm.trans h

end FastPrice20
end ahk.Certificate.a9e.a9c
