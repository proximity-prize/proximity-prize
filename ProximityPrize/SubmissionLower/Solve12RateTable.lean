import ProximityPrize.SubmissionLower.Solve12RetargetDirect

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Koala6979.Solve12.Retarget

open K1_13 (Shape InBox)
open Part41 (bank)
open Proof07 (Eligible)

structure Plan where
  m : ℕ
  u : ℕ
  p : ℕ
  vector : Shape
  cut : Shape
  discount : ℕ
  delayCut : ℕ

inductive Rule where
  | plain
  | volume (k stop : ℕ)
  | individual (e stop : ℕ)
  | exceptional

def ordinary (q : Plan) (x : Shape) : Prop :=
  let e := proposed x q.discount q.delayCut
  DelayTest x q.discount q.delayCut e ∧ Upper x q.cut q.p q.u e q.vector

instance (q : Plan) (x : Shape) : Decidable (ordinary q x) := by
  unfold ordinary
  infer_instance

def ruleAt (q : Plan) (x : Shape) : Rule → Prop
  | .plain => ordinary q x
  | .volume k stop => ShapeVolume.Test source q.u k stop x ∧ k < 766
  | .individual e stop => 11 ≤ e ∧ ShapeVolume.EarlyTest source (e-1) stop x ∧ Upper x q.cut q.p q.u e q.vector
  | .exceptional => Upper x q.cut q.p q.u 12 q.vector

instance (q : Plan) (x : Shape) (r : Rule) : Decidable (ruleAt q x r) := by
  cases r with
  | plain => exact inferInstanceAs (Decidable (ordinary q x))
  | volume => unfold ruleAt ShapeVolume.Test; infer_instance
  | individual => unfold ruleAt ShapeVolume.EarlyTest; infer_instance
  | exceptional => unfold ruleAt; infer_instance

def row (q : Plan) (rule : Shape → Rule) (b j : ℕ) : Prop :=
  (j ≤ 2*b → Lower ⟨b,j,0⟩ q.p q.u q.vector) ∧
  (3 ≤ j → j ≤ 2*b+j/3 → (ordinary q ⟨b,j,j/3⟩ ∨
    ∀ t : Fin (j/3+1), 0 < t.val → j ≤ 2*b+t.val → ruleAt q ⟨b,j,t.val⟩ (rule ⟨b,j,t.val⟩)))

instance (q : Plan) (rule : Shape → Rule) (b j : ℕ) : Decidable (row q rule b j) := by
  unfold row
  infer_instance

theorem forShape (q : Plan) (rule : Shape → Rule)
    (table : ∀ b j, 1 ≤ b → 2 ≤ j → b+5*j < q.m → row q rule b j)
    {x : Shape} (hx : Eligible bank x) (hw : weight x < q.m) :
    (x.t = 0 → Lower x q.p q.u q.vector) ∧
    (0 < x.t → ordinary q x ∨ ruleAt q x (rule x)) := by
  obtain ⟨b,j,t⟩ := x
  obtain ⟨_,hb,hj,ht,hfit⟩ := hx
  obtain ⟨h0,h1⟩ := table b j hb hj hw
  refine ⟨?_,?_⟩
  · intro hz
    change t = 0 at hz
    subst t
    exact h0 (by simpa using hfit)
  · intro hpos
    have h3 : 3 ≤ j := by change 0 < t at hpos; change 3*t ≤ j at ht; omega
    have ht' : t ≤ j/3 := by change 3*t ≤ j at ht; omega
    rcases h1 h3 (by change j ≤ 2*b+t at hfit; omega) with ho | he
    · left
      let x : Shape := ⟨b,j,t⟩
      let y : Shape := ⟨b,j,j/3⟩
      let e := proposed x q.discount q.delayCut
      change DelayTest y q.discount q.delayCut e ∧ Upper y q.cut q.p q.u e q.vector at ho
      change DelayTest x q.discount q.delayCut e ∧ Upper x q.cut q.p q.u e q.vector
      have hbox : InBox x y := ⟨le_rfl,le_rfl,ht'⟩
      exact ⟨ho.1, upper_of_box (x := x) (x' := y) hpos hbox ht rfl rfl ho.2⟩
    · exact Or.inr (he ⟨t,Nat.lt_succ_of_le ht'⟩ hpos hfit)

def plainRule (_ : Shape) : Rule := .plain

end Koala6979.Solve12.Retarget
