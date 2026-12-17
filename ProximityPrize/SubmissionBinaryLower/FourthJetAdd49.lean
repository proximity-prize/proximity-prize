import ProximityPrize.SubmissionBinaryLower.FourthJetMark49
import ProximityPrize.SubmissionBinaryLower.Sphere51Root
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {n B:ℕ} (a:Core g n) (p:Forest g B)
def mark (p:Forest g B) (n w:ℕ):ℕ:=if [0]∈p.deck.keys then w else 9425*n+w
def singleton (L:Type) [Field L] (v:ℕ) (h:9000≤ v):Deck L:=
  ⟨{[0]},fun _=>v,by simp,fun _ _=>h⟩
def boost (p:Forest g B) (n w:ℕ) (hw:9000≤ w):Deck L:=
  p.deck.overlay (singleton L (mark p n w) (by unfold mark;split_ifs<;> omega))

variable (w:ℕ) (hw:9000≤ w)
theorem boost_key:[0]∈(boost p n w hw).keys:=
  Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))

include a in
theorem boost_wt:(boost p n w hw).wt [0]=9425*n+w:=by
  by_cases z:[0]∈p.deck.keys
  · simp [boost,Deck.overlay,singleton,mark,z,a.key_head p z]
  simp [boost,Deck.overlay,singleton,mark,z]

theorem boost_higher (z:L) (v:[0,z]∈(boost p n w hw).keys):
    [0,z]∈p.deck.keys∧(boost p n w hw).wt [0,z]=p.deck.wt [0,z]:=by
  have h:[0,z]∈p.deck.keys:=by simpa [boost,Deck.overlay,singleton] using v
  exact ⟨h,by simp [boost,Deck.overlay,singleton,h]⟩

include a in
theorem boost_earn (s:g.Sect B):
    (boost p n w hw).reward s.P=9425*s.r+(if s.P.eval 0=0 then w else 0) ∧
    (boost p n w hw).count s.P+(if s.P.eval 0=0 then n else 0)≤
      s.r+(if s.P.eval 0=0 then 1 else 0):=by
  have k:=p.count s
  constructor
  · rw [boost,Deck.overlay_reward,p.reward]
    simp only [singleton,Deck.reward,Finset.sum_singleton,Core.single]
    split_ifs with z
    · by_cases h:0< n
      · rw [mark,ite_eq_left (a.head_mem p s z h)]
      unfold mark;split_ifs<;> omega
    rfl
  by_cases v:s.P.eval 0=0
  · by_cases h:0< n
    · have eq:(boost p n w hw).keys=p.deck.keys:=by
        simp [boost,Deck.overlay,singleton,a.head_mem p s v h]
      rw [Deck.count,eq,ite_eq_left v,ite_eq_left v]
      exact a.head_count p s v h
    have q:=Deck.overlay_count p.deck (singleton L (mark p n w) (by unfold mark;split_ifs<;> omega)) s.P
    simp only [singleton,Deck.count,Finset.sum_singleton,Core.single] at q
    rw [boost,ite_eq_left v,ite_eq_left v]
    simp only [Deck.count,singleton]
    rw [Deck.count] at k
    rw [ite_eq_left v] at q
    omega
  apply le_trans (Nat.add_le_add_right (Deck.overlay_count _ _ _) _)
  simp only [singleton,Deck.count,Finset.sum_singleton,Core.single,ite_eq_right v,add_zero]
  exact k

include a in
theorem boost_cost [Infinite L] (hn:g.h≠0) (m:Measure L) (f:Factors g m):
    5*(boost p n w hw).cost+9425^2*profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b ≤
      9425^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(9425*n*w)):=by
  rw [boost,Deck.overlay_cost,p.cost]
  have z:=p.budget51 f
  simp only [singleton,Deck.cost,Finset.sum_singleton]
  by_cases h:[0]∈p.deck.keys
  · rw [ite_eq_left h,a.key_head p h,mark,ite_eq_left h]
    linarith
  rw [ite_eq_right h,mark,ite_eq_right h]
  by_cases b:n=0
  · rw [b];simp;linarith
  have e:p.Empty:=fun s k=>h (a.head_mem p s k (by omega))
  linarith [p.budget_empty51 f e hn a.pf a.ph a.top]
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
