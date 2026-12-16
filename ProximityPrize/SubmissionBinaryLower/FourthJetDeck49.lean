import ProximityPrize.SubmissionBinaryLower.FourthJetCount49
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

namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Forest g B) (f:Factors g m)

def keys (p:Forest g B) (j:ℕ) : Finset (List L):=(p.S j).image (fun s=>s.key j)
def words (p:Forest g B):Finset (List L):=(Finset.range B).biUnion p.keys
def units (p:Forest g B) (k:List L):ℕ:=
  if h:∃s∈p.S (k.length-1),s.key (k.length-1)=k then h.choose.m (k.length-1) else 0
theorem units_eval (j:ℕ) (s:g.Sect B) (hs:s∈p.S j) : p.units (s.key j)=s.m j:=by
  unfold units; simp only [Sect.key_len,Nat.add_sub_cancel]
  have h:∃t∈p.S j,t.key j=s.key j:=⟨s,hs,rfl⟩
  rw [dif_pos h]
  exact h.choose.same_m s h.choose_spec.2

theorem mem {k:List L} (h:k∈p.words) : ∃j,∃s∈p.S j,s.key j=k:=by
  obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h
  exact ⟨j,Finset.mem_image.mp hj⟩

def deck (p:Forest g B):Deck L where
  keys:=p.words
  wt:=fun k=>9425*p.units k
  pos:=by
    intro k hk
    obtain ⟨j,s,_,rfl⟩:=p.mem hk
    intro h
    have e:=congrArg List.length h
    simp at e
  unit:=by
    intro k hk
    obtain ⟨j,s,hs,rfl⟩:=p.mem hk
    rw [p.units_eval _ _ hs]
    have :=(p.row j).pos s hs
    omega

theorem sum (F:List L→ℕ):
    (∑k∈p.deck.keys,F k)=∑j∈Finset.range B,∑s∈p.S j,F (s.key j):=by
  have dis:Set.PairwiseDisjoint ↑(Finset.range B) p.keys:=by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro k hk hl
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hk
    obtain ⟨t,_,e⟩:=Finset.mem_image.mp hl
    exact ne (by simpa using (congrArg List.length e).symm)
  change (∑k∈p.words,F k)=_
  rw [words,Finset.sum_biUnion dis]
  exact Finset.sum_congr rfl (fun j _=>Finset.sum_image (p.row j).inj)

theorem weight (j:ℕ) (s:g.Sect B) (hs:s∈p.S j):
    p.deck.wt (s.key j)=9425*s.m j:=congrArg (9425*·) (p.units_eval _ _ hs)

theorem cost :
    p.deck.cost=9425^2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2):=by
  rw [Deck.cost,p.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s hs=>by rw [p.weight j s hs,mul_pow])

theorem reward_at (t:g.Sect B) (j:ℕ):
    (∑s∈p.S j,if keyMatches (s.key j) t.P then p.deck.wt (s.key j) else 0)=9425*t.m j:=by
  by_cases z:0< t.m j
  · obtain ⟨s,hs,e⟩:=(p.row j).cover t z
    change s∈p.S j at hs
    rw [Finset.sum_eq_single_of_mem s hs,if_pos ((s.key_iff t _).mpr e.symm),
      p.weight _ _ hs,s.same_m t e]
    intro u hu ne
    refine if_neg (fun h=>ne ((p.row j).inj hu hs ?_))
    exact ((u.key_iff t j).mp h).symm.trans e.symm
  have h:t.m j=0:=by omega
  rw [h,mul_zero]
  apply Finset.sum_eq_zero
  intro s hs
  refine if_neg (fun a=>?_ )
  have e:=t.same_m s ((s.key_iff t j).mp a)
  exact z (e.symm ▸ (p.row j).pos s hs)

theorem reward (t:g.Sect B):p.deck.reward t.P=9425*t.r:=by
  have total (n:ℕ):(∑j∈Finset.range n,t.m j)=t.M n:=by
    induction n with
    | zero=>simp
    | succ j ih=>rw [Finset.sum_range_succ,ih,t.step]
  rw [Deck.reward,p.sum,←t.full,←total,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>p.reward_at t j)

theorem count (t:g.Sect B):p.deck.count t.P≤ t.r:=by
  suffices q:9425*p.deck.count t.P≤ p.deck.reward t.P by rw [p.reward t] at q;omega
  rw [Deck.count,Deck.reward,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  split_ifs
  · obtain ⟨j,s,hs,rfl⟩:=p.mem hk
    rw [p.weight _ _ hs]
    have := (p.row j).pos s hs
    omega
  simp
end Curve.Forest

theorem raw [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
    (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) :
    ∃d:Deck L,5*d.cost≤9425^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25) ∧
      ∀s:g.Sect B,d.reward s.P=9425*s.r ∧ d.count s.P≤ s.r:=by
  obtain ⟨m,mz⟩:=measure_zero_exists L
  obtain ⟨f⟩:=factors_exists g m mz an rn
  let p:=g.plant B hp
  refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
  rw [p.cost,mul_left_comm]
  exact Nat.mul_le_mul_left _ (p.budget f)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
