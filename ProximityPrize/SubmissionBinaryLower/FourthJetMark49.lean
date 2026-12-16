import ProximityPrize.SubmissionBinaryLower.FourthJetEmpty49
import ProximityPrize.SubmissionBinaryLower.FourthJetTangent49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthOverlay47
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
structure Core (g:Curve L) (n:ℕ) : Prop where
  pf:OrdinaryOrder g.f n
  ph:OrdinaryOrder g.h n
  ex:¬OrdinaryOrder g.f (n+1) ∨ ¬OrdinaryOrder g.h (n+1)
  top:n≤5

namespace Core
variable {g:Curve L} {n B:ℕ} (a:Core g n)
include a in
theorem first (s:g.Sect B) (v:s.P.eval 0=0) : s.m 0=n:=
  le_antisymm (s.head_exact v a.ex) (head_low a.pf a.ph s v)

include a in
theorem key_head (p:Forest g B) (h:[0]∈p.deck.keys):
    p.deck.wt [0]=9425*n:=by
  obtain ⟨j,s,hs,k⟩:=p.mem h
  have z:j=0:=by simpa using congrArg List.length k
  subst j
  have v:s.P.eval 0=0:=by simpa [Sect.key0] using k
  rw [←k,p.weight _ _ hs,a.first s v]

include a in
theorem head_mem (p:Forest g B) (s:g.Sect B) (v:s.P.eval 0=0) (nz:0< n):
    [0]∈p.deck.keys:=by
  obtain ⟨t,mt,k⟩:=(p.row 0).cover s (by rwa [a.first s v])
  have b:0< B:=by
    have q:=s.leR 1;have u:=s.rc;have l:=a.first s v
    rw [Sect.m,s.zero,Nat.sub_zero,zero_add] at l;omega
  exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr b,
    Finset.mem_image.mpr ⟨t,mt,k.trans (by rw [s.key0,v])⟩⟩

theorem single (P:L[X]):keyMatches [0] P ↔ P.eval 0=0:=by
  simp [keyMatches,coeff_zero_eq_eval_zero]

include a in
theorem head_count (p:Forest g B) (s:g.Sect B) (v:s.P.eval 0=0) (nz:0< n):
    p.deck.count s.P+n≤ s.r+1:=by
  have add:9425*p.deck.count s.P+9425*n≤ p.deck.reward s.P+9425:=by
    rw [Deck.count,Deck.reward,Finset.mul_sum]
    have h:=a.head_mem p s v nz
    rw [←Finset.add_sum_erase _ _ h,←Finset.add_sum_erase _ (fun k=>
      if keyMatches k s.P then p.deck.wt k else 0) h,ite_eq_left ((single _).mpr v),
      ite_eq_left ((single _).mpr v),a.key_head p h]
    have low: (∑k∈p.deck.keys.erase [0],9425*(if keyMatches k s.P then 1 else 0)) ≤
        ∑k∈p.deck.keys.erase [0],if keyMatches k s.P then p.deck.wt k else 0:=by
      apply Finset.sum_le_sum
      intro k hk
      split_ifs
      · obtain ⟨j,t,ht,rfl⟩:=p.mem (Finset.mem_of_mem_erase hk)
        rw [p.weight _ _ ht]
        have :=(p.row j).pos t ht;omega
      simp
    omega
  rw [p.reward s] at add;omega
end Core
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
