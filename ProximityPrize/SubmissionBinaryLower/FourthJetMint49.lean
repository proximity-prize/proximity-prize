import ProximityPrize.SubmissionBinaryLower.FourthJetSlope49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {B n:ℕ} (a:Core g n) (p:Forest g B) (w:ℕ) (hw:9000≤ w)
    (m:Measure L) (f:Factors g m) [Infinite L]

def Ink (g:Curve L) (n B w:ℕ):Prop:=
  ∃d:Deck L,5*d.cost+9425^2*profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b≤
    9425^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(9425*n*w)) ∧
    [0]∈d.keys∧d.wt [0]=9425*n+w ∧
    ∀s:g.Sect B,d.reward s.P=9425*s.r+(if s.P.eval 0=0 then w else 0) ∧
      d.count s.P+(if s.P.eval 0=0 then n else 0)≤ s.r+(if s.P.eval 0=0 then 1 else 0)

include a p hw f in
theorem ink (hn:g.h≠0):Ink g n B w:=
  ⟨boost p n w hw,boost_cost a p w hw hn m f,boost_key p w hw,boost_wt a p w hw,boost_earn a p w hw⟩

theorem ink4 (t:Core g 4) (hp:g.Prim) (B:ℕ) (hn:g.h≠0) (m:Measure L) (f:Factors g m):
    ∃d:Deck L,5*d.cost+9425^2*profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b≤9425^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+
      5*(32831^2+2*(9425*4*32831))+5*(9425^2*9) ∧
      [0]∈d.keys∧d.wt [0]=70531 ∧
      ∀s:g.Sect B,d.reward s.P=9425*s.r+(if s.P.eval 0=0 then 42256 else 0) ∧
        d.count s.P+(if s.P.eval 0=0 then 2 else 0)≤ s.r:=by
  let p:=g.plant B hp
  let d:=boost p 4 32831 (by decide)
  obtain ⟨U,cover,c⟩:=slope_add t p d (fun z hz=>boost_higher p _ _ z hz)
  have old:[0]∈d.keys:=boost_key p _ _
  have val:d.wt [0]=70531:=boost_wt t p _ _
  refine ⟨d.overlay (twig U),?_,Finset.mem_union.mpr (Or.inl old),?_,?_⟩
  · have u:=boost_cost t p 32831 (by decide) hn m f
    unfold d at c ⊢
    omega
  · simp [Deck.overlay,old,val,twig]
  intro s
  have b:=boost_earn t p 32831 (by decide) s
  change d.reward _=_∧d.count _+_≤_ at b
  have k:=Deck.overlay_count d (twig U) s.P
  rw [Deck.overlay_reward,b.1,(twig_eq s.P U).1]
  rw [(twig_eq s.P U).2] at k
  by_cases v:s.P.eval 0=0
  · simp only [v,true_and,cover s v,ite_true] at b k ⊢
    omega
  simp [v] at b k ⊢
  exact k.trans b.2

end Curve

def Rate (d:Deck L) (n r e:ℕ):Prop:=
  5*(d.cost+3104700318*(if n=0 then 1 else 0)+1214000000*(if n=1∨n=2 then 1 else 0))+9425^2*e ≤
  9425^2*(4*r+45+31*(if n≤2 then 1 else 0))+5*(3997485086+3426426789*(if n=5 then 1 else 0))

theorem inkN0 {e:ℕ} (d:Deck L) (n r:ℕ) (nn:n≤3)
    (b:5*d.cost+9425^2*e≤9425^2*(4*r+25)+5*(42256^2+2*(9425*n*42256))):Rate d n r e:=by
  interval_cases n <;> norm_num [Rate] at * <;> omega
theorem inkN4_eq (b q y r:ℕ) (v:q^2+8*b*q+5*b^2=y):
    b^2*(4*r+25)+5*(q^2+2*(b*4*q))+5*(b^2*9)=
    b^2*(4*r+45)+5*y:=by rw [←v];ring
theorem inkN4 {e:ℕ} (d:Deck L) (r:ℕ)
    (b:5*d.cost+9425^2*e≤9425^2*(4*r+25)+5*(32831^2+2*(9425*4*32831))+5*(9425^2*9)):
    Rate d 4 r e:=by
  simp only [Rate,show ¬(4:ℕ)=0 by decide,show ¬((4:ℕ)=1∨4=2) by decide,show ¬(4:ℕ)≤2 by decide,
    ite_false,mul_zero,add_zero]
  apply le_trans b
  rw [ite_eq_right (by decide:(4:ℕ)≠5),mul_zero,add_zero]
  exact (inkN4_eq 9425 32831 3997485086 r (by decide)).le
theorem inkN5 {e:ℕ} (d:Deck L) (r:ℕ)
    (b:5*d.cost+9425^2*e≤9425^2*(4*r+25)+5*(52875^2+2*(9425*5*52875))):
    Rate d 5 r e:=by
  simp only [Rate,show ¬(5:ℕ)=0 by decide,show ¬((5:ℕ)=1∨5=2) by decide,show ¬(5:ℕ)≤2 by decide,
    ite_false,mul_zero,add_zero]
  apply le_trans b
  apply le_of_eq
  norm_num
  ring
theorem inkT (n t r:ℕ) (v:Prop) [Decidable v] (l:n≤3∨n=5)
    (b:t+(if v then n else 0)≤ r+(if v then 1 else 0)):
    t+(if v then 2 else 0)≤ r+(if n≤2 then 4 else 0):=by
  split_ifs at *<;> omega

theorem Curve.mint [Infinite L] (g:Curve L) (n B:ℕ) (a:g.Core n) (hp:g.Prim) (an:g.a≠0)
    (rn:resultant g.f g.h 5 4≠0):
    ∃d:Deck L,Rate d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b) ∧
      (3≤ n→ n≤4→ [0]∈d.keys∧d.wt [0]=70531) ∧
      ∀s:g.Sect B,d.reward s.P=9425*s.r+(if s.P.eval 0=0 then (if n=5 then 52875 else 42256) else 0) ∧
        d.count s.P+(if s.P.eval 0=0 then 2 else 0)≤ s.r+(if n≤2 then 4 else 0):=by
  obtain ⟨m,mz⟩:=measure_zero_exists L
  obtain ⟨f⟩:=factors_exists g m mz an rn
  have hn:g.h≠0:=by intro z;apply rn;rw[z,resultant_zero_right];simp
  let p:=g.plant B hp
  by_cases e:n=4
  · subst n
    obtain ⟨d,c,k,w,j⟩:=ink4 a hp B hn m f
    refine ⟨d,?_,fun _ _=>⟨k,w⟩,?_⟩
    · exact inkN4 d _ c
    intro s
    simpa using j s
  by_cases h:n=5
  · subst n
    obtain ⟨d,c,k,w,j⟩:=ink a p 52875 (by decide) m f hn
    refine ⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)≤4) l),?_⟩
    · exact inkN5 d _ c
    intro s
    obtain ⟨v,u⟩:=j s
    exact ⟨v,inkT 5 _ _ _ (Or.inr rfl) u⟩
  obtain ⟨d,c,k,w,j⟩:=ink a p 42256 (by decide) m f hn
  have top:=a.top
  refine ⟨d,?_,?_,?_⟩
  · exact inkN0 d n _ (by omega) c
  · intro l hi
    have e:n=3:=by omega
    rw [e] at w
    exact ⟨k,w⟩
  intro s
  obtain ⟨v,u⟩:=j s
  rw [ite_eq_right h]
  exact ⟨v,inkT _ _ _ _ (Or.inl (by omega)) u⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
