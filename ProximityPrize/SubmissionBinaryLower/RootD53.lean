import ProximityPrize.SubmissionBinaryLower.Sphere51Root
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
/- If b vanishes to order two higher than v, the derivative in
D(P) = v + (b P)' cannot change its initial term, for any section P. -/
def creditD53 (x:L) (R:ℕ) (a b v:L[X]):ℕ :=
 if 25≤R ∧ v≠0 ∧ v.rootMultiplicity x+2≤b.rootMultiplicity x then
  (5*R-(20*v.rootMultiplicity x+15*a.rootMultiplicity x+50))/2 else 0
theorem creditDcap53 (x:L) (R:ℕ) (a b v:L[X]):creditD53 x R a b v≤5*R:=by
 unfold creditD53
 split <;> omega
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
variable (vn:g.v≠0) (high:g.v.rootMultiplicity 0+2≤g.b.rootMultiplicity 0)
include vn high
theorem priceD53 (s:g.Sect B):s.d≤g.v.rootMultiplicity 0:=by
 let j:=g.v.rootMultiplicity 0
 have good:¬X^(j+1)∣g.v:=by
  simpa only [map_zero,sub_zero] using (rootMultiplicity_le_iff vn 0 j).mp le_rfl
 have h:X^(j+2)∣g.b*s.P:=by
  apply dvd_mul_of_dvd_left
  simpa only [map_zero,sub_zero] using (pow_dvd_pow (X-C (0:L)) high).trans (pow_rootMultiplicity_dvd g.b 0)
 have hd:X^(j+1)∣(g.b*s.P).derivative:=by
  obtain ⟨q,eq⟩:=h
  rw [eq,derivative_mul,derivative_pow,derivative_X,mul_one]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
  ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 have nd:¬X^(j+1)∣g.D s.P:=by
  intro a
  apply good
  simpa only [D,add_sub_cancel_right] using dvd_sub a hd
 have dn:g.D s.P≠0:=fun z=>nd (by rw [z];exact dvd_zero _)
 rw [Sect.d,ordB,ite_eq_right dn]
 apply (rootMultiplicity_le_iff dn 0 j).mpr
 simpa only [map_zero,sub_zero] using nd
theorem feeD53 (s:g.Sect B) (i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))≤f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw [←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
 have h:(s.d:ℝ)≤g.v.rootMultiplicity 0:=by exact_mod_cast priceD53 vn high s
 linarith [s.fee_d pos.le,f.gain s i pos]
theorem rootD53 (i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)≤f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (feeD53 f vn high t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw [Finset.sum_eq_zero (fun j hj=>by simp [root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
theorem totalD53:
  2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤(∑i,f.F i)+4*(g.v.rootMultiplicity 0:ℝ)+8:=by
 rw [Finset.sum_comm]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.rootD53 f vn high i)
 rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem total_priceD53:
  2*(∑j∈Finset.range B,p.price f j)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)
   +4*(g.v.rootMultiplicity 0:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+10:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw [Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.totalD53 f vn high
 unfold Factors.F at u
 linarith [cap51 f]
omit vn high in
include f in
theorem budgetD53 [Infinite L] (big:25≤(resultant g.f g.h 5 4).rootMultiplicity 0):
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+creditD53 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v≤
   5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 unfold creditD53
 split
 ·next valid =>
  have ht:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤2 by norm_num)).trans
   (p.total_priceD53 f valid.2.1 valid.2.2)
  unfold E at ht
  have h:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+
    4*g.v.rootMultiplicity 0+3*g.a.rootMultiplicity 0+10:=by exact_mod_cast ht
  have:=p.budget f
  omega
 have:=p.budget f
 omega
end Curve.Forest
theorem rawD53 [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) (big:25≤(resultant g.f g.h 5 4).rootMultiplicity 0):
  ∃d:Deck L,d.cost+17766125*creditD53 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v≤
    9425^2*(resultant g.f g.h 5 4).rootMultiplicity 0 ∧
   ∀s:g.Sect B,d.reward s.P=9425*s.r∧d.count s.P≤ s.r:=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 let p:=g.plant B hp
 refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw [p.cost,show (9425:ℕ)^2=17766125*5 from by decide]
 have:=p.budgetD53 f big
 omega
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
