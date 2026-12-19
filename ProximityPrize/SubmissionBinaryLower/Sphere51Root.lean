import ProximityPrize.SubmissionBinaryLower.Sphere51Credit
import ProximityPrize.SubmissionBinaryLower.FourthJetEmpty49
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
theorem settle51 {R A B U:ℕ} (h:5*U≤4*R+25) (u:3*U≤2*R+4*B+2*A+11):
  5*U+extra51 R A B≤4*R+25:=by unfold extra51;omega
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
theorem fee51 (s:g.Sect B) (i:Fin 4):
  3*s.fee B (m.dist s.P (f.θ i))≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw [←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
 linarith [s.fee_b pos.le,f.gain s i pos]
theorem cap51:f.V≤(g.a.rootMultiplicity 0:ℝ):=by
 apply f.cap.trans
 split_ifs<;>first |exact le_rfl|positivity
theorem root_le51 (i:Fin 4):
  3*(∑j∈Finset.range B,p.root m (f.θ i) j)≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (fee51 f t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw [Finset.sum_eq_zero (fun j hj=>by simp [root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
theorem total_roots51:
  3*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw [Finset.sum_comm,Finset.mul_sum (a:=2)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le51 f i)
 rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem total_price51:
  3*(∑j∈Finset.range B,p.price f j)≤2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw [Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.total_roots51 f
 unfold Factors.F at u
 linarith [cap51 f]
include f in
theorem budget51 [Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have old:=p.budget f
 unfold profit51
 split_ifs with bn
 ·simpa using old
 apply settle51 old
 have hb:Sect.b g B=g.b.rootMultiplicity 0:=by simp [Sect.b,ordB,bn]
 rw [←hb]
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤3 by norm_num)).trans (p.total_price51 f)
 unfold E at h
 exact_mod_cast h
theorem aug_one51 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤Sect.b g B+2) (i:Fin 4):
  3*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw [←z,mul_zero,add_zero];exact p.root_le51 f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw [frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only [zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)≤(Sect.b g B:ℝ)+2:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast hn)
 have c:=(m.depth_price _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem aug_total51 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤Sect.b g B+2):
  3*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw [Finset.sum_comm,Finset.mul_sum (a:=2),Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one51 f e pf hn i)
 rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [cap51 f]
include f in
theorem budget_empty51 [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have old:=p.budget_empty f e hn pf ph t
 unfold profit51
 split_ifs with bn
 ·simpa using old
 apply settle51 old
 have hb:Sect.b g B=g.b.rootMultiplicity 0:=by simp [Sect.b,ordB,bn]
 rw [←hb]
 have H:(3:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
  have d:=p.aug_vert f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
   rw [Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw [f.many]
  have hc:=coef_ord ph 2
  have he:g.h.coeff 2=g.b:=by
   simp only [Curve.h,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
   norm_num
  rw [he] at hc
  have bnd:=(cut_ord bn).mp hc
  have u:=p.aug_total51 f e pf (by omega)
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith [cap51 f]
 unfold E at H
 exact_mod_cast H
end Curve.Forest
namespace Curve
/- A bound for sections with both long contact and large quadratic coefficient.
One unit covers the derivative in the shifted equation. -/
def Light54 (g:Curve L) (B O:ℕ):Prop:=
 ∀s:g.Sect B,s.r≤O∨s.r+Sect.b g B≤2*O∨s.d<O
def Fit54 (g:Curve L) (n B bon:ℕ):Prop:=
 bon≤profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b ∨
 ∃O:ℕ,n≤O+1∧Light54 g B O ∧
 2*bon+20*O+15*g.a.rootMultiplicity 0≤3*(resultant g.f g.h 5 4).rootMultiplicity 0+20
namespace Forest
variable {g:Curve L} {m:Measure L} {B n bon O:ℕ} (p:Forest g B) (f:Factors g m)
variable (lit:Light54 g B O)
include lit
theorem fee54 (s:g.Sect B) (i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))≤f.F i+((O:ℝ)+1):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw [←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
 have v:=f.gain s i pos
 rcases lit s with h|h|h
 ·linarith [s.fee_r pos.le,Nat.cast_le (α:=ℝ) |>.mpr h]
 ·have k:(s.r:ℝ)+(Sect.b g B:ℝ)≤2*(O:ℝ):=by exact_mod_cast h
  linarith [s.fee_r pos.le,s.fee_b pos.le]
 ·have k:(s.d:ℝ)+1≤(O:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
  linarith [s.fee_d pos.le]
theorem root_le54 (i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)≤f.F i+((O:ℝ)+1):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (fee54 f lit t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw [Finset.sum_eq_zero (fun j hj=>by simp [root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
theorem aug_one54 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤O+1) (i:Fin 4):
  2*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤f.F i+((O:ℝ)+1):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw [←z,mul_zero,add_zero];exact p.root_le54 f lit i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw [frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only [zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)≤(O:ℝ)+1:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast hn)
 have c:=(m.depth_price _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem aug_total54 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤O+1):
  2*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤(∑i,f.F i)+4*(O:ℝ)+4:=by
 rw [Finset.sum_comm,Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one54 f lit e pf hn i)
 rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [cap51 f]
include f
omit lit in
theorem budget54 [Infinite L] (fit:Fit54 g n B bon) :
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with old|⟨O,no,lit,cost⟩
 ·have:=p.budget51 f; omega
 have total:2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤(∑i,f.F i)+4*(O:ℝ)+4:=by
  rw [Finset.sum_comm]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le54 f lit i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  linarith
 have H:(2:ℝ)*(∑j∈Finset.range B,p.E j)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+6:=by
  have z:=p.total_le f
  rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at z
  rw [f.many]
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
   rw [Finset.sum_ite_eq']
   split_ifs
   ·exact f.plusV p.hp (p.S 0) (p.row 0).inj
   linarith [f.zero]
  unfold Factors.F at total
  linarith [cap51 f]
 unfold E at H
 have bound:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*g.a.rootMultiplicity 0+6:=by exact_mod_cast H
 omega
omit lit in
theorem budget_empty54 [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5) (fit:Fit54 g n B bon):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with old|⟨O,no,lit,cost⟩
 ·have:=p.budget_empty51 f e hn pf ph t; omega
 have H:(2:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+6:=by
  have d:=p.aug_vert f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
   rw [Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw [f.many]
  have u:=p.aug_total54 f lit e pf no
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith [cap51 f]
 unfold E at H
 have bound:2*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*g.a.rootMultiplicity 0+6:=by exact_mod_cast H
 omega
end Forest
end Curve
theorem raw51 [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (fit:Curve.Fit54 g 0 B bon):
  ∃d:Deck L,5*d.cost+9425^2*bon≤9425^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25) ∧
   ∀s:g.Sect B,d.reward s.P=9425*s.r∧d.count s.P≤ s.r:=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 let p:=g.plant B hp
 refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw [p.cost,mul_left_comm,←Nat.mul_add]
 exact Nat.mul_le_mul_left _ (p.budget54 f fit)
