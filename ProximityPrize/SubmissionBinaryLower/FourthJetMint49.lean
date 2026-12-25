import ProximityPrize.SubmissionBinaryLower.FourthJetMark49
set_option linter.all false

set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
section
open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
def extra51 (R A B:ℕ):ℕ:=(2*R+20-(20*B+10*A))/3
def profit51 (x:L) (R:ℕ) (a b:L[X]):ℕ :=
 if b=0 then 0 else extra51 R (a.rootMultiplicity x) (b.rootMultiplicity x)
def cash51 (x:L) (a b:L[X]) (R due:ℕ):ℕ :=
 (R-due)+(if due≤R then profit51 x R a b else 0)
theorem cash_mono51 {x:L} {a b:L[X]} {R due cost:ℕ} (h:cost≤due) :
  cash51 x a b R due ≤ cash51 x a b R cost:=by
 unfold cash51
 split_ifs<;>omega
theorem cash_base51 {x:L} {a b:L[X]} {R due:ℕ} :
  R-due ≤ cash51 x a b R due:=Nat.le_add_right _ _
theorem cash_cap51 {x:L} {a b:L[X]} {R due:ℕ} :
  cash51 x a b R due≤2*(R-due)+due+7∧(R<due → cash51 x a b R due=0):=by
 unfold cash51 profit51 extra51
 split_ifs<;>omega
def guarded51 (x:L) (a b:L[X]) (R due toll:ℕ):ℕ :=
 min (cash51 x a b R due) ((R-due)+4*(R-due+34-toll))
theorem guard_base51 {x:L} {a b:L[X]} {R due toll:ℕ} :
  R-due≤guarded51 x a b R due toll:=le_min cash_base51 (Nat.le_add_right _ _)
theorem guard_mono51 {x:L} {a b:L[X]} {R due toll cost:ℕ} (h:cost≤due) :
  guarded51 x a b R due toll ≤ cash51 x a b R cost :=
 (min_le_left _ _).trans (cash_mono51 h)
theorem guard_due51 {x:L} {a b:L[X]} {R due toll debit fee:ℕ}
  (d:debit≤toll) (f:fee+34≤due+debit) (e:fee≤R) :
  guarded51 x a b R due toll-debit+5*fee≤5*R:=by
 by_cases h:R<due
 ·rw[guarded51,(cash_cap51).2 h]
  omega
 unfold guarded51
 omega
end
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
section
theorem settle51 {R A B U:ℕ} (h:5*U≤4*R+25) (u:3*U≤2*R+4*B+2*A+11):
  5*U+extra51 R A B≤4*R+25:=by unfold extra51;omega
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
theorem fee51 (s:g.Sect B) (i:Fin 4):
  3*s.fee B (m.dist s.P (f.θ i))≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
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
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
theorem total_roots51:
  3*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le51 f i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem total_price51:
  3*(∑j∈Finset.range B,p.price f j)≤2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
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
 have hb:Sect.b g B=g.b.rootMultiplicity 0:=by simp[Sect.b,ordB,bn]
 rw[←hb]
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤3 by norm_num)).trans (p.total_price51 f)
 unfold E at h
 exact_mod_cast h
theorem aug_one51 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤Sect.b g B+2) (i:Fin 4):
  3*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw[←z,mul_zero,add_zero];exact p.root_le51 f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)≤(Sect.b g B:ℝ)+2:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast hn)
 have c:=(m.depth_price _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem aug_total51 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤Sect.b g B+2):
  3*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2),Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one51 f e pf hn i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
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
 have hb:Sect.b g B=g.b.rootMultiplicity 0:=by simp[Sect.b,ordB,bn]
 rw[←hb]
 have H:(3:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
  have d:=p.aug_vert f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have hc:=coef_ord ph 2
  have he:g.h.coeff 2=g.b:=by
   simp only[Curve.h,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
   norm_num
  rw[he] at hc
  have bnd:=(cut_ord bn).mp hc
  have u:=p.aug_total51 f e pf (by omega)
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith [cap51 f]
 unfold E at H
 exact_mod_cast H
end Curve.Forest
namespace Curve
def Light54 (g:Curve L) (B O:ℕ):Prop:=
 ∀s:g.Sect B,s.r≤O∨s.r+Sect.b g B≤2*O∨s.d<O
def Fit54 (g:Curve L) (n B bon:ℕ):Prop:=
 bon≤profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b ∨
 (Light54 g B 0∧n≤2∧bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0) ∨
 ∃O:ℕ,n≤O+1∧Light54 g B O ∧
 2*bon+20*O+15*g.a.rootMultiplicity 0≤3*(resultant g.f g.h 5 4).rootMultiplicity 0+20+(if 1<g.a.rootMultiplicity 0 then 10 else 0)
namespace Forest
variable {g:Curve L} {m:Measure L} {B n bon O:ℕ} (p:Forest g B) (f:Factors g m)
variable (lit:Light54 g B O)
include lit
omit lit in
theorem nothing60 (s:Light54 g B 0) :
  (∑j∈Finset.range B,∑t∈p.S j,(t.m j)^2)=0:=by
 apply Finset.sum_eq_zero
 intro j _
 apply Finset.sum_eq_zero
 intro t _
 have h:=s t
 have a:=t.leR (j+1)
 have v:t.m j=0:=by unfold Sect.m;omega
 rw[v];decide
theorem fee54 (s:g.Sect B) (i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))≤f.F i+((O:ℝ)+1):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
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
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
theorem aug_one54 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤O+1) (i:Fin 4):
  2*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤f.F i+((O:ℝ)+1):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw[←z,mul_zero,add_zero];exact p.root_le54 f lit i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)≤(O:ℝ)+1:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast hn)
 have c:=(m.depth_price _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem aug_total54 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤O+1):
  2*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤(∑i,f.F i)+4*(O:ℝ)+4:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one54 f lit e pf hn i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [cap51 f]
/- A leading coefficient vanishing twice leaves at most four
   initial directions. Only the other cases use the extra unit. -/
def headSlack64 (g:Curve L):ℕ:=if 1<g.a.rootMultiplicity 0 then 0 else 1
include f
omit lit in
theorem first64 :
  (∑t∈p.S 0,(t.m 0:ℝ)*f.V)≤4*f.V+(headSlack64 g:ℝ):=by
 unfold headSlack64
 split_ifs with high
 ·have h:(∑t∈p.S 0,(t.m 0:ℝ))≤(g.firstCap:ℝ):=by
   exact_mod_cast Curve.Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  rw[←Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  simp [Curve.firstCap,high]
 simpa using f.plusV p.hp (p.S 0) (p.row 0).inj
omit lit in
theorem aug64 (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V≤4*f.V+(headSlack64 g:ℝ):=by
 unfold headSlack64
 split_ifs with high
 ·have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)≤(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e pf ph
  rw[←Finset.sum_mul,←add_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  simp [Curve.firstCap,high]
 simpa using p.aug_vert f e pf ph
omit lit in
theorem budget54 [Infinite L] (fit:Fit54 g n B bon) :
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with old|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 ·have:=p.budget51 f; omega
 ·rw[p.nothing60 a];omega
 have total:2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤(∑i,f.F i)+4*(O:ℝ)+4:=by
  rw[Finset.sum_comm]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le54 f lit i)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  linarith
 have H:(2:ℝ)*(∑j∈Finset.range B,p.E j)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+4+2*(headSlack64 g:ℝ):=by
  have z:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at z
  rw[f.many]
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+(headSlack64 g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact p.first64 f
   linarith [f.zero,Nat.cast_nonneg (α:=ℝ) (headSlack64 g)]
  unfold Factors.F at total
  linarith [cap51 f]
 unfold E at H
 have bound:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*g.a.rootMultiplicity 0+4+2*headSlack64 g:=by exact_mod_cast H
 unfold headSlack64 at bound
 split_ifs at bound cost<;>omega
omit lit in
theorem budget_empty54 [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5) (fit:Fit54 g n B bon):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with old|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 ·have:=p.budget_empty51 f e hn pf ph t; omega
 ·rw[p.nothing60 a];have :=Nat.pow_le_pow_left b 2;omega
 have H:(2:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+4+2*(headSlack64 g:ℝ):=by
  have d:=p.aug64 f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+(headSlack64 g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.aug_total54 f lit e pf no
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith [cap51 f]
 unfold E at H
 have bound:2*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*g.a.rootMultiplicity 0+4+2*headSlack64 g:=by exact_mod_cast H
 unfold headSlack64 at bound
 split_ifs at bound cost<;>omega
end Forest
end Curve
theorem raw51 [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (fit:Curve.Fit54 g 0 B bon):
  ∃d:Deck L,5*d.cost+10000^2*bon≤10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25) ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r∧d.count s.P≤ s.r:=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 let p:=g.plant B hp
 refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw[p.cost,mul_left_comm,←Nat.mul_add]
 exact Nat.mul_le_mul_left _ (p.budget54 f fit)
end
section
def creditD53 (x:L) (R:ℕ) (a b v:L[X]):ℕ :=
 if 25≤R∧v≠0∧v.rootMultiplicity x+2≤b.rootMultiplicity x then
  (5*R-(20*v.rootMultiplicity x+15*a.rootMultiplicity x+50))/2 else 0
theorem creditDcap53 (x:L) (R:ℕ) (a b v:L[X]):creditD53 x R a b v≤5*R:=by
 unfold creditD53
 split<;>omega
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
  rw[eq,derivative_mul,derivative_pow,derivative_X,mul_one]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
  ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 have nd:¬X^(j+1)∣g.D s.P:=by
  intro a
  apply good
  simpa only [D,add_sub_cancel_right] using dvd_sub a hd
 have dn:g.D s.P≠0:=fun z=>nd (by rw[z];exact dvd_zero _)
 rw[Sect.d,ordB,ite_eq_right dn]
 apply (rootMultiplicity_le_iff dn 0 j).mpr
 simpa only [map_zero,sub_zero] using nd
theorem feeD53 (s:g.Sect B) (i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))≤f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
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
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
theorem totalD53:
  2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤(∑i,f.F i)+4*(g.v.rootMultiplicity 0:ℝ)+8:=by
 rw[Finset.sum_comm]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.rootD53 f vn high i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem total_priceD53:
  2*(∑j∈Finset.range B,p.price f j)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)
   +4*(g.v.rootMultiplicity 0:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+10:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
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
  ∃d:Deck L,d.cost+20000000*creditD53 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v≤
    10000^2*(resultant g.f g.h 5 4).rootMultiplicity 0 ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r∧d.count s.P≤ s.r:=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 let p:=g.plant B hp
 refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw[p.cost,show (10000:ℕ)^2=20000000*5 from by decide]
 have:=p.budgetD53 f big
 omega
end
namespace Curve
section
variable {g:Curve L} {n B:ℕ} (a:Core g n) (p:Forest g B)
def mark (p:Forest g B) (n w:ℕ):ℕ:=if [0]∈p.deck.keys then w else 10000*n+w
def singleton (L:Type) [Field L] (v:ℕ) (h:10000≤ v∧5∣v):Deck L:=
 ⟨{[0]},fun _=>v,by simp,fun _ _=>h⟩
private theorem mark_ok (p:Forest g B) (n w:ℕ) (hw:10000≤ w∧5∣w):10000≤ mark p n w∧5∣mark p n w:=by
 unfold mark
 split_ifs
 ·exact hw
 ·exact ⟨by omega,dvd_add ⟨2000*n,by ring⟩ hw.2⟩
def boost (p:Forest g B) (n w:ℕ) (hw:10000≤ w∧5∣w):Deck L:=
 p.deck.overlay (singleton L (mark p n w) (mark_ok p n w hw))
variable (w:ℕ) (hw:10000≤ w∧5∣w)
theorem boost_key:[0]∈(boost p n w hw).keys:=
 Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
include a in
theorem boost_wt:(boost p n w hw).wt [0]=10000*n+w:=by
 by_cases z:[0]∈p.deck.keys
 ·simp[boost,Deck.overlay,singleton,mark,z,a.key_head p z]
 simp[boost,Deck.overlay,singleton,mark,z]
theorem boost_higher (z:L) (v:[0,z]∈(boost p n w hw).keys):
  [0,z]∈p.deck.keys∧(boost p n w hw).wt [0,z]=p.deck.wt [0,z]:=by
 have h:[0,z]∈p.deck.keys:=by simpa [boost,Deck.overlay,singleton] using v
 exact ⟨h,by simp[boost,Deck.overlay,singleton,h]⟩
include a in
theorem boost_earn (s:g.Sect B):
  (boost p n w hw).reward s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) ∧
  (boost p n w hw).count s.P+(if s.P.eval 0=0 then n else 0)≤
   s.r+(if s.P.eval 0=0 then 1 else 0):=by
 have k:=p.count s
 constructor
 ·rw[boost,Deck.overlay_reward,p.reward]
  simp only[singleton,Deck.reward,Finset.sum_singleton,Core.single]
  split_ifs with z
  ·by_cases h:0< n
   ·rw[mark,ite_eq_left (a.head_mem p s z h)]
   unfold mark;split_ifs<;> omega
  rfl
 by_cases v:s.P.eval 0=0
 ·by_cases h:0< n
  ·have eq:(boost p n w hw).keys=p.deck.keys:=by
    simp[boost,Deck.overlay,singleton,a.head_mem p s v h]
   rw[Deck.count,eq,ite_eq_left v,ite_eq_left v]
   exact a.head_count p s v h
  have q:=Deck.overlay_count p.deck (singleton L (mark p n w) (mark_ok p n w hw)) s.P
  simp only[singleton,Deck.count,Finset.sum_singleton,Core.single] at q
  rw[boost,ite_eq_left v,ite_eq_left v]
  simp only[Deck.count,singleton]
  rw[Deck.count] at k
  rw[ite_eq_left v] at q
  omega
 apply le_trans (Nat.add_le_add_right (Deck.overlay_count _ _ _) _)
 simp only[singleton,Deck.count,Finset.sum_singleton,Core.single,ite_eq_right v,add_zero]
 exact k
include a in
theorem boost_cost [Infinite L] (hn:g.h≠0) (m:Measure L) (f:Factors g m) {bon:ℕ} (permit:Fit54 g n B bon):
  5*(boost p n w hw).cost+10000^2*bon ≤
   10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)):=by
 rw[boost,Deck.overlay_cost,p.cost]
 have z:=p.budget54 f permit
 simp only[singleton,Deck.cost,Finset.sum_singleton]
 by_cases h:[0]∈p.deck.keys
 ·rw[ite_eq_left h,a.key_head p h,mark,ite_eq_left h]
  linarith
 rw[ite_eq_right h,mark,ite_eq_right h]
 by_cases b:n=0
 ·rw[b];simp;linarith
 have e:p.Empty:=fun s k=>h (a.head_mem p s k (by omega))
 linarith [p.budget_empty54 f e hn a.pf a.ph a.top permit]
end
section
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem slope_poly:
  ∃q:L[X],q≠0∧q.natDegree≤5 ∧
   ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 5:=by
  intro i j ij
  rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=blow_divisible _ _ t
 have n:=reduced_nonzero_of_exact _ _ _ t (tangent_exact a.pf a.ph a.ex) h
 exact ⟨_,n,reduced_degree_le _ _ _ h,fun s v=>slope_order s v (a.first s v) h⟩
def twig (U:Finset L):Deck L:=⟨U.image (fun z=>[0,z]),fun _=>10000,by
  intro k hk
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
  simp,fun _ _=>⟨by decide,by decide⟩⟩
theorem twig_eq (P:L[X]) (U:Finset L):
  (twig U).reward P=(if P.eval 0=0∧P.coeff 1∈U then 10000 else 0) ∧
  (twig U).count P=(if P.eval 0=0∧P.coeff 1∈U then 1 else 0):=by
 have H (z:L):keyMatches [0,z] P↔P.eval 0=0∧P.coeff 1=z:=by
  rw[matches_cons]
  simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,sectionTail_coeff,zero_add]
  simp[eq_comm]
 have F:(twig U).keys.filter (fun k=>keyMatches k P)=if P.eval 0=0∧P.coeff 1∈U then
  {[0,P.coeff 1]} else ∅:=by
  ext k
  rw[Finset.mem_filter]
  constructor
  ·rintro ⟨hk,matchk⟩
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
   obtain ⟨eq,rfl⟩:=(H _).mp matchk
   rw[ite_eq_left ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  ·split_ifs with h
   ·intro hk
    obtain rfl:=Finset.mem_singleton.mp hk
    exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   simp
 rw[Deck.reward,Deck.count,←Finset.sum_filter,F,←Finset.sum_filter,F]
 split_ifs<;>simp[twig]
theorem twig_cost (d:Deck L) (U:Finset L) (w:L→ℕ)
  (e:∀z∈U,(if [0,z]∈d.keys then d.wt [0,z] else 0)=10000*w z)
  (b:(∑z∈U,(w z+1))≤5):
  (d.overlay (twig U)).cost≤ d.cost+10000^2*9:=by
 have inj:Function.Injective (fun z:L=>[0,z]):=by simp[Function.Injective]
 have first:(twig U).cost=U.card*10000^2:=by
  simp only[Deck.cost,twig]
  rw[Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul]
 have cross:(∑k∈(twig U).keys,if k∈d.keys then d.wt k*(twig U).wt k else 0)=
  10000^2*∑z∈U,w z:=by
  rw[twig,Finset.sum_image inj.injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have h:=e z hz
  change (if [0,z]∈d.keys then d.wt [0,z]*10000 else 0)=_
  split_ifs at *<;>omega
 rw[Deck.overlay_cost,first,cross]
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
 by_cases z:U=∅
 ·simp[z]
 have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
 omega
variable (p:Forest g B)
include a in
theorem slope_add (d:Deck L) (same:∀z:L,[0,z]∈d.keys→
  [0,z]∈p.deck.keys∧d.wt [0,z]=p.deck.wt [0,z]):
  ∃U:Finset L,(∀s:g.Sect B,s.P.eval 0=0→ s.P.coeff 1∈U) ∧
   (d.overlay (twig U)).cost≤ d.cost+10000^2*9:=by
 obtain ⟨q,qn,hq,h⟩:=slope_poly (B:=B) a
 let U:=q.roots.toFinset
 let w:L→ℕ:=fun z=>if [0,z]∈d.keys then p.units [0,z] else 0
 have dvd (z:L) (v:z∈U):(X-C z)^(w z+1)∣q:=by
  unfold w
  split_ifs with j
  ·obtain ⟨l,s,hs,k⟩:=p.mem (same z j).1
   have u:l=1:=by simpa using congrArg List.length k
   subst l
   rw[←k,p.units_eval _ _ hs]
   have m:s.P.eval 0=0∧s.P.coeff 1=z:=by
    simpa [Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero] using k
   rw[←m.2]
   exact h s m.1
  rw[zero_add,pow_one,dvd_iff_isRoot]
  exact (mem_roots qn).mp (Multiset.mem_toFinset.mp v)
 have pd:(∏z∈U,(X-C z)^(w z+1))∣q:=by
  apply Finset.prod_dvd_of_coprime _ dvd
  intro i _ j _ ne
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
 have cap:=(natDegree_le_of_dvd pd qn).trans hq
 rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at cap
 refine ⟨U,?_,twig_cost d U w ?_ cap⟩
 ·intro s e
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots qn,←dvd_iff_isRoot]
  exact dvd_trans (dvd_pow_self _ (by omega)) (h s e)
 intro z _
 unfold w
 split_ifs with v
 ·rw[(same z v).2];rfl
 simp
end
section
variable {g:Curve L}
theorem tangent_exact60 (p:OrdinaryOrder g.f 2) (q:OrdinaryOrder g.h 2)
  (ex:¬OrdinaryOrder g.f 3∨¬OrdinaryOrder g.h 3): ¬OrdinaryOrder (corrected g.f g.h) 4:=by
 intro o
 have F0:(g.f.coeff 0).coeff 2=0:=by
  have r:=o 3 0 (by decide)
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have F2:(g.f.coeff 2).coeff 0=0:=by
  have r:=o 1 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F1:(g.f.coeff 1).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:OrdinaryOrder g.f 3:=by
  intro i j ij
  by_cases v:i+j<2
  ·exact p i j v
  have s:i+j=2:=by omega
  have hv:j≤2:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=1:=by omega;rw[d];exact F1)
 have H:OrdinaryOrder g.h 3:=by
  intro i j ij
  have b:=o i (j+1) (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=> simpa using b
  | succ i=> rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ} (s:g.Sect B)
theorem slope_order60 (fit:s.P.eval 0=0) (first:s.m 0=2)
  {w:BiPoly L} (d:blow (corrected g.f g.h)=C (X:L[X])^3*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=xcut fit
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=corrected_high s fit
  have n:s.M 2+2=3+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 2=s.M 1 at a
   omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[bcut,pow_add] at H
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have eu:r=C (s.P.coeff 1)+X*sectionTail r:=by rw[←c];exact sectionTail_eq r
 have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (sectionTail r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) eu
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[eq] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold blow shiftBi
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact child_fibre_power _ _ _ t.ord
variable (a:Core g 2)
include a in
theorem slopeSpecial60:
  ∃q:L[X],q≠0∧q.natDegree≤3 ∧
   ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 3:=by
  intro i j ij
  rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=blow_divisible _ _ t
 have n:=reduced_nonzero_of_exact _ _ _ t (tangent_exact60 a.pf a.ph a.ex) h
 refine ⟨_,n,?_,fun s v=>slope_order60 s v (a.first s v) h⟩
 exact reduced_degree_le _ _ _ h
include a in
theorem slopeSum60 (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))≤3:=by
  obtain ⟨q,qn,hq,dvd⟩:=slopeSpecial60 (B:=B) a
  have one (s t:g.Sect B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro eq
   apply ne
   apply inj hs ht
   simp[Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
  have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
  have cap:=(natDegree_le_of_dvd pd qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using cap
end
end Curve
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B n:ℕ} (a:Core g n) (p:Forest g B) (w:ℕ) (hw:10000≤ w∧5∣w)
  (m:Measure L) (f:Factors g m) [Infinite L]
def Ink (g:Curve L) (n B w bon:ℕ):Prop:=
 ∃d:Deck L,5*d.cost+10000^2*bon≤
  10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)) ∧
  [0]∈d.keys∧d.wt [0]=10000*n+w ∧
  ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) ∧
   d.count s.P+(if s.P.eval 0=0 then n else 0)≤ s.r+(if s.P.eval 0=0 then 1 else 0)
include a p hw f in
theorem ink (hn:g.h≠0) {bon:ℕ} (permit:Fit54 g n B bon):Ink g n B w bon:=
 ⟨boost p n w hw,boost_cost a p w hw hn m f permit,boost_key p w hw,boost_wt a p w hw,boost_earn a p w hw⟩
theorem ink4 (t:Core g 4) (hp:g.Prim) (B:ℕ) (hn:g.h≠0) (m:Measure L) (f:Factors g m) {bon:ℕ} (permit:Fit54 g 4 B bon):
  ∃d:Deck L,5*d.cost+10000^2*bon≤10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+
   5*(30500^2+2*(10000*4*30500))+5*(10000^2*9) ∧
   [0]∈d.keys∧d.wt [0]=70500 ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then 40500 else 0) ∧
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)≤ s.r:=by
 let p:=g.plant B hp
 let d:=boost p 4 30500 ⟨by decide,by decide⟩
 obtain ⟨U,cover,c⟩:=slope_add t p d (fun z hz=>boost_higher p _ _ z hz)
 have old:[0]∈d.keys:=boost_key p _ _
 have val:d.wt [0]=70500:=boost_wt t p _ _
 refine ⟨d.overlay (twig U),?_,Finset.mem_union.mpr (Or.inl old),?_,?_⟩
 ·have u:=boost_cost t p 30500 (by decide) hn m f permit
  unfold d at c ⊢
  omega
 ·simp[Deck.overlay,old,val,twig]
 intro s
 have b:=boost_earn t p 30500 (by decide) s
 change d.reward _=_∧d.count _+_≤_ at b
 have k:=Deck.overlay_count d (twig U) s.P
 rw[Deck.overlay_reward,b.1,(twig_eq s.P U).1]
 rw[(twig_eq s.P U).2] at k
 by_cases v:s.P.eval 0=0
 ·simp only[v,true_and,cover s v,ite_true] at b k ⊢
  omega
 simp[v] at b k ⊢
 exact k.trans b.2
end Curve
def Rate (d:Deck L) (n r e:ℕ):Prop:=
 5*(d.cost+3050000000*(if n=0 then 1 else 0)+1420000000*(if n=1∨n=2 then 1 else 0))+10000^2*e ≤
 10000^2*(4*r+45+21*(if n≤2 then 1 else 0))+5*(3870250000+3229750000*(if n=5 then 1 else 0))
theorem inkN0 {e:ℕ} (d:Deck L) (n r:ℕ) (nn:n≤3)
  (b:5*d.cost+10000^2*e≤10000^2*(4*r+25)+5*(40500^2+2*(10000*n*40500))):Rate d n r e:=by
 interval_cases n<;>norm_num[Rate] at *<;>omega
theorem inkN4_eq (b q y r:ℕ) (v:q^2+8*b*q+5*b^2=y):
  b^2*(4*r+25)+5*(q^2+2*(b*4*q))+5*(b^2*9)=
  b^2*(4*r+45)+5*y:=by rw[←v];ring
theorem inkN4 {e:ℕ} (d:Deck L) (r:ℕ)
  (b:5*d.cost+10000^2*e≤10000^2*(4*r+25)+5*(30500^2+2*(10000*4*30500))+5*(10000^2*9)):
  Rate d 4 r e:=by
 simp only[Rate,show ¬(4:ℕ)=0 by decide,show ¬((4:ℕ)=1∨4=2) by decide,show ¬(4:ℕ)≤2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 rw[ite_eq_right (by decide:(4:ℕ)≠5),mul_zero,add_zero]
 exact (inkN4_eq 10000 30500 3870250000 r (by decide)).le
theorem inkN5 {e:ℕ} (d:Deck L) (r:ℕ)
  (b:5*d.cost+10000^2*e≤10000^2*(4*r+25)+5*(50000^2+2*(10000*5*50000))):
  Rate d 5 r e:=by
 simp only[Rate,show ¬(5:ℕ)=0 by decide,show ¬((5:ℕ)=1∨5=2) by decide,show ¬(5:ℕ)≤2 by decide,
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
  (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (permit:Curve.Fit54 g n B bon):
  ∃d:Deck L,Rate d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (bon) ∧
   (3≤ n→ n≤4→ [0]∈d.keys∧d.wt [0]=70500) ∧
   (n=5→ [0]∈d.keys∧d.wt [0]=100000) ∧
   (1≤ n→ n≤2→ [0]∈d.keys∧20250≤d.wt [0]) ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then (if n=5 then 50000 else 40500) else 0) ∧
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)≤ s.r+(if n≤2 then 4 else 0):=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 have hn:g.h≠0:=by intro z;apply rn;rw[z,resultant_zero_right];simp
 let p:=g.plant B hp
 by_cases e:n=4
 ·subst n
  obtain ⟨d,c,k,w,j⟩:=ink4 a hp B hn m f permit
  refine ⟨d,?_,fun _ _=>⟨k,w⟩,fun h=>False.elim ((by decide:(4:ℕ)≠5) h),fun _ h=>False.elim ((by decide:¬(4:ℕ)≤2) h),?_⟩
  ·exact inkN4 d _ c
  intro s
  simpa using j s
 by_cases h:n=5
 ·subst n
  obtain ⟨d,c,k,w,j⟩:=ink a p 50000 ⟨by decide,by decide⟩ m f hn permit
  refine ⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)≤4) l),fun _=>⟨k,w⟩,fun _ l=>False.elim ((by decide:¬(5:ℕ)≤2) l),?_⟩
  ·exact inkN5 d _ c
  intro s
  obtain ⟨v,u⟩:=j s
  exact ⟨v,inkT 5 _ _ _ (Or.inr rfl) u⟩
 obtain ⟨d,c,k,w,j⟩:=ink a p 40500 ⟨by decide,by decide⟩ m f hn permit
 have top:=a.top
 refine ⟨d,?_,?_,fun hn5=>False.elim (h hn5),fun _ _=>⟨k,by omega⟩,?_⟩
 ·exact inkN0 d n _ (by omega) c
 ·intro l hi
  have e:n=3:=by omega
  rw[e] at w
  exact ⟨k,w⟩
 intro s
 obtain ⟨v,u⟩:=j s
 rw[ite_eq_right h]
 exact ⟨v,inkT _ _ _ _ (Or.inl (by omega)) u⟩
