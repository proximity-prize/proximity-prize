import ProximityPrize.SubmissionBinaryLower.FourthJetShadow49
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
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
def Empty (p:Forest g B) := ∀s:g.Sect B,s.P.eval 0≠0

theorem head_aug (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n) :
    (∑s∈p.S 0,s.m 0)+n≤ g.firstCap:=by
  obtain ⟨q,qn,hc,v,h⟩:=g.head_poly_plus p.hp
  have dvd:(∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0)∣q:=by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj ne
      refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ?_))).pow
      intro u
      exact ne ((p.row 0).inj hi hj (by simp [Sect.key0,u]))
    exact fun s _=>h s
  have x:X^n∣q:=by
    rcases v with v|v
    · rw [v,residue,X_pow_dvd_iff]
      intro j hj
      rw [coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
      exact pf 0 j (by omega)
    rw [v,residue,X_pow_dvd_iff]
    intro j hj
    rw [coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
    exact ph 0 j (by omega)
  have hc':IsCoprime (∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0) (X^n):=by
    apply IsCoprime.prod_left
    intro i _
    have c:=Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (e i)))
    rw [C_0,sub_zero] at c
    exact c.pow
  have d:=(natDegree_le_of_dvd (hc'.mul_dvd dvd x) qn).trans hc
  rw [natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _)))
    (pow_ne_zero _ X_ne_zero),natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
  simpa only [natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one] using d

theorem aug_vert (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n) :
    (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V≤4*f.V+1:=by
  have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)≤(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e pf ph
  rw [←Finset.sum_mul,←add_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  unfold Curve.firstCap
  split_ifs with high
  · norm_num
  have upper:f.V≤1:=f.cap.trans (by
    split_ifs
    · norm_num
    exact_mod_cast le_of_not_gt high)
  norm_num;linarith

theorem aug_one (e:p.Empty) (pf:OrdinaryOrder g.f n) (t:n≤5) (i:Fin 4):
    5*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤4*f.F i+5:=by
  rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
  · rw [←z,mul_zero,add_zero];exact p.root_le f i
  have zero (j:ℕ):p.root m (f.θ i) j=0:=by
    apply Finset.sum_eq_zero
    intro s _
    rw [frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
  simp only [zero,Finset.sum_const_zero,zero_add]
  exact f.f_shadow pf t i

theorem aug_total (e:p.Empty) (pf:OrdinaryOrder g.f n) (t:n≤5):
    5*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤4*(∑i,f.F i)+20:=by
  rw [Finset.sum_comm,Finset.mul_sum (a:=4),Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one f e pf t i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  exact z

include f in
theorem budget_empty [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
    (ph:OrdinaryOrder g.h n) (t:n≤5):
    5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
  have H:(5:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
    have d:=p.aug_vert f e pf ph
    have h:(∑j∈Finset.range B, if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact d
      have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
      linarith
    have a:=p.total_le f
    rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
    rw [f.many]
    have u:=p.aug_total f e pf t
    unfold Factors.F at u
    have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
    linarith
  unfold E at H
  exact_mod_cast H
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
