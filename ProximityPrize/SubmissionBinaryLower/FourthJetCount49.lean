import ProximityPrize.SubmissionBinaryLower.FourthJetEnergy49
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

theorem one (m:Measure L) (θ:Ext L) (t:g.Sect B) (j:ℕ)
    (best:∀s∈p.S j,m.dist s.P θ≤ m.dist t.P θ):
    p.root m θ j≤(t.m j:ℝ)*frac j (m.dist t.P θ):=by
  by_cases z:∃s∈p.S j,(j:ℝ)< m.dist s.P θ
  · obtain ⟨s,hs,pos⟩:=z
    have d:s.key j=t.key j:=(s.keyeq t j).mpr (m.dist_share pos (pos.trans_le (best s hs)))
    unfold root
    rw [Finset.sum_eq_single_of_mem s hs]
    · rw [s.same_m t d]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold frac
      rw [min_eq_left pos.le,min_eq_left (pos.le.trans (best s hs))]
      exact sub_le_sub_right (min_le_min le_rfl (best s hs)) _
    intro a ha ne
    have l:m.dist a.P θ≤ j:=by
      by_contra! h
      exact ne ((p.row j).inj ha hs ((a.keyeq s j).mpr (m.dist_share h pos)))
    rw [frac_eq l,mul_zero]
  push Not at z
  unfold root
  rw [Finset.sum_eq_zero (fun s hs=>by rw [frac_eq (z s hs),mul_zero])]
  exact mul_nonneg (by positivity) (frac_nn _ _)

theorem root_le (i:Fin 4):
    5*(∑j∈Finset.range B,p.root m (f.θ i) j)≤4*f.F i+5:=by
  let A:=(Finset.range B).biUnion p.S
  by_cases z:A.Nonempty
  · obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
    apply le_trans _ (f.fee_cap t p.hp i)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
      (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
  have empty (j:ℕ) (hj:j∈Finset.range B) : p.S j=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
  rw [Finset.sum_eq_zero (fun j hj=>by simp [root,empty j hj])]
  linarith [f.F_nn i]

theorem total_roots:
    5*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤4*(∑i,f.F i)+20:=by
  rw [Finset.sum_comm,Finset.mul_sum (a:=4)]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le f i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  exact z

theorem total_price:
    5*(∑j∈Finset.range B,p.price f j)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
  have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
  have h:(∑j∈Finset.range B, if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact t
    linarith [f.zero]
  rw [Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
  have u:=p.total_roots f
  unfold Factors.F at u
  linarith

include f in
theorem budget [Infinite L]:
    5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
  have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤5 by norm_num)).trans (p.total_price f)
  unfold E at h
  exact_mod_cast h
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
