import ProximityPrize.SubmissionBinaryLower.FourthJetOrd49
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

namespace Measure
variable (m:Measure L) (θ:Ext L)
def depth (m:Measure L) (θ:Ext L):ℝ:=if θ=0 then 1 else min 1 (m.dist 0 θ)
lemma depth_hi : m.depth θ≤1:=by unfold depth;split_ifs <;> first |exact min_le_left _ _|exact le_rfl
lemma depth_lo : 0≤ m.depth θ:=by unfold depth;split_ifs <;> first |exact le_min (by norm_num) (m.dist_nn _ _)|norm_num
lemma depth_pos (v:0< m.depth θ) : m.low θ (m.depth θ):=by
  by_cases z:θ=0
  · exact Or.inl z
  rw [depth,ite_eq_right z,dist,map_zero,zero_add] at v ⊢
  right
  exact (min_le_right _ _).trans (max_le
    ((lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)).le le_rfl)
lemma depth_null (v:0< m.depth θ) (p:L[X]) (h:p.eval 0≠0) : m.dist p θ≤0:=by
  by_contra! a
  let t:=min (m.dist p θ) (m.depth θ)
  have f:m.low (emb L p+θ) t:=by
    right;exact (min_le_left _ _).trans (max_le
      ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl)
  have p0:p≠0:=by intro z;simp [z] at h
  have n:emb L p≠0:=fun v=>p0 (injective (by rwa [map_zero]))
  have q:=f.plus ((m.depth_pos θ v).weaken (min_le_right _ _))
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at q
  have w:=(show 0< t from lt_min a v).trans_le (q.bound n)
  rw [m.pol p0] at w
  have z:0< rootMultiplicity 0 p:=by exact_mod_cast w
  have d:=(cut_ord p0).mpr z
  exact h (by rw [cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d)
lemma depth_price {n:ℕ} (p:BiPoly L) (h:OrdinaryOrder p n) (v:0< m.depth θ):
    m.low ((p.map (emb L)).eval θ) (n*m.depth θ):=by
  rw [eval_eq_sum_range]
  apply Finset.sum_induction _ (fun y=>m.low y (n*m.depth θ))
  · intro a b ha hb;exact ha.plus hb
  · exact Or.inl rfl
  intro j hj
  rw [coeff_map]
  apply ((m.low_poly (coef_ord h j)).mul ((m.depth_pos θ v).pow j)).weaken
  have a:(n:ℝ)≤((n-j:ℕ):ℝ)+j:=by exact_mod_cast (show n≤ n-j+j by omega)
  have b:=mul_le_mul_of_nonneg_right a v.le
  have c:=mul_le_mul_of_nonneg_left (m.depth_hi θ) (show (0:ℝ)≤(n-j:ℕ) by positivity)
  linarith
end Measure

variable {g:Curve L} {m:Measure L} {B n:ℕ}
namespace Factors
variable (f:Factors g m)
theorem h_shadow [Infinite L] (hn:g.h≠0) (h:OrdinaryOrder g.h n) :
    (n:ℝ)≤ f.V+∑i,m.depth (f.θ i):=by
  obtain ⟨p,hp,pn,hp'⟩:=m.avoid 0 1 g.h hn f.θ
  have d:cut p 1:=by simpa using hp
  have z:p.eval 0=0:=by rw [cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d
  have a:(n:ℝ)≤((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp (plain_root h p z)
  rw [f.val p pn] at a
  apply a.trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  have hi:m.dist p (f.θ i)≤1:=by simpa using hp' i
  rw [Measure.depth]
  split_ifs with b
  · exact hi
  refine le_min hi ?_
  have t:=m.dist_symm hp (f.θ i) (by rwa [map_zero,zero_add])
  rw [Nat.cast_one,min_eq_right hi] at t
  exact t

theorem f_shadow (p:OrdinaryOrder g.f n) (t:n≤5) (i:Fin 4):
    5*(n*m.depth (f.θ i))≤4*f.F i+5:=by
  by_cases z:0< m.depth (f.θ i)
  · have c:=(m.depth_price _ _ p z).bound (f.fn i)
    have u:(n:ℝ)≤5:=by exact_mod_cast t
    have v:=mul_le_mul_of_nonneg_left (m.depth_hi (f.θ i)) (show (0:ℝ)≤ n by positivity)
    rw [F]
    linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
  have e: m.depth (f.θ i)=0:=le_antisymm (le_of_not_gt z) (m.depth_lo _)
  rw [e,mul_zero,mul_zero]
  linarith [f.F_nn i]
end Factors

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
