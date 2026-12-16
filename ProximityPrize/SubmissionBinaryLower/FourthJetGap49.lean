import ProximityPrize.SubmissionBinaryLower.FourthJetMeasure49
import ProximityPrize.SubmissionBinaryLower.FourthJetLayer49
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

namespace Factors
variable {g:Curve L} {m:Measure L} {B:ℕ} (f:Factors g m) (s:g.Sect B)
theorem away (i:Fin 4) : emb L s.P+f.θ i≠0:=by
  intro z
  have e:=eq_neg_of_add_eq_zero_left z
  rw [CharTwo.neg_eq] at e
  have q:emb L (g.h.eval s.P)=0:=by
    rw [←eval_map_apply, e, f.root]
  exact s.good (Measure.injective (by rwa [map_zero]))

def H (f:Factors g m) (s:g.Sect B) (j:ℕ):ℝ:=
  (if j=0 then 0 else f.V) + ∑i, min (j:ℝ) (m.dist s.P (f.θ i))
def gap (f:Factors g m) (s:g.Sect B) (j:ℕ):ℝ:= f.H s j - s.M j
theorem head : f.H s 0=0:=by
  unfold H
  simp only [Nat.cast_zero,↓reduceIte,zero_add]
  exact Finset.sum_eq_zero (fun i _=>min_eq_left (m.dist_nn _ _))
@[simp] theorem start : f.gap s 0=0:=by rw [gap,f.head,s.zero,Nat.cast_zero,sub_zero]

theorem same {t:g.Sect B} {j:ℕ} (q:cut (s.P+t.P) j):f.gap s j=f.gap t j:=by
  rw [gap,gap,s.same t j q,H,H]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact le_antisymm (le_min (min_le_left _ _) (m.dist_symm (by rwa [add_comm]) _ (f.away t i)))
    (le_min (min_le_left _ _) (m.dist_symm q _ (f.away s i)))

theorem nonneg [Infinite L] (j:ℕ) : 0≤ f.gap s j:=by
  by_cases z:j=0
  · rw[z,f.start]
  have hn:g.h≠0:=fun v=>s.good (by rw [v,eval_zero])
  obtain ⟨p,hp,pn,h⟩:=m.avoid s.P j g.h hn f.θ
  have A:cut g.a (Curve.Sect.a g B):=cutB _ _
  have B':cut g.b (Curve.Sect.b g B):=cutB _ _
  have d:=((s.cutR.down (s.leR j)).add ((A.mul (hp.pow 4)).down (s.ca j))).add
      ((B'.mul (hp.pow 2)).down (s.cb j))
  rw [←g.h_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at d
  have top:(s.M j:ℝ)≤((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp d
  rw [gap,H,if_neg z]
  apply sub_nonneg.mpr
  rw [f.val p pn] at top
  apply top.trans
  apply add_le_add le_rfl
  refine Finset.sum_le_sum (fun i _=>le_min (h i) ?_)
  have w:=m.dist_symm hp (f.θ i) (f.away s i)
  rw [min_eq_right (h i)] at w
  exact w

theorem plusV (hp:g.Prim) (S:Finset (g.Sect B))
    (inj:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
    (∑t∈S,(t.m 0:ℝ)*f.V)≤4*f.V+1:=by
  have h:(∑t∈S,(t.m 0:ℝ))≤(g.firstCap:ℝ):=by exact_mod_cast Curve.Sect.head_sum hp S inj
  rw [←Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  unfold Curve.firstCap
  split_ifs with high
  · norm_num
  have upper:f.V≤1:=f.cap.trans (by
    split_ifs
    · norm_num
    exact_mod_cast le_of_not_gt high)
  norm_num;linarith
end Factors
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
