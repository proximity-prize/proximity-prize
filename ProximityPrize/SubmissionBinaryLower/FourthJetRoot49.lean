import ProximityPrize.SubmissionBinaryLower.FourthJetGap49
import ProximityPrize.SubmissionBinaryLower.FourthJetWeight49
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

variable {g:Curve L} {m:Measure L} {B:ℕ}
lemma Measure.low_deriv (m:Measure L) {p:L[X]} {n:ℕ} (h:cut p n) :
    m.low (emb L p.derivative) ((n:ℝ)-1):=by
  apply (m.low_poly h.deriv).weaken
  have e:(n:ℝ)≤((n-1:ℕ):ℝ)+1:=by exact_mod_cast (show n≤ n-1+1 by omega)
  linarith

lemma Measure.any (m:Measure L) (p:L[X]) :m.low (emb L p) 0:=by
  simpa using m.low_poly (p:=p) (j:=0) (by simp [cut])

namespace Factors
variable (f:Factors g m) (s:g.Sect B)
def F (f:Factors g m) (i:Fin 4):ℝ:=m.val ((g.f.map (emb L)).eval (f.θ i))-5*min 0 (m.val (f.θ i))
theorem F_nn (i:Fin 4) : 0≤ f.F i:=by
  let t:=min 0 (m.val (f.θ i))
  have neg:t≤0:=min_le_left _ _
  have x:m.low (f.θ i) t:=Or.inr (min_le_right _ _)
  rw [F,sub_nonneg]
  apply Measure.low.bound _ (f.fn i)
  change m.low _ (5*t)
  simp only [Curve.f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
    eval_mul,eval_add,eval_C,eval_X,eval_pow]
  apply Measure.low.plus
  · apply Measure.low.plus
    · apply Measure.low.plus
      · apply Measure.low.plus
        · apply Measure.low.plus
          · exact ((m.any _).mul (x.pow 5)).weaken (by norm_num)
          · exact ((m.any _).mul (x.pow 4)).weaken (by norm_num;linarith)
        · exact ((m.any _).mul (x.pow 3)).weaken (by norm_num;linarith)
      · exact ((m.any _).mul (x.pow 2)).weaken (by norm_num;linarith)
    · exact ((m.any _).mul x).weaken (by linarith)
  · exact (m.any _).weaken (by linarith)

theorem shift_eval (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i) :
    (g.f.map (emb L)).eval (f.θ i)=
    emb L (g.h.eval s.P).derivative*z+emb L (g.D s.P)*z^2+emb L g.b.derivative*z^3+
      emb L (g.E s.P)*z^4+emb L g.a.derivative*z^5:=by
  have h:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval z) s.shift_f
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
    Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
  have k:emb L s.P+z=f.θ i:=by rw [e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rwa [k,f.root,zero_mul,add_zero] at h

theorem gain (i:Fin 4) (a:0< m.dist s.P (f.θ i)) :
    s.fee B (m.dist s.P (f.θ i))+m.dist s.P (f.θ i)-1≤ f.F i:=by
  let t:=m.dist s.P (f.θ i)
  let z:=emb L s.P+f.θ i
  have zt:m.low z t:=by
    right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
  have tn:0≤ t:=a.le
  rw [F]
  apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
  apply Measure.low.bound _ (f.fn i)
  rw [f.shift_eval s i z rfl]
  change m.low _ (s.fee B t+t-1)
  apply Measure.low.plus
  · apply Measure.low.plus
    · apply Measure.low.plus
      · apply Measure.low.plus
        · exact ((m.low_deriv s.cutR).mul zt).weaken (by linarith [s.fee_r tn])
        · have d:cut (g.D s.P) s.d:=cutB _ _
          exact ((m.low_poly d).mul (zt.pow 2)).weaken (by norm_num;linarith [s.fee_d tn])
      · have d:cut g.b (Curve.Sect.b g B):=cutB _ _
        exact ((m.low_deriv d).mul (zt.pow 3)).weaken (by norm_num;linarith [s.fee_b tn])
    · have d:cut (g.E s.P) s.e:=cutB _ _
      exact ((m.low_poly d).mul (zt.pow 4)).weaken (by norm_num;linarith [s.fee_e tn])
  · have d:cut g.a (Curve.Sect.a g B):=cutB _ _
    exact ((m.low_deriv d).mul (zt.pow 5)).weaken (by norm_num;linarith [s.fee_a tn])

theorem fee_cap (hp:g.Prim) (i:Fin 4) :
    5*s.fee B (m.dist s.P (f.θ i))≤4*f.F i+5:=by
  rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
  · rw [←z,s.fee_zero];linarith [f.F_nn i]
  linarith [s.small hp pos.le,f.gain s i pos]
end Factors
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
