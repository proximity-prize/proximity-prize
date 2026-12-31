import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.StationaryFast
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {d:Derivation ℤ E E}{P:Ideal (MvPolynomial Coord E)}
 {T:Finset K}{y:K→ Coord→E}{B:Box Coord}{b w v l:ℕ}{c:ℚ}
 {H Q R:MvPolynomial Coord E}{x:Coord→E}
/-- The velocity equation uses no inverse, hence holds even at the ramified sites. -/
theorem Aligned.unscaled(hj:Aligned d x 3)(hq:eval x Q=0)(i:Coord):
  eval x (Implicit.W d (after 3) Q 3 i)=eval x (pderiv 3 Q)*d (x i):=by
 have hy (j:Coord) (hj':j≠3):eval x (after 3 j)=d (x j):=by
  have hh:=hj.trimmed j hj'
  rw[freeze_full] at hh
  exact hh
 by_cases e:i=3
 · subst i
   rw[Implicit.W,if_pos rfl,eval_sub,eval_mul,Implicit.correction d (after 3) Q 3 x hy hq]
   ring
 rw[Implicit.W,if_neg e,sub_zero,eval_mul,hy i e]

theorem Heavy.control_fast(h:Heavy B P T y 291 v l c 49000)
  (he:Speeds B l 291 v)(hj:∀z∈T,Aligned d (y z) 3)
  (hq:Q∈P)(hb:Q.totalDegree≤292)(hw:WeightCap Fin.val (v+2) Q):
  Controlled B ((Stationary.fast d Q).differential d) T y 291 v:=by
 have h₁:(Stationary.fast d Q).Small B.S 291:=by
  rw[he.first]
  exact Stationary.ordinary d hb (by decide) (by decide)
 have h₂:(Stationary.fast d Q).Small B.T v:=by
  rw[he.second]
  exact Stationary.index d hw (by have:=he.index;omega)
 refine⟨fun {_ _} hf=>⟨h₁.growth hf.first,h₂.growth hf.second⟩,?_⟩
 intro z hz
 exact Tangent.thickened ((hj z hz).unscaled
  (Q:=Q) (by rw[←aeval_eq_eval];exact h.sites z hz Q hq)) 1

theorem Tangent.scale_fast(h:Tangent ((Stationary.fast d Q).differential d) P):
  Tangent ((scalarMotion d Q).differential d) P:=by
 intro R hR
 have hmul:=Ideal.mul_mem_left P (pderiv 3 Q) (h R hR)
 unfold Motion.differential at hmul ⊢
 rw[dr_apply] at hmul ⊢
 simpa only[scalarMotion,Implicit.motion,Stationary.fast,mul_add,mul_sum,mul_assoc] using hmul

/-- A common formulation of the two price windows. -/
def Jammed(d:Derivation ℤ E E)(y:K→ Coord→E)(T:Finset K)(v:ℕ):Prop:=
 ∀D∈flat.frame E 291 (v-1), ∀A∈flat.frame E 292 (v+3),
  ∀C∈flat.frame E 291 v,
  (∀z∈T,eval (y z) A=eval (y z) D*d (y z 3) ∧
   eval (y z) C=eval (y z) (pderiv 3 D)*d (y z 3)) →
  ∀z∈T,eval (y z) D=0

theorem Layers.RigidSamples.jammed(h:RigidSamples d y T):Jammed d y T 126:=
 fun D hD A hA C hC hmove z hz=>by
  by_contra he
  exact h.fixed z hz ⟨D,⟨hD,A,hA,C,hC,hmove⟩,he⟩

theorem Layers.SwiftRigid.jammed(h:SwiftRigid d y T):Jammed d y T 93:=
 fun D hD A hA C hC hmove z hz=>by
  by_contra he
  exact h.fixed z hz ⟨D,⟨hD,A,hA,C,hC,hmove⟩,he⟩

theorem Aligned.transport(hj:Aligned d x 3)(hq:eval x Q=0):
  eval x (-dr d 1 (after 3) Q)=eval x (pderiv 3 Q)*d (x 3):=by
 have hy (i:Coord) (hi:i≠3):eval x (after 3 i)=d (x i):=by
  have hh:=hj.trimmed i hi
  rw[freeze_full] at hh
  exact hh
 rw[map_neg,Implicit.correction d (after 3) Q 3 x hy hq]
 simp[after,mul_comm]

theorem Jammed.obstructs(h:Jammed d y T v)(hj:∀z∈T,Aligned d (y z) 3)
  (hq:∀z∈T,eval (y z) Q=0)
  (hb:Q.totalDegree≤292)(hw:WeightCap Fin.val (v+2) Q)
  (hB:R∈flat.frame E 291 v)
  (hr:∀z∈T,eval (y z) R=eval (y z) (pderiv 3 (pderiv 3 Q))*d (y z 3)):
  ∀z∈T,eval (y z) (pderiv 3 Q)=0:=by
 refine h (pderiv 3 Q) ?_ (-dr d 1 (after 3) Q) ?_ R hB
  (fun z hz=>⟨(hj z hz).transport (hq z hz),hr z hz⟩)
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   refine⟨(WeightCap.of_total hb).pd 3,(hw.pd 3).mono ?_⟩
   change v+2-3≤v-1
   omega
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 exact⟨(dr_cap d 1 (after 3) WeightCap.one (after_one 3) (WeightCap.of_total hb)).neg,
  (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg⟩

theorem Heavy.no_correction(h:Heavy B P T y 291 v l c 49000)
  (he:Speeds B l 291 v)(hj:∀z∈T,Aligned d (y z) 3)
  (hs:Jammed d y T v)(hq:Q∈P)(h₃:pderiv 3 Q∉P)
  (hb:Q.totalDegree≤292)(hw:WeightCap Fin.val (v+2) Q)
  (hB:R∈flat.frame E 291 v):
  ¬ (∀z∈T,eval (y z) R=eval (y z) (pderiv 3 (pderiv 3 Q))*d (y z 3)):=by
 intro hr
 apply h₃
 refine h.contains (he.ordinary_charge _) (t:=1) (by decide) ?_ ?_
 · have h':=total_of_cap ((WeightCap.of_total hb).pd 3)
   change (pderiv 3 Q).totalDegree≤292-1 at h'
   omega
 intro z hz
 rw[thick_one,aeval_eq_eval]
 exact hs.obstructs hj (fun i hi=>by rw[←aeval_eq_eval];exact h.sites i hi Q hq)
  hb hw hB hr z hz

theorem Heavy.bent(h:Heavy B P T y 291 v l c 49000)
  (he:Speeds B l 291 v)(hj:∀z∈T,Aligned d (y z) 3)
  (hs:Jammed d y T v)(hq:Q∈P)(h₃:pderiv 3 Q∉P)
  (hb:Q.totalDegree≤292)(hw:WeightCap Fin.val (v+2) Q):
  pderiv 3 (pderiv 3 Q)∉P:=by
 intro h₂
 apply h.no_correction he hj hs hq h₃ hb hw (R:=0) (Submodule.zero_mem _)
 intro z hz
 have hzero:eval (y z) (pderiv 3 (pderiv 3 Q))=0:=by
  rw[←aeval_eq_eval]
  exact h.sites z hz _ h₂
 rw[map_zero,hzero,zero_mul]

/-- The surface obstruction produces an implicit law with a nonzero
first and second derivative. Both associated derivations preserve P. -/
theorem Heavy.forced(h:Heavy B P T y 291 v l c 49000)
  (he:Speeds B l 291 v)(hj:∀z∈T,Aligned d (y z) 3)
  (hs:Jammed d y T v)(hH:H∈P)(hp:Prime H)
  (hL:Law H 3 b w)(hi:3∈H.vars)(hb:b≤292)(hw:w≤v+2)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧ ∀z∈T,eval (y z) F=0):
  ∃Q a,Law Q 3 b a∧a-3≤w-3∧Derived d H Q∧Q∈P ∧
   pderiv 3 Q∉P∧pderiv 3 (pderiv 3 Q)∉P ∧
   Tangent ((Stationary.fast d Q).differential d) P ∧
   Tangent ((scalarMotion d Q).differential d) P:=by
 obtain⟨Q,a,hQ,ha,hder,hq,h₃⟩:=h.full he hj (by omega) hL hi
  (by omega:b<2130706433) hH
 have hb':=hQ.ordinary.trans hb
 have hw':WeightCap Fin.val (v+2) Q:=
  hQ.index.mono (by have:=he.index;omega)
 have hm:=h.control_fast he hj hq hb' hw'
 have ht:=h.coupled_implies_tangent he (p:=2130706433) (by decide) (by decide)
  hQ hm hq h₃ hb hH hp (hL.ordinary.trans hb) haux
 exact⟨Q,a,hQ,ha,hder,hq,h₃,h.bent he hj hs hq h₃ hb' hw',ht,ht.scale_fast⟩

end Aster71
end
#print axioms Aster71.Heavy.forced
