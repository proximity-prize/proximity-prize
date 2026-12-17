import ProximityPrize.SubmissionLower.PolarPrincipal90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (Shape FX Jet L atX seedEmbedding)
open K1_14_2 (Ambient toJet ODE jetMarkHom OnJet)
open K1_14_2_2 (Active sectionDegree RowCaps jetPlaneIncl fixedOn)
open MvPolynomial
variable {I J:Ideal Ambient}
open K1_14_2 (CoordinateRing)
open K1_14_2_2_7 (cutComponents cutComponent_curve ConstantSeed movingComponents)
open K1_14_2_2 (ordinateIncl)
local instance (priority := 5000) : CommRing (Polynomial FX) :=
  @AddMonoidAlgebra.commRing FX ℕ inferInstance _
local instance (priority := 5000) : CommRing ODE :=
  @AddMonoidAlgebra.commRing (Polynomial FX) ℕ inferInstance _
variable {s : Polynomial K1.K} {z : K1.K} {G:ODE}
def atMark (on : OnJet J z s) : CoordinateRing J →ₐ[FX] FX :=
  Ideal.Quotient.liftₐ J
    (MvPolynomial.aeval ![seedEmbedding z, (seedEmbedding z)^K1.p, atX s, atX s.derivative])
    (fun _ ha => RingHom.mem_ker.mp (on ha))

lemma algebraic_eq [J.IsPrime] (on:OnJet J z s) (x:Ambient) (hx:IsAlgebraic FX (proj J x)) :
    proj J x=proj J (cX (jetMarkHom z s x)):= by
  let u:=proj J x
  have int:IsIntegral FX u:=hx.isIntegral
  have eq:atMark on u=jetMarkHom z s x:=rfl
  change u=algebraMap FX (CoordinateRing J) (jetMarkHom z s x)
  symm
  apply minpoly.root int
  have hw:=congrArg (atMark on) (minpoly.aeval FX u)
  rw [← Polynomial.aeval_algHom_apply,map_zero,eq] at hw
  simpa [Polynomial.IsRoot,Polynomial.aeval_def] using hw

lemma axis_special (v:FX) (h:yo-cX v∈J) (A:ODE) :
    Polynomial.aeval (proj J zo) (A.map (Polynomial.evalRingHom v))=proj J (jetPlaneIncl A):=by
  have e:proj J yo=proj J (cX v):=Ideal.Quotient.eq.mpr h
  induction A using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,Polynomial.map_add,ha,hb]
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_C,Polynomial.map_X,map_mul,map_pow,Polynomial.aeval_X,
        Polynomial.aeval_C,map_mul jetPlaneIncl,map_pow jetPlaneIncl,incl_z,map_mul (proj J),
        map_pow (proj J)]
    congr 1
    change proj J (cX (a.eval v))=_
    rw [y_incl]
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,Polynomial.eval_add,ha,hb]
    | monomial m a =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_C,Polynomial.eval_X,map_mul,map_pow,map_mul ordinateIncl,
        map_pow ordinateIncl,map_mul,map_mul,map_pow,map_pow]
      have hy: ordinateIncl Polynomial.X=yo:=by simp [ordinateIncl,yo]
      have hc: ordinateIncl (Polynomial.C a)=cX a:=by simp [ordinateIncl,cX]
      rw [hy,hc,e]

lemma fibre_le_ideal (act:Active I) (face:FAxis I G) [J.IsPrime]
    (on:OnJet J z s) (incl:I≤J) (hm:yo-cX (atX s)∈J) :
    fibre I s≤J:=by
  have int : IsAlgebraic FX (proj J zo) :=by
    refine ⟨G.map (Polynomial.evalRingHom (atX s)),face.eval_ne act _,?_⟩
    rw [axis_special _ hm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (incl face.ax)
  have e:=algebraic_eq on zo int
  have ec:jetMarkHom z s zo=atX s.derivative:=by simp [jetMarkHom,zo]
  rw [ec] at e
  apply sup_le incl
  rw [Ideal.span_le]
  intro y hy
  rcases hy with (rfl|rfl)
  · exact hm
  · exact Ideal.Quotient.eq.mp e

lemma surj_dim {k A:Type} [Field k] [CommRing A] [Algebra k A]
    (h:Function.Surjective (algebraMap k A)) : ringKrullDim A≠1:=by
  intro dim
  have v:=ringKrullDim_le_of_surjective (algebraMap k A) h
  rw [dim,ringKrullDim_eq_zero_of_field] at v
  exact one_pos.not_ge v

lemma nc_ideal [J.IsPrime] (dim : ringKrullDim (CoordinateRing J)=1) (on:OnJet J z s)
    (inc:fibre I s≤J) : ¬ConstantSeed J:=by
  intro cs
  have e (i:Fin 4) : proj J (MvPolynomial.X i)=proj J (cX (jetMarkHom z s (MvPolynomial.X i))):=by
    fin_cases i
    · exact algebraic_eq on _ (cs 0)
    · exact algebraic_eq on _ (cs 1)
    · have h:yo-cX (atX s)∈J:=inc (Ideal.mem_sup_right <| Ideal.subset_span (by simp))
      simpa [jetMarkHom,yo] using (Ideal.Quotient.eq.mpr h)
    · have h:zo-cX (atX s.derivative)∈J:=inc (Ideal.mem_sup_right <| Ideal.subset_span (by simp))
      simpa [jetMarkHom,zo] using (Ideal.Quotient.eq.mpr h)
  have eq:proj J=((proj J).comp cX).comp (jetMarkHom z s):=by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [jetMarkHom,cX]
    · exact e
  have surj:Function.Surjective (algebraMap FX (CoordinateRing J)):=by
    intro x
    obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
    exact ⟨jetMarkHom z s p,(RingHom.congr_fun eq p).symm⟩
  exact surj_dim (k:=FX) (A:=CoordinateRing J) surj dim

end Band78A1.Chart90
end

