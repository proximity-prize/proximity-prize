import ProximityPrize.SubmissionLower.PolarSite90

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
open K1_14_2_2 (ordinateIncl)
lemma dual_yo {D:Ambient} (act:Active I) (hn:D∉I) :
    ∃ f:Ambient→ₗ[FX]FX, f (D*yo)≠0 ∧ f D=0 ∧ ∀ x∈I,f x=0:=by
  let V:=I.restrictScalars FX ⊔ Submodule.span FX ({D}:Set Ambient)
  have no:D*yo∉V:=by
    intro bad
    obtain ⟨x,hx,t,ht,e⟩:=Submodule.mem_sup.mp bad
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp ht
    have ep : D * (yo-cX c) = x :=by
      change x+c • D=D*yo at e
      rw [mul_sub,←e,mul_comm D (cX c)]
      rw [show cX c * D=c • D from (Algebra.smul_def c D).symm,add_sub_cancel_right]
    have mem:yo-cX c∈I:= (act.prime.mem_or_mem (ep.symm ▸ (show x∈I from hx))).resolve_left hn
    have j : ((Ideal.Quotient.mk I).comp ordinateIncl) Polynomial.X =
      ((Ideal.Quotient.mk I).comp ordinateIncl) (Polynomial.C c):=by
      apply Ideal.Quotient.eq.mpr
      simpa [ordinateIncl,yo,cX] using mem
    exact Polynomial.X_ne_C c (act.ordinate_dominant j)
  obtain ⟨f,hn,e⟩:=Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
  have kill : ∀u∈V,f u=0:=by
    intro u hu
    have h : f u∈V.map f := ⟨u,hu,rfl⟩
    rw [e] at h
    simpa using h
  exact ⟨f,hn,kill D (Submodule.mem_sup_right <| Submodule.subset_span (by simp)),
    fun x hx=>kill x (Submodule.mem_sup_left hx)⟩

lemma scalar_left (f:Ambient→ₗ[FX]FX) (a:FX) (x:Ambient) : f (cX a*x)=a*f x:=by
  rw [show cX a * x=a • x from (Algebra.smul_def a x).symm,LinearMap.map_smul,smul_eq_mul]
lemma bad_sites {ι:Type} (P Q:Ambient) (i:Fin 4) (d:ℕ)
    (act:Active I) (hn:det P Q i ∉ I) (X₀ W₀:ι→K1.K)
    (inj:Function.Injective X₀) (S:Finset ι)
    (all:∀y∈S,cut P Q i d (X₀ y) (W₀ y) ∈ I) : S.card ≤ d := by
  obtain ⟨f,hn,hv,kill⟩:=dual_yo act (D:=det P Q i ^ (2*d)) (fun e=>hn (act.prime.mem_of_pow_mem _ e))
  let a:=fun n=>f (body P Q i d n)
  let g : Polynomial FX:=∑ n∈range (d+1), Polynomial.C (a n)*Polynomial.X^n
  have gn:g≠0:=by
    intro hz
    have e:=congrArg (Polynomial.eval (0:FX)) hz
    unfold g at e
    rw [Polynomial.eval_finsetSum,Finset.sum_eq_single_of_mem 0 (by simp)] at e
    · simp [a,body_zero] at e
      exact hn e
    · intro n _ ne; simp [zero_pow ne]
  have deg : g.natDegree≤d:=by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ.mp (mem_range.mp hn))
  have ineq:(S.image (point ∘ X₀)).card≤g.natDegree:=by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    simp only [Function.comp_apply]
    apply (Polynomial.mem_roots gn).mpr
    have e:=kill _ (all z hz)
    unfold cut at e
    rw [map_sub,map_sum,scalar_left,hv,mul_zero,sub_zero] at e
    unfold Polynomial.IsRoot g
    rw [Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro n _
    rw [scalar_left,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      mul_comm]
  rw [card_image_of_injective S (point_inj.comp inj)] at ineq
  exact ineq.trans deg

end Band78A1.Chart90
end

