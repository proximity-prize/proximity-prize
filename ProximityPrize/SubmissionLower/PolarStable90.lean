import ProximityPrize.SubmissionLower.PolarRel90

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
variable (P Q:Ambient) (i:Fin 4) (s:Polynomial K1.K) (z:K1.K)
theorem flow_cX (x:FX) : flow P Q i (cX x)=det P Q i *cX (Dx x):=by
  simp [flow_act,cX,fracFlow_act]
theorem flow_yo (i2:i≠2) : flow P Q i yo=det P Q i*zo:=by
  simp [flow_act,fracFlow_act,yo,zo,pderiv_X,Pi.single_apply,Fin.ext_iff,i2,Ne.symm i2]
theorem flow_zo (i3:i≠3) : flow P Q i zo=vel P Q i:=by
  simp [flow_act,fracFlow_act,zo,pderiv_X,Pi.single_apply,Fin.ext_iff,i3,Ne.symm i3]
theorem flow_y (i2:i≠2) :
    flow P Q i (yo-cX (atX s))=det P Q i*(zo-cX (atX s.derivative)):=by
  rw [map_sub,flow_cX,Dx_atX,flow_yo P Q i i2,mul_sub]

theorem axis_z (h:fibre I s≤J) (on:OnJet I z s) (A:ODE) (ax:fixedOn A I) (i2:i≠2) (i3:i≠3)
    (st:∀ x∈I,flow P Q i x∈I) :
    proj J (pderiv 3 (jetPlaneIncl A)) * proj J (flow P Q i (zo-cX (atX s.derivative)))=0 :=by
  have v:proj J (flow P Q i (jetPlaneIncl A))=0:=Ideal.Quotient.eq_zero_iff_mem.mpr
    (h (Ideal.mem_sup_left (st _ ax)))
  rw [flow_act,d_axis _ i2 i3,mul_zero,add_zero,map_add,map_mul,map_mul] at v
  have e:=axis_combo s z A h on ax
  rw [map_sub, flow_zo _ _ _ i3,flow_cX,Dx_atX,map_sub,map_mul]
  linear_combination v - proj J (det P Q i) * e

theorem stable_z (on:OnJet I z s) (A:ODE) (ax:fixedOn A I) (i2:i≠2) (i3:i≠3)
    (st:∀ x∈I,flow P Q i x∈I)
    (good:jetMarkHom z s (pderiv 3 (jetPlaneIncl A))≠0) :
    flow P Q i (zo-cX (atX s.derivative))∈fibre I s :=by
  have e:=axis_z P Q i s z (J:=fibre I s) le_rfl on A ax i2 i3 st
  rw [d_axis_z,axis_eval s z (I:=I) (J:=fibre I s) le_rfl A.derivative] at e
  rw [d_axis_z] at good
  have u := ((isUnit_iff_ne_zero.mpr good).map cX).map (proj (fibre I s))
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((u.mul_right_inj).mp (e.trans (mul_zero _).symm))
lemma stable_fibre (on:OnJet I z s) (A:ODE) (ax:fixedOn A I) (i2:i≠2) (i3:i≠3)
    (st:∀ x∈I,flow P Q i x∈I)
    (good:jetMarkHom z s (pderiv 3 (jetPlaneIncl A))≠0) :
    ∀ x∈fibre I s,flow P Q i x∈fibre I s:=by
  intro x hx
  obtain ⟨y,hy,t,ht,rfl⟩:=Submodule.mem_sup.mp hx
  obtain ⟨a,b,rfl⟩:=Ideal.mem_span_pair.mp ht
  have v:yo-cX (atX s)∈fibre I s:=Ideal.mem_sup_right <| Ideal.subset_span (by simp)
  have w:zo-cX (atX s.derivative)∈fibre I s:=Ideal.mem_sup_right <| Ideal.subset_span (by simp)
  have dv:flow P Q i (yo-cX (atX s))∈fibre I s:=by
    rw [flow_y _ _ _ _ i2]
    exact (fibre I s).mul_mem_left _ w
  have dw:=stable_z P Q i s z on A ax i2 i3 st good
  rw [map_add,map_add,show _ = _ from flow_leib P Q i a _,show _ = _ from flow_leib P Q i b _]
  exact (fibre I s).add_mem (Ideal.mem_sup_left (st _ hy))
    ((fibre I s).add_mem
      ((fibre I s).add_mem ((fibre I s).mul_mem_left _ v) ((fibre I s).mul_mem_left _ dv))
      ((fibre I s).add_mem ((fibre I s).mul_mem_left _ w) ((fibre I s).mul_mem_left _ dw)))

end Band78A1.Chart90
end

