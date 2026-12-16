import ProximityPrize.SubmissionLower.PolarAxis90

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

def fibre (I:Ideal Ambient) (s:Polynomial K1.K) :=
  I ⊔ Ideal.span ({yo-cX (atX s),zo-cX (atX s.derivative)}:Set Ambient)
abbrev proj (I:Ideal Ambient) := Ideal.Quotient.mk I

lemma fibre_on (h:OnJet I z s) : OnJet (fibre I s) z s := by
  refine sup_le h (Ideal.span_le.mpr ?_)
  intro r hr
  rcases hr with (rfl|rfl)
  · simp [RingHom.mem_ker,jetMarkHom,yo,cX]
  · simp [RingHom.mem_ker,jetMarkHom,zo,cX]

lemma axis_eval (h:fibre I s≤J) (A:ODE) :
    proj J (jetPlaneIncl A)=proj J (cX (jetMarkHom z s (jetPlaneIncl A))):=by
  refine axis_ind (P:=fun f=>proj J f=proj J (cX (jetMarkHom z s f))) ?_ ?_ ?_ ?_ ?_ A
  · intro a; simp [jetMarkHom,cX]
  · have e:yo-cX (atX s)∈J:=h (Ideal.mem_sup_right <| Ideal.subset_span (by simp))
    exact (Ideal.Quotient.eq.mpr e).trans (by simp [yo,jetMarkHom,cX,proj])
  · have e:zo-cX (atX s.derivative)∈J:=h (Ideal.mem_sup_right <| Ideal.subset_span (by simp))
    exact (Ideal.Quotient.eq.mpr e).trans (by simp [zo,jetMarkHom,cX,proj])
  · intro a b ha hb; rw [map_add,ha,hb,map_add,map_add,map_add]
  · intro a b ha hb; rw [map_mul,ha,hb,map_mul,map_mul,map_mul]
lemma d_at_axis (A:ODE) :
    Dx (jetMarkHom z s (jetPlaneIncl A)) =
      jetMarkHom z s (fracFlow (jetPlaneIncl A))+
      atX s.derivative.derivative * jetMarkHom z s (pderiv 3 (jetPlaneIncl A)) :=by
  refine axis_ind (P:=fun f=>Dx (jetMarkHom z s f)=jetMarkHom z s (fracFlow f)+
    atX s.derivative.derivative * jetMarkHom z s (pderiv 3 f)) ?_ ?_ ?_ ?_ ?_ A
  · intro a; simp [jetMarkHom,fracFlow_act,cX]
  · simp [fracFlow_act,jetMarkHom,yo,pderiv_X,Pi.single_apply,Fin.ext_iff]
  · simp [fracFlow_act,jetMarkHom,zo,pderiv_X,Pi.single_apply,Fin.ext_iff]
  · intro a b ha hb; simp only [map_add,ha,hb];ring
  intro a b ha hb
  have lf : fracFlow (a*b)=fracFlow a*b+a*fracFlow b := by
    rw [fracFlow_act,fracFlow_act,fracFlow_act,show _ = _ from coeffD_leib a b,pderiv_mul]
    ring
  rw [map_mul,dx_leib,ha,hb,lf,pderiv_mul]
  simp only [map_add,map_mul]
  ring

lemma axis_combo (A:ODE) (h:fibre I s≤J) (on:OnJet I z s) (ax:fixedOn A I) :
    proj J (fracFlow (jetPlaneIncl A))+
      proj J (cX (atX s.derivative.derivative))*proj J (pderiv 3 (jetPlaneIncl A))=0:=by
  have hm:jetMarkHom z s (jetPlaneIncl A)=0:=on ax
  have e:=d_at_axis s z A
  rw [hm,map_zero] at e
  have cp : proj J (fracFlow (jetPlaneIncl A))=proj J (cX (jetMarkHom z s (fracFlow (jetPlaneIncl A)))):=by
    let eqv:=fun f:Ambient=>proj J f=proj J (cX (jetMarkHom z s f))
    have ea (u v:Ambient) (hu:eqv u) (hv:eqv v):eqv (u+v):=by
      unfold eqv; rw [map_add,hu,hv,map_add,map_add,map_add]
    have em (u v:Ambient) (hu:eqv u) (hv:eqv v):eqv (u*v):=by
      unfold eqv; rw [map_mul,hu,hv,map_mul,map_mul,map_mul]
    suffices eqv (jetPlaneIncl A) ∧ eqv (fracFlow (jetPlaneIncl A)) from this.2
    refine axis_ind (P:=fun f=>eqv f ∧ eqv (fracFlow f)) ?_ ?_ ?_ ?_ ?_ A
    · intro a; simp [eqv,jetMarkHom,cX,fracFlow_act]
    · have y:=axis_eval s z h (Polynomial.C Polynomial.X)
      have t:=axis_eval s z h Polynomial.X
      rw [incl_y] at y
      rw [incl_z] at t
      exact ⟨y,by simpa [eqv,fracFlow_act,yo,zo,pderiv_X] using t⟩
    · have t:=axis_eval s z h Polynomial.X
      rw [incl_z] at t
      exact ⟨t,by simp [eqv,fracFlow_act,zo,pderiv_X,Pi.single_apply,Fin.ext_iff]⟩
    · intro a b ha hb; rw [map_add]; exact ⟨ea _ _ ha.1 hb.1,ea _ _ ha.2 hb.2⟩
    intro a b ha hb
    have lf : fracFlow (a*b)=fracFlow a*b+a*fracFlow b := by
      rw [fracFlow_act,fracFlow_act,fracFlow_act,show _ = _ from coeffD_leib a b,pderiv_mul]
      ring
    rw [lf]
    exact ⟨em _ _ ha.1 hb.1,ea _ _ (em _ _ ha.2 hb.1) (em _ _ ha.1 hb.2)⟩
  rw [cp,d_axis_z,axis_eval s z h A.derivative,←map_mul,←map_mul,←map_add,←map_add,
    ←d_axis_z,←e,map_zero,map_zero]

end Band78A1.Chart90
end

