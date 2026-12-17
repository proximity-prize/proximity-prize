import ProximityPrize.SubmissionLower.PolarGet90
import ProximityPrize.SubmissionLower.PolarDx90

section MergedPolarFlow90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (Shape FX Jet)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active sectionDegree RowCaps)
open K1_14_3_2 (ProperPair)
open MvPolynomial
variable {I : Ideal Ambient}
open K1_14 (L atX seedEmbedding)
variable (P Q : Ambient) (i:Fin 4)

def pd (i:Fin 4) : Ambient →+ Ambient := (pderiv i).toAddMonoidHom
@[simp] theorem pd_act (i : Fin 4) (x:Ambient) : pd i x=pderiv i x:=rfl
theorem pd_leib (i:Fin 4) : Leib (pd i) := fun _ _=>pderiv_mul
def fracFlow : Ambient→+Ambient := coeffD + (MvPolynomial.X 3 : Ambient) • pd 2
theorem fracFlow_act (f:Ambient) :
    fracFlow f = coeffD f + MvPolynomial.X 3 * pderiv 2 f := rfl
def sid : Ambient := pderiv 3 P*fracFlow Q-pderiv 3 Q*fracFlow P
def vel : Ambient := pderiv i Q*fracFlow P-pderiv i P*fracFlow Q
def det : Ambient := bracket i 3 P Q
theorem det_act : det P Q i=pderiv i P*pderiv 3 Q-pderiv 3 P*pderiv i Q:=rfl
def flow : Ambient →+ Ambient := det P Q i • fracFlow + sid P Q • pd i + vel P Q i • pd 3
theorem flow_act (f:Ambient) : flow P Q i f =
    det P Q i * fracFlow f + sid P Q * pderiv i f + vel P Q i * pderiv 3 f:=rfl

theorem flow_p : flow P Q i P=0:=by
  simp only [flow_act,det_act,sid,vel]; ring
theorem flow_q : flow P Q i Q=0:=by
  simp only [flow_act,det_act,sid,vel]; ring
theorem flow_leib : Leib (flow P Q i):=by
  intro x y
  simp only [flow_act,fracFlow_act,show ∀ x y, coeffD (x*y)=coeffD x*y+x*coeffD y from coeffD_leib,pderiv_mul]
  ring
theorem flow_tangent (a:Active I) (p:P∈I) (q:Q∈I) (n:det P Q i∉I) :
    ∀ x∈I,flow P Q i x∈I:=
  tangent a.prime (active_pair a) p q (pd i) (pd 3) _ (pd_leib i) (pd_leib 3)
    (flow_leib P Q i) n (flow_p ..) (flow_q ..)

lemma w_X (b j u:ℕ) (k:Fin 4) : W b j u (MvPolynomial.X k) ≤ wage b j u k:=
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp (X_mem_restrictWeightedDegree _ _ _ le_rfl)
lemma w_fracFlow (b j u:ℕ) (F:Ambient) :
    W b j u (fracFlow F) ≤ b+j+W b j u F :=by
  rw [fracFlow_act]
  refine w_sum ((w_coeffD le_rfl).trans (Nat.le_add_left _ _)) ?_
  exact w_mul (w_X ..) (w_pd _ le_rfl)

lemma w_det (b j u:ℕ) : W b j u (det P Q i) ≤ W b j u P+W b j u Q :=
  w_bracket _ _ le_rfl le_rfl
lemma w_direction (k l:Fin 4) (b j u:ℕ) :
    W b j u (pderiv k P*fracFlow Q-pderiv l Q*fracFlow P) ≤ b+j+(W b j u P+W b j u Q):=by
  apply w_sub
  · exact (w_mul (w_pd _ le_rfl) (w_fracFlow ..)).trans (by omega)
  · exact (w_mul (w_pd _ le_rfl) (w_fracFlow ..)).trans (by omega)
lemma w_flow (b j u:ℕ) (F:Ambient) :
    W b j u (flow P Q i F) ≤ b+j+(W b j u P+W b j u Q)+W b j u F :=by
  rw [flow_act]
  apply w_sum
  · apply w_sum
    · exact (w_mul (w_det ..) (w_fracFlow ..)).trans (by omega)
    · exact w_mul (w_direction P Q 3 3 b j u) (w_pd _ le_rfl)
  · exact w_mul ((w_direction Q P i i b j u).trans (by omega)) (w_pd _ le_rfl)

end Band78A1.Chart90
end


end MergedPolarFlow90

section MergedPolarAxis90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L atX seedEmbedding)
open K1_14_2 (Ambient toJet ODE jetMarkHom toRoot rootSeeds rootIncl)
open K1_14_2_2 (jetPlaneIncl fixedIncl)
open K1_14_3 (fixedEmbedding)
abbrev cX : FX →+* Ambient := MvPolynomial.C
abbrev yo : Ambient := MvPolynomial.X 2
abbrev zo : Ambient := MvPolynomial.X 3

@[simp] lemma incl_c (a:FX) :
  jetPlaneIncl (Polynomial.C (Polynomial.C a))=cX a:=by
  simp [jetPlaneIncl,toJet,fixedIncl,fixedEmbedding,toRoot,rootSeeds,rootIncl,cX]
@[simp] lemma incl_y :
  jetPlaneIncl (Polynomial.C Polynomial.X)=yo:=by
  simp [jetPlaneIncl,toJet,fixedIncl,fixedEmbedding,toRoot,rootSeeds,rootIncl,yo]
@[simp] lemma incl_z :
  jetPlaneIncl Polynomial.X=zo:=by
  simp [jetPlaneIncl,toJet,fixedIncl,fixedEmbedding,toRoot,rootSeeds,rootIncl,zo]

lemma axis_ind {P:Ambient→Prop}
    (c:∀ a:FX,P (cX a)) (y:P yo) (z:P zo)
    (ad:∀a b,P a→P b→P (a+b)) (mu:∀a b,P a→P b→P (a*b))
    (f:ODE) : P (jetPlaneIncl f):=by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ad _ _ ha hb
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,incl_z]
    apply mu
    · induction a using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add,map_add]; exact ad _ _ ha hb
      | monomial k b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,incl_c,incl_y]
        apply mu _ _ (c _)
        induction k with
        | zero => simpa [cX] using c 1
        | succ k ih => rw [pow_succ];exact mu _ _ ih y
    · induction n with
      | zero => simpa [cX] using c 1
      | succ k ih => rw [pow_succ];exact mu _ _ ih z

open MvPolynomial
lemma d_axis (i:Fin 4) (h:i≠2) (k:i≠3) (f:ODE) : pderiv i (jetPlaneIncl f)=0:=by
  refine axis_ind (P:=fun a=>pderiv i a=0) ?_ ?_ ?_ ?_ ?_ f
  · intro a; simp [cX]
  · simp [yo,pderiv_X,Pi.single_apply,h,Ne.symm h]
  · simp [zo,pderiv_X,Pi.single_apply,k,Ne.symm k]
  · intro a b ha hb; rw [map_add,ha,hb,add_zero]
  · intro a b ha hb; rw [pderiv_mul,ha,hb,mul_zero,zero_mul,add_zero]

lemma d_axis_z (f:ODE) : pderiv 3 (jetPlaneIncl f)=jetPlaneIncl f.derivative:=by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial n a =>
    have h:pderiv 3 (jetPlaneIncl (Polynomial.C a))=0:=by
      induction a using Polynomial.induction_on' with
      | add a b ha hb => simp [ha,hb]
      | monomial i b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,incl_c,incl_y]
        simp [cX,yo,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,Polynomial.derivative_X_pow,
        map_mul jetPlaneIncl,map_pow jetPlaneIncl,map_mul jetPlaneIncl,map_mul jetPlaneIncl,map_pow jetPlaneIncl,incl_z,Polynomial.C_eq_natCast,map_natCast jetPlaneIncl,pderiv_mul,h]
    simp [zo,pderiv_pow,pderiv_X,Pi.single_apply]

end Band78A1.Chart90
end


end MergedPolarAxis90
