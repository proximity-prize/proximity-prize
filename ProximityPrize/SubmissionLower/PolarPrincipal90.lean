import ProximityPrize.SubmissionLower.PolarMany90
import ProximityPrize.SubmissionLower.Fast076
import ProximityPrize.SubmissionLower.Fast067

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (Shape FX Jet L atX seedEmbedding)
open K1_14_2 (Ambient toJet ODE jetMarkHom OnJet)
open K1_14_2_2 (Active sectionDegree RowCaps jetPlaneIncl fixedOn)
open MvPolynomial
variable {I J:Ideal Ambient}
local instance (priority := 5000) : CommRing (Polynomial FX) :=
  @AddMonoidAlgebra.commRing FX ℕ inferInstance _
local instance (priority := 5000) : CommRing ODE :=
  @AddMonoidAlgebra.commRing (Polynomial FX) ℕ inferInstance _
open K1_14_2_2 (ordinateIncl ODECaps fixedIncl dual)
open K1_14_2_2_5 (jet_image_principal parent_caps)
open K1_14_2_2_2_1 (divisor_caps)
open K1_14_3 (fixedEmbedding)
lemma y_incl (f:Polynomial FX) : jetPlaneIncl (Polynomial.C f)=ordinateIncl f:=by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,incl_c,incl_y]
    simp [ordinateIncl,yo,cX]

lemma fixed_inj : Function.Injective fixedIncl:=by
  exact Polynomial.map_injective _ (Polynomial.map_injective _ (MvPolynomial.C_injective _ _))
lemma fixed_caps {B J:ℕ} {G:ODE} (hg:ODECaps G B J) :
    RowCaps (fixedIncl G) ⟨0,B,J,0⟩:=by
  intro j i he
  have eq: ((fixedIncl G).coeff j).coeff i = MvPolynomial.C ((G.coeff j).coeff i):=by
    simp [fixedIncl,fixedEmbedding,Polynomial.coeff_map]
  rw [eq] at he ⊢
  have hn : (G.coeff j).coeff i≠0:=by
    intro z; exact he (by simp [z])
  have hj : G.coeff j≠0:=by intro z;exact hn (by simp [z])
  exact ⟨hg.2.2 _ _ hn,(Polynomial.le_natDegree_of_ne_zero hj).trans hg.2.1,by simp⟩

structure FAxis (I:Ideal Ambient) (G:ODE) : Prop where
  ideal : I.comap jetPlaneIncl=Ideal.span {G}
  nz : G≠0
  ax : fixedOn G I
  der : pderiv 3 (jetPlaneIncl G)∉I
  degree : ∀ b j u:ℕ, W b j u (jetPlaneIncl G) ≤ b*sectionDegree I 2+j*sectionDegree I 1

lemma make_axis (a:Active I) (nd:¬dual I) (small:sectionDegree I 1<K1.p) :
    ∃ G:ODE,FAxis I G := by
  obtain ⟨G,gn,hi⟩:=jet_image_principal a nd
  obtain ⟨H,hc,hm⟩:=parent_caps K1_14_2_2_5_1.proof K1_14_2_2_5_2.proof a nd
  have div:G∣H:=by apply Ideal.mem_span_singleton.mp; rw [←hi]; exact hm
  have g : fixedOn G I := by
    change G∈I.comap jetPlaneIncl
    rw [hi]
    exact Ideal.subset_span rfl
  refine ⟨G,hi,gn,g,?_,?_⟩
  · have hs : G.natDegree<K1.p:=(Polynomial.natDegree_le_of_dvd div hc.1).trans_lt
      (hc.2.1.trans_lt small)
    have pos:0<G.natDegree:=by
      by_contra! h
      have e:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
      have fm:jetPlaneIncl G∈I:=g
      have mm : ordinateIncl (G.coeff 0)∈I:=by rw [←y_incl,←e];exact fm
      have c :G.coeff 0=0:=a.ordinate_dominant ((Ideal.Quotient.eq_zero_iff_mem.mpr mm).trans
        (map_zero _).symm)
      exact gn (by rw [e,c,map_zero])
    rw [d_axis_z]
    intro bad
    exact K1_14_2_1_1.derivative_not_dvd G pos hs
      (by apply Ideal.mem_span_singleton.mp; rw [←hi]; exact bad)
  · intro b j u
    have hc':=divisor_caps (P:=fixedIncl H)
      (fun z=>hc.1 (fixed_inj (z.trans (map_zero _).symm))) (fixed_caps hc) (map_dvd fixedIncl div)
    simpa [amount,jetPlaneIncl] using (w_caps _ _).mp hc' b j u
lemma y_not (a:Active I) (v:FX) : yo-cX v∉I:=by
  intro bad
  have e := Ideal.Quotient.eq.mpr bad
  have z : ((Ideal.Quotient.mk I).comp ordinateIncl) Polynomial.X =
      ((Ideal.Quotient.mk I).comp ordinateIncl) (Polynomial.C v):=by
      simpa [RingHom.comp_apply,ordinateIncl,yo,cX] using e
  exact Polynomial.X_ne_C v (a.ordinate_dominant z)

lemma FAxis.eval_ne {G:ODE} (g:FAxis I G) (a:Active I) (v:FX) :
    G.map (Polynomial.evalRingHom v)≠0:=by
  intro he
  have d:Polynomial.C (Polynomial.X-Polynomial.C v)∣G := by
    refine (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr ?_
    intro k
    apply Polynomial.dvd_iff_isRoot.mpr
    change (Polynomial.evalRingHom v) (G.coeff k)=0
    rw [←Polynomial.coeff_map,he,Polynomial.coeff_zero]
  obtain ⟨H,eq⟩:=d
  have m : jetPlaneIncl G∈I:=g.ax
  rw [eq,map_mul,y_incl,map_sub] at m
  have h : jetPlaneIncl H ∈ I := (a.prime.mem_or_mem m).resolve_left (by
    simpa [ordinateIncl,yo,cX] using y_not a v)
  have he : G ∣ H:=by
    apply Ideal.mem_span_singleton.mp
    rw [←g.ideal]
    exact h
  obtain ⟨K,e⟩:=he
  have unit : 1 = Polynomial.C (Polynomial.X-Polynomial.C v)*K := by
    apply mul_left_cancel₀ g.nz
    rw [mul_one,mul_left_comm,←e]
    exact eq
  have w:=congrArg (Polynomial.map (Polynomial.evalRingHom v)) unit
  simp at w

end Band78A1.Chart90
end

