import ProximityPrize.SubmissionLower.TarEq90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open K1_14 (L FX atX seedEmbedding liftPoly)
open K1_14_2_4 K1_14_2_4_2
open P1 (K I node p)
open MvPolynomial
variable {n g H : ℕ} {U:Finset K} {s:K→Polynomial K}

open K1_14_6_1 (derivativeAt Dx Dx_mul rationalJet rationalJet_incl)
variable {W:Type} [Field W] {A:RegularChart U s g H n} {d r:ℕ}
namespace Frame
variable (b:Frame A W)

theorem specialise_base {a:K} (ha:a∈U) (ds:d<K1.p) (sd:(s a).natDegree≤d)
    (z:K) :
    let ψ:=markEval (A.parameter a) (s a)
    let f:=flatten A.equation
    ψ (den f d)≠0 ∧ ψ (den f d)*seedEmbedding ((s a).eval z)=ψ (imageNum f d (center-seedEmbedding z)):=by
  constructor
  · rw [den,map_pow]
    exact pow_ne_zero _ (nonzero_at ha)
  · have hf: markEval (A.parameter a) (s a) (flatten A.equation)=0:=by
      rw [eval_flatten,A.root a ha,map_zero]
    have eq:=image_eq (mark_test (A.parameter a) (s a)) hf d (center-seedEmbedding z)
    rw [RingHom.id_apply,show markEval (A.parameter a) (s a) ordinate = atX (s a) from MvPolynomial.eval_X _] at eq
    rw [flow_mark _ _ _ ds sd] at eq
    exact eq
include b in
theorem occupancy (hg:0<g) (gc:g≤80) (hd:100≤d) (dc:d≤133730)
    (ub:fee g d*H<U.card) (sd:∀a∈U,(s a).natDegree≤d)
    (z w:K) (hm:∃γ∈U,(s γ).eval z≠w) :
    (U.filter fun γ=>(s γ).eval z=w).card ≤192*(g*H)+H:=by
  let f:=flatten A.equation
  let V:=den f d
  let N:=imageNum f d (center-seedEmbedding z)
  have ds:d<K1.p:=dc.trans_lt (by decide)
  have rel:b.φ V*b.base z d=b.φ N:=image_eq b.ev (b.curve_holder hg hd ub) d _
  have vn:b.base z d≠b.φ (MvPolynomial.C (seedEmbedding w)):=by
    obtain ⟨a,ha,miss⟩:=hm
    obtain ⟨hn,eq⟩:=specialise_base ha ds (sd a ha) z
    intro e
    rw [e,←map_mul,←sub_eq_zero,←map_sub] at rel
    have ep:=b.specialise rel ha
    rw [map_sub,map_mul,MvPolynomial.eval_C,sub_eq_zero,←eq] at ep
    exact miss (seedEmbedding.injective (mul_left_cancel₀ hn ep.symm))
  obtain ⟨q,bq,nz,ev⟩:=b.root_equation hg gc hd dc ub sd z
  obtain ⟨c,bc,cn,tr⟩:=polynomial_separator b.φ q bq nz _ _ vn ev
  have bc':c ∈ box n 1 192:=mem_restrictBidegree_mono bc (by decide) le_rfl
  suffices (U.filter fun γ=>(s γ).eval z=w).card ≤192*(g*H)+1*H by simpa using this
  refine slice_count A b.distinct (by decide:0<1) (by decide:0<192)
    bc' (mt (b.ker c).mpr cn) _ (filter_subset _ _) ?_
  intro a ha
  obtain ⟨ha,e⟩:=mem_filter.mp ha
  obtain ⟨hn,eq⟩:=specialise_base ha ds (sd a ha) z
  apply tr V N rel _ (fun _ hz=>b.specialise hz ha) hn
  rw [MvPolynomial.eval_C,←e]
  exact eq.symm
end Frame
end TarDX

end Band78A1.Chart90
end

