import ProximityPrize.SubmissionLower.TarImage90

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
structure Frame (A:RegularChart U s g H n) (W:Type) [Field W] where
  D:Derivation ℕ W W
  ι:FX→+*W
  φ:SourceRing n →+*W
  ev:Evaluates D ι φ
  ker:∀p,φ p=0↔p∈A.source
  distinct:Set.InjOn s (U:Set K)
variable {W:Type} [Field W] {A:RegularChart U s g H n} {d r:ℕ}
namespace Frame
variable (b:Frame A W)

theorem specialise {p:SourceRing n} (e:b.φ p=0) {a:K} (ha:a∈U) :
    markEval (A.parameter a) (s a) p=0 := A.lies_on a ha p ((b.ker p).mp e)
theorem inside {p:SourceRing n} {c j:ℕ} (cp:0<c) (jp:0<j)
    (pb:p∈box n c j) (ub:j*(g*H)+c*H<U.card)
    (all:∀a∈U,markEval (A.parameter a) (s a) p=0) : b.φ p=0:=by
  by_contra e
  exact (not_le_of_gt ub) (slice_count A b.distinct cp jp pb (mt (b.ker p).mpr e) U (Subset.refl _) all)
theorem dx_origin (t:K) : b.D (b.ι (center-seedEmbedding t))=1:= by
  have ec:Dx (center-seedEmbedding t)=1:=by
    have e: center-seedEmbedding t=atX (Polynomial.X-Polynomial.C t):=by
      simp only [atX,liftPoly,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
        center,seedEmbedding]
      rfl
    rw [e,K1_14_6_1.Dx_atX,map_sub,derivative_X,derivative_C,sub_zero]
    simp [atX,liftPoly]
  rw [b.ev.dx,ec,map_one]

def fee (g d:ℕ):ℕ:=(2*d+1)*(2*g-1)+1
theorem curve_holder (hg:0<g) (hd:100≤d)
    (ub:fee g d*H<U.card) : b.φ (flatten A.equation)=0:=by
  have bb:1*(g*H)+g*H<U.card:=by
    refine lt_of_le_of_lt ?_ ub
    rw [one_mul,←add_mul]
    apply Nat.mul_le_mul_right
    unfold fee
    nlinarith only [Nat.mul_le_mul (show 2≤2*d+1 by omega) (show g≤2*g-1 by omega)]
  apply b.inside hg (by decide:0<1) (flatten_bound A.equation_degree) bb
  intro a ha
  rw [eval_flatten,A.root a ha,map_zero]

theorem nonzero_at {a:K} (ha:a∈U) :
    markEval (A.parameter a) (s a) (separant (flatten A.equation))≠0:=by
  rw [eval_separant]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ FX)).mpr (A.simple a ha)
theorem denom (ub:fee g d*H<U.card) :
    b.φ (separant (flatten A.equation))≠0:= by
  obtain ⟨a,ha⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ub)
  exact fun e=>nonzero_at ha (b.specialise e ha)

theorem stationary (hg:0<g) (hd:100≤d)
    (ub:fee g d*H<U.card) (sd:∀a∈U,(s a).natDegree≤d) :
    (b.D : W→W)^[d+1 ] (b.φ ordinate)=0:=by
  let f := flatten A.equation
  have sm : (2*d+1)*1*(g*H)+(1+(2*d+1)*(g-1))*H<U.card:=by
    suffices (2*d+1)*1*(g*H)+(1+(2*d+1)*(g-1))*H=fee g d*H by rw [this];exact ub
    unfold fee
    rw [show 2*g-1=g+(g-1) by omega]
    ring
  have ez:b.φ (cleared f d)=0:=by
    apply b.inside (by positivity:0<1+(2*d+1)*(g-1)) (by positivity)
      (cleared_bound hg (flatten_bound A.equation_degree) d) sm
    intro a ha
    have hr:markEval (A.parameter a) (s a) f=0:=by
      unfold f;rw [eval_flatten,A.root a ha,map_zero]
    rw [eval_cleared _ _ _ hr,derivativeAt,iterate_derivative_eq_zero
      (Nat.lt_succ_of_le (sd a ha))]
    simp [atX,liftPoly]
  rw [b.ev.jet (b.curve_holder hg hd ub)] at ez
  exact (mul_eq_zero.mp ez).resolve_left (pow_ne_zero _ (b.denom ub))
end Frame
end TarDX


end Band78A1.Chart90
end

