import ProximityPrize.SubmissionLower.AxisRows89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

open K1_14_3 (seedFibreEval seedGeneric)
open NativeGraphExceptional (den rhs)
open NativeProjectedWitness (graph_eq)
variable {G:Pade.Row SeedField} {A B:Equation}

theorem eval_ground (F:Equation) (y v:SeedClosure) :
    seedFibreEval y v (C F)=(F.map seedGeneric).eval y := by
  change (eval₂RingHom (eval₂RingHom seedGeneric y) v) (C F) = _
  rw [coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval_map]

theorem cut_ground (h:ProjectedProduct {q} H) (m:C F∈q.asIdeal) : H∣F := by
  by_cases n:F=0
  · rw [n];exact dvd_zero _
  have o:∀ p∈({q}:Finset Surface),OrderAt p (C F) 1:=by
    intro p hp z v atz
    have pq:=mem_singleton.mp hp
    subst p
    have eq:=m
    rw [←atz,RingHom.mem_ker,eval_ground] at eq
    rw [fibreRow,Polynomial.map_C,coe_mapRingHom]
    apply (PadeJetOrder.point_order_iff ..).mpr
    intro i
    rw [taylor_C]
    cases i
    · rw [coeff_C_zero,Nat.sub_zero,pow_one]
      exact dvd_iff_isRoot.mpr eq
    · simp
  simpa using h.divides_leading (C F) 1 (by simpa using n) o

theorem small_ground (h:ProjectedProduct {q} H) (m:C F∈q.asIdeal)
    (lt:axisDegree F 1<axisDegree H 1) : F=0 := by
  by_contra n
  obtain ⟨R,fac⟩:=cut_ground h m
  have rn:=right_ne_zero_of_mul (fac ▸ n)
  rw [fac,axisDegree_mul h.primitive.ne_zero rn] at lt
  omega

theorem den_out (geo:Parent q) (N:Native G) (gp:G.primitive)
    (owner:N.poly∈q.asIdeal) : C (den N) ∉ q.asIdeal := by
  intro hn
  have hn':C (rhs N) ∈ q.asIdeal:=by
    rw [←graph_eq N gp] at owner
    have hn0:=Ideal.mul_mem_right (Polynomial.X : Jet) _ hn
    have d:=q.asIdeal.sub_mem hn0 owner
    rwa [sub_sub_cancel] at d
  obtain ⟨z,v,atq,_⟩:=geo.seed_side
  rw [←atq,RingHom.mem_ker,eval_ground] at hn hn'
  obtain ⟨u,w,bez⟩:=NativeGraphExceptional.coprime_generic N gp
  apply_fun eval z at bez
  simp [hn,hn'] at bez

end Research6966.AxisWitness89
end

