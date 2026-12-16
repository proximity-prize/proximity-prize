import ProximityPrize.SubmissionLower.Link14Lift
import ProximityPrize.SubmissionLower.Merge03Row
/-! Integrate the order-133480 test supplied by `chart_branch` in the
contracted field, then specialize coefficients in the geometric field.
The message observations use length 133472. The chart keeps its weaker
degree bound, with all slots from 133480 to 133671 proved zero. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open K1_13 (Row Geom TrueWeightLE taylorLength atJet)
open K1_13_6 (GeoJets GeoField separant jetNumerator toGeneric Invariant markIdeal)
open K1_13_6_3 (CoeffIdeal dimension extendIdeal freshImage FreshBirational coefficientKernel
  trajectory componentConstants JetField Integrated onComponent genericArgument coeffPoint)
open K1_13_6_3_2 (ContractedField rowAt abscissa jetCoordinate toComponent
  componentRow dividedIterate fromTaylor differentialTaylor chartTaylor)
open MvPolynomial (zeroLocus)
open scoped BigOperators Classical
variable {F:Row 4} {«Z» :Ideal GeoJets} {A:CoeffIdeal}

structure Model (F:Row 4) (A:CoeffIdeal):Prop where
  prime:A.IsPrime
  ext: (extendIdeal A).IsPrime
  bir:FreshBirational A
  dim:dimension (freshImage A) = dimension A
  row:toGeneric F ∈ freshImage A
  reg:toGeneric (separant F) ∉ freshImage A

theorem model (ha:A.IsPrime) (hf:toGeneric F ∈ freshImage A)
    (hs:toGeneric (separant F) ∉ freshImage A):Model F A:=by
  obtain ⟨he,hd,_⟩:=K1_13_6_3_3_1.proof A ha
  exact ⟨ha,he,P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof ha he hf hs,
    (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof ha he hf hs).trans hd,hf,hs⟩

def Short (A:CoeffIdeal):Prop:=
  ∀ i:Fin taylorLength,133480 ≤ i.val → MvPolynomial.X i ∈ A

private theorem short_taylor {E:Type} [Field E] [Algebra Geom E]
    (D:Derivation Geom E E) (x y:E) (hz: (D:E → E)^[133480] y = 0) :
    (differentialTaylor D x y).natDegree < 133480:=by
  unfold differentialTaylor fromTaylor
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ (n:=133479) _ ?_)
    (by decide)
  intro i _
  by_cases hi:133480 ≤ i.val
  · have h: (D:E → E)^[i.val] y = 0:=by
      rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply,hz]
      exact Function.iterate_fixed D.map_zero _
    simp [dividedIterate,h]
  · apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,zero_add]
    exact (Polynomial.natDegree_pow_le_of_le i.val (Polynomial.natDegree_X_sub_C_le x)).trans
      (by omega)

theorem integrate (hp: «Z».IsPrime) (hf:toGeneric F ∈ «Z»)
    (hs:toGeneric (separant F) ∉ «Z») (hi:Invariant F «Z»)
    (test:toGeneric (jetNumerator F 133480) ∈ «Z»)
    (light:TrueWeightLE F 30114141) :
    ∃ A,Model F A ∧ Short A ∧ freshImage A ≤ «Z» ∧
      ∀ T:Polynomial Geom,T.natDegree < taylorLength → «Z» ≤ markIdeal T →
        atJet (separant F) T ≠ 0 → coeffPoint T ∈ zeroLocus Geom A:=by
  letI:=hp
  let e:=rowAt «Z»
  let x:=abscissa e
  let y:=jetCoordinate e 0
  let k:=toComponent «Z»
  let U:=chartTaylor (componentRow «Z») F
  obtain ⟨D,hx,shifted,action⟩:=K1_13_6_3_2_1.proof F «Z» hp hf hs hi
  have hn:e (separant F) ≠ 0:=fun h => hs ((K1_13_6_3_2.rowAt_eq_zero «Z» _).mp h)
  have hz: (D:ContractedField «Z» → ContractedField «Z»)^[133480] y = 0:=by
    have h:= (K1_13_6_3_2.rowAt_eq_zero «Z» _).mpr test
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D action] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hn)
  have late: (D:ContractedField «Z» → ContractedField «Z»)^[taylorLength] y = 0:=by
    rw [show taylorLength = 192 + 133480 by decide,Function.iterate_add_apply,hz]
    exact Function.iterate_fixed D.map_zero _
  have eq: (differentialTaylor D x y).map k = U:=by
    have he:chartTaylor e F = differentialTaylor D x y:=by
      apply congrArg (fromTaylor (M:=taylorLength) x)
      funext i
      unfold dividedIterate
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D action,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
    rw [← he]
    exact P0_9_6_3_1.chartTaylor_toComponent «Z» F
  have hd:U.natDegree < 133480:=by
    rw [← eq]
    exact Polynomial.natDegree_map_le.trans_lt (short_taylor D x y hz)
  have first (i:Fin 4):dividedIterate D y i.val = jetCoordinate e i:=
    P0_9_6_3_1.initial_dividedIterate e D shifted i
  have traj:trajectory (componentConstants «Z») F U = 0:=by
    have v:MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i:Fin 4 => dividedIterate D y i.val) F = 0:=by
      simp only [first]
      exact (P0_9_6_3_1.rowAt_eval «Z» F).trans ((K1_13_6_3_2.rowAt_eq_zero «Z» F).mpr hf)
    have constants:k.comp (algebraMap Geom (ContractedField «Z»)) = componentConstants «Z» :=
      RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt «Z» a
    have h:=congrArg (fun t:Polynomial (ContractedField «Z») => t.map k)
      (K1_13_6_3_2_2.proof (ContractedField «Z») D x y hx late F 30114141 light (by decide) v)
    rw [K1_13_6_3_2.map_trajectory,constants,eq,Polynomial.map_zero] at h
    exact h
  have initial (i:Fin 4): (Polynomial.hasseDeriv i.val U).eval
      (onComponent «Z» (MvPolynomial.C genericArgument)) = onComponent «Z» (MvPolynomial.X i):=by
    rw [← eq,Polynomial.hasseDeriv_map,← K1_13_6_3_2.toComponent_abscissa «Z»]
    change ((Polynomial.hasseDeriv i.val (differentialTaylor D x y)).map k).eval (k x) = _
    rw [Polynomial.eval_map_apply]
    have h:=K1_13_6_3_2.fromTaylor_hasse x
      (fun j:Fin taylorLength => dividedIterate D y j.val)
      (i.castLE (by decide:4 ≤ taylorLength))
    change (Polynomial.hasseDeriv i.val (differentialTaylor D x y)).eval x = dividedIterate D y i.val at h
    rw [h,first]
    exact K1_13_6_3_2.toComponent_jetCoordinate «Z» i
  have hspec:=K1_13_6_3_2_3.proof F «Z» hf hs
  have hU:Integrated F F F «Z» U:=
    ⟨hd.trans (by decide),initial,traj,traj,traj,by unfold U; exact hspec⟩
  obtain ⟨_,hle,hf',hs'⟩:=K1_13_6_3_3.trajectory_to_fresh hU hs
  refine ⟨coefficientKernel (componentConstants «Z») U,model (RingHom.ker_isPrime _) hf' hs',?_,hle,hU.specializes⟩
  intro i h
  rw [coefficientKernel,RingHom.mem_ker,MvPolynomial.eval₂Hom_X']
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_le h)

end
end Koala6979.Link14
