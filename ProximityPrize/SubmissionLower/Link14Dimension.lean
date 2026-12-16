import ProximityPrize.SubmissionLower.Link14Singular
import ProximityPrize.SubmissionLower.Solve14Cone
import ProximityPrize.SubmissionLower.Merge03Row

section Pack
/-! On an open graph the two choices of clearing denominator differ
by a power of four. Invariance descends to the physical chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open K1_13 (Geom Row)
open K1_13_6 (separant partialFlow flowNumerator jetNumerator Invariant GeoJets toGeneric)
open K1_13_6_2_2 (fixedFlow fifthFlow numerator rawGraph lift4)
open K1_13_6_2_2_2 (negQuarter negQuarter_mul_four)
open Koala6978.Jet4.AlgGeo (flowNumerator5 partialFlow5 liftRow totalDeriv)
open Koala6978.Jet4.Subcase2b (genToGeo genToGeo_comp_toGen toGen)
open Proof04 (rowMap up slope)
open Solve14 (vector lifted derived openCoord Stable graph)
open scoped Classical

variable {F:Row 4} {P:Ideal Five} {«Z» :Ideal GeoJets}

private theorem fixed_eq (x:Row 5):fixedFlow x = partialFlow5 x:=by
  unfold fixedFlow partialFlow5
  apply congrArg (fun y => K1_13_6_2_2.coefficientDerivative5 x + y)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.C_eq_natCast,mul_right_comm]

theorem slope_eq (F:Row 4):Proof04.slope F = 4 * separant F:=by
  unfold Proof04.slope separant
  rw [map_natCast] <;> norm_num <;> rfl

private theorem quarter: (4:Row 5) * MvPolynomial.C (Polynomial.C negQuarter) = -1:=by
  let r:Geom →+* Row 5:=MvPolynomial.C.comp Polynomial.C
  change 4 * r negQuarter = -1
  rw [mul_comm,← map_ofNat r 4,← map_mul,negQuarter_mul_four,map_neg,map_one]

theorem num_eq (F:Row 4) (n:ℕ) :
    Solve14.num (totalDeriv F) n = 4^n * numerator F n:=by
  induction n with
  | zero =>
    simp only [Solve14.num,numerator,pow_zero,one_mul] <;>
      norm_num [Nat.factorial] <;> rfl
  | succ n ih =>
    let A:Row 5:=numerator F n
    let d:=liftRow (separant F)
    have constant (i:ℕ) (x:Row 5) :
        partialFlow5 (4^i*x) = 4^i * partialFlow5 x:=by
      have he: (4:Row 5)^i = MvPolynomial.C (Polynomial.C ((4:Geom)^i)):=by
        simp only [map_pow,map_ofNat]
      rw [he,Koala6978.Jet4.AlgGeo.partialFlow5_mul,Koala6978.Jet4.AlgGeo.partialFlow5_C]
      rw [Polynomial.derivative_C,map_zero,zero_mul,zero_add]
    have h4:Koala6978.Jet4.AlgGeo.separant5 (totalDeriv F) = 4*d:=by
      rw [Solve14.last_flow,slope_eq,map_mul,map_ofNat]
    simp only [Solve14.num,ih,numerator]
    have step:partialFlow5 (4*d) = 4 * partialFlow5 d:=by
      simpa only [pow_one] using constant 1 d
    have pd:MvPolynomial.pderiv (4:Fin 5) ((4:Row 5)^n * A) =
        4^n * MvPolynomial.pderiv (4:Fin 5) A:=by
      have he: (4:Row 5)^n = MvPolynomial.C ((4:Polynomial Geom)^n):=by
        simp only [map_pow,map_ofNat]
      rw [he,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add]
    rw [flowNumerator5,h4,constant n,step,pd,fifthFlow,graph_eq]
    simp only [fixed_eq,map_natCast]
    change 4*d*(4^n*partialFlow5 A) - 4^n*MvPolynomial.pderiv 4 A*partialFlow5 (totalDeriv F) -
      (n:Row 5)*(4*partialFlow5 d)*(4^n*A) =
      4^(n+1)*(d*partialFlow5 A + MvPolynomial.C (Polynomial.C negQuarter) *
        partialFlow5 (totalDeriv F) * MvPolynomial.pderiv 4 A - (n:Row 5)*partialFlow5 d*A)
    rw [pow_succ (4:Row 5) n]
    linear_combination -((4:Row 5)^n) * partialFlow5 (totalDeriv F) *
      MvPolynomial.pderiv 4 A * quarter

theorem old_mem (R:Row 4) :
    lifted R ∈ P ↔ rowMap R ∈ P.comap up:=by
  rw [lifted,Proof04.rowMap_lift] <;> rfl

theorem above_mem («over» : «Z».comap genToGeo = P.comap up) (R:Row 4) :
    toGeneric R ∈ «Z» ↔ lifted R ∈ P:=by
  rw [old_mem,← «over»]
  change toGeneric R ∈ «Z» ↔ genToGeo (toGen R) ∈ «Z»
  rw [genToGeo_comp_toGen]

theorem base_pair (le:graph F ≤ P):lifted F ∈ P ∧ derived F ∈ P:=
  ⟨le (Proof04.le_sat _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))),
   le (Proof04.le_sat _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))⟩

theorem slope_lift (F:Row 4):openCoord F = 4 * lifted (separant F):=by
  unfold openCoord lifted
  rw [slope_eq,map_mul,map_ofNat,map_mul,map_ofNat]

theorem test_iff (hp:P.IsPrime) (le:graph F ≤ P) (ho:openCoord F ∉ P)
    (i:ℕ):Solve14.testRow F i ∈ P ↔ rowMap (jetNumerator F (133500+i)) ∈ P.comap up:=by
  have hn: (4:Five) ∉ P:=
    fun h => ho (by rw [slope_lift]; exact P.mul_mem_right _ h)
  have hs:lifted (separant F) ∉ P:=
    fun h => ho (by rw [slope_lift]; exact P.mul_mem_left _ h)
  have h:=graph_prime_iff (rowMap (n:=5)) hp (F:=F) hs (base_pair le).2 (133496+i)
  rw [show 133496+i+4 = 133500+i by omega] at h
  rw [Solve14.testRow,num_eq,map_mul,map_pow,map_ofNat,← old_mem]
  refine Iff.trans ?_ h
  exact ⟨fun hh => (hp.mem_or_mem hh).resolve_left (fun e => hn (hp.mem_of_pow_mem _ e)),
    fun hh => P.mul_mem_left _ hh⟩

private theorem lift_flow (R:Row 4) :
    lifted (flowNumerator F R) =
      lifted (separant F) * derived R - derived F * lifted (separant R):=by
  have form (U:Row 4):derived U = lifted (partialFlow U) +
      4 * lifted (separant U) * rowMap (MvPolynomial.X (Fin.last 4):Row 5):=by
    unfold derived lifted
    rw [← graph_eq,rawGraph,map_add,map_mul,map_mul]
    have e:rowMap (MvPolynomial.C (4:Polynomial Geom):Row 5) = 4:=by
      simp only [map_ofNat]
    rw [e] <;> rfl
  rw [form,form]
  simp only [flowNumerator,lifted,map_sub,map_mul]
  ring

theorem invariant (hp:P.IsPrime) (le:graph F ≤ P) (ho:openCoord F ∉ P)
    (st:Stable (vector F) P) («over» : «Z».comap genToGeo = P.comap up) :
    Invariant F «Z» :=by
  intro R hr
  have h:=st _ ((above_mem «over» R).mp hr)
  have e:vector F (lifted R) = openCoord F * derived R:=by
    unfold openCoord lifted derived
    rw [Solve14.vector_row,flowNumerator5,Solve14.last_flow,Solve14.flow_lift,
      Solve14.lift_last,zero_mul,sub_zero,map_mul]
  rw [e] at h
  rw [above_mem «over»,lift_flow]
  exact P.sub_mem (P.mul_mem_left _ ((hp.mem_or_mem h).resolve_left ho))
    (P.mul_mem_right _ (base_pair le).2)

/-- The contraction records every point of the original branch, and
all these points remain on the chosen geometric prime. -/
theorem chart_branch (hp:P.IsPrime) (le:graph F ≤ P) (ho:openCoord F ∉ P)
    (st:Stable (vector F) P) (hx:Solve14.testRow F 0 ∈ P) :
    ∃ «Z» :Ideal GeoJets,«Z».IsPrime ∧ «Z».comap genToGeo = P.comap up ∧
      toGeneric F ∈ «Z» ∧ toGeneric (separant F) ∉ «Z» ∧
      toGeneric (jetNumerator F 133500) ∈ «Z» ∧ Invariant F «Z» :=by
  obtain ⟨«Z»,hz,«over»⟩:=Crit10.above (hp.comap up)
  refine ⟨«Z»,hz,«over»,(above_mem «over» F).mpr (base_pair le).1,?_,?_,invariant hp le ho st «over»⟩
  · intro h
    apply ho
    rw [slope_lift]
    exact P.mul_mem_left _ ((above_mem «over» _).mp h)
  · rw [above_mem «over»,old_mem]
    exact (test_iff hp le ho 0).mp hx

end
end Koala6979.Link14
end Pack

section Pack
/-! Integrate the order-133500 test supplied by `chart_branch` in the
contracted field, then specialize coefficients in the geometric field.
The message observations use length 133478. The chart keeps its weaker
degree bound, with all slots from 133500 to 133671 proved zero. -/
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
  ∀ i:Fin taylorLength,133500 ≤ i.val → MvPolynomial.X i ∈ A

private theorem short_taylor {E:Type} [Field E] [Algebra Geom E]
    (D:Derivation Geom E E) (x y:E) (hz: (D:E → E)^[133500] y = 0) :
    (differentialTaylor D x y).natDegree < 133500:=by
  unfold differentialTaylor fromTaylor
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ (n:=133499) _ ?_)
    (by decide)
  intro i _
  by_cases hi:133500 ≤ i.val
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
    (test:toGeneric (jetNumerator F 133500) ∈ «Z»)
    (light:TrueWeightLE F 31140849) :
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
  have hz: (D:ContractedField «Z» → ContractedField «Z»)^[133500] y = 0:=by
    have h:= (K1_13_6_3_2.rowAt_eq_zero «Z» _).mpr test
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D action] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hn)
  have late: (D:ContractedField «Z» → ContractedField «Z»)^[taylorLength] y = 0:=by
    rw [show taylorLength = 172 + 133500 by decide,Function.iterate_add_apply,hz]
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
  have hd:U.natDegree < 133500:=by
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
      (K1_13_6_3_2_2.proof (ContractedField «Z») D x y hx late F 31140849 light (by decide) v)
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
end Pack

section Pack
/-! Recover the old rows of a coefficient component by testing its
polynomial points. This uses only evaluations in the constant field,
so the degree of the family can be shortened before taking a section. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open K1_13 (Geom Row atJet taylorLength jet)
open K1_13_6 (GeoField GenericField toGeneric genericCoeffs separant jetNumerator)
open K1_13_6_3 (CoeffRing CoeffIdeal FreshCoeffRing freshImage freshJetMap
  geomConstants genericArgument coeffPoint extendIdeal jetLinear)
open MvPolynomial (zeroLocus)
open scoped BigOperators Classical

abbrev CoeffVec:=Fin taylorLength → Geom
variable {A:CoeffIdeal} {F R:Row 4} {a:CoeffVec}

def poly (a:CoeffVec):Polynomial Geom:=
  ∑ i:Fin taylorLength,Polynomial.monomial i.val (a i)

private theorem poly_coeff_all {n:ℕ} (a:Fin n → Geom) :
    (fun i:Fin n => (∑ j:Fin n,Polynomial.monomial j.val (a j)).coeff i.val) = a:=by
  funext i
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j _ h
    exact Polynomial.coeff_monomial_of_ne _ (fun e => h (Fin.ext e.symm))
  · simp

theorem poly_coeff (a:CoeffVec):coeffPoint (poly a) = a:=by
  unfold coeffPoint poly
  exact poly_coeff_all a

theorem coeff_poly {T:Polynomial Geom} (hd:T.natDegree < taylorLength) :
    poly (coeffPoint T) = T:=by
  unfold poly coeffPoint
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (T.coeff i))]
  exact (T.as_sum_range' _ hd).symm

theorem short_degree (h:Short A) (ha:a ∈ zeroLocus Geom A) :
    (poly a).natDegree < 133500:=by
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n:=133499) ?_).trans_lt (by decide)
  intro i _
  by_cases hi:133500 ≤ i.val
  · have e:MvPolynomial.eval a (MvPolynomial.X i) = 0:=ha _ (h i hi)
    rw [MvPolynomial.eval_X] at e
    simp [e]
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

private def family:Polynomial CoeffRing:=
  ∑ i:Fin taylorLength,Polynomial.monomial i.val (MvPolynomial.X i)
private def jets:Row 4 →+* Polynomial CoeffRing:=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i:Fin 4 => Polynomial.hasseDeriv i.val family)
private def lift:Polynomial CoeffRing →+* FreshCoeffRing:=
  Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)

private theorem realize (a:CoeffVec) (R:Row 4) :
    (jets R).map (MvPolynomial.eval a) = atJet R (poly a):=by
  have fam:family.map (MvPolynomial.eval a) = poly a:=by
    simp [family,poly,Polynomial.map_sum]
  change ((Polynomial.mapRingHom (MvPolynomial.eval a)).comp jets) R =
    MvPolynomial.eval (jet (poly a)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro x
    have c: (MvPolynomial.eval a).comp (MvPolynomial.C:Geom →+* CoeffRing) =
        RingHom.id Geom:=RingHom.ext fun y => MvPolynomial.eval_C y
    simp only [RingHom.comp_apply,jets,MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C,
      Polynomial.coe_mapRingHom,Polynomial.map_map,c,Polynomial.map_id]
  · intro i
    simp only [RingHom.comp_apply,jets,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,
      Polynomial.coe_mapRingHom,← Polynomial.hasseDeriv_map,fam,jet]

private theorem generic (R:Row 4):lift (jets R) = freshJetMap (toGeneric R):=by
  change (lift.comp jets) R = (freshJetMap.comp (MvPolynomial.map genericCoeffs)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro x
    change lift (jets (MvPolynomial.C x)) = freshJetMap (toGeneric (MvPolynomial.C x))
    have e: (MvPolynomial.map geomConstants).comp (MvPolynomial.C:Geom →+* CoeffRing) =
        (MvPolynomial.C:GeoField →+* FreshCoeffRing).comp geomConstants:=by
      ext t
      simp
    have p:Polynomial.eval₂RingHom geomConstants genericArgument = genericCoeffs:=
      Polynomial.ringHom_ext (fun c => Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)
    simp only [RingHom.comp_apply,lift,jets,toGeneric,freshJetMap,MvPolynomial.eval₂Hom_C,
      MvPolynomial.map_C,Polynomial.coe_mapRingHom,Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_map,e,← Polynomial.hom_eval₂]
    exact congrArg MvPolynomial.C (RingHom.congr_fun p x)
  · intro i
    change lift (jets (MvPolynomial.X i)) = freshJetMap (toGeneric (MvPolynomial.X i))
    simp only [jets,MvPolynomial.eval₂Hom_X',freshJetMap,toGeneric,MvPolynomial.map_X,
      family,jetLinear,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.hasseDeriv_monomial]
    simp only [lift,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,map_mul,
      map_natCast,MvPolynomial.map_X,map_pow]
    ac_rfl

theorem below_poly (ha:a ∈ zeroLocus Geom A) :
    freshImage A ≤ K1_13_6.markIdeal (poly a):=by
  let p:=MvPolynomial.eval (geomConstants ∘ a)
  have base:p.comp (MvPolynomial.map geomConstants) = geomConstants.comp (MvPolynomial.eval a):=by
    apply MvPolynomial.ringHom_ext <;> intro b <;> simp [p]
  have incl:extendIdeal A ≤ RingHom.ker p:=by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change (p.comp (MvPolynomial.map geomConstants)) x = 0
    rw [base,RingHom.comp_apply,show MvPolynomial.eval a x = 0 from ha x hx,map_zero]
  have same:p.comp lift = genericCoeffs.comp (Polynomial.mapRingHom (MvPolynomial.eval a)):=by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply,lift,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom,Polynomial.map_C]
      exact RingHom.congr_fun base b
    · simp [lift,p,genericArgument]
  have eq:p.comp freshJetMap = K1_13_6.evalGeneric (poly a):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [freshJetMap,p,K1_13_6.evalGeneric]
    · intro i
      have h:=RingHom.congr_fun same (jets (MvPolynomial.X i))
      rw [RingHom.comp_apply,generic,RingHom.comp_apply,Polynomial.coe_mapRingHom,realize] at h
      rw [toGeneric,MvPolynomial.map_X,atJet,MvPolynomial.eval_X] at h
      rw [RingHom.comp_apply,K1_13_6.evalGeneric,MvPolynomial.eval_X]
      exact h
  intro q hq
  change K1_13_6.evalGeneric (poly a) q = 0
  rw [← eq]
  exact incl (show freshJetMap q ∈ extendIdeal A from hq)

theorem physical (h:toGeneric R ∈ freshImage A) (ha:a ∈ zeroLocus Geom A) :
    atJet R (poly a) = 0:=by
  exact K1_13_6_1.mem_markIdeal.mp (below_poly ha h)

theorem fresh (hp:A.IsPrime) (test: ∀ a ∈ zeroLocus Geom A,atJet R (poly a) = 0) :
    toGeneric R ∈ freshImage A:=by
  have coeff (n:ℕ): (jets R).coeff n ∈ A:=by
    rw [← hp.radical,← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K:=Geom)]
    intro a ha
    change MvPolynomial.eval a ((jets R).coeff n) = 0
    rw [← Polynomial.coeff_map,realize,test _ ha,Polynomial.coeff_zero]
  change freshJetMap (toGeneric R) ∈ extendIdeal A
  rw [← generic,congrArg lift (jets R).as_sum_range,map_sum]
  apply Ideal.sum_mem
  intro n _
  rw [lift,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (coeff n))

theorem Model.tail (m:Model F A) (h:Short A) (i:ℕ) :
    toGeneric (jetNumerator F (133500+i)) ∈ freshImage A:=by
  refine fresh m.prime fun a ha => ?_
  rw [K1_13_6.eval_jetNumerator _ _ (physical m.row ha),
    Polynomial.iterate_derivative_eq_zero ((short_degree h ha).trans_le (Nat.le_add_right _ _)),
    mul_zero]

end
end Koala6979.Link14
end Pack

section Pack
/-! Affine dimension on the actual graph. A saturated prime of the
lower row need not stay prime after extending coefficients. We compare
heights before adjoining the fifth coordinate, then take a principal
cut on the cylinder. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open MvPolynomial
open K1_13 (Row)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant)
open K1_13_6_3 (CoeffIdeal dimension freshImage)
open Proof04 (up rowMap slope)
open Koala6978.Jet4.AlgGeo (map_rename_castSucc_isPrime comap_map_rename_castSucc)
open Koala6978.Jet4.Subcase2b (genToGeo height_comap_genToGeo_eq)
open Solve14 (lifted derived graph openCoord)
open scoped Classical

section Dimensions
variable {k:Type} [Field k] {n:ℕ} {P Q:Ideal (Part23.Jets k n)}

theorem ht_finite (hp:P.IsPrime):P.height ≠ ⊤ :=by
  have h: (P.height:WithBot ℕ∞) ≤ ringKrullDim (Part23.Jets k n):=by
    have eq:P.height = Order.height (⟨P,hp⟩:PrimeSpectrum (Part23.Jets k n)):=
      PrimeSpectrum.height_eq_orderHeight ⟨P,hp⟩
    rw [eq]
    exact Order.height_le_krullDim (a:= (⟨P,hp⟩:PrimeSpectrum (Part23.Jets k n)))
  have dim:ringKrullDim (Part23.Jets k n) = ((n:ℕ∞):WithBot ℕ∞):=by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  rw [dim] at h
  intro ht
  rw [ht] at h
  exact ENat.top_ne_natCast n (le_antisymm (WithBot.coe_le_coe.mp h) le_top)

/-- A predecessor along a maximal chain, as in the five-dimensional
height argument of Step2Descent. This version works over both fields. -/
private theorem below (hp:P.IsPrime) {d:ℕ} (he:P.height = ↑(d+1:ℕ)) :
    ∃ Q:Ideal (Part23.Jets k n),Q.IsPrime ∧ Q.height = d ∧
      ∃ x ∉ Q,(Q ⊔ Ideal.span {x}).IsMinimalPrime P:=by
  letI:=hp
  obtain ⟨s,last,len⟩:=Ideal.exists_ltSeries_length_eq_height P
  have hl:s.length = d+1:=ENat.natCast_inj.mp (len.trans he)
  let Q:=s.eraseLast.last.asIdeal
  letI hq:Q.IsPrime:=s.eraseLast.last.isPrime
  have hlt:Q < P:=by
    have h:s.eraseLast.last < s.last:=by
      change s ⟨s.length-1,by omega⟩ < s ⟨s.length,Nat.lt_succ_self _⟩
      exact s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have e:s.last = ⟨P,hp⟩:=last
    rw [e] at h
    exact h
  have hle: (d:ℕ∞) ≤ Q.height:=by
    have e:Q.height = Order.height (⟨Q,hq⟩:PrimeSpectrum (Part23.Jets k n)):=
      PrimeSpectrum.height_eq_orderHeight ⟨Q,hq⟩
    rw [e,← show s.eraseLast.length = d by simp [RelSeries.eraseLast_length,hl]]
    exact Order.length_le_height (p:=s.eraseLast) (x:=s.eraseLast.last) le_rfl
  have upper:=Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [he,← ENat.natCast_toNat (ht_finite hq)] at upper
  have bound:Q.height.toNat+1 ≤ d+1:=by exact_mod_cast upper
  have height:Q.height = d:=le_antisymm
    (by rw [← ENat.natCast_toNat (ht_finite hq)]; exact_mod_cast Nat.le_of_succ_le_succ bound) hle
  obtain ⟨x,hx,out⟩:=IsConcreteLE.exists_of_lt hlt
  refine ⟨Q,hq,height,x,out,⟨hp,sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩,?_⟩
  intro J hJ sub
  letI:=hJ.1
  have strict:Q < J:=lt_of_le_not_ge (le_sup_left.trans hJ.2)
    (fun h => out (h (hJ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  have h:=Ideal.height_add_one_le_of_lt_of_isPrime strict
  rw [height] at h
  exact (Ideal.eq_of_le_of_height_le J sub (by rw [he]; exact_mod_cast h)).ge

theorem dimensions (hp:P.IsPrime) (d:ℕ) (h:P.height = d) :
    dimension P + d = n ∧ dimension (P.map up) = dimension P + 1:=by
  induction d generalizing P with
  | zero =>
    letI:=hp
    have e:P = ⊥ :=Ideal.height_eq_zero_iff_eq_bot.mp (by simpa using h)
    simp [e,Ideal.map_bot,dimension,natDegree_affineHilbertPolynomial_bot,Nat.card_fin]
  | succ d ih =>
    obtain ⟨Q,hq,hQ,x,out,minP⟩:=below hp h
    letI:=hq
    letI: (Q.map up).IsPrime:=map_rename_castSucc_isPrime Q
    have hm: ((Q ⊔ Ideal.span {x}).map up).IsMinimalPrime (P.map up):=by
      letI:=hp
      refine ⟨⟨map_rename_castSucc_isPrime P,Ideal.map_mono minP.le⟩,?_⟩
      intro J hJ le
      apply Ideal.map_le_iff_le_comap.mpr
      exact minP.2 ⟨hJ.1.comap up,Ideal.map_le_iff_le_comap.mp hJ.2⟩
        ((Ideal.comap_mono le).trans_eq (comap_map_rename_castSucc P))
    have outside:up x ∉ Q.map up:=fun hx => out
      (show x ∈ Q by rw [← comap_map_rename_castSucc Q]; exact hx)
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at hm
    have old:=principalCut_natDegree_affineHilbertPolynomial_add_one out minP
    have new:=principalCut_natDegree_affineHilbertPolynomial_add_one outside hm
    obtain ⟨h₁,h₂⟩:=ih hq hQ
    unfold dimension at *
    omega

theorem dim_lt (hp:P.IsPrime) (hq:Q.IsPrime) (lt:P < Q) :
    dimension Q < dimension P:=by
  letI:=hp
  letI:=hq
  obtain ⟨x,hx,out⟩:=IsConcreteLE.exists_of_lt lt
  obtain ⟨U,hU,sub⟩:=Ideal.exists_minimalPrimes_le
    (sup_le lt.le ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  exact lt_of_le_of_lt (natDegree_affineHilbertPolynomial_le_of_le sub)
    (Nat.lt_of_succ_le (principalCut_natDegree_affineHilbertPolynomial_add_one out hU).le)

end Dimensions

variable {A:CoeffIdeal} {F:Row 4} {P:Ideal Five}

def shadow (A:CoeffIdeal):= (freshImage A).comap genToGeo

theorem Model.shadow_prime (m:Model F A): (shadow A).IsPrime:=
  (P0_9_6_3.fresh_prime m.ext).comap _

theorem Model.shadow_dim (m:Model F A):dimension ((shadow A).map up) = dimension A + 1:=by
  have h:=P0_9_6_3.fresh_prime m.ext
  let d:= (freshImage A).height.toNat
  have e: (freshImage A).height = d:= (ENat.natCast_toNat (ht_finite h)).symm
  have c:= (dimensions h d e).1
  obtain ⟨a,b⟩:=dimensions m.shadow_prime d ((height_comap_genToGeo_eq h).trans e)
  rw [m.dim] at c
  exact b.trans (congrArg (· + 1) (Nat.add_right_cancel (a.trans c.symm)))

/-- Use a minimal prime under the given mark or branch. The linear
equation is proper and its contraction is exactly the source prime. -/
theorem Model.cone (m:Model F A) (hp:P.IsPrime) (hg:graph F ≤ P)
    (ho:openCoord F ∉ P) (sub:shadow A ≤ P.comap up) :
    ∃ Q ≤ P,Q.IsPrime ∧ graph F ≤ Q ∧ Q.comap up = shadow A ∧ dimension Q = dimension A:=by
  letI:=hp
  letI:=m.shadow_prime
  letI: ((shadow A).map up).IsPrime:=map_rename_castSucc_isPrime _
  have le: (shadow A).map up ⊔ Ideal.span {derived F} ≤ P:=
    sup_le (Ideal.map_le_iff_le_comap.mpr sub)
      ((Ideal.span_singleton_le_iff_mem _).mpr (base_pair hg).2)
  obtain ⟨Q,hq,hsub⟩:=Ideal.exists_minimalPrimes_le le
  have avoid:openCoord F ∉ Q:=fun h => ho (hsub h)
  have ctr:=Solve14.cone_contract m.shadow_prime avoid hq
  have reg:rowMap (slope F) ∉ shadow A:=fun h =>
    avoid ((old_mem _).mpr (by rw [ctr]; exact h))
  have out:derived F ∉ (shadow A).map up:=by
    rw [derived,Proof04.flow_eq]
    exact Crit02.proper_over _ _ _ reg
  have dim:=principalCut_natDegree_affineHilbertPolynomial_add_one out hq
  have e:dimension Q + 1 = dimension A + 1:=dim.trans m.shadow_dim
  refine ⟨Q,hsub,hq.isPrime,Proof04.sat_le hq.isPrime avoid ?_,ctr,Nat.add_right_cancel e⟩
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr
    ((above_mem («Z» :=freshImage A) ctr.symm F).mp m.row)) (le_sup_right.trans hq.le)

def MinimalTail (F:Row 4) (P:Ideal Five):=
  ∀ Q:Ideal Five,Q.IsPrime → Q ≤ P → graph F ≤ Q →
    (∀ i:ℕ,Solve14.testRow F i ∈ Q) → P ≤ Q

theorem stable_model (hp:P.IsPrime) (hg:graph F ≤ P) (ho:openCoord F ∉ P)
    (st:Solve14.Stable (Solve14.vector F) P) (hx:Solve14.testRow F 0 ∈ P)
    (light:K1_13.TrueWeightLE F 31140849) (minP:MinimalTail F P) :
    ∃ A,Model F A ∧ Short A ∧ P.comap up = shadow A ∧ dimension P = dimension A ∧
      ∀ T:Polynomial K1_13.Geom,T.natDegree < K1_13.taylorLength →
        P.comap up ≤ Part26.nativeMark T → K1_13.atJet (separant F) T ≠ 0 →
          K1_13_6_3.coeffPoint T ∈ zeroLocus K1_13.Geom A:=by
  obtain ⟨«Z»,hz,«over»,hf,hs,cut,inv⟩:=chart_branch hp hg ho st hx
  obtain ⟨A,m,short,le,all⟩:=integrate hz hf hs inv cut light
  have sub:shadow A ≤ P.comap up:= (Ideal.comap_mono le).trans_eq «over»
  obtain ⟨Q,hqp,hq,hgq,ctr,dim⟩:=m.cone hp hg ho sub
  have oq:openCoord F ∉ Q:=fun h => ho (hqp h)
  have tail (i:ℕ):Solve14.testRow F i ∈ Q:=by
    rw [test_iff hq hgq oq,ctr]
    change genToGeo (Koala6978.Jet4.Subcase2b.toGen _) ∈ freshImage A
    rw [Koala6978.Jet4.Subcase2b.genToGeo_comp_toGen]
    exact m.tail short i
  have eq:=le_antisymm (minP Q hq hqp hgq tail) hqp
  exact ⟨A,m,short,eq.symm ▸ ctr,eq.symm ▸ dim,fun T hd hT =>
    all T hd (Part25.branch_le_mark «over» (hT.trans_eq (Part26.mark_comap T).symm))⟩

end
end Koala6979.Link14
end Pack
