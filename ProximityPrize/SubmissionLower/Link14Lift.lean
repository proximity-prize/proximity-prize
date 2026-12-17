import ProximityPrize.SubmissionLower.Link14Singular
import ProximityPrize.SubmissionLower.Solve14Cone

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
