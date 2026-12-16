import ProximityPrize.SubmissionLower.Link24Regular

/-! Differentiation of the physical graph and its simple sections.
All differentiation takes place before extending the coefficients. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Curve87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open K1_13 (Row Geom taylorLength)
open K1_13_6 (GeoJets toGeneric separant coefficientDerivative partialFlow
  flowNumerator Invariant jetNumerator membershipTest nextTest divisorIdeal cycleLength)
open Part26 (NativeJets extendJets)
open Proof04 (up rowMap rowMap_lift rowMap_prime slope rest)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow coeffDerivRow_C
  coeffDerivRow_add coeffDerivRow_mul coeffDerivRow_X cycleWeight cycleLength_pos)
open scoped ENat Classical

variable {F:Row 3} {g:Row 4} {P:Ideal NativeJets} {«Z» W:Ideal GeoJets}

section Flow

private theorem coeff_lift (x:Row 3) :
    coefficientDerivative (liftRow x) = liftRow (coeffDerivRow x):=by
  change coeffDerivRow (liftRow x) = _
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [coeffDerivRow_C,show liftRow (C c:Row 3) = C c from rename_C _ _,coeffDerivRow_C]
    exact (rename_C _ _).symm
  | add x y hx hy => rw [map_add,coeffDerivRow_add,hx,hy,coeffDerivRow_add,map_add]
  | mul_X x i hx =>
    have he:liftRow (MvPolynomial.X i:Row 3) = MvPolynomial.X i.castSucc:=rename_X _ _
    rw [map_mul,coeffDerivRow_mul,hx,coeffDerivRow_mul,he,coeffDerivRow_X,coeffDerivRow_X,
      mul_zero,add_zero,mul_zero,add_zero,map_mul,he]

theorem flow_lift (x:Row 3):partialFlow (liftRow x) = totalDeriv x:=by
  rw [partialFlow,totalDeriv,coeff_lift]
  refine congrArg (fun z:Row 4 => liftRow (coeffDerivRow x) + z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he:pderiv i.castSucc (liftRow x) = liftRow (pderiv i x):=
    pderiv_rename (Fin.castSucc_injective 3) i x
  rw [he,Polynomial.C_eq_natCast,mul_right_comm]


private theorem flow_add (g x y:Row 4) :
    flowNumerator g (x+y) = flowNumerator g x + flowNumerator g y:=by
  have h:coefficientDerivative (x+y) = coefficientDerivative x + coefficientDerivative y:=
    coeffDerivRow_add _ _
  simp only [flowNumerator,partialFlow,separant,h,map_add,mul_add,Finset.sum_add_distrib]
  ring

private theorem flow_mul (g x y:Row 4) :
    flowNumerator g (x*y) = flowNumerator g x*y + x*flowNumerator g y:=by
  have h:coefficientDerivative (x*y) =
      coefficientDerivative x*y + x*coefficientDerivative y:=coeffDerivRow_mul _ _
  have hf:partialFlow (x*y) = partialFlow x*y + x*partialFlow y:=by
    unfold partialFlow
    rw [h,add_mul,mul_add x,
      add_add_add_comm (coefficientDerivative x*y),Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul]
    ring
  simp only [flowNumerator,hf,separant,pderiv_mul]
  ring

theorem Regular.relation (h:Regular F) (x:Row 4) (hx:rowMap x ∈ component F) :
    ∃ (m:ℕ) (u v:Row 4),liftRow (slope F) ^ m * x =
      liftRow F * u + totalDeriv F * v:=by
  obtain ⟨m,y,v,hy⟩:=clear_last (rest F) (slope F) x
  change liftRow (slope F) ^ m * x =
    liftRow y + (liftRow (rest F) + liftRow (slope F)*MvPolynomial.X 3) * v at hy
  rw [← linear_form] at hy
  have hv:rowMap (totalDeriv F) ∈ component F:=
    h.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have rel:=congrArg rowMap hy
  rw [map_mul,map_add,map_mul] at rel
  have hy' :rowMap (liftRow y) ∈ component F:=
    ((component F).add_mem_iff_left ((component F).mul_mem_right _ hv)).mp
      (by rw [← rel]; exact (component F).mul_mem_left _ hx)
  rw [rowMap_lift,component_eq] at hy'
  have hd:= ((graph_spec (rowMap (rest F)) (rowMap_prime h.irr h.top) h.proper).2 _).mp hy'
  obtain ⟨u,hu⟩:= (Proof04.rowMap_mem h.irr h.top y).mp hd
  refine ⟨m,liftRow u,v,?_⟩
  rw [hy,hu,map_mul]

theorem Regular.invariant (h:Regular F) :
    Invariant (totalDeriv F) (surface F):=by
  intro x hx
  obtain ⟨m,u,v,he⟩:=h.relation x ((surface_row F x).mp hx)
  let T:= (component F).comap rowMap
  have hp:T.IsPrime:=h.minimal.isPrime.comap rowMap
  have hz:liftRow (slope F) ∉ T:=h.opened
  have fx:x ∈ T:= (surface_row F x).mp hx
  have h₀:liftRow F ∈ T:=by
    change row₀ F ∈ component F
    exact h.minimal.le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have h₁:totalDeriv F ∈ T:=by
    change row₁ F ∈ component F
    exact h.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have d₀:flowNumerator (totalDeriv F) (liftRow F) ∈ T:=by
    rw [flowNumerator,flow_lift,no_last,mul_zero,sub_zero]
    exact T.mul_mem_left _ h₁
  have d₁:flowNumerator (totalDeriv F) (totalDeriv F) ∈ T:=by
    rw [flowNumerator,mul_comm,sub_self]
    exact T.zero_mem
  have e:flowNumerator (totalDeriv F) (liftRow (slope F)^m * x) ∈ T:=by
    rw [he,flow_add,flow_mul,flow_mul _ (totalDeriv F)]
    exact T.add_mem (T.add_mem (T.mul_mem_right _ d₀) (T.mul_mem_right _ h₀))
      (T.add_mem (T.mul_mem_right _ d₁) (T.mul_mem_right _ h₁))
  rw [flow_mul] at e
  apply (surface_row F _).mpr
  exact (hp.mem_or_mem ((T.add_mem_iff_right (T.mul_mem_left _ fx)).mp e)).resolve_left
    (fun hm => hz (hp.mem_of_pow_mem m hm))

theorem Regular.regular (h:Regular F):toGeneric (separant (totalDeriv F)) ∉ surface F:=by
  rw [surface_row,sep_flow]
  exact h.opened

end Flow

section Simple

def test (g:Row 4):=rowMap (membershipTest g)
def sectionOf (P:Ideal NativeJets) (g:Row 4):=Part24.cut P (test g)

/-- The four fields of the simple-curve case, so the local calculation
also works with the rank-only extraction of Fast053. -/
structure SimpleSection (g:Row 4) («Z» W:Ideal GeoJets):Prop where
  proper:toGeneric (membershipTest g) ∉ «Z»
  minimal: (divisorIdeal «Z» (membershipTest g)).IsMinimalPrime W
  one:cycleLength (divisorIdeal «Z» (membershipTest g)) W minimal.isPrime = 1
  next:toGeneric (nextTest g) ∈ W

/-- Data for the continued-curve branch. No separant condition on
the child, or simple-fibre condition on its contraction, is needed. -/
structure SimpleData (P:Ideal NativeJets) (g:Row 4) (W:Ideal GeoJets):Prop where
  prime:W.IsPrime
  proper:test g ∉ P
  minimal: (sectionOf P g).IsMinimalPrime (W.comap extendJets)
  length:Join14.lengthAt (sectionOf P g) (W.comap extendJets) minimal.isPrime = 1
  fibre:cycleLength ((W.comap extendJets).map extendJets) W prime = 1
  regular:toGeneric (separant g) ∉ W
  invariant:Invariant g W
  continued: ∀ k:ℕ,rowMap (jetNumerator g (taylorLength+k)) ∈ W.comap extendJets

theorem simple_data (eq:P.map extendJets = «Z») (hz: «Z».IsPrime)
    (hs:toGeneric (separant g) ∉ «Z») (st:Invariant g «Z») (cut:SimpleSection g «Z» W) :
    SimpleData P g W:=by
  letI hw:=cut.minimal.isPrime
  obtain ⟨pr,m,l,_⟩:=Join14.row_simple_cut (Q:=membershipTest g) (E:=nextTest g)
    eq cut.proper cut.minimal cut.one cut.next
  obtain ⟨reg,inv⟩:=Join14.simple_curve_invariant taylorLength (by decide)
    eq hz hs st cut.minimal cut.one cut.next
  refine ⟨hw,pr,m,l,?_,reg,inv,?_⟩
  · refine le_antisymm ?_ (cycleLength_pos Ideal.map_comap_le)
    let L:=Localization.AtPrime W
    have le:divisorIdeal «Z» (membershipTest g) ≤ (W.comap extendJets).map extendJets:=by
      have e: (sectionOf P g).map extendJets = divisorIdeal «Z» (membershipTest g):=by
        change (P ⊔ Ideal.span {Part25.nativeRow (membershipTest g)}).map extendJets = _
        rw [Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton,Join14.extend_row] <;> rfl
      rw [← e]
      exact Ideal.map_mono m.le
    let j:=algebraMap GeoJets L
    have hl: (divisorIdeal «Z» (membershipTest g)).map j ≤
        ((W.comap extendJets).map extendJets).map j:=Ideal.map_mono le
    exact (Module.length_le_of_surjective (Submodule.factor hl)
      (Submodule.factor_surjective hl)).trans_eq cut.one
  · intro k
    change extendJets (Part25.nativeRow (jetNumerator g (taylorLength+k))) ∈ W
    rw [Join14.extend_row]
    let T:=W.comap (MvPolynomial.map K1_13_6.genericCoeffs)
    change jetNumerator g (taylorLength+k) ∈ T
    induction k with
    | zero => exact cut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    | succ k ih =>
      have h:flowNumerator g (jetNumerator g (taylorLength+k)) ∈ T:=inv _ ih
      rw [Nat.add_succ,jetNumerator,K1_13_6.clearedStep]
      exact T.sub_mem (T.mul_mem_left _ h) (T.mul_mem_left _ ih)

theorem SimpleData.weight (s:SimpleData P g W) :
    cycleWeight (sectionOf P g) (W.comap extendJets) = 1:=
  weight_at (m:=1) s.minimal.isPrime (by rw [Nat.cast_one]; exact s.length)

theorem Regular.simple (h:Regular F) (hz: (surface F).IsPrime)
    (cut:SimpleSection (totalDeriv F) (surface F) W) :
    SimpleData (component F) (totalDeriv F) W:=
  simple_data rfl hz h.regular h.invariant cut

/-- The unrestricted triple for a simple cut of the regular graph.
This is the length of the actual equations over both fields. -/
theorem Regular.triple (h:Regular F)
    (s:SimpleData (component F) (totalDeriv F) W) (m:ℕ) (hm:0 < m) :
    let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
    let B:=W.comap extendJets
    A.IsMinimalPrime B ∧ cycleWeight A B = m ∧
      Join14.lengthAt A B s.minimal.isPrime = (m:ℕ∞) ∧
      cycleLength (A.map extendJets) W s.prime = (m:ℕ∞):=by
  let B:=W.comap extendJets
  let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
  have hd:pivot F ∉ B:=by
    intro h'
    apply s.regular
    rw [sep_flow,← Join14.extend_row]
    exact h'
  obtain ⟨len,wt⟩:=local_power h.minimal.isPrime s.minimal.isPrime hd
    (show Proof04.sat (pivot F) (equations F) = component F from rfl) s.proper s.length m
  have incl:A ≤ B:=
    (sup_le_sup h.minimal.le (le_refl _)).trans (Part24.minimal_cut_pow s.minimal hm).le
  have ma:A.IsMinimalPrime B:=Join14.minimal_of_finite s.minimal.isPrime incl
    (len.trans_ne (ne_of_lt (ENat.natCast_lt_top _)))
  exact ⟨ma,wt,len,(Join14.length_eq_of_fibre_one ma s.prime rfl s.fibre).symm.trans len⟩

end Simple


end
end Koala6979.Link24
