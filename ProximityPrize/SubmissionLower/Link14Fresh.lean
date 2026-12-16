import ProximityPrize.SubmissionLower.Link14Trajectory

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
