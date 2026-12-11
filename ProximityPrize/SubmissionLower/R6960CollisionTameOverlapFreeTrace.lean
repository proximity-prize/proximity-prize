import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import ProximityPrize.SubmissionLower.R6960CollisionTameDiscriminant
import ProximityPrize.SubmissionLower.R6960LineEulerFree

set_option Elab.async true
-- merged module: R6960CollisionTameLineDegree
section
set_option Elab.async true
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Matrix LaurentPolynomial LineEuler Module
open scoped Polynomial Matrix BigOperators
variable {k E ι : Type*} [Field k] [Field E] [Algebra (Laurent k) E]
  [Fintype ι] [DecidableEq ι]
theorem trace_matrix_on_torus (s : Bool) (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s)) :
    (Algebra.traceMatrix (Polynomial k) b).map (chartEmbedding s (k:=k))=
      Algebra.traceMatrix (Laurent k) (localBasis s b) := by
  have tr (x : chartOrder (k:=k) (E:=E) s) : chartEmbedding s (Algebra.trace (Polynomial k) _ x)=
      Algebra.trace (Laurent k) _ (chartOrderMap s x) := by
    rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace (localBasis s b)]
    unfold Matrix.trace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change chartEmbedding s ((Algebra.leftMulMatrix b x) i i)=
      ((Algebra.leftMulMatrix (localBasis s b) (chartOrderMap s x)) i i)
    rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,
      localBasis_apply,←map_mul,localBasis_repr]
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,localBasis_apply,←map_mul]
  exact tr (b i*b j)
private theorem transition_expansion
    (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) (i : ι) :
    (∑ j,normalizedTransition bf bi j i • localBasis false bf j)=localBasis true bi i := by
  let fin := localBasis false bf
  let inf := localBasis true bi
  have coord : normalizedTransition bf bi *ᵥ Pi.single i (1:Laurent k) = fin.equivFun (inf i) := by
    rw [normalizedTransition_mulVec]
    have s : inf.equivFun (inf i)=Pi.single i 1 := by
      funext j
      rw [Basis.equivFun_apply,Basis.repr_self]
      simp only [Finsupp.single_eq_pi_single]
    rw [←s,LinearEquiv.symm_apply_apply]
  have repr : ∀ j,normalizedTransition bf bi j i=fin.equivFun (inf i) j := by
    rw [Matrix.mulVec_single_one] at coord
    exact fun j=>congrFun coord j
  rw [show (∑ j,normalizedTransition bf bi j i • fin j)=(∑ j,fin.equivFun (inf i) j • fin j)
    from Finset.sum_congr rfl (fun j _=>congrArg (· • fin j) (repr j))]
  exact (fin.equivFun_symm_apply (fin.equivFun (inf i))).symm.trans (fin.equivFun.symm_apply_apply (inf i))
theorem normalized_trace_transition
    (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) :
    invert ((Algebra.traceMatrix (Polynomial k) bi).det.toLaurent)=
      (normalizedTransition bf bi).det^2*(Algebra.traceMatrix (Polynomial k) bf).det.toLaurent := by
  let G := normalizedTransition bf bi
  let X := Algebra.traceMatrix (Polynomial k) bf
  let Z := Algebra.traceMatrix (Polynomial k) bi
  let M := (Algebra.traceMatrix (Laurent k) (localBasis false bf))
  let N := (Algebra.traceMatrix (Laurent k) (localBasis true bi))
  have change : N=G.transpose*M*G := by
    let tr := Algebra.traceForm (Laurent k) (torusOrder (k:=k) (E:=E))
    change tupleGram tr (localBasis true bi)=G.transpose*tupleGram tr (localBasis false bf)*G
    rw [←tupleGram_change]
    exact congrArg (tupleGram tr) (funext fun i=>(transition_expansion bf bi i).symm)
  have finDet : M.det=X.det.toLaurent := by
    have h := congrArg Matrix.det (trace_matrix_on_torus false bf)
    have det : (X.map (chartEmbedding false (k:=k))).det=chartEmbedding false X.det :=
      ((chartEmbedding false (k:=k)).toRingHom.map_det X).symm
    exact h.symm.trans det
  have infDet : N.det=infinityEmbedding Z.det := by
    have h := congrArg Matrix.det (trace_matrix_on_torus true bi)
    have det : (Z.map (chartEmbedding true (k:=k))).det=chartEmbedding true Z.det :=
      ((chartEmbedding true (k:=k)).toRingHom.map_det Z).symm
    exact h.symm.trans det
  change infinityEmbedding Z.det=G.det^2*X.det.toLaurent
  rw [←infDet,change,det_mul,det_mul,det_transpose,finDet]
  ring
theorem normalized_line_discriminant_degree
    (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true))
    (nonzero : (Algebra.traceMatrix (Polynomial k) bf).det≠0) :
    ∃ d : ℤ,(normalizedTransition bf bi).det.degree=(d:WithBot ℤ) ∧
      ((Algebra.traceMatrix (Polynomial k) bf).det.natDegree:ℤ)≤-2*d := by
  let G := normalizedTransition bf bi
  let X := Algebra.traceMatrix (Polynomial k) bf
  let Z := Algebra.traceMatrix (Polynomial k) bi
  obtain ⟨c,d,cn,dc⟩ := unit_monomial G.det ((Matrix.isUnit_iff_isUnit_det G).mp (normalizedTransition_unit bf bi))
  have h := normalized_trace_transition bf bi
  change infinityEmbedding Z.det=G.det^2*X.det.toLaurent at h
  rw [dc] at h
  have product : infinityEmbedding Z.det=LaurentPolynomial.C (c^2)*(T (d+d)*X.det.toLaurent) := by
    rw [T_add,map_pow,h,pow_two]
    ring
  refine ⟨d,by rw [dc,degree_C_mul_T _ _ cn],?_⟩
  let n : ℤ := X.det.natDegree
  have alive : (X.det.toLaurent).coeff n≠0 := Finsupp.mem_support_iff.mp (by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero nonzero,rfl⟩)
  have supported : infinityEmbedding Z.det∈AddMonoidAlgebra.supported k k (Set.Iic ((0:ℕ):ℤ)) := by
    rw [←range_shiftPolynomial 0]
    exact ⟨Z.det,by rw [shiftPolynomial_apply,Nat.cast_zero,T_zero,one_mul]⟩
  by_contra bad
  have neg : ¬ n+(d+d)∈Set.Iic ((0:ℕ):ℤ) := by
    change ¬n+(d+d)≤0
    change ¬n≤-2*d at bad
    omega
  have z := AddMonoidAlgebra.mem_supported'.mp supported _ neg
  rw [product,←single_eq_C,AddMonoidAlgebra.coeff_single_zero_mul,coeff_shift,add_sub_cancel_right] at z
  exact mul_ne_zero (pow_ne_zero 2 cn) alive z
#print axioms trace_matrix_on_torus
#print axioms normalized_trace_transition
#print axioms normalized_line_discriminant_degree
end
end Lower6960.CollisionTame

end

-- merged module: R6960CollisionTameOverlapFreeTrace
section
set_option Elab.async true

-- merged module R6960CollisionTameOverlapUnit
section Merged_R6960CollisionTameOverlapUnit
set_option Elab.async true
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial LaurentPolynomial
open scoped Polynomial
section Unit
variable {R : Type*} [CommRing R] [IsDomain R]
theorem laurent_unit_over_domain (f : LaurentPolynomial R) (unit : IsUnit f) :
    ∃ (c : R) (m : ℤ),IsUnit c ∧ f=LaurentPolynomial.C c*T m := by
  obtain ⟨u,rfl⟩ := unit
  obtain ⟨n,a,ea⟩ := LaurentPolynomial.exists_T_pow (u:LaurentPolynomial R)
  obtain ⟨l,b,eb⟩ := LaurentPolynomial.exists_T_pow (↑u⁻¹:LaurentPolynomial R)
  have ab : a*b=(Polynomial.X : (Polynomial R))^(n+l) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,ea,eb,Polynomial.toLaurent_X_pow,mul_mul_mul_comm,Units.mul_inv,one_mul,←T_add]
    push_cast
    rfl
  obtain ⟨j,_,assoc⟩ := (dvd_prime_pow (Polynomial.prime_X (R:=R)) (n+l)).mp (show a∣_ from ⟨b,ab.symm⟩)
  obtain ⟨v,hv⟩ := assoc.symm
  obtain ⟨c,cu,cv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have aa : a=(Polynomial.X : (Polynomial R))^j*Polynomial.C c := by rw [cv,hv]
  refine ⟨c,(j:ℤ)-n,cu,?_⟩
  have shifted : (u:LaurentPolynomial R)*T (n:ℤ)=LaurentPolynomial.C c*T (j:ℤ) := by
    rw [←ea,aa,map_mul,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_C,mul_comm]
  calc
    (u:LaurentPolynomial R) = ((u:LaurentPolynomial R)*T (n:ℤ))*T (-(n:ℤ)) := by
      rw [mul_assoc,←T_add,add_neg_cancel,T_zero,mul_one]
    _ = LaurentPolynomial.C c*T ((j:ℤ)-n) := by rw [shifted,mul_assoc,T_sub]
end Unit
section CoefficientMap
variable {R S : Type*} [CommRing R] [CommRing S]
private def unitT (S : Type*) [CommRing S] : (LaurentPolynomial S)ˣ :=
  ⟨T 1,T (-1),by rw [←T_add,show (1:ℤ)+(-1)=0 by decide,T_zero],
    by rw [←T_add,show (-1:ℤ)+1=0 by decide,T_zero]⟩
def laurentCoefficients (f : R→+*S) : LaurentPolynomial R→+*LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (unitT S)
@[simp] theorem laurentCoefficients_C (f : R→+*S) (a : R) :
    laurentCoefficients f (LaurentPolynomial.C a)=LaurentPolynomial.C (f a) :=
  LaurentPolynomial.eval₂_C _ _ _
@[simp] theorem laurentCoefficients_T (f : R→+*S) (m : ℤ) :
    laurentCoefficients f (T m)=T m := by
  cases m with
  | ofNat n =>
    change laurentCoefficients f (T (n:ℤ))=T (n:ℤ)
    rw [laurentCoefficients,LaurentPolynomial.eval₂_T_n]
    change (T (1:ℤ):LaurentPolynomial S)^n=T (n:ℤ)
    rw [T_pow,mul_one]
  | negSucc n =>
    change laurentCoefficients f (T (-(↑(n+1):ℤ)))=T (-(↑(n+1):ℤ))
    rw [laurentCoefficients,LaurentPolynomial.eval₂_T_neg_n]
    change (T (-1):LaurentPolynomial S)^(n+1)=T (-(↑(n+1):ℤ))
    rw [T_pow,mul_neg_one]
@[simp] theorem laurentCoefficients_polynomial (f : R→+*S) (p : (Polynomial R)) :
    laurentCoefficients f p.toLaurent=(p.map f).toLaurent := by
  have eq : (laurentCoefficients f).comp Polynomial.toLaurent=
      Polynomial.toLaurent.comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,Polynomial.toLaurent_C,Polynomial.coe_mapRingHom,
        Polynomial.map_C,laurentCoefficients_C]
    · simp only [RingHom.comp_apply,Polynomial.toLaurent_X,Polynomial.coe_mapRingHom,
        Polynomial.map_X,laurentCoefficients_T]
  exact RingHom.congr_fun eq p
@[simp] theorem laurentCoefficients_inverse (f : R→+*S) (p : (Polynomial R)) :
    laurentCoefficients f (invert p.toLaurent)=invert ((p.map f).toLaurent) := by
  let v := (invert (R:=S)).toRingEquiv.toRingHom
  let u := (invert (R:=R)).toRingEquiv.toRingHom
  have eq : (laurentCoefficients f).comp (u.comp Polynomial.toLaurent)=
      v.comp (Polynomial.toLaurent.comp (Polynomial.mapRingHom f)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change laurentCoefficients f (invert ((Polynomial.C a).toLaurent))=
        invert (((Polynomial.C a).map f).toLaurent)
      simp only [Polynomial.toLaurent_C,Polynomial.map_C,invert_C,laurentCoefficients_C]
    · change laurentCoefficients f (invert ((Polynomial.X (R:=R)).toLaurent))=
        invert (((Polynomial.X (R:=R)).map f).toLaurent)
      simp only [Polynomial.toLaurent_X,Polynomial.map_X,invert_T,laurentCoefficients_T]
  exact RingHom.congr_fun eq p
end CoefficientMap
section Degree
variable {k K : Type*} [Field k] [Field K]
theorem plane_overlap_unit (δfin δinf : (Polynomial (Polynomial k)))
    (glue : (Ideal.span {δfin.toLaurent} : Ideal (LaurentPolynomial (Polynomial k)))=
      Ideal.span {invert δinf.toLaurent}) :
    ∃ (c : k) (m : ℤ),c≠0 ∧
      δfin.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δinf.toLaurent := by
  have assoc : Associated (invert δinf.toLaurent) δfin.toLaurent :=
    Ideal.span_singleton_eq_span_singleton.mp glue.symm
  obtain ⟨u,hu⟩ := assoc
  obtain ⟨a,m,au,eq⟩ := laurent_unit_over_domain (u:LaurentPolynomial (Polynomial k)) u.isUnit
  obtain ⟨c,cu,hc⟩ := Polynomial.isUnit_iff.mp au
  refine ⟨c,m,cu.ne_zero,?_⟩
  rw [←hu,eq,←hc,mul_comm]
private theorem associated_constant {u v : (Polynomial K)} (h : Associated u v) :
    ∃ c : K, c≠0 ∧ u=Polynomial.C c*v := by
  obtain ⟨x,hx⟩ := h.symm
  obtain ⟨c,cu,eq⟩ := Polynomial.isUnit_iff.mp x.isUnit
  exact ⟨c,cu.ne_zero,by rw [←hx,eq,mul_comm]⟩
theorem overlap_transition_exponent (δfin δinf : (Polynomial (Polynomial k))) (c : k) (cn : c≠0) (m : ℤ)
    (glue : δfin.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δinf.toLaurent)
    (spec : (Polynomial k)→+*K) (nonzero : δfin.map spec≠0)
    (finDisc infDisc : (Polynomial K)) (hf : Associated finDisc (δfin.map spec))
    (hi : Associated infDisc (δinf.map spec))
    (G : LaurentPolynomial K) (gUnit : IsUnit G)
    (trace : invert infDisc.toLaurent=G^2*finDisc.toLaurent) :
    ∃ d : ℤ,G.degree=(d:WithBot ℤ) ∧ 2*d+m=0 := by
  let fin := (δfin.map spec).toLaurent
  let inf := invert (δinf.map spec).toLaurent
  let scalar := spec (Polynomial.C c)
  have scalar_ne : scalar≠0 := (map_ne_zero_iff _ (spec.comp Polynomial.C).injective).mpr cn
  have h := congrArg (laurentCoefficients spec) glue
  have specialized : fin=LaurentPolynomial.C scalar*T m*inf := by
    simpa only [fin,inf,scalar,map_mul,laurentCoefficients_polynomial,laurentCoefficients_inverse,
      laurentCoefficients_C,laurentCoefficients_T] using h
  have fn : fin≠0 := (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr nonzero
  have inn : inf≠0 := by
    intro z
    exact fn (by rw [specialized,z,mul_zero])
  obtain ⟨a,an,eqf⟩ := associated_constant hf
  obtain ⟨b,bn,eqi⟩ := associated_constant hi
  have F := congrArg (Polynomial.toLaurent (R:=K)) eqf
  rw [map_mul,Polynomial.toLaurent_C] at F
  change finDisc.toLaurent=LaurentPolynomial.C a*fin at F
  have I := congrArg ((invert (R:=K)).toRingEquiv.toRingHom.comp (Polynomial.toLaurent (R:=K))) eqi
  change invert infDisc.toLaurent=invert ((Polynomial.C b*(δinf.map spec)).toLaurent) at I
  rw [map_mul,Polynomial.toLaurent_C,map_mul,invert_C] at I
  obtain ⟨w,d,wn,mon⟩ := LineEuler.unit_monomial G gUnit
  rw [I,F,specialized,mon] at trace
  have eq : LaurentPolynomial.C b * inf = LaurentPolynomial.C (w^2*a*scalar)*T (d+d+m)*inf := by
    rw [map_mul,map_mul,map_pow,T_add,T_add,pow_two]
    convert trace using 1; ring
  have base := mul_right_cancel₀ inn eq
  have degree := congrArg LaurentPolynomial.degree base
  rw [LaurentPolynomial.degree_C bn,degree_C_mul_T _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 wn) an) scalar_ne)] at degree
  have z := WithBot.coe_inj.mp degree
  exact ⟨d,by rw [mon,degree_C_mul_T _ _ wn],by omega⟩
#print axioms plane_overlap_unit
#print axioms overlap_transition_exponent
end Degree
end
end Lower6960.CollisionTame

end Merged_R6960CollisionTameOverlapUnit

-- merged module R6960CollisionTameOverlapFreeTrace
section Merged_R6960CollisionTameOverlapFreeTrace
set_option Elab.async true
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Matrix Module LineEuler LaurentPolynomial
open scoped Polynomial Matrix BigOperators
variable {k U V M ι : Type*} [Field k] [CommRing U] [CommRing V] [CommRing M]
  [Algebra (Polynomial k) U] [Algebra (Polynomial k) V] [Algebra (Laurent k) M] [Fintype ι] [DecidableEq ι]
theorem free_trace_matrix_on_torus (s : Bool) (b : Basis ι (Polynomial k) U)
    (f : ChartMap (k:=k) s U M) (loc : IsChartLocalization s f)
    (r : U→+*M) (agree : ∀ x,f x=r x) :
    (Algebra.traceMatrix (Polynomial k) b).map (chartEmbedding s (k:=k))=
      Algebra.traceMatrix (Laurent k) (localFreeBasis s b f loc) := by
  let B := localFreeBasis s b f loc
  have tr (x : U) : chartEmbedding s (Algebra.trace (Polynomial k) U x)=Algebra.trace (Laurent k) M (r x) := by
    rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace B]
    unfold Matrix.trace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change chartEmbedding s ((Algebra.leftMulMatrix b x) i i)=((Algebra.leftMulMatrix B (r x)) i i)
    rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,
      show B i=r (b i) from (localFreeBasis_apply s b f loc i).trans (agree _),←map_mul,←agree]
    exact (localFreeBasis_repr s b f loc _ i).symm
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,localFreeBasis_apply,
    agree,←map_mul]
  exact tr (b i*b j)
section Both
variable (bf : Basis ι (Polynomial k) U) (bi : Basis ι (Polynomial k) V)
  (ff : ChartMap (k:=k) false U M) (fi : ChartMap (k:=k) true V M)
  (lf : IsChartLocalization false ff) (li : IsChartLocalization true fi)
private theorem free_expansion (i : ι) :
    (∑ j,freeTransition bf bi ff fi lf li j i • localFreeBasis false bf ff lf j)=localFreeBasis true bi fi li i := by
  let fin := localFreeBasis false bf ff lf
  let inf := localFreeBasis true bi fi li
  have coord : freeTransition bf bi ff fi lf li *ᵥ Pi.single i (1:Laurent k) = fin.equivFun (inf i) := by
    rw [freeTransition_mulVec]
    have same : inf.equivFun (inf i)=Pi.single i 1 := by
      funext j
      rw [Basis.equivFun_apply,Basis.repr_self]
      simp only [Finsupp.single_eq_pi_single]
    rw [←same,LinearEquiv.symm_apply_apply]
  have repr : ∀ j,freeTransition bf bi ff fi lf li j i=fin.equivFun (inf i) j := by
    rw [Matrix.mulVec_single_one] at coord
    exact fun j=>congrFun coord j
  rw [show (∑ j,freeTransition bf bi ff fi lf li j i • fin j)=(∑ j,fin.equivFun (inf i) j • fin j)
    from Finset.sum_congr rfl (fun j _=>congrArg (· • fin j) (repr j))]
  exact (fin.equivFun_symm_apply (fin.equivFun (inf i))).symm.trans (fin.equivFun.symm_apply_apply (inf i))
theorem free_trace_transition (r0 : U→+*M) (r1 : V→+*M)
    (h0 : ∀ x,ff x=r0 x) (h1 : ∀ x,fi x=r1 x) :
    invert ((Algebra.traceMatrix (Polynomial k) bi).det.toLaurent)=
      (freeTransition bf bi ff fi lf li).det^2*(Algebra.traceMatrix (Polynomial k) bf).det.toLaurent := by
  let G := freeTransition bf bi ff fi lf li
  let tr := Algebra.traceForm (Laurent k) M
  let X := Algebra.traceMatrix (Polynomial k) bf
  let Y := Algebra.traceMatrix (Polynomial k) bi
  let D := Algebra.traceMatrix (Laurent k) (localFreeBasis false bf ff lf)
  let N := Algebra.traceMatrix (Laurent k) (localFreeBasis true bi fi li)
  have change : N=G.transpose*D*G := by
    change tupleGram tr (localFreeBasis true bi fi li)=G.transpose*tupleGram tr (localFreeBasis false bf ff lf)*G
    rw [←tupleGram_change]
    exact congrArg (tupleGram tr) (funext fun i=>(free_expansion bf bi ff fi lf li i).symm)
  have detF : D.det=X.det.toLaurent := by
    have eq := congrArg Matrix.det (free_trace_matrix_on_torus false bf ff lf r0 h0)
    have det : (X.map (chartEmbedding false (k:=k))).det=chartEmbedding false X.det :=
      ((chartEmbedding false (k:=k)).toRingHom.map_det X).symm
    exact eq.symm.trans det
  have detI : N.det=invert Y.det.toLaurent := by
    have eq := congrArg Matrix.det (free_trace_matrix_on_torus true bi fi li r1 h1)
    have det : (Y.map (chartEmbedding true (k:=k))).det=chartEmbedding true Y.det :=
      ((chartEmbedding true (k:=k)).toRingHom.map_det Y).symm
    exact eq.symm.trans det
  change invert Y.det.toLaurent=G.det^2*X.det.toLaurent
  rw [←detI,change,det_mul,det_mul,det_transpose,detF]
  ring
end Both
#print axioms free_trace_transition
end
end Lower6960.CollisionTame

end Merged_R6960CollisionTameOverlapFreeTrace

end
