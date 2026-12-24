-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart109
import Mathlib.RingTheory.PrincipalIdealDomain

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionTameOverlapUnit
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
end Degree
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameOverlapUnit
section Merged_R6960CollisionTameOverlapFreeTrace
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
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameOverlapFreeTrace
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open CollisionTame Module Algebra Matrix Polynomial
variable {A B F K E : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
    [Field F] [Field K] [Field E]
    [Algebra A F] [IsFractionRing A F] [Algebra B K] [IsFractionRing B K]
    [Algebra A E] [Algebra B E] [Algebra F E] [Algebra K E]
    [IsScalarTower A F E] [IsScalarTower B K E]
    [FiniteDimensional F E] [FiniteDimensional K E]
    [Algebra.IsSeparable F E] [Algebra.IsSeparable K E]
theorem discriminant_transport (e:A≃+*B) (f:F≃+*K)
    (base : ∀ a,algebraMap B K (e a)=f (algebraMap A F a))
    (root : ∀ x,algebraMap K E (f x)=algebraMap F E x) :
    (normalizationDiscriminant (A:=A) (E:=E) F).map e.toRingHom =
      normalizationDiscriminant (A:=B) (E:=E) K := by
  classical
  have hbase (a:A) : algebraMap B E (e a)=algebraMap A E a := by
    rw [IsScalarTower.algebraMap_apply B K E,base,root,←IsScalarTower.algebraMap_apply]
  have int (x:E) : IsIntegral A x↔IsIntegral B x := by
    constructor
    · rintro ⟨p,pm,hp⟩
      refine ⟨p.map e.toRingHom,pm.map _,?_⟩
      rw [eval₂_map,show (algebraMap B E).comp e.toRingHom=algebraMap A E from RingHom.ext hbase]
      exact hp
    · rintro ⟨p,pm,hp⟩
      have back (b:B) : algebraMap A E (e.symm b)=algebraMap B E b := by rw [←hbase,e.apply_symm_apply]
      refine ⟨p.map e.symm.toRingHom,pm.map _,?_⟩
      rw [eval₂_map,show (algebraMap A E).comp e.symm.toRingHom=algebraMap B E from RingHom.ext back]
      exact hp
  let Q : integralClosure A E≃integralClosure B E := {
    toFun := fun a=>⟨a,(int _).mp a.property⟩
    invFun := fun b=>⟨b,(int _).mpr b.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  let b := Module.finBasis F E
  let c := b.mapCoeffs f (fun a x=>by simp only [Algebra.smul_def,root])
  have eq : finrank K E=finrank F E :=
    (finrank_eq_card_basis c).trans (Fintype.card_fin _)
  have tr (x:E) : f (Algebra.trace F E x)=Algebra.trace K E x := by
    have same : (algebraMap K E).comp f.toRingHom=
      (RingEquiv.refl E).toRingHom.comp (algebraMap F E) := RingHom.ext root
    have h := Algebra.trace_eq_of_equiv_equiv f (RingEquiv.refl E) same x
    exact (congrArg f h).trans (f.apply_symm_apply _)
  let u := integralTraceForm (A:=A) (E:=E) F
  let v := integralTraceForm (A:=B) (E:=E) K
  have fm (a b:integralClosure A E) : e (u a b)=v (Q a) (Q b) := by
    apply IsFractionRing.injective B K
    rw [base]
    change f (algebraMap A F (integralTraceForm (A:=A) (E:=E) F a b)) =
      algebraMap B K (integralTraceForm (A:=B) (E:=E) K (Q a) (Q b))
    rw [integralTraceForm_map,integralTraceForm_map]
    exact tr _
  let I := Fin (finrank F E)
  have det (a:I→integralClosure A E) : e ((tupleGram u a).det) = (tupleGram v (Q ∘ a)).det := by
    have mat : (tupleGram u a).map e=(tupleGram v (Q ∘ a)) := by
      apply Matrix.ext
      intro i l
      exact fm (a i) (a l)
    exact (e.toRingHom.map_det _).trans (congrArg Matrix.det mat)
  unfold normalizationDiscriminant
  rw [eq]
  change (gramIdeal (ι:=I) u).map e.toRingHom=gramIdeal (ι:=I) v
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change e (tupleGram u a).det∈gramIdeal (ι:=I) v
    rw [det]
    exact gramIdeal_mem v _
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have h : Q ∘ (Q.symm ∘ a)=a := by funext i; exact Q.apply_symm_apply (a i)
    have hd := det (Q.symm ∘ a)
    rw [h] at hd
    change (tupleGram v a).det∈(gramIdeal (ι:=I) u).map e.toRingHom
    rw [←hd]
    exact Ideal.mem_map_of_mem e.toRingHom (gramIdeal_mem u (Q.symm ∘ a))
end
end Lower6960.CollisionMarked
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial
open scoped Polynomial
variable {k V Bf Bi : Type*} [Field k] [CommRing V] [CommRing Bf] [CommRing Bi]
  [Algebra (Polynomial k) Bi]
theorem boundary_clearings (φ : Bi→+*V) (a : (Polynomial k)→+*V)
    (scalars : ∀ f,φ (algebraMap (Polynomial k) Bi f)=a f)
    (w : V) (n : ℕ) (D : (Polynomial k)) (unit : D.eval 0≠0)
    (p : ∃ u : Bi,φ u=a (Polynomial.X^n)*w)
    (d : ∃ u : Bi,φ u=a D*w) : ∃ u : Bi,φ u=w := by
  have nx : ¬ (Polynomial.X:(Polynomial k))∣D := by
    intro dv
    obtain ⟨g,hg⟩ := dv
    apply unit
    rw [hg,eval_mul,eval_X,zero_mul]
  have cp : IsCoprime ((Polynomial.X:(Polynomial k))^n) D :=
    (irreducible_X.coprime_iff_not_dvd.mpr nx).pow_left
  obtain ⟨x,y,xy⟩ := cp
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := d
  refine ⟨x • u+y • v,?_⟩
  simp only [Algebra.smul_def,map_add,map_mul,scalars,hu,hv]
  calc _ = a (x*Polynomial.X^n+y*D)*w := by rw [map_add,map_mul,map_mul]; ring
       _ = w := by rw [xy,map_one,one_mul]
theorem marked_multiple_two_charts (ι : k→+*V) (X : Vˣ)
    (φf : Bf→+*V) (φi : Bi→+*V)
    (scalars : ∀ f,φi (algebraMap (Polynomial k) Bi f)=f.eval₂ ι (↑X⁻¹))
    (common : ∀ u : Bf,∃ n : ℕ,∃ v : Bi,φi v=((↑X⁻¹:V)^n)*φf u)
    (η : V) (D : (Polynomial k)) (unit : D.eval 0≠0)
    (clears : ∃ v : Bi,φi v=D.eval₂ ι (↑X⁻¹)*η)
    (h : (Polynomial k)) (a : ℕ) (deg : h.natDegree≤a)
    (finite : ∃ u : Bf,φf u=h.eval₂ ι (X:V)*η) :
    ∃ (u : Bf) (v : Bi),φf u=h.eval₂ ι (X:V)*η ∧
      φi v=((↑X⁻¹:V)^a)*φf u := by
  obtain ⟨u,hu⟩ := finite
  obtain ⟨n,y,hy⟩ := common u
  obtain ⟨z,hz⟩ := clears
  let w : V := ((↑X⁻¹:V)^a)*φf u
  let j := eval₂RingHom ι (↑X⁻¹:V)
  have jX : j Polynomial.X=(↑X⁻¹:V) := eval₂_X ι (↑X⁻¹:V)
  have power_clear : ∃ v : Bi,φi v=j (Polynomial.X^n)*w := by
    refine ⟨((Polynomial.X:(Polynomial k))^a) • y,?_⟩
    rw [Algebra.smul_def,map_mul,scalars,hy]
    change j (Polynomial.X^a)*_ = _
    rw [map_pow,map_pow,jX]
    unfold w
    ring
  let : Invertible (X:V) := invertibleOfLeftInverse (X:V) (↑X⁻¹:V) X.inv_mul
  have h_reflect : (h.reflect a).eval₂ ι (↑X⁻¹:V)=(↑X⁻¹:V)^a*h.eval₂ ι (X:V) := by
    have eq := eval₂_reflect_mul_pow ι (X:V) a h deg
    change (h.reflect a).eval₂ ι (↑X⁻¹:V)*(X:V)^a=h.eval₂ ι (X:V) at eq
    rw [←eq,mul_left_comm,←mul_pow,Units.inv_mul,one_pow,mul_one]
  have det_clear : ∃ v : Bi,φi v=j D*w := by
    refine ⟨(h.reflect a) • z,?_⟩
    rw [Algebra.smul_def,map_mul,scalars,hz,h_reflect]
    change _ = D.eval₂ ι (↑X⁻¹:V)*w
    unfold w
    rw [hu]
    ring
  obtain ⟨v,hv⟩ := boundary_clearings φi j scalars w n D unit power_clear det_clear
  exact ⟨u,v,hu,hv⟩
end
end Lower6960.CollisionMarked
end

section
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V]
theorem exceptional_polynomial (L : F → V →ₗ[F] W) (D : ℕ)
    (hp : ∀ (f : W →ₗ[F] F) (v : V), ∃ P : F[X], P.natDegree ≤ D ∧
      ∀ z, P.eval z = f (L z v)) (z₀ : F) (h₀ : (L z₀).ker = ⊥) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ finrank F V * D ∧
      ∀ z, (∃ v, v ≠ 0 ∧ L z v = 0) → P.eval z = 0 := by
  classical
  obtain ⟨g, hg⟩ := (L z₀).exists_leftInverse_of_injective h₀
  let I := Fin (finrank F V)
  let b := finBasis F V
  choose r deg val using fun (i j : I) => hp (b.coord i ∘ₗ g) (b j)
  let M : Matrix I I F[X] := Matrix.of r
  have spec (z : F) : M.det.eval z = LinearMap.det (g ∘ₗ L z) := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact val i j z
  refine ⟨M.det, ?_, ?_, ?_⟩
  · intro zero
    have h := spec z₀
    rw [zero, eval_zero, hg, LinearMap.det_id] at h
    exact zero_ne_one h
  · have h := FrobeniusLocator.natDegree_det_le_row_sum M (fun _ => D) deg
    simpa [I] using h
  · rintro z ⟨v, hv, hit⟩
    rw [spec, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro h
    exact hv ((LinearMap.ker_eq_bot'.mp h) v (by simp [hit]))
theorem polynomial_entry {E : Type} [Field E] [Algebra F E]
    (f : E →ₗ[F] F) (P : E[X]) (D : ℕ) (width : P.natDegree ≤ D) :
    ∃ Q : F[X], Q.natDegree ≤ D ∧ ∀ z, Q.eval z = f (P.eval (algebraMap F E z)) := by
  let Q := ∑ i ∈ range (D+1), C (f (P.coeff i)) * X^i
  refine ⟨Q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · intro z
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le width), map_sum]
    unfold Q
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm (P.coeff i),
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end Lower6960.ShortOde
end
end

section
noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset
variable {F E : Type} [Field F] [Field E]
private theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * (n : F) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
private theorem euler_degree (P : F[X]) :
    (X * P.derivative).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [euler_coeff, coeff_eq_zero_of_natDegree_lt h, zero_mul]
private theorem same_degree {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) :
    P.natDegree = Q.natDegree := by
  have eq : X * P.derivative * Q = P * (X * Q.derivative) := by
    rw [mul_assoc, wr, mul_left_comm]
  have h := congrArg (fun R : F[X] => R.coeff (P.natDegree + Q.natDegree)) eq
  rw [coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q), euler_coeff, euler_coeff,
    coeff_natDegree, coeff_natDegree] at h
  apply CharP.natCast_injOn_Iio F p pd qd
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  rw [h, mul_assoc, mul_comm (Q.natDegree : F)]
theorem same_zero {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) {x : F} (hx : P.eval x = 0) :
    Q.eval x = 0 := by
  have eq := same_degree hp hq pd qd wr
  let R := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  have rd : R.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans eq.ge)
      (natDegree_C_mul_le _ _))
  have zero : R = 0 := by
    by_contra hr
    have w : P.derivative * R = P * R.derivative := by
      simp only [R, derivative_sub, derivative_C_mul]
      linear_combination C P.leadingCoeff * wr
    have de := same_degree hp hr pd (lt_of_le_of_lt rd pd) w
    have vanish : R.coeff P.natDegree = 0 := by
      unfold R
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree, eq, coeff_natDegree,
        mul_comm, sub_self]
    rw [de, coeff_natDegree] at vanish
    exact leadingCoeff_ne_zero.mpr hr vanish
  have h := congrArg (fun S : F[X] => S.eval x) zero
  simp only [R, eval_sub, eval_mul, eval_C, hx, mul_zero, sub_zero, eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (leadingCoeff_ne_zero.mpr hp)
theorem wronskian (j : F[X] →+* E) (inj : Function.Injective j) {a b : E} (ha : a ≠ 0)
    {P Q : F[X]} (p : a * j P.derivative + b * j P = 0)
    (q : a * j Q.derivative + b * j Q = 0) :
    P.derivative * Q = P * Q.derivative := by
  apply inj
  rw [map_mul, map_mul]
  apply mul_left_cancel₀ ha
  linear_combination j Q * p - j P * q
end Lower6960.ShortOde
end
end
