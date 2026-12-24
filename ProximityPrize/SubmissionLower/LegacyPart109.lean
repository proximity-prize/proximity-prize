-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart108

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionTameDiscriminantLocalization
set_option maxRecDepth 18000
set_option maxHeartbeats 5100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Module Matrix
open scoped Matrix BigOperators
variable {A R F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
  [Field F] [Field E] [Algebra A R] [Algebra A F] [Algebra A E] [Algebra R F] [Algebra R E] [Algebra F E]
  [IsScalarTower A R F] [IsScalarTower A R E] [IsScalarTower A F E] [IsScalarTower R F E]
  [IsFractionRing A F] [IsFractionRing R F] [FiniteDimensional F E] [Algebra.IsSeparable F E]
def integralsIncl : integralClosure A E→+*integralClosure R E :=
  Subring.inclusion (show (integralClosure A E).toSubring≤(integralClosure R E).toSubring
    from fun _ h=>(show IsIntegral A _ from h).tower_top)
theorem gram_map {ι : Type*} (u : ι→integralClosure A E) :
    (tupleGram (integralTraceForm (A:=A) (E:=E) F) u).map (algebraMap A R) =
      tupleGram (integralTraceForm (A:=R) (E:=E) F) (fun i=>integralsIncl (R:=R) (u i)) := by
  apply Matrix.ext
  intro i j
  apply IsFractionRing.injective R F
  change algebraMap R F (algebraMap A R (integralTraceForm (A:=A) (E:=E) F (u i) (u j)))=
    algebraMap R F (integralTraceForm (A:=R) (E:=E) F (integralsIncl (u i)) (integralsIncl (u j)))
  rw [←IsScalarTower.algebraMap_apply,integralTraceForm_map,integralTraceForm_map]
  rfl
theorem normalizationDiscriminant_map (S : Submonoid A) [IsLocalization S R] :
    (normalizationDiscriminant (A:=A) (E:=E) F).map (algebraMap A R)=
      normalizationDiscriminant (A:=R) (E:=E) F := by
  let e := finrank F E
  let trA := integralTraceForm (A:=A) (E:=E) F
  let trR := integralTraceForm (A:=R) (E:=E) F
  let iR := (normalizationDiscriminant (A:=A) (E:=E) F).map (algebraMap A R)
  let j := algebraMap A R
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change j (tupleGram trA u).det∈gramIdeal (ι:=Fin e) trR
    have det : j (tupleGram trA u).det=(tupleGram trR (fun i=>integralsIncl (u i))).det :=
      (RingHom.map_det j _).trans (congrArg Matrix.det (gram_map u))
    rw [det]
    exact gramIdeal_mem trR _
  · change gramIdeal (ι:=Fin e) trR ≤ iR
    apply Ideal.span_le.mpr
    rintro _ ⟨v,rfl⟩
    classical
    choose a ha using fun i : Fin e=>IsIntegral.exists_multiple_integral_of_isLocalization S (v i:E) (v i).property
    let s : S := ∏ i,a i
    have clear (i : Fin e) : IsIntegral A ((s:A) • (v i:E)) := by
      obtain ⟨t,ht⟩ : a i∣s := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have es : (s:A)=(t:A)*(a i:A) := by rw [ht]; exact mul_comm _ _
      rw [es,mul_smul]
      exact (ha i).smul (t:A)
    let u (i : Fin e) : integralClosure A E := ⟨_,clear i⟩
    have scale (i : Fin e) : integralsIncl (u i)=j (s:A) • v i := by
      apply Subtype.ext
      change (s:A) • (v i:E)=_
      rw [Subalgebra.coe_smul,←IsScalarTower.algebraMap_smul R]
    have mapped : (tupleGram trA u).map j=(j (s:A))^2 • tupleGram trR v := by
      rw [gram_map,show (fun i=>integralsIncl (u i))=(fun i=>j (s:A) • v i) from funext scale,
        tupleGram_smul]
    have det : j (tupleGram trA u).det=(j (s:A))^(2*e)*(tupleGram trR v).det := by
      rw [show j (tupleGram trA u).det=((tupleGram trA u).map j).det from RingHom.map_det j _,
        mapped,det_smul,←pow_mul,Fintype.card_fin]
    have mem : j (tupleGram trA u).det∈iR := Ideal.mem_map_of_mem j (gramIdeal_mem trA u)
    rw [det] at mem
    exact (Ideal.unit_mul_mem_iff_mem iR ((IsLocalization.map_units R s).pow (2*e))).mp mem
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameDiscriminantLocalization
section Merged_R6960CollisionTameBranchFrame
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Ideal IsLocalRing Module Polynomial Matrix NormalizedFiber
open scoped Polynomial Matrix BigOperators
open Lower6960.CollisionTame (gram_map integralsIncl)
open Lower6960.CollisionTame (integralClosure_torsionFree)
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem branch_frame_trace_order {n : ℕ}
    (P : Ideal (Plane k)) [P.IsPrime] (q : Plane k) (pir : Irreducible q)
    (span : P=Ideal.span {q}) (p : ℕ) [CharP k p] (small : finrank (FractionRing (Plane k)) E<p)
    (u : Fin n→Order k E) (f : (Fin n→Plane k)→ₗ[Plane k]Order k E)
    (sum : ∀ t,f t=∑ i,t i • u i) (inj : Function.Injective f)
    (g : Plane k) (outside : g∉P) (clear : ∀ x : Order k E,∃ t,f t=g • x) :
    let T := tupleGram (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))) u
    emultiplicity q T.det=((n-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank : ℕ):ℕ∞) := by
  classical
  let A := Plane k
  let F := FractionRing A
  let D := Localization.AtPrime P
  let : IsDiscreteValuationRing D := principal_prime_dvr P q pir.ne_zero span
  let : Algebra D F := (branchFractionHom (F:=F) P).toAlgebra
  let : IsFractionRing D F := branchFraction_isFractionRing (F:=F) P
  let : IsScalarTower A D F := IsScalarTower.of_algebraMap_eq (R:=A) (S:=D) (A:=F) fun r=>
    (branchFractionHom_apply (F:=F) P r).symm
  let : Algebra D E := ((algebraMap F E).comp (branchFractionHom (F:=F) P)).toAlgebra
  let : IsScalarTower D F E := IsScalarTower.of_algebraMap_eq (R:=D) (S:=F) (A:=E) fun _=>rfl
  let : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq (R:=A) (S:=D) (A:=E) fun r=>by
    change algebraMap A E r=algebraMap F E (branchFractionHom P (algebraMap A D r))
    rw [branchFractionHom_apply,IsScalarTower.algebraMap_apply A F E]
  let C := integralClosure D E
  let : CommRing C := @Subalgebra.toCommRing D E _ _ (inferInstance : Algebra D E) C
  let B := Order k E
  let incl : B→+*C := Lower6960.CollisionTame.integralsIncl
  let : Algebra B C := incl.toAlgebra
  let : Algebra A C := C.algebra'
  let : IsScalarTower A D C := IsScalarTower.of_algebraMap_eq (R:=A) (S:=D) (A:=C) fun r=>by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply A D E r
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (R:=A) (S:=B) (A:=C) fun a=>by
    apply Subtype.ext
    change algebraMap A E a=(incl (algebraMap A B a):E)
    rfl
  let : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq (R:=B) (S:=C) (A:=E) fun _=>rfl
  let M := P.primeCompl
  let : IsLocalization (Algebra.algebraMapSubmonoid E M) E := by
    apply IsLocalization.of_le_isUnit
    rintro _ ⟨a,ha,rfl⟩
    have nz : a≠0 := fun eq=>(Ideal.mem_primeCompl_iff.mp ha) (eq.symm ▸ P.zero_mem)
    have ainj : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A F E]
      exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ ainj).mpr nz)
  let : IsLocalization (Algebra.algebraMapSubmonoid B M) C :=
    IsLocalization.integralClosure (S:=E) (Rf:=D) (Sf:=E) M
  let j := (IsScalarTower.toAlgHom A B C).toLinearMap
  let : IsLocalizedModule M j := inferInstanceAs (IsLocalizedModule M (IsScalarTower.toAlgHom A B C).toLinearMap)
  have jinj : Function.Injective j := fun x y eq=>Subtype.ext (congrArg (fun t : C=>(t:E)) eq)
  obtain ⟨b,basis⟩ := localized_fibre_frame (A:=A) (R:=D) (M:=B) (P:=C) M j jinj f inj
    ⟨g,Ideal.mem_primeCompl_iff.mpr outside⟩ clear
  have repr (i : Fin n) : b i=incl (u i) := by
    rw [basis]
    have l : f (Pi.single i 1)=u i := by
      rw [sum,Finset.sum_eq_single i]
      · simp
      · intro j _ ji
        simp [Ne.symm ji]
        exact zero_smul A (u j)
      · simp
    rw [l]
    rfl
  let : Module.Free D C := Module.Free.of_basis b
  let : Module.Finite D C := Module.Finite.of_basis b
  let : Module.IsTorsionFree D C := Lower6960.CollisionTame.integralClosure_torsionFree (A:=D) (E:=E) F
  let : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let tr := integralTraceForm (A:=A) (E:=E) F
  let T := tupleGram tr u
  have localMatrix : T.map (algebraMap A D)=Algebra.traceMatrix D b := by
    calc
      _ = tupleGram (integralTraceForm (A:=D) (E:=E) F) (fun i=>incl (u i)) :=
        Lower6960.CollisionTame.gram_map (A:=A) (R:=D) (F:=F) (E:=E) u
      _ = _ := by
        rw [show (fun i=>incl (u i))=(b:Fin n→C) from funext fun i=>(repr i).symm]
        apply Matrix.ext
        intro i j
        change Algebra.intTrace D C (b i*b j)=Algebra.trace D C (b i*b j)
        rw [Algebra.intTrace_eq_trace]
  let charMap : k→+*ResidueField D := (residue D).comp ((algebraMap A D).comp (Polynomial.C.comp Polynomial.C))
  let : CharP (ResidueField D) p := charP_of_injective_ringHom charMap.injective p
  have h := trace_order_from_local_matrix P q pir span p small b T localMatrix
  simpa only [Fintype.card_fin] using h
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameBranchFrame
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Module NormalizedFiber
open scoped Polynomial Matrix BigOperators
open Lower6960.NormalizedFiber (specialize)
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
local instance fibreRing (z : k) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (sliceIdeal E z)
local instance fibreAlgebra (z : k) : Algebra (Polynomial k) (Fiber E z) :=
  @RingHom.toAlgebra (Polynomial k) (Fiber E z) _ (fibreRing (E:=E) z).toCommSemiring (baseMap E z)
private abbrev FieldDegree (k E : Type) [Field k] [Field E] [Algebra (FractionRing (Plane k)) E] :=
  Fin (finrank (FractionRing (Plane k)) E)
omit [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E] in
private theorem quotient_smul (z : k) (a : Plane k) (x : Order k E) :
    quotientMap E z (a • x)=a.eval (C z) • quotientMap E z x := by
  rw [Algebra.smul_def,map_mul,Algebra.smul_def]
  change quotientMap E z (algebraMap (Plane k) (Order k E) a)*quotientMap E z x=
    baseMap E z (a.eval (C z))*quotientMap E z x
  exact congrArg (· * quotientMap E z x) (Lower6960.NormalizedFiber.specialize E z a)
theorem trace_reduces_on_fibre (z : k) (b : Basis (FieldDegree k E) (Polynomial k) (Fiber E z))
    (bf : Basis (FieldDegree k E) (FractionRing (Plane k)) E)
    (u : FieldDegree k E→Order k E) (g : Plane k)
    (red : ∀ i,quotientMap E z (u i)=b i) (gen : ∀ i,bf i=(u i:E))
    (one : g.eval (C z)=1)
    (patch : ∀ w : Order k E,∃ t : FieldDegree k E→Plane k,(∑ i,t i • u i)=g • w)
    (x : Order k E) :
    (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) x 1).eval (C z)=
      Algebra.trace (Polynomial k) (Fiber E z) (quotientMap E z x) := by
  let A := Plane k
  let F := FractionRing A
  let j := algebraMap A F
  let ev := evalRingHom (C z)
  choose c hc using fun i=>patch (x*u i)
  have sumF (i : FieldDegree k E) :
      (∑ l,j (c i l) • bf l)=((g • x:Order k E):E)*bf i := by
    calc
      _ = ((∑ l,c i l • u l : Order k E):E) := by
        rw [show (((∑ l,c i l • u l : Order k E)):E) = ∑ l,((c i l • u l : Order k E):E)
          from (map_sum (Order k E).val _ _)]
        apply Finset.sum_congr rfl
        intro l _
        rw [gen,Subalgebra.coe_smul,IsScalarTower.algebraMap_smul]
      _ = _ := by
        rw [hc,gen]
        change g • ((x:E)*(u i:E))=(g • (x:E))*(u i:E)
        rw [smul_mul_assoc]
  have sumk (i : FieldDegree k E) :
      (∑ l,ev (c i l) • b l)=quotientMap E z x*b i := by
    calc
      _ = quotientMap E z (∑ l,c i l • u l) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _=>by rw [quotient_smul,red]; rfl
      _ = _ := by rw [hc,quotient_smul,one,one_smul,map_mul,red]
  have eq : integralTraceForm (A:=A) (E:=E) F (g • x) 1=∑ i,c i i := by
    apply IsFractionRing.injective A F
    rw [integralTraceForm_map,Subalgebra.coe_one,mul_one,map_sum,Algebra.trace_eq_matrix_trace bf]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,←sumF i,bf.repr_sum_self]
  have fromA := congrArg ev eq
  rw [(integralTraceForm (A:=A) (E:=E) F).map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,map_sum] at fromA
  change g.eval (C z)*(integralTraceForm (A:=A) (E:=E) F x 1).eval (C z)=∑ i,ev (c i i) at fromA
  rw [one,one_mul] at fromA
  rw [fromA,Algebra.trace_eq_matrix_trace b]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,←sumk i,b.repr_sum_self]
theorem gram_reduces_on_fibre (z : k) (b : Basis (FieldDegree k E) (Polynomial k) (Fiber E z))
    (bf : Basis (FieldDegree k E) (FractionRing (Plane k)) E)
    (u : FieldDegree k E→Order k E) (g : Plane k)
    (red : ∀ i,quotientMap E z (u i)=b i) (gen : ∀ i,bf i=(u i:E))
    (one : g.eval (C z)=1)
    (patch : ∀ w : Order k E,∃ t : FieldDegree k E→Plane k,(∑ i,t i • u i)=g • w) :
    (tupleGram (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))) u).map (evalRingHom (C z))=
      Algebra.traceMatrix (Polynomial k) b := by
  apply Matrix.ext
  intro i j
  have same : integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) (u i) (u j)=
      integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) (u i*u j) 1 := by
    apply IsFractionRing.injective (Plane k) (FractionRing (Plane k))
    rw [integralTraceForm_map,integralTraceForm_map,Subalgebra.coe_mul,Subalgebra.coe_one,mul_one]
  change (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) (u i) (u j)).eval (C z)=_
  rw [same,trace_reduces_on_fibre z b bf u g red gen one patch,map_mul,red,red,
    Algebra.traceMatrix_apply,Algebra.traceForm_apply]
theorem fibre_trace_det_associated (δ : Plane k)
    (principal : normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
    (z : k) :
    ∃ b : Basis (FieldDegree k E) (Polynomial k) (Fiber E z),
      Associated (Algebra.traceMatrix (Polynomial k) b).det (δ.eval (C z)) := by
  obtain ⟨b,bf,u,g,red,gen,one,patch⟩ := scalar_fibre_frames (E:=E) z
  let tr := integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))
  let n := Fintype.card (FieldDegree k E)
  let D := (tupleGram tr u).det
  let j := evalRingHom (C z)
  have divides : δ∣D := by
    have mem : D∈normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k)) :=
      gramIdeal_mem tr u
    rw [principal,Ideal.mem_span_singleton] at mem
    exact mem
  have δmem : δ∈normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k)) := by
    rw [principal]; exact Ideal.subset_span (Set.mem_singleton δ)
  have clear : D∣g^(2*n)*δ := gramIdeal_clear tr u g patch δ δmem
  have rev : j D∣j δ := by
    have d := map_dvd j clear
    rw [map_mul,map_pow,show j g=1 from one,one_pow,one_mul] at d
    exact d
  have eq := congrArg Matrix.det (gram_reduces_on_fibre z b bf u g red gen one patch)
  have det : j D=(Algebra.traceMatrix (Polynomial k) b).det := (RingHom.map_det j _).trans eq
  exact ⟨b,det ▸ (dvd_dvd_iff_associated.mp ⟨rev,map_dvd j divides⟩)⟩
end
end Lower6960.CollisionTame
end

section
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
end
end Lower6960.CollisionTame
end
