import ProximityPrize.SubmissionLower.LegacyPart145
import ProximityPrize.SubmissionLower.LegacyPart146
import ProximityPrize.SubmissionLower.LegacyPart150
import ProximityPrize.SubmissionLower.LegacyPart153
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option autoImplicit false
section
set_option maxHeartbeats 800000
namespace K1_14_2_2_4_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open MvPolynomial (weightedTotalDegree weightedTotalDegree_mul_le weightedTotalDegree_pow_le restrictWeightedDegree mem_restrictWeightedDegree_iff_weightedTotalDegree_le)
private abbrev expandSeed:Seeds →+* Ambient:=rootIncl.comp rootSeeds
private theorem rootIncl_X(i:Fin 3):
  rootIncl (MvPolynomial.X i)=MvPolynomial.X (Fin.castLE (by decide) i):=by
 simp[rootIncl]
private theorem row_sum(P:Jet):
  toJet P=P.sum fun j g=>
   (g.sum fun i c=>expandSeed c*MvPolynomial.X 2^i)*MvPolynomial.X 3^j:=by
 simp only[toJet,toRoot,coe_eval₂RingHom,eval₂_eq_sum,RingHom.comp_apply,
  Polynomial.sum,map_sum,map_mul,map_pow,expandSeed,rootIncl_X]
 rfl
private def substitute{F:Type} [Field F][Algebra FX F](x:Fin 4→ Plane F):Ambient →+* Plane F:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX F)) x
private theorem seed_substitution{F:Type} [Field F][Algebra FX F](x:Fin 4→ Plane F)(c:Seeds):
  substitute x (expandSeed c) =
   MvPolynomial.aeval (fun i:Fin 2=>x (Fin.castLE (by decide) i))
    (MvPolynomial.map (algebraMap FX F) c):=by
 have he:(substitute x).comp expandSeed =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX F))
    (fun i:Fin 2=>x (Fin.castLE (by decide) i)):=by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp[substitute,expandSeed,rootSeeds,rootIncl]
  · intro i
    fin_cases i<;>simp[substitute,expandSeed,rootSeeds,rootIncl]
 rw[←RingHom.comp_apply,he,MvPolynomial.aeval_def]
 apply(MvPolynomial.eval₂Hom_map_hom (algebraMap FX F) _ MvPolynomial.C c).symm
private theorem row_weight_le{F:Type} [Field F][Algebra FX F](w:Fin 2→ℕ)(x:Fin 4→ Plane F)
  {P:Jet}{s:Shape}(hP:RowCaps P s)(a b c D:ℕ)
  (hseed:∀i:Fin 2,weightedTotalDegree w (x (Fin.castLE (by decide) i))≤a)
  (hy:weightedTotalDegree w (x 2)≤b)(hv:weightedTotalDegree w (x 3)≤c)
  (hcap:∀j i,i+j≤ s.B→j≤ s.J→a*s.U+i*b+j*c≤D):
  weightedTotalDegree w (substitute x (toJet P))≤D:=by
 classical
 have hcoeff (q:Seeds):weightedTotalDegree w (substitute x (expandSeed q)) ≤
   a*q.totalDegree:=by
  rw[seed_substitution]
  refine(MvPolynomial.weightedTotalDegree_aeval_le_of_le (fun _:Fin 2=>a) w _ _
   hseed).trans ?_
  apply Finset.sup_le
  intro m hm
  have hdeg:=MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hm)
  have hweight:Finsupp.weight (fun _:Fin 2=>a) m=a*m.degree:=by
   simp only[Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum,smul_eq_mul,
    Finset.mul_sum,Nat.mul_comm]
  rw[hweight]
  exact Nat.mul_le_mul_left _ hdeg
 rw[row_sum]
 simp only[Polynomial.sum,map_sum,map_mul,map_pow,substitute,MvPolynomial.eval₂Hom_X']
 change weightedTotalDegree w (∑j∈P.support,
  (∑i∈(P.coeff j).support,substitute x (expandSeed ((P.coeff j).coeff i))*x 2^i) *
   x 3^j)≤D
 apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
 apply Submodule.sum_mem
 intro j _
 rw[Finset.sum_mul]
 apply Submodule.sum_mem
 intro i hi
 apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
 obtain⟨hij,hj,hseeddeg⟩:=hP j i (Polynomial.mem_support_iff.mp hi)
 refine(weightedTotalDegree_mul_le _ _ _).trans (le_trans ?_ (hcap j i hij hj))
 exact Nat.add_le_add
  ((weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add
   ((hcoeff _).trans (Nat.mul_le_mul_left _ hseeddeg))
   ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hy))))
  ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hv))
private theorem weight_X{F:Type} [Field F](w:Fin 2→ℕ)(i:Fin 2):
  weightedTotalDegree w (MvPolynomial.X i:Plane F)=w i:=by
 rw[MvPolynomial.X,MvPolynomial.weightedTotalDegree_monomial _ _ _ one_ne_zero,
  Finsupp.weight_single,one_smul]
private theorem weight_line{F:Type} [Field F](w:Fin 2→ℕ)(a b:F)(i:Fin 2):
  weightedTotalDegree w (MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X i:Plane F)≤w i:=by
 apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
 apply Submodule.sub_mem
 · simp
 · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
   exact(weightedTotalDegree_mul_le _ _ _).trans (by simp[weight_X])
private abbrev seedValues:Fin 4→ Plane SeedField:=
 ![MvPolynomial.C (generic 0),MvPolynomial.C (generic 1),MvPolynomial.X 0,MvPolynomial.X 1]
private abbrev jetValues:Fin 4→ Plane SeedField:=
 ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.C (generic 0),MvPolynomial.C (generic 1)]
theorem seedSlice_total{P:Jet}{s:Shape}(hP:RowCaps P s):
  (mapGenericSeed (toJet P)).totalDegree≤ s.B:=by
 rw[←MvPolynomial.weightedTotalDegree_one]
 exact row_weight_le (F:=SeedField) 1 seedValues hP 0 1 1 s.B
  (fun i=>by fin_cases i<;>simp)
  (by simp[weight_X]) (by simp[weight_X]) (fun j i hij _=>by simpa using hij)
theorem seedSlice_derivative{P:Jet}{s:Shape}(hP:RowCaps P s):
  (mapGenericSeed (toJet P)).degreeOf 1≤ s.J:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 exact row_weight_le (F:=SeedField) (Pi.single 1 1) seedValues hP 0 0 1 s.J
  (fun i=>by fin_cases i<;>simp)
  (by simp[MvPolynomial.degreeOf_X]) (by simp) (fun j i _ hj=>by simpa using hj)
theorem jetSlice_total{P:Jet}{s:Shape}(hP:RowCaps P s):
  (mapGenericJets (toJet P)).totalDegree≤ s.U:=by
 rw[←MvPolynomial.weightedTotalDegree_one]
 exact row_weight_le (F:=SeedField) 1 jetValues hP 1 0 0 s.U
  (fun i=>by fin_cases i<;>simp[weight_X])
  (by simp) (by simp) (by simp)
theorem lineSlice_seed(mixed:Bool){P:Jet}{s:Shape}(hP:RowCaps P s):
  (lineMap mixed (toJet P)).degreeOf 0≤ s.U:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 refine row_weight_le (F:=SectionField) (Pi.single 0 1) (lineValues mixed) hP 1 0 0 s.U ?_ ?_ ?_ (by simp)
 · intro i
   fin_cases i
   · exact(weight_line (Pi.single 0 1) _ _ 0).trans (by simp)
   · simp[lineValues]
 · cases mixed
   · simp[lineValues]
   · exact(weight_line (Pi.single 0 1) _ _ 1).trans (by simp)
 · simp[lineValues,MvPolynomial.degreeOf_X]
theorem ordinateSlice_derivative{P:Jet}{s:Shape}(hP:RowCaps P s):
  (lineMap false (toJet P)).degreeOf 1≤ s.J:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 refine row_weight_le (F:=SectionField) (Pi.single 1 1) (lineValues false) hP 0 0 1 s.J ?_ ?_ ?_ ?_
 · intro i
   fin_cases i
   · exact(weight_line (Pi.single 1 1) _ _ 0).trans (by simp)
   · simp[lineValues,MvPolynomial.degreeOf_X]
 · simp[lineValues]
 · simp[lineValues]
 · intro j i _ hj
   simpa using hj
theorem mixedSlice_jet{P:Jet}{s:Shape}(hP:RowCaps P s):
  (lineMap true (toJet P)).degreeOf 1≤ s.B:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 refine row_weight_le (F:=SectionField) (Pi.single 1 1) (lineValues true) hP 0 1 1 s.B ?_ ?_ ?_ ?_
 · intro i
   fin_cases i
   · exact(weight_line (Pi.single 1 1) _ _ 0).trans (by simp)
   · simp[lineValues,MvPolynomial.degreeOf_X]
 · exact(weight_line (Pi.single 1 1) _ _ 1).trans (by simp)
 · simp[lineValues]
 · intro j i hij _
   simpa using hij
end
end K1_14_2_2_4_5
end
section
namespace K1_14_2_2_4_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4
def c1:Prop:=
 ∀(F:Type) [Field F] (φ:Ambient →+* Plane F) (k:Fin 4),
  SectionChart F φ k →
  ∀(P Q:Jet) (S:Finset (Ideal Ambient)) (d:ℕ),
   Module.Finite F (PlaneSection φ (RowIdeal P Q))→0<d →
   (∀I∈S, ∃hI:Active I,
    sectionDegree I k≠0→(d:ℕ∞)≤localLength P Q I hI.prime) →
   d*mass S k≤Module.finrank F (PlaneSection φ (RowIdeal P Q))
def c2:Prop:=
 SectionChart SeedField mapGenericSeed 0∧SectionChart SeedField mapGenericJets 3
def c3:Prop:=
 SectionChart SectionField (lineMap false) 1 ∧
  SectionChart SectionField (lineMap true) 2
def c4:Prop:=
 ∀(F:Type) [Field F] (f g:Plane F) (a b c e:ℕ),
  IsRelPrime f g→f.degreeOf 0≤a→f.degreeOf 1≤b →
  g.degreeOf 0≤c→ g.degreeOf 1≤e →
  Module.Finite F (PlaneIntersection f g) ∧
   Module.finrank F (PlaneIntersection f g)≤a*e+c*b
def c5:Prop:=
 ∀(F:Type) [Field F] (f g:Plane F) (b j c e:ℕ),
  IsRelPrime f g→j≤b→e≤c →
  f.totalDegree≤b→f.degreeOf 1≤j→ g.totalDegree≤c→ g.degreeOf 1≤e →
  Module.Finite F (PlaneIntersection f g) ∧
   Module.finrank F (PlaneIntersection f g)≤b*e+c*j-j*e
private theorem map_rowIdeal{F:Type} [Field F](φ:Ambient →+* Plane F)(P Q:Jet):
  (RowIdeal P Q).map φ=Ideal.span {φ (toJet P),φ (toJet Q)}:=by
 rw[Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
theorem of_children(h1:c1)(h2:c2)(h3:c3)(h4:c4)(h5:c5):
  K1_14_2_2_4.c5:=by
 intro P Q s t S k d _ _ hrel hs ht hP hQ hd hlocal
 have apply_cap {F:Type} [Field F] (φ:Ambient →+* Plane F) (k:Fin 4)
   (chart:SectionChart F φ k)
   (cap:Module.Finite F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ∧
    Module.finrank F (PlaneIntersection (φ (toJet P)) (φ (toJet Q)))≤pairCap s t k)
   (hlocal:∀I∈S, ∃hI:Active I,
    sectionDegree I k≠0→(d:ℕ∞)≤localLength P Q I hI.prime):
   d*mass S k≤pairCap s t k:=by
  obtain⟨hfinite,hdim⟩:=cap
  have hmap:=map_rowIdeal φ P Q
  have hfinite':Module.Finite F (PlaneSection φ (RowIdeal P Q)):=by
   change Module.Finite F (Plane F ⧸ (RowIdeal P Q).map φ)
   rwa[hmap]
  refine(h1 F φ k chart P Q S d hfinite' hd hlocal).trans ?_
  change Module.finrank F (Plane F ⧸ (RowIdeal P Q).map φ)≤pairCap s t k
  rwa[hmap]
 fin_cases k
 · apply apply_cap mapGenericSeed 0 h2.1 _ hlocal
   exact h5 SeedField _ _ s.B s.J t.B t.J (h2.1.relPrime _ _ hrel) hs ht
    (seedSlice_total hP) (seedSlice_derivative hP) (seedSlice_total hQ) (seedSlice_derivative hQ)
 · apply apply_cap (lineMap false) 1 h3.1 _ hlocal
   exact h4 SectionField _ _ s.U s.J t.U t.J (h3.1.relPrime _ _ hrel)
    (lineSlice_seed false hP) (ordinateSlice_derivative hP)
    (lineSlice_seed false hQ) (ordinateSlice_derivative hQ)
 · apply apply_cap (lineMap true) 2 h3.2 _ hlocal
   exact h4 SectionField _ _ s.U s.B t.U t.B (h3.2.relPrime _ _ hrel)
    (lineSlice_seed true hP) (mixedSlice_jet hP) (lineSlice_seed true hQ) (mixedSlice_jet hQ)
 · apply apply_cap mapGenericJets 3 h2.2 _ hlocal
   have htotalP:=jetSlice_total hP
   have htotalQ:=jetSlice_total hQ
   obtain⟨hfinite,hdim⟩:=h5 SeedField _ _ s.U s.U t.U t.U (h2.2.relPrime _ _ hrel)
    le_rfl le_rfl htotalP ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalP)
    htotalQ ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalQ)
   refine⟨hfinite, ?_⟩
   change _≤ s.U*t.U
   simpa[Nat.mul_comm t.U s.U] using hdim
end
end K1_14_2_2_4_5
end
section
namespace K1_14_2_2_4_5_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4_5
open MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev WithSlopes:=MvPolynomial Bool Ambient
private abbrev Params:=MvPolynomial (Fin 4) FX
private abbrev BeforeLocalization:=MvPolynomial (Fin 2) Params
private abbrev Target:=Plane SectionField
private def toChart{R:Type} [CommRing R](mixed:Bool):
  MvPolynomial Bool (MvPolynomial (Fin 4) R) →+*
   MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R):=
 eval₂Hom
  (eval₂Hom (C.comp C)
   ![C (MvPolynomial.X 2)-C (MvPolynomial.X 0)*MvPolynomial.X 0,MvPolynomial.X 0,
    if mixed then C (MvPolynomial.X 3)-C (MvPolynomial.X 1)*MvPolynomial.X 1
    else C (MvPolynomial.X 3),MvPolynomial.X 1])
  (fun i=>if i then C (MvPolynomial.X 1) else C (MvPolynomial.X 0))
private def fromChart{R:Type} [CommRing R](mixed:Bool):
  MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R) →+*
   MvPolynomial Bool (MvPolynomial (Fin 4) R):=
 eval₂Hom
  (eval₂Hom (C.comp C)
   ![MvPolynomial.X false,MvPolynomial.X true,
    C (MvPolynomial.X 0)+MvPolynomial.X false*C (MvPolynomial.X 1),
    if mixed then C (MvPolynomial.X 2)+MvPolynomial.X true*C (MvPolynomial.X 3)
    else C (MvPolynomial.X 2)])
  ![C (MvPolynomial.X 1),C (MvPolynomial.X 3)]
private def shear{R:Type} [CommRing R](mixed:Bool):
  MvPolynomial Bool (MvPolynomial (Fin 4) R) ≃+*
   MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R):=by
 refine RingEquiv.ofRingHom (toChart mixed) (fromChart mixed) ?_ ?_
 · apply MvPolynomial.ringHom_ext'
   · apply MvPolynomial.ringHom_ext
     · intro a
       simp[toChart,fromChart]
     · intro i
       fin_cases i<;>cases mixed<;>simp[toChart,fromChart]
   · intro i
     fin_cases i<;>simp[toChart,fromChart]
 · apply MvPolynomial.ringHom_ext'
   · apply MvPolynomial.ringHom_ext
     · intro a
       simp[toChart,fromChart]
     · intro i
       fin_cases i<;>cases mixed <;>
        simp[toChart,fromChart, -MvPolynomial.coe_eval₂Hom]
   · intro i
     cases i<;>simp[toChart,fromChart]
private abbrev denominators:Submonoid BeforeLocalization:=
 (nonZeroDivisors Params).map C
private abbrev extendedMap(mixed:Bool):WithSlopes →+* Target:=
 (algebraMap BeforeLocalization Target).comp (shear mixed).toRingHom
private theorem lineMap_eq(mixed:Bool):
  lineMap mixed=(extendedMap mixed).comp C:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   change lineMap mixed (C a) =
    MvPolynomial.map (algebraMap Params SectionField) (toChart mixed (C (C a)))
   simp[lineMap,toChart]
   rfl
 · intro i
   change lineMap mixed (MvPolynomial.X i) =
    MvPolynomial.map (algebraMap Params SectionField) (toChart mixed (C (MvPolynomial.X i)))
   fin_cases i<;>cases mixed <;>
    simp[lineMap,lineValues,toChart,sliceParameter]
private theorem polynomial_prime{R:Type} [CommRing R](I:Ideal R)(hI:I.IsPrime):
  (I.map (C:R →+* MvPolynomial Bool R)).IsPrime ∧
   (I.map (C:R →+* MvPolynomial Bool R)).comap C=I:=by
 let _:I.IsPrime:=hI
 let q:MvPolynomial Bool R →+* MvPolynomial Bool (R ⧸ I):=
  MvPolynomial.map (Ideal.Quotient.mk I)
 have hker:RingHom.ker q=I.map C:=calc
  RingHom.ker q=(RingHom.ker (Ideal.Quotient.mk I)).map C:=
   MvPolynomial.ker_map (σ:=Bool) (Ideal.Quotient.mk I)
  _=I.map C:=by rw[Ideal.mk_ker]
 rw[←hker]
 constructor
 · rw[RingHom.ker_eq_comap_bot]
   exact Ideal.comap_isPrime q ⊥
 · rw[RingHom.comap_ker]
   have hq:q.comp C=C.comp (Ideal.Quotient.mk I):=by
    apply RingHom.ext
    intro a
    simp[q]
   rw[hq,RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective _ _),Ideal.mk_ker]
private theorem flat_and_prime(mixed:Bool):
  @Module.Flat Ambient Target _ _ (@Algebra.toModule _ _ _ _ (lineMap mixed).toAlgebra) ∧
  (∀I:Ideal Ambient,I.IsPrime→I.map (lineMap mixed)≠ ⊤ →
   (I.map (lineMap mixed)).IsPrime∧(I.map (lineMap mixed)).comap (lineMap mixed)=I):=by
 let slopeAlgebra:Algebra WithSlopes Target:=(extendedMap mixed).toAlgebra
 let _:Algebra WithSlopes Target:=slopeAlgebra
 let S:Submonoid WithSlopes:=denominators.comap (shear mixed).toMulEquiv.toMonoidHom
 let _:IsLocalization S Target:=by
  apply IsLocalization.of_ringEquiv_left (shear mixed) (M₁:=denominators)
  · change S.map (shear mixed).toMulEquiv.toMonoidHom=denominators
    exact Submonoid.map_comap_eq_of_surjective (shear mixed).surjective _
  · intro x
    rfl
 constructor
 · let ambientAlgebra:Algebra Ambient Target:=(lineMap mixed).toAlgebra
   let _:Algebra Ambient Target:=ambientAlgebra
   let _:Module Ambient Target:= @Algebra.toModule _ _ _ _ ambientAlgebra
   let _:Module WithSlopes Target:= @Algebra.toModule _ _ _ _ slopeAlgebra
   let _:IsScalarTower Ambient WithSlopes Target:=
    IsScalarTower.of_algebraMap_eq' (lineMap_eq mixed)
   let _:Module.Flat WithSlopes Target:=IsLocalization.flat Target S
   exact Module.Flat.trans Ambient WithSlopes Target
 · intro I hI hproper
   rw[lineMap_eq, ←Ideal.map_map] at hproper ⊢
   rw[←Ideal.comap_comap]
   obtain⟨hprime,hcontract⟩:=polynomial_prime I hI
   let J:Ideal WithSlopes:=I.map C
   have hd:Disjoint (S:Set WithSlopes) (J:Set WithSlopes):=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S Target J).mp hproper
   exact⟨IsLocalization.isPrime_of_isPrime_disjoint S Target J hprime hd,
    (congrArg (fun D:Ideal WithSlopes=>D.comap C)
     (IsLocalization.under_map_of_isPrime_disjoint S Target hprime hd)).trans hcontract⟩
private theorem relPrime_of_prime_over{R T:Type} [CommRing R][CommRing T]
  [IsDomain R][IsDomain T][UniqueFactorizationMonoid R][UniqueFactorizationMonoid T]
  (φ:R →+* T)
  (hφ:∀I:Ideal R,I.IsPrime→I.map φ≠ ⊤ →
   (I.map φ).IsPrime∧(I.map φ).comap φ=I)
  (a b:R)(hab:IsRelPrime a b):IsRelPrime (φ a) (φ b):=by
 have hinj:Function.Injective φ:=by
  rw[RingHom.injective_iff_ker_eq_bot,RingHom.ker_eq_comap_bot]
  simpa using (hφ ⊥ Ideal.isPrime_bot (by simp)).2
 by_cases ha:a=0
 · subst a
   simp only[map_zero,isRelPrime_zero_left] at hab ⊢
   exact hab.map φ
 have ha':φ a≠0:=fun h=>ha (hinj (h.trans (map_zero φ).symm))
 apply(UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha').mpr
 intro d hda hdb hd
 have liftFactor (x:R):x≠0→d∣φ x →
   ∃p:R,Prime p∧p∣x∧d∣φ p:=by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=>simp
  | h₂ u hu=>exact fun _ hdu=>(hd.not_isUnit (isUnit_of_dvd_unit hdu (hu.map φ))).elim
  | h₃ x p hx hp ih=>
   intro _ hdp
   rw[map_mul] at hdp
   rcases hd.dvd_mul.mp hdp with h | h
   · exact⟨p,hp,dvd_mul_right p x,h⟩
   · obtain⟨q,hq,hqx,hdq⟩:=ih hx h
     exact⟨q,hq,hqx.trans (dvd_mul_left x p),hdq⟩
 obtain⟨p,hp,hpa,hdp⟩:=liftFactor a ha hda
 have hproper:(Ideal.span {p}).map φ≠ ⊤ := by
  intro htop
  rw[Ideal.map_span,Set.image_singleton] at htop
  exact hd.not_isUnit (isUnit_of_dvd_unit hdp (Ideal.span_singleton_eq_top.mp htop))
 obtain⟨hprime,hcontract⟩:=hφ _ (Ideal.isPrime_span_singleton_of_prime hp) hproper
 have hp':φ p≠0:=fun h=>hp.ne_zero (hinj (h.trans (map_zero φ).symm))
 rw[Ideal.map_span,Set.image_singleton,Ideal.span_singleton_prime hp'] at hprime
 have hpb:φ p∣φ b:=
  ((hd.dvd_prime_iff_associated hprime).mp hdp).dvd'.trans hdb
 apply hp.not_isUnit (hab hpa ?_)
 rw[←Ideal.mem_span_singleton, ←hcontract,Ideal.mem_comap,Ideal.map_span,
  Set.image_singleton,Ideal.mem_span_singleton]
 exact hpb
private theorem elim_eq_lineMap(mixed:Bool):
  (K1_14_2_2_2_5.lineElim mixed).toRingHom.comp sectionBase=lineMap mixed:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[K1_14_2_2_2_5.lineElim,sectionBase,lineMap,MvPolynomial.algebraMap_eq]
 · intro i
   fin_cases i<;>cases mixed <;>
    simp[K1_14_2_2_2_5.lineElim,sectionBase,lineMap,lineValues]
private theorem finite_rank_of_equiv{A B:Type} [AddCommGroup A][AddCommGroup B]
  [Module SectionField A][Module SectionField B](e:A ≃ₗ[SectionField] B)
  (h:Module.Finite SectionField A):
  Module.Finite SectionField B∧Module.finrank SectionField B=Module.finrank SectionField A:=
 letI:=h
 ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq.symm⟩
theorem proof:K1_14_2_2_4_5.c3:=by
 obtain⟨hf₁,hp₁⟩:=flat_and_prime false
 obtain⟨hf₂,hp₂⟩:=flat_and_prime true
 refine⟨⟨hf₁, ?_,hp₁,relPrime_of_prime_over _ hp₁⟩,
  ⟨hf₂, ?_,hp₂,relPrime_of_prime_over _ hp₂⟩⟩
 · intro I hI
   have e:=(K1_14_2_2_2_5.ordinateEquiv I).toLinearEquiv
   have h:=finite_rank_of_equiv e hI.ordinate_finite
   change Module.Finite SectionField (PlaneSection
    ((K1_14_2_2_2_5.lineElim false).toRingHom.comp sectionBase) I) ∧
    Module.finrank SectionField (PlaneSection
     ((K1_14_2_2_2_5.lineElim false).toRingHom.comp sectionBase) I) =
     Module.finrank SectionField (OverOrdinate I) at h
   rwa[elim_eq_lineMap] at h
 · intro I hI
   have e:=(K1_14_2_2_2_5.mixedEquiv I).toLinearEquiv
   have h:=finite_rank_of_equiv e hI.mixed_finite
   change Module.Finite SectionField (PlaneSection
    ((K1_14_2_2_2_5.lineElim true).toRingHom.comp sectionBase) I) ∧
    Module.finrank SectionField (PlaneSection
     ((K1_14_2_2_2_5.lineElim true).toRingHom.comp sectionBase) I) =
     Module.finrank SectionField (OverMixed I) at h
   rwa[elim_eq_lineMap] at h
end
end K1_14_2_2_4_5_3
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_5_4
noncomputable section
open K1_14_2_2_4_5 MvPolynomial
private abbrev BoxPlane(F:Type)[Field F]:=MvPolynomial (Option (Fin 1)) F
private abbrev box(F:Type)[Field F]:=
 restrictBidegree (Fin 1) F
variable{F:Type} [Field F]
private theorem mem_box{p:BoxPlane F}{i j:ℕ}:
  p∈box F i j↔p.degreeOf none≤ i∧p.degreeOf (some 0)≤j:=by
 simp only[mem_restrictBidegree,degreeOf_le_iff,Finsupp.degree_eq_sum,Fin.sum_univ_one,
  Finsupp.some_apply]
 exact⟨fun h=>⟨fun m hm=>(h m hm).1,fun m hm=>(h m hm).2⟩,
  fun h m hm=>⟨h.1 m hm,h.2 m hm⟩⟩
private theorem finrank_box(i j:ℕ):
  Module.finrank F (box F i j)=(i+1)*(j+1):=by
 simp[box,finrank_restrictBidegree,Nat.card_eq_fintype_card]
private abbrev multiples(p:BoxPlane F)(i j:ℕ):Submodule F (BoxPlane F):=
 (box F i j).map (LinearMap.mulLeft F p)
private theorem finrank_multiples{p:BoxPlane F}(hp:p≠0)(i j:ℕ):
  Module.finrank F (multiples p i j)=(i+1)*(j+1):=by
 rw[multiples, ←LinearMap.range_domRestrict,
  LinearMap.finrank_range_of_inj,finrank_box]
 intro u v huv
 change p*(u:BoxPlane F)=p*(v:BoxPlane F) at huv
 exact Subtype.ext (mul_left_cancel₀ hp huv)
private theorem multiples_le_box{p:BoxPlane F}(i j:ℕ):
  multiples p i j≤box F (p.degreeOf none+i) (p.degreeOf (some 0)+j):=by
 rintro _ ⟨q,hq,rfl⟩
 exact mul_mem_restrictBidegree (mem_box.mpr ⟨le_rfl,le_rfl⟩) hq
private theorem overlap_le{f g:BoxPlane F}
  (hg:g≠0)(hrel:IsRelPrime f g)(i j:ℕ):
  multiples f (g.degreeOf none+i) (g.degreeOf (some 0)+j) ⊓
   multiples g (f.degreeOf none+i) (f.degreeOf (some 0)+j) ≤
   multiples (f*g) i j:=by
 let:UniqueFactorizationMonoid F:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:UniqueFactorizationMonoid (BoxPlane F):=
  MvPolynomial.uniqueFactorizationMonoid (Option (Fin 1))
 rintro p ⟨⟨u,hu,hpu⟩,⟨v,_,hpv⟩⟩
 change f*u=p at hpu
 change g*v=p at hpv
 have hd:g∣f*u:=⟨v,hpu.trans hpv.symm⟩
 have hd':=UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hg
  (fun h₁ h₂ hprime=>hprime.not_isUnit (hrel h₂ h₁)) hd
 obtain⟨w,rfl⟩:=hd'
 have hw:w∈box F i j:=by
  by_cases hz:w=0
  · simp[hz]
  rcases mem_box.mp hu with ⟨h₀,h₁⟩
  rw[degreeOf_mul_eq hg hz] at h₀
  rw[degreeOf_mul_eq hg hz] at h₁
  exact mem_box.mpr ⟨Nat.le_of_add_le_add_left h₀,Nat.le_of_add_le_add_left h₁⟩
 exact⟨w,hw,(mul_assoc f g w).trans hpu⟩
private theorem box_image_le{f g:BoxPlane F}(hf:f≠0)(hg:g≠0)
  (hrel:IsRelPrime f g)(i j:ℕ):
  Module.finrank F (quotientBidegreeLE (Ideal.span {f,g})
   (f.degreeOf none+g.degreeOf none+i) (f.degreeOf (some 0)+g.degreeOf (some 0)+j)) ≤
   f.degreeOf none*g.degreeOf (some 0)+g.degreeOf none*f.degreeOf (some 0):=by
 let a:=f.degreeOf none
 let b:=f.degreeOf (some 0)
 let c:=g.degreeOf none
 let e:=g.degreeOf (some 0)
 let W:=box F (a+c+i) (b+e+j)
 let U:=multiples f (c+i) (e+j)
 let V:=multiples g (a+i) (b+j)
 let I:Ideal (BoxPlane F):=Ideal.span {f,g}
 let T:=quotientBidegreeLE I (a+c+i) (b+e+j)
 let π:=(Ideal.Quotient.mkₐ F I).toLinearMap.domRestrict W
 have hUW:U≤W:=by
  simpa only[U,W,a,b,c,e,Nat.add_assoc] using
   (multiples_le_box (p:=f) (c+i) (e+j))
 have hVW:V≤W:=by
  simpa only[V,W,a,b,c,e,Nat.add_left_comm,Nat.add_assoc] using
   (multiples_le_box (p:=g) (a+i) (b+j))
 have hW:U⊔V≤W:=sup_le hUW hVW
 have hker:(U⊔V).comap W.subtype≤LinearMap.ker π:=by
  have hUI:U≤I.restrictScalars F:=by
   rintro _ ⟨p,_,rfl⟩
   exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hVI:V≤I.restrictScalars F:=by
   rintro _ ⟨p,_,rfl⟩
   exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  intro x hx
  have hx':(x:BoxPlane F)∈U⊔V:=hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((sup_le hUI hVI) hx')
 have hk:=Submodule.finrank_mono hker
 rw[(Submodule.comapSubtypeEquivOfLe hW).finrank_eq] at hk
 have hover:=Submodule.finrank_mono (overlap_le hg hrel i j)
 rw[finrank_multiples (mul_ne_zero hf hg)] at hover
 have hsum:=Submodule.finrank_sup_add_finrank_inf_eq U V
 rw[show U=multiples f (c+i) (e+j) from rfl,
  show V=multiples g (a+i) (b+j) from rfl,
  finrank_multiples hf,finrank_multiples hg] at hsum
 have hrank:=π.finrank_range_add_finrank_ker
 rw[show LinearMap.range π=T from LinearMap.range_domRestrict _ _] at hrank
 change _+_=Module.finrank F (box F (a+c+i) (b+e+j)) at hrank
 rw[finrank_box] at hrank
 have htotal:Module.finrank F T+Module.finrank F (U⊔V:Submodule F (BoxPlane F)) ≤
   (a+c+i+1)*(b+e+j+1):=
  (Nat.add_le_add_left hk (Module.finrank F T)).trans_eq hrank
 have hpair:(c+i+1)*(e+j+1)+(a+i+1)*(b+j+1) ≤
   Module.finrank F (U⊔V:Submodule F (BoxPlane F))+(i+1)*(j+1):=
  hsum.symm.trans_le (Nat.add_le_add_left hover _)
 have harith:
   (a+c+i+1)*(b+e+j+1)+(i+1)*(j+1) =
   (c+i+1)*(e+j+1)+(a+i+1)*(b+j+1)+(a*e+c*b):=by
  ring
 change Module.finrank F T≤a*e+c*b
 omega
private theorem plane_bound(f g:BoxPlane F)(hrel:IsRelPrime f g):
  Module.Finite F (BoxPlane F ⧸ Ideal.span {f,g}) ∧
  Module.finrank F (BoxPlane F ⧸ Ideal.span {f,g}) ≤
   f.degreeOf none*g.degreeOf (some 0)+g.degreeOf none*f.degreeOf (some 0):=by
 classical
 let I:Ideal (BoxPlane F):=Ideal.span {f,g}
 let Q:=BoxPlane F ⧸ I
 let k:=f.degreeOf none*g.degreeOf (some 0)+g.degreeOf none*f.degreeOf (some 0)
 change Module.Finite F Q∧Module.finrank F Q≤k
 have hfI:f∈I:=Ideal.subset_span (by simp)
 have hgI:g∈I:=Ideal.subset_span (by simp)
 by_cases ht:I= ⊤
 · let:Subsingleton Q:=Ideal.Quotient.subsingleton_iff.mpr ht
   exact⟨Module.Finite.of_injective (0:Q →ₗ[F] F) (fun x y _=>Subsingleton.elim x y),
    (Module.finrank_eq_zero_of_subsingleton F Q).le.trans (Nat.zero_le k)⟩
 have hf:f≠0:=by
  intro hz
  rw[hz] at hrel
  exact ht (Ideal.eq_top_of_isUnit_mem I hgI (isRelPrime_zero_left.mp hrel))
 have hg:g≠0:=by
  intro hz
  rw[hz] at hrel
  exact ht (Ideal.eq_top_of_isUnit_mem I hfI (isRelPrime_zero_right.mp hrel))
 have hdim (n:ℕ) (x:Fin n→Q) (hx:LinearIndependent F x):n≤k:=by
  choose p hp using fun t=>(Ideal.Quotient.mk_surjective (I:=I) (x t))
  let i:=Finset.univ.sup fun t:Fin n=>(p t).degreeOf none
  let j:=Finset.univ.sup fun t:Fin n=>(p t).degreeOf (some 0)
  let A:=f.degreeOf none+g.degreeOf none+i
  let B:=f.degreeOf (some 0)+g.degreeOf (some 0)+j
  let S:=quotientBidegreeLE I A B
  have hmem (t:Fin n):x t∈S:=by
   refine mem_quotientBidegreeLE.mpr ⟨p t,mem_box.mpr ⟨?_, ?_⟩,hp t⟩
   · have hi:(p t).degreeOf none≤ i:=
      Finset.le_sup (f:=fun u=>(p u).degreeOf none) (Finset.mem_univ t)
     exact hi.trans (Nat.le_add_left _ _)
   · have hj:(p t).degreeOf (some 0)≤j:=
      Finset.le_sup (f:=fun u=>(p u).degreeOf (some 0)) (Finset.mem_univ t)
     exact hj.trans (Nat.le_add_left _ _)
  let y (t:Fin n):S:=⟨x t,hmem t⟩
  have hy:LinearIndependent F y:=LinearIndependent.of_comp S.subtype hx
  have hy':n≤Module.finrank F S:=by simpa using hy.fintype_card_le_finrank
  exact hy'.trans (box_image_le hf hg hrel i j)
 have hfinite:Module.Finite F Q:=by
  apply Module.rank_lt_aleph0_iff.mp
  by_contra! h
  have hn:((k+1:ℕ):Cardinal)≤Module.rank F Q:=
   Cardinal.natCast_lt_aleph0.le.trans h
  obtain⟨x,hx⟩:=exists_linearIndependent_of_le_rank hn
  have hh:=hdim (k+1) x hx
  omega
 obtain⟨x,hx⟩:=exists_linearIndependent_of_le_finrank
  (le_rfl:Module.finrank F Q≤Module.finrank F Q)
 exact⟨hfinite,hdim _ x hx⟩
theorem proof:K1_14_2_2_4_5.c4:=by
 intro F _ f g a b c e hrel hf₀ hf₁ hg₀ hg₁
 let ρ:=MvPolynomial.renameEquiv F (finSuccEquiv 1)
 have hrel':IsRelPrime (ρ f) (ρ g):=by
  apply IsRelPrime.of_map ρ.symm
  simpa using hrel
 have degree₀ (p:Plane F):(ρ p).degreeOf none=p.degreeOf 0:=by
  simp only[ρ,renameEquiv_apply, ←show finSuccEquiv 1 0=none from rfl,
   degreeOf_rename_of_injective (finSuccEquiv 1).injective]
 have degree₁ (p:Plane F):(ρ p).degreeOf (some 0)=p.degreeOf 1:=by
  simp only[ρ,renameEquiv_apply, ←show finSuccEquiv 1 1=some 0 from rfl,
   degreeOf_rename_of_injective (finSuccEquiv 1).injective]
 let q:=Ideal.quotientEquivAlg (Ideal.span ({f,g}:Set (Plane F))) ρ (J:=
  Ideal.span {ρ f,ρ g}) (by simp[Ideal.map_span,Set.image_insert_eq,Set.image_singleton])
 obtain⟨hfinite,hbound⟩:=plane_bound (ρ f) (ρ g) hrel'
 let _:=hfinite
 refine⟨Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective, ?_⟩
 refine q.toLinearEquiv.finrank_eq.trans_le (hbound.trans ?_)
 simp only[degree₀,degree₁]
 exact Nat.add_le_add (Nat.mul_le_mul hf₀ hg₁) (Nat.mul_le_mul hg₀ hf₁)
end
end K1_14_2_2_4_5_4
end
section
namespace K1_14_2_2_4_5_5
noncomputable section
open K1_14_2_2_4_5 (Plane PlaneIntersection)
open MvPolynomial
variable{F:Type} [Field F]
private abbrev cap(F:Type)[Field F](B J:ℕ):Submodule F (Plane F):=
 restrictCappedDegree (Fin 2) F 1 B J
private theorem mem_cap{p:Plane F}{B J:ℕ}:
  p∈cap F B J↔p.totalDegree≤B∧p.degreeOf 1≤J:=by
 rw[mem_restrictCappedDegree,degreeOf_le_iff,totalDegree,Finset.sup_le_iff]
 exact⟨fun h=>⟨fun m hm=>(h m hm).1,fun m hm=>(h m hm).2⟩,
  fun h m hm=>⟨h.1 m hm,h.2 m hm⟩⟩
private abbrev multiples(f:Plane F)(B J:ℕ):Submodule F (Plane F):=
 (cap F B J).map (LinearMap.mulLeft F f)
private theorem mem_multiples{f p:Plane F}(hf:f≠0){B J:ℕ}:
  p∈multiples f B J↔
   p∈cap F (f.totalDegree+B) (f.degreeOf 1+J)∧f∣p:=by
 constructor
 · rintro ⟨q,hq,rfl⟩
   exact⟨mul_mem_restrictCappedDegree (mem_cap.mpr ⟨le_rfl,le_rfl⟩) hq,⟨q,rfl⟩⟩
 · rintro ⟨hp,q,rfl⟩
   refine⟨q, ?_,rfl⟩
   by_cases hq:q=0
   · rw[hq]
     exact Submodule.zero_mem _
   · rw[mem_cap,totalDegree_mul_of_isDomain hf hq,degreeOf_mul_eq hf hq] at hp
     exact mem_cap.mpr ⟨by omega,by omega⟩
private abbrev capCount(B J:ℕ):ℕ:=
 (cappedDegreeExponents (Fin 2) 1 B J).ncard
private theorem finrank_multiples{f:Plane F}(hf:f≠0)(B J:ℕ):
  Module.finrank F (multiples f B J)=capCount B J:=by
 rw[multiples, ←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj,
  finrank_restrictCappedDegree]
 intro p q h
 exact Subtype.ext (mul_left_cancel₀ hf h)
private theorem capCount_mixed(B J b j c e:ℕ)
  (hJB:J≤B)(hjb:j≤b)(hec:e≤c):
  capCount (B+b+c) (J+j+e)+capCount B J =
   capCount (B+c) (J+e)+capCount (B+b) (J+j) +
    cappedDegreeMixedVolume b j c e:=by
 have h00:=two_mul_ncard_cappedDegreeExponents_fin_two B J hJB
 have h10:=two_mul_ncard_cappedDegreeExponents_fin_two (B+b) (J+j) (by omega)
 have h01:=two_mul_ncard_cappedDegreeExponents_fin_two (B+c) (J+e) (by omega)
 have h11:=two_mul_ncard_cappedDegreeExponents_fin_two (B+b+c) (J+j+e) (by omega)
 have hcalc:
   (J+j+e+1)*(2*(B+b+c)+2-(J+j+e)) +
    (J+1)*(2*B+2-J) =
   (J+e+1)*(2*(B+c)+2-(J+e)) +
    (J+j+1)*(2*(B+b)+2-(J+j)) +
    2*cappedDegreeMixedVolume b j c e:=by
  unfold cappedDegreeMixedVolume
  zify [hec,show J+j+e≤2*(B+b+c)+2 by omega,
   show J≤2*B+2 by omega,show J+e≤2*(B+c)+2 by omega,
   show J+j≤2*(B+b)+2 by omega]
  ring
 change 2*capCount B J=_ at h00
 change 2*capCount (B+b) (J+j)=_ at h10
 change 2*capCount (B+c) (J+e)=_ at h01
 change 2*capCount (B+b+c) (J+j+e)=_ at h11
 rw[←h00, ←h10, ←h01, ←h11] at hcalc
 omega
private theorem filtered_bound{f g:Plane F}(hf:f≠0)(hg:g≠0)
  (hrel:IsRelPrime f g)(B J:ℕ)(hJB:J≤B):
  Module.finrank F
   ((cap F (B+f.totalDegree+g.totalDegree) (J+f.degreeOf 1+g.degreeOf 1)).map
    (Ideal.Quotient.mkₐ F (Ideal.span {f,g})).toLinearMap) ≤
   cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) g.totalDegree (g.degreeOf 1):=by
 let I:Ideal (Plane F):=Ideal.span {f,g}
 let V:=cap F (B+f.totalDegree+g.totalDegree) (J+f.degreeOf 1+g.degreeOf 1)
 let q:=(Ideal.Quotient.mkₐ F I).toLinearMap
 let π:=q.domRestrict V
 let K:=(LinearMap.ker π).map V.subtype
 let U:=multiples f (B+g.totalDegree) (J+g.degreeOf 1)
 let W:=multiples g (B+f.totalDegree) (J+f.degreeOf 1)
 let T:=multiples (f*g) B J
 have hU {p:Plane F}:p∈U↔p∈V∧f∣p:=by
  simpa[U,V,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
   (mem_multiples hf (p:=p) (B:=B+g.totalDegree) (J:=J+g.degreeOf 1))
 have hW {p:Plane F}:p∈W↔p∈V∧g∣p:=by
  simpa[W,V,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
   (mem_multiples hg (p:=p) (B:=B+f.totalDegree) (J:=J+f.degreeOf 1))
 have hT {p:Plane F}:p∈T↔p∈V∧f*g∣p:=by
  simpa[T,V,totalDegree_mul_of_isDomain hf hg,degreeOf_mul_eq hf hg,
   Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
   (mem_multiples (mul_ne_zero hf hg) (p:=p) (B:=B) (J:=J))
 have hUW:U⊓W=T:=by
  ext p
  simp only[Submodule.mem_inf,hU,hW,hT]
  exact⟨fun ⟨⟨hp,hf'⟩,⟨_,hg'⟩⟩=>⟨hp,hrel.mul_dvd hf' hg'⟩,
   fun ⟨hp,hd⟩=>⟨⟨hp,(dvd_mul_right f g).trans hd⟩,⟨hp,(dvd_mul_left g f).trans hd⟩⟩⟩
 have hinK {p:Plane F} (hp:p∈V) (hI:p∈I):p∈K:=by
  refine⟨⟨p,hp⟩, ?_,rfl⟩
  exact LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hI)
 have hfI:f∈I:=Ideal.subset_span (by simp)
 have hgI:g∈I:=Ideal.subset_span (by simp)
 have hle:U⊔W≤K:=by
  apply sup_le
  · intro p hp
    obtain⟨hp,d,rfl⟩:=hU.mp hp
    exact hinK hp (Ideal.mul_mem_right _ _ hfI)
  · intro p hp
    obtain⟨hp,d,rfl⟩:=hW.mp hp
    exact hinK hp (Ideal.mul_mem_right _ _ hgI)
 have hdim:=Submodule.finrank_mono hle
 have hsum:=Submodule.finrank_sup_add_finrank_inf_eq U W
 rw[hUW,finrank_multiples hf,finrank_multiples hg,finrank_multiples (mul_ne_zero hf hg)]
  at hsum
 have hnull:=π.finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,finrank_restrictCappedDegree] at hnull
 change Module.finrank F (V.map q)+Module.finrank F (LinearMap.ker π) =
  capCount (B+f.totalDegree+g.totalDegree) (J+f.degreeOf 1+g.degreeOf 1) at hnull
 rw[Submodule.finrank_map_subtype_eq] at hdim
 have hcount:=capCount_mixed B J f.totalDegree (f.degreeOf 1) g.totalDegree (g.degreeOf 1)
  hJB (degreeOf_le_totalDegree f 1) (degreeOf_le_totalDegree g 1)
 change Module.finrank F (V.map q)≤_
 omega
private theorem finite_of_exhaustion{M:Type} [AddCommGroup M][Module F M]
  (V:ℕ→ Submodule F M) [∀N,Module.Finite F (V N)](hmono:Monotone V)
  (hex:∀x:M, ∃N,x∈V N)(d:ℕ)
  (hb:∀N,Module.finrank F (V N)≤d):
  Module.Finite F M∧Module.finrank F M≤d:=by
 classical
 let P:ℕ→ Prop:=fun k=> ∃N,Module.finrank F (V N)=k
 obtain⟨N,hN⟩:=Nat.findGreatest_spec (P:=P) (hb 0) ⟨0,rfl⟩
 have htop:V N= ⊤ := by
  apply top_unique
  intro x _
  obtain⟨n,hn⟩:=hex x
  have hle:V N≤V (max N n):=hmono (le_max_left _ _)
  have hdim:Module.finrank F (V (max N n))≤Module.finrank F (V N):=by
   rw[hN]
   exact Nat.le_findGreatest (P:=P) (hb _) ⟨_,rfl⟩
  rw[Submodule.eq_of_le_of_finrank_le hle hdim]
  exact hmono (le_max_right _ _) hn
 let E:V N ≃ₗ[F] M:=(LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
 exact⟨Module.Finite.of_surjective E.toLinearMap E.surjective,E.finrank_eq.symm.trans_le (hb N)⟩
private theorem top_quotient(f g:Plane F)(htop:Ideal.span {f,g}= ⊤)(d:ℕ):
  Module.Finite F (PlaneIntersection f g)∧Module.finrank F (PlaneIntersection f g)≤d:=by
 let:Subsingleton (PlaneIntersection f g):=Ideal.Quotient.subsingleton_iff.mpr htop
 exact⟨inferInstance,(Module.finrank_eq_zero_of_subsingleton F _).trans_le (Nat.zero_le d)⟩
theorem proof:K1_14_2_2_4_5.c5:=by
 intro F _ f g b j c e hrel hjb hec hfb hfj hgc hge
 have hfI:f∈Ideal.span ({f,g}:Set (Plane F)):=Ideal.subset_span (by simp)
 have hgI:g∈Ideal.span ({f,g}:Set (Plane F)):=Ideal.subset_span (by simp)
 by_cases hf:f=0
 · have hu:IsUnit g:=hrel (hf ▸ dvd_zero g) dvd_rfl
   exact top_quotient f g (Ideal.eq_top_of_isUnit_mem _ hgI hu) _
 by_cases hg:g=0
 · have hu:IsUnit f:=hrel dvd_rfl (hg ▸ dvd_zero f)
   exact top_quotient f g (Ideal.eq_top_of_isUnit_mem _ hfI hu) _
 let I:Ideal (Plane F):=Ideal.span {f,g}
 let q:=(Ideal.Quotient.mkₐ F I).toLinearMap
 let V (N:ℕ):=
  (cap F (2*N+f.totalDegree+g.totalDegree) (N+f.degreeOf 1+g.degreeOf 1)).map q
 have hmono:Monotone V:=by
  intro N M hNM
  apply Submodule.map_mono
  intro p hp
  obtain⟨ht,hj⟩:=mem_cap.mp hp
  exact mem_cap.mpr ⟨by omega,by omega⟩
 have hex (x:PlaneIntersection f g):∃N,x∈V N:=by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  refine⟨p.totalDegree,p,mem_cap.mpr ⟨by omega, ?_⟩,rfl⟩
  have:=degreeOf_le_totalDegree p 1
  omega
 obtain⟨hfin,hle⟩:=finite_of_exhaustion V hmono hex _ fun N=>
  filtered_bound hf hg hrel (2*N) N (by omega)
 have hpad:=(cappedDegreeMixedVolume_mono_left (c:=e) (b:=c) hfb hfj)
 have hmix:=cappedDegreeMixedVolume_mono_right (degreeOf_le_totalDegree f 1)
  (degreeOf_le_totalDegree g 1) hec hgc hge
 have hcap:cappedDegreeMixedVolume b j c e=b*e+c*j-j*e:=by
  have hsub:j*e≤b*e+c*j:=
   (Nat.mul_le_mul_right _ hjb).trans (Nat.le_add_right _ _)
  unfold cappedDegreeMixedVolume
  zify [hec,hsub]
  ring
 exact⟨hfin,hle.trans ((hmix.trans hpad).trans_eq hcap)⟩
end
end K1_14_2_2_4_5_5
end
section
namespace K1_14_2_2_4_5_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_5
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev SplitPoly:=MvPolynomial (Fin 2) Seeds
private abbrev seedVariables:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 (finSumFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private def seedChart:Ambient ≃+* SplitPoly:=
 ((MvPolynomial.renameEquiv FX seedVariables).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem seed_map_eq:mapGenericSeed =
  (algebraMap SplitPoly FibreRing).comp seedChart.toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[mapGenericSeed,seedChart]
   rfl
 · intro i
   rw[RingHom.comp_apply,mapGenericSeed,MvPolynomial.eval₂Hom_X']
   change _=algebraMap SplitPoly FibreRing
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
     (MvPolynomial.renameEquiv FX seedVariables (MvPolynomial.X i)))
   rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,MvPolynomial.algebraMap_def]
   trans Sum.elim MvPolynomial.X (fun j=>MvPolynomial.C (generic j)) (seedVariables i)
   · fin_cases i<;>rfl
   · cases seedVariables i<;>simp[generic]
private abbrev denominators:Submonoid SplitPoly:=
 (nonZeroDivisors Seeds).map MvPolynomial.C
private theorem chart_localization(e:Ambient ≃+* SplitPoly):
  letI:=((algebraMap SplitPoly FibreRing).comp e.toRingHom).toAlgebra
  IsLocalization (denominators.map e.symm) FibreRing:=
 IsLocalization.isLocalization_of_base_ringEquiv denominators FibreRing e.symm
private theorem relPrime_localization{R S:Type*} [CommRing R][CommRing S][Algebra R S]
  [DecompositionMonoid R](M:Submonoid R)[IsLocalization M S]{a b:R}
  (hab:IsRelPrime a b):IsRelPrime (algebraMap R S a) (algebraMap R S b):=by
 intro d ha hb
 obtain⟨c,u,rfl⟩:=IsLocalization.exists_mk'_eq M d
 have hcu:=IsLocalization.mk'_spec S c u
 have clear_denominator (x:R) (hx:IsLocalization.mk' S c u∣algebraMap R S x):
   ∃t:M,c∣(t:R)*x:=by
  have hmem:algebraMap R S x∈(Ideal.span {c}).map (algebraMap R S):=by
   rw[Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton, ←hcu,
    (IsLocalization.map_units S u).mul_right_dvd]
   exact hx
  obtain⟨t,ht,htx⟩:=
   (IsLocalization.algebraMap_mem_map_algebraMap_iff M S _ _).mp hmem
  exact⟨⟨t,ht⟩,Ideal.mem_span_singleton.mp htx⟩
 obtain⟨m,hm⟩:=clear_denominator a ha
 obtain⟨n,hn⟩:=clear_denominator b hb
 obtain⟨x,y,hx,hy,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul hm
 have hyn:y∣(n:R):=
  (hab.of_dvd_left hy).dvd_of_dvd_mul_right ((dvd_mul_left y x).trans hn)
 have hu:IsUnit (algebraMap R S (x*y)):=by
  rw[map_mul]
  exact(isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.map_units S m)).mul
   (isUnit_of_dvd_unit (map_dvd _ hyn) (IsLocalization.map_units S n))
 apply isUnit_of_dvd_unit _ hu
 rw[←hcu]
 exact dvd_mul_right _ _
private theorem chart_of_localization(φ:Ambient →+* FibreRing)(k:Fin 4)
  (e:Ambient ≃+* SplitPoly)
  (hφ:φ=(algebraMap SplitPoly FibreRing).comp e.toRingHom)
  (hfinite:∀I:Ideal Ambient,Active I →
   Module.Finite SeedField (PlaneSection φ I) ∧
    Module.finrank SeedField (PlaneSection φ I)=sectionDegree I k):
  SectionChart SeedField φ k:=by
 subst φ
 let:Algebra Ambient FibreRing:=
  ((algebraMap SplitPoly FibreRing).comp e.toRingHom).toAlgebra
 let M:Submonoid Ambient:=denominators.map e.symm
 let:IsLocalization M FibreRing:=chart_localization e
 refine⟨IsLocalization.flat FibreRing M,hfinite, ?_, ?_⟩
 · intro I hI hproper
   change I.map (algebraMap Ambient FibreRing)≠ ⊤ at hproper
   change (I.map (algebraMap Ambient FibreRing)).IsPrime ∧
    (I.map (algebraMap Ambient FibreRing)).comap (algebraMap Ambient FibreRing)=I
   have hd:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint M FibreRing I).mp hproper
   exact⟨IsLocalization.isPrime_of_isPrime_disjoint M FibreRing I hI hd,
    IsLocalization.under_map_of_isPrime_disjoint M FibreRing hI hd⟩
 · intro a b hab
   exact relPrime_localization M hab
theorem proof:K1_14_2_2_4_5.c2:=by
 constructor
 · refine chart_of_localization mapGenericSeed 0 seedChart seed_map_eq ?_
   intro I hI
   exact⟨hI.seed_finite,rfl⟩
 · refine chart_of_localization mapGenericJets 3 seedPresentation ?_ ?_
   · exact mapGenericJets_eq
   · intro I hI
     exact⟨hI.jet_finite,rfl⟩
end
end K1_14_2_2_4_5_2
end
section
namespace K1_14_2_2_2_4_3
theorem proof:K1_14_2_2_2_4.c3:=by
 intro F _ P Q u j v k hproper hP₀ hP₁ hQ₀ hQ₁
 let:UniqueFactorizationMonoid F:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:UniqueFactorizationMonoid (K1_14_2_2_2_4.Plane F):=
  MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 have hrel:IsRelPrime P Q:=
  WfDvdMonoid.isRelPrime_of_no_irreducible_factors
   (fun h=>hproper.left_ne h.1) hproper.no_common
 exact K1_14_2_2_4_5_4.proof F P Q u j v k hrel hP₀ hP₁ hQ₀ hQ₁
end K1_14_2_2_2_4_3
end
section
namespace K1_14_2_2_2_4_2
theorem proof:K1_14_2_2_2_4.c2:=by
 intro F _ P Q b j c k hj hk hProper hPb hPj hQc hQk
 have hRel:IsRelPrime P Q:=
  WfDvdMonoid.isRelPrime_of_no_irreducible_factors
   (fun h=>hProper.left_ne h.1) hProper.no_common
 exact K1_14_2_2_4_5_5.proof F P Q b j c k hRel hj hk hPb hPj hQc hQk
end K1_14_2_2_2_4_2
end
section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_3
open scoped Polynomial
private theorem degree_tower{F A B:Type} [Field F][CommRing A][CommRing B]
  [Algebra F A][Algebra F B][IsDomain A][Nontrivial B]
  [Module.Finite F A][Module.Finite F B](f:A →ₐ[F] B):
  ∃g:ℕ,0<g∧Module.finrank F B=Module.finrank F A*g:=by
 let:Field A:=fieldOfFiniteDimensional F A
 let:Algebra A B:=f.toRingHom.toAlgebra
 let:IsScalarTower F A B:=IsScalarTower.of_algebraMap_eq fun r=>(f.commutes r).symm
 let:Module.Finite A B:=Module.Finite.of_restrictScalars_finite F A B
 exact⟨Module.finrank A B,Module.finrank_pos,(Module.finrank_mul_finrank F A B).symm⟩
theorem assemble
  (seedTower:∀I:Ideal Ambient,I.IsPrime→Nontrivial (JetSeedSection I) →
   IsDomain (JetSeedSection I) ∧
   ∃(f:PlaneSeedSection (seedImage I) →ₐ[SeedField] RootSeedSection (rootImage I))
    (j:RootSeedSection (rootImage I) →ₐ[SeedField] JetSeedSection I),
    Function.Injective f∧Function.Injective j)
  (planeDegree:∀Q:Seeds,Q≠0 →
   Module.finrank SeedField (PlaneSeedSection (Ideal.span {Q}))=Q.totalDegree)
  (yInclusion:∀I:Ideal Ambient,
   ∃j:RootYSection (rootImage I) →ₐ[SeedField] JetYSection I,Function.Injective j):
  K1_14_2_3.c2:=by
 intro I C hI hY hC hImg
 obtain⟨hPrime,_,hFinite,hPositive⟩:=hI
 let:=hPrime
 let:=hFinite
 let:=hY
 have:Nontrivial (JetSeedSection I):=(Module.finrank_pos_iff_of_free _ _).mp hPositive
 obtain⟨hDomain,f,j,hf,hj⟩:=seedTower I hPrime inferInstance
 have:=hDomain
 have:IsDomain (RootSeedSection (rootImage I)):=hj.isDomain j
 have:IsDomain (PlaneSeedSection (seedImage I)):=hf.isDomain f
 have:Module.Finite SeedField (RootSeedSection (rootImage I)):=
  Module.Finite.of_injective j.toLinearMap hj
 have:Module.Finite SeedField (PlaneSeedSection (seedImage I)):=
  Module.Finite.of_injective f.toLinearMap hf
 have hQ:MvPolynomial.map constantCoefficients C≠0:=by
  have hinj:Function.Injective constantCoefficients:=
   (IsFractionRing.injective (Polynomial L) FX).comp Polynomial.C_injective
  exact fun h=>hC.ne_zero ((MvPolynomial.map_injective constantCoefficients hinj) (h.trans (map_zero _).symm))
 have hD:Module.finrank SeedField (PlaneSeedSection (seedImage I))=C.totalDegree:=by
  rw[hImg,planeDegree _ hQ,constant_map_degree]
 obtain⟨g,hg,hmul⟩:=degree_tower f
 rw[hD] at hmul
 obtain⟨y,hy⟩:=yInclusion I
 have hrY:Module.Finite SeedField (RootYSection (rootImage I)):=
  Module.Finite.of_injective y.toLinearMap hy
 refine⟨g,hg,⟨Ideal.IsPrime.comap rootIncl,C,hC,hImg,inferInstance,hmul,hrY, ?_⟩, ?_⟩
 · exact LinearMap.finrank_le_finrank_of_injective (f:=y.toLinearMap) hy
 · rw[←hmul]
   exact LinearMap.finrank_le_finrank_of_injective (f:=j.toLinearMap) hj
end
end K1_14_2_3_2
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open scoped BigOperators
private def bivariate{R:Type*} [CommSemiring R]:
  Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R:=
 (MvPolynomial.finSuccEquiv R 1).symm.toRingHom.comp
  (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)
private theorem coeff_bivariate{R:Type*} [CommSemiring R]
  (P:Polynomial (Polynomial R))(d:Fin 2 →₀ ℕ):
  (bivariate P).coeff d=(P.coeff (d 0)).coeff (d 1):=by
 let Q:=(P.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)
 change ((MvPolynomial.finSuccEquiv R 1).symm Q).coeff d=_
 rw[←Finsupp.cons_tail d, ←MvPolynomial.finSuccEquiv_coeff_coeff,
  AlgEquiv.apply_symm_apply]
 simp only[Q,Polynomial.coeff_map]
 change ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm (P.coeff (d 0))).coeff d.tail=_
 rw[MvPolynomial.coeff_uniqueAlgEquiv_symm]
 rfl
private theorem bivariate_injective{R:Type*} [CommSemiring R]:
  Function.Injective (bivariate (R:=R)):=by
 exact(MvPolynomial.finSuccEquiv R 1).symm.injective.comp
  (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.injective)
private theorem sum_exponents(d:Fin 2 →₀ ℕ):(d.sum fun _ e=>e)=d 1+d 0:=by
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two,Nat.add_comm]
private theorem bivariate_totalDegree_le_iff{R:Type*} [CommSemiring R]
  (P:Polynomial (Polynomial R))(B:ℕ):
  (bivariate P).totalDegree≤B↔
   ∀j i,(P.coeff j).coeff i≠0→i+j≤B:=by
 constructor
 · intro h j i hji
   let d:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![j,i]
   have hd:d∈(bivariate P).support:=by
    rw[MvPolynomial.mem_support_iff,coeff_bivariate]
    exact hji
   have hsum:=(MvPolynomial.le_totalDegree hd).trans h
   rw[sum_exponents] at hsum
   exact hsum
 · intro h
   unfold MvPolynomial.totalDegree
   apply Finset.sup_le
   intro d hd
   rw[sum_exponents]
   rw[MvPolynomial.mem_support_iff,coeff_bivariate] at hd
   exact h _ _ hd
private theorem coeff_fixedIncl(G:ODE)(j i:ℕ):
  ((fixedIncl G).coeff j).coeff i=MvPolynomial.C ((G.coeff j).coeff i):=by
 simp only[fixedIncl,K1_14_3.fixedEmbedding,Polynomial.coe_mapRingHom,coeff_map]
private theorem fixedIncl_natDegree(G:ODE):(fixedIncl G).natDegree=G.natDegree:=by
 exact Polynomial.natDegree_map_eq_of_injective
  (Polynomial.map_injective _ (MvPolynomial.C_injective (Fin 2) FX)) G
private theorem fixedCaps{P:Jet}{G:ODE}{s:Shape}
  (hP:P≠0)(hCaps:RowCaps P s)(hd:fixedIncl G∣P):
  ODECaps G s.B s.J:=by
 have hG:G≠0:=by
  intro h
  exact hP (zero_dvd_iff.mp (by simpa only[h,map_zero] using hd))
 have hJ:P.natDegree≤ s.J:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw[coeff_zero]
  by_contra hi
  exact(Nat.not_le_of_lt hj) (hCaps j i hi).2.1
 have hB:(bivariate P).totalDegree≤ s.B:=
  (bivariate_totalDegree_le_iff P s.B).mpr (fun j i h=>(hCaps j i h).1)
 have hfixedB:(bivariate (fixedIncl G)).totalDegree≤ s.B:=by
  apply(MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd bivariate hd) _).trans hB
  exact fun h=>hP (bivariate_injective (h.trans (map_zero bivariate).symm))
 refine⟨hG, ?_, ?_⟩
 · rw[←fixedIncl_natDegree G]
   exact(natDegree_le_of_dvd hd hP).trans hJ
 · intro j i hji
   apply(bivariate_totalDegree_le_iff (fixedIncl G) s.B).mp hfixedB j i
   rw[coeff_fixedIncl]
   exact fun h=>hji ((MvPolynomial.C_injective (Fin 2) FX) (h.trans (map_zero _).symm))
private theorem extract(P:Jet):P≠0 →
  ∃(G:ODE) (R:Jet),P=fixedIncl G*R ∧
   ∀D:ODE,Irreducible (fixedIncl D)→ ¬ fixedIncl D∣R:=by
 classical
 refine(wellFounded_dvdNotUnit (α:=Jet)).induction
  (C:=fun P=>P≠0→ ∃(G:ODE)(R:Jet),P=fixedIncl G*R ∧
   ∀D:ODE,Irreducible (fixedIncl D)→ ¬ fixedIncl D∣R) P ?_
 intro P ih hP
 by_cases h:∃D:ODE,Irreducible (fixedIncl D)∧fixedIncl D∣P
 · obtain⟨D,hD,Q,hQ⟩:=h
   have hQ0:Q≠0:=by
    intro hz
    exact hP (by simpa[hz] using hQ)
   have hlt:DvdNotUnit Q P:=⟨hQ0,fixedIncl D,hD.not_isUnit,hQ.trans (mul_comm _ _)⟩
   obtain⟨G,R,hR,hstrip⟩:=ih Q hlt hQ0
   refine⟨D*G,R, ?_,hstrip⟩
   rw[map_mul,mul_assoc, ←hR, ←hQ]
 · refine⟨1,P,by rw[map_one,one_mul], ?_⟩
   exact fun D hD hdiv=>h ⟨D,hD,hdiv⟩
theorem proof:K1_14_2_2.c1:=by
 intro P s hP hCaps
 obtain⟨G,R,hfac,hstrip⟩:=extract P hP
 exact⟨⟨G,fixedCaps hP hCaps ⟨R,hfac⟩,R,hfac,hstrip⟩⟩
end
end K1_14_2_2_1
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_Fast072
set_option autoImplicit true
section
namespace K1_14_2_2_7_3_3_1_2
theorem proof:K1_14_2_2_7_3_3_1.c2:=
 K1_14_3R_3_1_3_2.proof
end K1_14_2_2_7_3_3_1_2
end
section
namespace K1_14_4
noncomputable section
open K1_14 Finset
open scoped BigOperators
theorem shapeSum_swap(s:Shape)(g:ℕ→ℕ→ℕ):
  (∑j∈range (s.J+1), ∑q∈Ico j (s.B+1),g q j)=shapeSum s g:=by
 have h (j:ℕ):(range (s.B+1)).filter (j≤ ·)=Ico j (s.B+1):=by
  ext q
  simp[and_comm]
 simp_rw [←h,sum_filter,shapeSum]
 rw[sum_comm]
 apply sum_congr rfl
 intro q _
 rw[←sum_filter]
 congr 1
 ext j
 simp
 omega
theorem slots_antitone(U:ℕ):Antitone (slots U):=by
 intro a b hab
 by_cases hb:b≤U
 · have ha:=hab.trans hb
   rw[slots,ite_eq_left hb,slots,ite_eq_left ha]
   unfold triangle
   have h:=Nat.sub_le_sub_left hab U
   exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
 · simp[slots,hb]
theorem sum_slot_drops(A:ℕ→ℕ)(hm:Antitone A)(n L:ℕ):
  (∑r∈range n,if r<L then A r-A (r+1) else 0)+A (min n L)=A 0:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ]
  by_cases h:n<L
  · rw[min_eq_left h.le] at ih
    rw[ite_eq_left h,min_eq_left (by omega:n+1≤L)]
    rw[add_assoc,Nat.sub_add_cancel (hm (show n≤n+1 by omega))]
    exact ih
  · rw[min_eq_right (by omega:L≤n)] at ih
    rwa[ite_eq_right h,add_zero,min_eq_right (by omega:L≤n+1)]
theorem sum_interval(top j t d c:ℕ)(hj:j≤t):
  (∑W∈range top,if t≤W+j∧W+d<top then c else 0) =
   c*(top+j-t-d):=by
 have hI:(range top).filter (fun W=>t≤W+j∧W+d<top) =
   Ico (t-j) (top-d):=by
  ext W
  simp only[mem_filter,mem_range,mem_Ico]
  omega
 rw[←sum_filter,hI]
 have hwidth:top-d-(t-j)=top+j-t-d:=by omega
 simp[hwidth,Nat.mul_comm]
theorem power_threshold(top step W j r:ℕ)(hW:W<top)(hs:0<step):
  r<1+(top-1-W)/step-j↔W+step*(j+r)<top:=by
 have h:r<1+(top-1-W)/step-j↔j+r≤(top-1-W)/step:=by omega
 rw[h,Nat.le_div_iff_mul_le hs,Nat.mul_comm (j+r)]
 omega
end
end K1_14_4
end
end Merged_Fast072
section Merged_Fast074
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
section
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
def c1:Prop:=
 ∀(I:Ideal Ambient) (hI:Active I) (f:Equation),
  dual I→Irreducible f→0<f.natDegree→f.natDegree<p →
  I.comap ordinaryIncl=Ideal.span {f} →
  letI:I.IsPrime:=hI.prime
  let a:=parentLocalMap I
  Prime (a (ordinaryIncl f))∧ ∃t,I.map a=Ideal.span {a (ordinaryIncl f),t}
def c2:Prop:=
 ∀(I:Ideal Ambient) (hI:Active I) (f:Equation),
  ¬ dual I→Irreducible f→0<f.natDegree→seedDegree f<p →
  I.comap ordinaryIncl=Ideal.span {f} →
  letI:I.IsPrime:=hI.prime
  let a:=parentLocalMap I
  let q:=jetQuotientMap I
  let f':=q (a (ordinaryIncl f))
  Function.Injective (fun x:JetQuotient I=>f'*x) ∧
   (I.map a).map q=Ideal.span {f'}
theorem of_children(h1:c1)(h2:c2):K1_14_2_2_4.c3:=by
 intro H P I m r hH hs hy hI hr hrm hhigh ho
 by_cases hmem:ordinaryIncl H∈I
 · obtain⟨f,g,e,hfac,he,hf,hpos,hdeg,hseed,hcontract,hg⟩:=
    ordinary_factorization hI hH hhigh hmem
   have hpow:orderOn I (C (f^e)*P) m:=by
    have hrow:C H*P=C g*(C (f^e)*P):=by
     rw[hfac,map_mul,mul_comm (C (f^e)) (C g),mul_assoc]
    apply cancel_unit hI.prime hg
    rwa[←hrow]
   refine cancel_power (f:=f) ?_ he hrm hpow
   have:I.IsPrime:=hI.prime
   intro Q n hQ
   by_cases hd:dual I
   · obtain⟨hprime,t,ht⟩:=h1 I hI f hd hf hpos (hdeg.trans_lt hy) hcontract
     apply(order_dual_iff I hd Q n).mpr
     apply cancel_pair hprime ht
     simpa only[map_mul,ordinaryIncl_apply] using
      (order_dual_iff I hd (C f*Q) (n+1)).mp hQ
   · obtain⟨hinj,hgen⟩:=h2 I hI f hd hf hpos (hseed.trans_lt hs) hcontract
     apply(order_rankOne_iff I hd Q n).mpr
     apply cancel_principal hgen hinj
     simpa only[map_mul,ordinaryIncl_apply] using
      (order_rankOne_iff I hd (C f*Q) (n+1)).mp hQ
 · exact lower_order (by omega) (cancel_unit hI.prime hmem ho)
end
end K1_14_2_2_4_3
end
section
namespace K1_14_2_2_4_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev Reduction(I:Ideal Ambient):=MvPolynomial (Fin 2) (JetImageRing I)
abbrev GenericFibre(I:Ideal Ambient):=MvPolynomial (Fin 2) (JetImageField I)
def reduceJets(I:Ideal Ambient):Ambient →+* Reduction I:=
 specializeJets (Ideal.Quotient.mk (I.comap jetInclude))
abbrev fibreDenominators(I:Ideal Ambient):Submonoid (Reduction I):=
 (JetImageRing I)⁰.map (MvPolynomial.C (σ:=Fin 2))
private theorem presentation_jetInclude:seedPresentation.toRingHom.comp jetInclude=MvPolynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · simp[jetInclude]
 · intro i
   change seedPresentation (MvPolynomial.rename (Fin.natAdd 2) (MvPolynomial.X i))=_
   rw[MvPolynomial.rename_X]
   exact seedPresentation_jet i
theorem specialize_jetInclude{A:Type*} [CommRing A](q:Seeds →+* A)(s:Seeds):
  specializeJets q (jetInclude s)=MvPolynomial.C (q s):=by
 change MvPolynomial.map q (seedPresentation (jetInclude s))=_
 rw[show seedPresentation (jetInclude s)=MvPolynomial.C s from
   RingHom.congr_fun presentation_jetInclude s,
  MvPolynomial.map_C]
theorem reduce_surjective(I:Ideal Ambient):Function.Surjective (reduceJets I):=
 (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp seedPresentation.surjective
theorem reduce_kernel(I:Ideal Ambient):RingHom.ker (reduceJets I)=jetImageIdeal I:=by
 rw[reduceJets,specializeJets, ←RingHom.comap_ker,MvPolynomial.ker_map,
  ←presentation_jetInclude, ←Ideal.map_map,
  Ideal.comap_map_of_bijective seedPresentation.toRingHom seedPresentation.bijective,Ideal.mk_ker]
 exact(imageIdeal_eq I).symm
theorem fibre_comp(I:Ideal Ambient):
  imageFibreMap I=(algebraMap (Reduction I) (GenericFibre I)).comp (reduceJets I):=by
 apply RingHom.ext
 intro z
 change MvPolynomial.map ((algebraMap (JetImageRing I) (JetImageField I)).comp
  (Ideal.Quotient.mk (I.comap jetInclude))) (seedPresentation z)=_
 rw[←MvPolynomial.map_map]
 rfl
theorem image_le(I:Ideal Ambient):jetImageIdeal I≤I:=
 Ideal.map_le_iff_le_comap.mpr le_rfl
private theorem disjoint_denominators(I:Ideal Ambient)[I.IsPrime]:
  Disjoint (fibreDenominators I:Set (Reduction I)) (I.map (reduceJets I):Set (Reduction I)):=by
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 rw[Set.disjoint_left]
 rintro _ ⟨d,hd,rfl⟩ hm
 obtain⟨s,rfl⟩:=Ideal.Quotient.mk_surjective (I:=I.comap jetInclude) d
 have hs:reduceJets I (jetInclude s)=MvPolynomial.C (Ideal.Quotient.mk (I.comap jetInclude) s):=
  specialize_jetInclude _ s
 rw[←hs] at hm
 change jetInclude s∈(I.map (reduceJets I)).comap (reduceJets I) at hm
 rw[Ideal.comap_map_of_surjective _ (reduce_surjective I), ←RingHom.ker_eq_comap_bot,reduce_kernel,
  sup_eq_left.mpr (image_le I)] at hm
 exact(nonZeroDivisors.ne_zero hd) (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem fibre_prime(I:Ideal Ambient)[I.IsPrime]:(I.map (imageFibreMap I)).IsPrime:=by
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 have hp:(I.map (reduceJets I)).IsPrime:=
  Ideal.map_isPrime_of_surjective (reduce_surjective I) (reduce_kernel I ▸ image_le I)
 rw[fibre_comp, ←Ideal.map_map]
 exact IsLocalization.isPrime_of_isPrime_disjoint (fibreDenominators I) (GenericFibre I)
  _ hp (disjoint_denominators I)
theorem fibre_comap(I:Ideal Ambient)[I.IsPrime]:
  (I.map (imageFibreMap I)).comap (imageFibreMap I)=I:=by
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 have hp:(I.map (reduceJets I)).IsPrime:=
  Ideal.map_isPrime_of_surjective (reduce_surjective I) (reduce_kernel I ▸ image_le I)
 have hu:=IsLocalization.under_map_of_isPrime_disjoint (fibreDenominators I)
  (GenericFibre I) hp (disjoint_denominators I)
 rw[Ideal.under_def] at hu
 rw[fibre_comp, ←Ideal.map_map, ←Ideal.comap_comap,hu,
  Ideal.comap_map_of_surjective _ (reduce_surjective I), ←RingHom.ker_eq_comap_bot,reduce_kernel,
  sup_eq_left.mpr (image_le I)]
private theorem image_ne_bot(I:Ideal Ambient)(hI:Active I)(hd:¬ dual I):
  jetImageIdeal I≠ ⊥ := by
 have:I.IsPrime:=hI.prime
 intro hJ
 let S:=Seeds⁰.map (MvPolynomial.C (σ:=Fin 2))
 let e:=seedPresentation.toRingHom
 have hdisj:Disjoint (S:Set (MvPolynomial (Fin 2) Seeds)) (I.map e:Set _):=by
  rw[Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ h
  rw[←show e (jetInclude s)=MvPolynomial.C s from RingHom.congr_fun presentation_jetInclude s] at h
  change jetInclude s∈(I.map e).comap e at h
  rw[Ideal.comap_map_of_bijective e seedPresentation.bijective] at h
  have hj:jetInclude s∈jetImageIdeal I:=by
   rw[jetImageIdeal,imageIdeal_eq]
   exact Ideal.mem_map_of_mem jetInclude h
  have hz:jetInclude s=0:=Ideal.mem_bot.mp (hJ ▸ hj)
  have hinj:Function.Injective jetInclude:=MvPolynomial.rename_injective _ (Fin.natAdd_injective 2 2)
  exact nonZeroDivisors.ne_zero hs (hinj (hz.trans (map_zero jetInclude).symm))
 have he:mapGenericJets=(algebraMap (MvPolynomial (Fin 2) Seeds) FibreRing).comp e:=by
  rw[mapGenericJets_eq]
  rfl
 have hp:(I.map e).IsPrime:=by
  exact Ideal.map_isPrime_of_surjective (f:=e) seedPresentation.surjective (by
   rw[(RingHom.injective_iff_ker_eq_bot e).mp seedPresentation.injective]
   exact bot_le)
 have hprime:(I.map mapGenericJets).IsPrime:=by
  rw[he, ←Ideal.map_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint S FibreRing _ hp hdisj
 have:Nontrivial (OverJets I):=Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
 have:=hI.jet_finite
 exact hd Module.finrank_pos
private theorem fibre_height_le_one(I:Ideal Ambient)(hI:Active I)(hd:¬ dual I):
  (I.map (imageFibreMap I)).height≤1:=by
 have:I.IsPrime:=hI.prime
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 let F:=imageFibreMap I
 let J:=I.map F
 have hprime:J.IsPrime:=fibre_prime I
 let E:Ideal (GenericFibre I) ↪o Ideal Ambient:=
  (IsLocalization.orderEmbedding (fibreDenominators I) (GenericFibre I)).comp
   (Ideal.orderEmbeddingOfSurjective (reduceJets I) (reduce_surjective I))
 have hE (P:Ideal (GenericFibre I)):E P=P.comap F:=by
  change (P.comap (algebraMap (Reduction I) (GenericFibre I))).comap (reduceJets I) =
   P.comap (imageFibreMap I)
  rw[Ideal.comap_comap,fibre_comp]
 rw[show(I.map (imageFibreMap I)).height= Order.height (⟨J,hprime⟩:PrimeSpectrum _) from
  PrimeSpectrum.height_eq_orderHeight ⟨J,hprime⟩]
 by_contra! hh
 obtain⟨P,Q,hQP,hPJ⟩:=Order.one_lt_height_iff.mp hh
 have:(E Q.asIdeal).IsPrime:=(hE Q.asIdeal).symm ▸ Ideal.comap_isPrime F Q.asIdeal
 have:(E P.asIdeal).IsPrime:=(hE P.asIdeal).symm ▸ Ideal.comap_isPrime F P.asIdeal
 have hQP':E Q.asIdeal<E P.asIdeal:=E.strictMono (show Q.asIdeal<P.asIdeal from hQP)
 have hPI:E P.asIdeal<I:=by
  have h:=E.strictMono (show P.asIdeal<J from hPJ)
  rwa[hE J,fibre_comap I] at h
 have hQ:(⊥ : Ideal Ambient)<E Q.asIdeal:=by
  refine(bot_lt_iff_ne_bot.mpr (image_ne_bot I hI hd)).trans_le ?_
  rw[hE,show F=imageFibreMap I from rfl,fibre_comp, ←Ideal.comap_comap,
   ←reduce_kernel,RingHom.ker_eq_comap_bot]
  exact Ideal.comap_mono bot_le
 have hdim:ringKrullDim Ambient=4:=by simp[Ambient,ringKrullDim_eq_zero_of_field]
 have hbad:(5:WithBot ℕ∞)≤4:=calc
  5=((ringKrullDim (CoordinateRing I)+1)+1)+1:=by rw[hI.dimension];decide
  _≤(ringKrullDim (Ambient ⧸ E P.asIdeal)+1)+1:=
   add_le_add (add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hPI) le_rfl) le_rfl
  _≤ringKrullDim (Ambient ⧸ E Q.asIdeal)+1:=
   add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hQP') le_rfl
  _≤ringKrullDim (Ambient ⧸ (⊥ : Ideal Ambient)):=
   Ideal.ringKrullDim_quotient_succ_le_of_lt hQ
  _=4:=(RingEquiv.quotientBot Ambient).ringKrullDim.trans hdim
 exact(by decide:¬ (5:WithBot ℕ∞)≤4) hbad
theorem fibre_principal(I:Ideal Ambient)(hI:Active I)(hd:¬ dual I)
  (hne:I.map (imageFibreMap I)≠ ⊥):
  ∃g:GenericFibre I,I.map (imageFibreMap I)=Ideal.span {g}:=by
 have:I.IsPrime:=hI.prime
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 have:UniqueFactorizationMonoid (JetImageField I):=PrincipalIdealRing.to_uniqueFactorizationMonoid
 have:UniqueFactorizationMonoid (GenericFibre I):=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 have:=fibre_prime I
 have hlt:(⊥ : Ideal (GenericFibre I))<I.map (imageFibreMap I):=bot_lt_iff_ne_bot.mpr hne
 have hlo:1≤(I.map (imageFibreMap I)).height:=by
  simpa only[Ideal.height_bot,zero_add] using Ideal.height_add_one_le_of_lt_of_isPrime hlt
 exact(UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  (le_antisymm (fibre_height_le_one I hI hd) hlo)).principal
end
end K1_14_2_2_4_3_2
end
section
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2_4_3 Polynomial
private def lastEquiv(n:ℕ):
  Polynomial (MvPolynomial (Fin n) FX) ≃+* MvPolynomial (Fin (n+1)) FX:=
 (MvPolynomial.optionEquivLeft FX (Fin n)).symm.toRingEquiv.trans
  (MvPolynomial.renameEquiv FX (finSuccEquivLast (n:=n)).symm).toRingEquiv
private theorem lastEquiv_X(n:ℕ):
  lastEquiv n Polynomial.X=MvPolynomial.X (Fin.last n):=by
 change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm Polynomial.X)=_
 simp
private theorem lastEquiv_C(n:ℕ)(x:MvPolynomial (Fin n) FX):
  lastEquiv n (C x)=MvPolynomial.rename Fin.castSucc x:=by
 have h:(MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x) =
   MvPolynomial.rename some x:=by
  change (Polynomial.aevalTower (MvPolynomial.rename some) (MvPolynomial.X none)) (C x)=_
  simp
 change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x))=_
 have he:(finSuccEquivLast (n:=n)).symm ∘ some=Fin.castSucc:=by
  funext i
  simp
 rw[h,MvPolynomial.rename_rename,he]
private theorem castLE_succ(n:ℕ):
  (Fin.castLE (Nat.le_succ n):Fin n→Fin (n+1))=Fin.castSucc:=by
 funext i
 apply Fin.ext
 rfl
private def jetEquiv:Jet ≃+* Ambient:=
 (Polynomial.mapEquiv (lastEquiv 2)).trans (lastEquiv 3)
private theorem jetEquiv_toRingHom:jetEquiv.toRingHom=toJet:=by
 have hroot:(lastEquiv 2).toRingHom=toRoot:=by
  apply Polynomial.ringHom_ext
  · intro x
    simpa[toRoot,rootSeeds,castLE_succ] using lastEquiv_C 2 x
  · simpa[toRoot,Polynomial.coe_eval₂RingHom] using lastEquiv_X 2
 apply Polynomial.ringHom_ext
 · intro x
   change lastEquiv 3 ((C x).map (lastEquiv 2).toRingHom)=toJet (C x)
   rw[Polynomial.map_C,lastEquiv_C,hroot]
   simp[toJet,rootIncl,castLE_succ]
 · change lastEquiv 3 (Polynomial.X.map (lastEquiv 2).toRingHom)=toJet Polynomial.X
   rw[Polynomial.map_X,lastEquiv_X]
   simp[toJet]
attribute [local instance] Polynomial.algebra in
private theorem generators_of_contraction{R T:Type*} [CommRing R][CommRing T]
  (P:Ideal (Polynomial R))[P.IsPrime](f:R)(hf:P.comap C=Ideal.span {f})
  (b:(Polynomial R) →+* T)(hb:∀x∉P,IsUnit (b x)):
  ∃t,P.map b=Ideal.span {b (C f),t}:=by
 let q:=P.comap C
 let Rq:=Localization.AtPrime q
 let M:=q.primeCompl.map (C:R →+* (Polynomial R))
 let g:(Polynomial R) →+* (Polynomial Rq):=algebraMap (Polynomial R) (Polynomial Rq)
 have:IsLocalization M (Polynomial Rq):=Polynomial.isLocalization q.primeCompl Rq
 let J:=P.map g
 have hdisjoint:Disjoint (M:Set (Polynomial R)) (P:Set (Polynomial R)):=by
  rw[Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩
  exact hx
 let:J.IsPrime:=
  IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial Rq) P inferInstance hdisjoint
 have hqspan:q.map (algebraMap R Rq)=Ideal.span {algebraMap R Rq f}:=by
  change (P.comap C).map _=_
  rw[hf,Ideal.map_span,Set.image_singleton]
 have hm:IsLocalRing.maximalIdeal Rq=Ideal.span {algebraMap R Rq f}:=
  (IsLocalization.AtPrime.map_eq_maximalIdeal q Rq).symm.trans hqspan
 have hCg:g (C f)=C (algebraMap R Rq f):=by
  change (C f).map (algebraMap R Rq)=_
  rw[Polynomial.map_C]
 have hfP:C f∈P:=by
  change f∈P.comap C
  rw[hf]
  exact Ideal.mem_span_singleton_self f
 have hcontract:J.comap C=IsLocalRing.maximalIdeal Rq:=by
  refine le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime (J.comap C)) ?_
  rw[hm,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap, ←hCg]
  exact Ideal.mem_map_of_mem g hfP
 have hbase:(J.comap C).map C=Ideal.span {g (C f)}:=by
  rw[hcontract,hm,Ideal.map_span,Set.image_singleton,hCg]
 obtain⟨v,hv⟩:∃v:(Polynomial Rq),J=Ideal.span {g (C f),v}:=by
  by_cases he:J=(J.comap C).map C
  · exact⟨0,by rw[he,hbase,Ideal.span_pair_zero]⟩
  · have hmax:(J.comap C).IsMaximal:=
     hcontract.symm ▸ IsLocalRing.maximalIdeal.isMaximal Rq
    obtain⟨v,_,hv⟩:=Polynomial.exists_monic_span_sup_map_eq Rq J hmax he
    exact⟨v,by rw[hv,hbase,Ideal.span_insert]⟩
 have hu:∀y:M,IsUnit (b y):=by
  rintro ⟨_,x,hx,rfl⟩
  exact hb _ hx
 let l:=IsLocalization.lift (S:=(Polynomial Rq)) hu
 have hl (x:(Polynomial R)):l (g x)=b x:=IsLocalization.lift_eq hu x
 have hcomp:l.comp g=b:=RingHom.ext hl
 refine⟨l v, ?_⟩
 calc
  P.map b=J.map l:=by
   change P.map b=(P.map g).map l
   rw[Ideal.map_map,hcomp]
  _=Ideal.span {b (C f),l v}:=by
   rw[hv,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hl]
theorem proof:K1_14_2_2_4_3.c1:=by
 intro I hI f _ hirr _ _ hcon
 let:I.IsPrime:=hI.prime
 let a:=parentLocalMap I
 change Prime (a (ordinaryIncl f))∧ ∃t,I.map a=Ideal.span {a (ordinaryIncl f),t}
 have he:jetEquiv.toRingHom.comp (C:Equation →+* Jet)= ordinaryIncl:=by
  rw[jetEquiv_toRingHom,ordinaryIncl]
 have heval:jetEquiv (C f)= ordinaryIncl f:=RingHom.congr_fun he f
 have hfPrime:Prime f:=by
  apply(Ideal.span_singleton_prime hirr.ne_zero).mp
  rw[←hcon]
  infer_instance
 have hfAmbient:Prime (ordinaryIncl f):=by
  rw[←heval]
  exact(MulEquiv.prime_iff jetEquiv).mpr (Polynomial.prime_C_iff.mpr hfPrime)
 have hle:Ideal.span {ordinaryIncl f}≤I:=by
  rw[Ideal.span_singleton_le_iff_mem]
  change f∈I.comap ordinaryIncl
  rw[hcon]
  exact Ideal.mem_span_singleton_self f
 have hprime:Prime (a (ordinaryIncl f)):=by
  have hne:a (ordinaryIncl f)≠0:=by
   simpa only[a,map_zero] using
    (IsLocalization.injective (ParentLocal I) I.primeCompl_le_nonZeroDivisors).ne
     hfAmbient.ne_zero
  apply(Ideal.span_singleton_prime hne).mp
  rw[←Set.image_singleton, ←Ideal.map_span]
  have:(Ideal.span {ordinaryIncl f}).IsPrime:=
   (Ideal.span_singleton_prime hfAmbient.ne_zero).mpr hfAmbient
  exact Ideal.isPrime_map_of_isLocalizationAtPrime I hle
 refine⟨hprime, ?_⟩
 let P:=I.comap jetEquiv.toRingHom
 let b:=a.comp jetEquiv.toRingHom
 have hp:P.comap C=Ideal.span {f}:=by
  change (I.comap jetEquiv.toRingHom).comap C=_
  rw[Ideal.comap_comap,he,hcon]
 have hb (x:Jet) (hx:x∉P):IsUnit (b x):=
  (IsLocalization.AtPrime.isUnit_to_map_iff (ParentLocal I) I (jetEquiv x)).mpr hx
 obtain⟨t,ht⟩:=generators_of_contraction P f hp b hb
 refine⟨t, ?_⟩
 have hmap:P.map b=I.map a:=by
  change P.map (a.comp jetEquiv.toRingHom)=_
  rw[←Ideal.map_map]
  congr 1
  exact Ideal.map_comap_of_surjective jetEquiv.toRingHom jetEquiv.surjective I
 rw[←hmap,ht]
 change Ideal.span {a (jetEquiv (C f)),t}=_
 rw[heval]
end
end K1_14_2_2_4_3_1
end
namespace K1_14_2_2_4_3_2
noncomputable section
section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open MvPolynomial
open scoped Polynomial
private def seedView:Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX):=
 (optionEquivLeft FX (Fin 2)).symm.trans (optionEquivRight FX (Fin 2))
private theorem seedView_C(a:Seeds):seedView (Polynomial.C a)=map Polynomial.C a:=by
 have h:seedView.toRingHom.comp (Polynomial.C:Seeds →+* Equation) =
   map (Polynomial.C:FX →+* (Polynomial FX)):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[seedView,optionEquivLeft_symm_C_C]
  · intro i
    simp[seedView,optionEquivLeft_symm_C_X]
 exact RingHom.congr_fun h a
private theorem seedView_X:seedView Polynomial.X=C (Polynomial.X:(Polynomial FX)):=by
 simp[seedView,optionEquivLeft_symm_X]
private theorem seedView_coeff(f:Equation)(j:ℕ)(d:Fin 2 →₀ ℕ):
  ((seedView f).coeff d).coeff j=(f.coeff j).coeff d:=by
 change ((optionEquivRight FX (Fin 2) ((optionEquivLeft FX (Fin 2)).symm f)).coeff d).coeff j=_
 rw[optionEquivRight_coeff_coeff, ←optionEquivLeft_coeff_coeff]
 simp
private theorem seedView_degree_le(f:Equation):
  (seedView f).totalDegree≤K1_14_2_2_4.seedDegree f:=by
 rw[totalDegree,Finset.sup_le_iff]
 intro d hd
 obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
 rw[Polynomial.mem_support_iff,seedView_coeff, ←MvPolynomial.mem_support_iff] at hj
 have hle:=le_totalDegree hj
 exact hle.trans (Finset.le_sup (f:=fun j=>(f.coeff j).totalDegree)
  (Polynomial.mem_support_iff.mpr (fun hz=>MvPolynomial.mem_support_iff.mp hj (by simp[hz]))))
private def ordinateSeed:(Polynomial FX) →+* Seeds:=
 Polynomial.eval₂RingHom C (MvPolynomial.X 0)
private theorem ordinateSeed_include:jetInclude.comp ordinateSeed= ordinateIncl:=by
 apply Polynomial.ringHom_ext
 · intro a
   simp[ordinateSeed,ordinateIncl,jetInclude]
 · simp[ordinateSeed,ordinateIncl,jetInclude]
private theorem specialize_ordinary{A:Type*} [CommRing A](q:Seeds →+* A)(f:Equation):
  specializeJets q (ordinaryIncl f)=map (q.comp ordinateSeed) (seedView f):=by
 have hs:(specializeJets q).comp (rootIncl.comp rootSeeds) =
   MvPolynomial.map (q.comp MvPolynomial.C):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[rootIncl,rootSeeds,specializeJets]
  · intro i
    simp only[RingHom.comp_apply,rootIncl,rootSeeds,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,MvPolynomial.rename_X,MvPolynomial.map_X]
    exact specialize_seed_var q i
 have ho:(specializeJets q).comp ordinaryIncl =
   (map (q.comp ordinateSeed)).comp seedView.toRingHom:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,ordinaryIncl_apply,toJet,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C]
    change specializeJets q (rootIncl (toRoot (Polynomial.C a))) =
     map (q.comp ordinateSeed) (seedView (Polynomial.C a))
    rw[seedView_C,map_map]
    have hc:(q.comp ordinateSeed).comp (Polynomial.C:FX →+* (Polynomial FX))=q.comp C:=by
     ext c
     simp[ordinateSeed]
    rw[hc]
    simpa only[RingHom.comp_apply,toRoot,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using
     RingHom.congr_fun hs a
  · simp only[RingHom.comp_apply,ordinaryIncl_apply,toJet,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C]
    change specializeJets q (rootIncl (toRoot Polynomial.X)) =
     map (q.comp ordinateSeed) (seedView Polynomial.X)
    rw[seedView_X,map_C]
    simp only[toRoot,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,rootIncl,
     AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.rename_X,
     RingHom.comp_apply,ordinateSeed]
    rw[show Fin.castLE (by decide:3≤4) (2:Fin 3)=Fin.natAdd 2 (0:Fin 2) from rfl]
    exact specialize_jet_var q 0
 exact RingHom.congr_fun ho f
private theorem ordinate_injective(I:Ideal Ambient)(hI:Active I):
  Function.Injective ((jetImageMap I).comp ordinateSeed):=by
 have:I.IsPrime:=hI.prime
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 refine(IsFractionRing.injective (JetImageRing I) (JetImageField I)).comp ?_
 change Function.Injective ((Ideal.Quotient.mk (I.comap jetInclude)).comp ordinateSeed)
 rw[injective_iff_map_eq_zero]
 intro f hf
 have hm:ordinateSeed f∈I.comap jetInclude:=Ideal.Quotient.eq_zero_iff_mem.mp hf
 change jetInclude (ordinateSeed f)∈I at hm
 rw[←RingHom.comp_apply,ordinateSeed_include] at hm
 exact(injective_iff_map_eq_zero _).mp hI.ordinate_dominant f
  (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem separant(I:Ideal Ambient)(hI:Active I)(f:Equation)(hf:f≠0)
  (hdeg:K1_14_2_2_4.seedDegree f<p)(hcontract:I.comap ordinaryIncl=Ideal.span {f}):
  ∃i:Fin 2,pderiv i (imageFibreMap I (ordinaryIncl f))∉I.map (imageFibreMap I):=by
 have:I.IsPrime:=hI.prime
 have:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 let F:=imageFibreMap I
 let P:=I.map F
 have hP:P.IsPrime:=fibre_prime I
 let v:=seedView f
 let e:=(jetImageMap I).comp ordinateSeed
 have hv:v≠0:=map_ne_zero_iff seedView seedView.injective |>.mpr hf
 have hfe (a:Equation):F (ordinaryIncl a)=map e (seedView a):=
  specialize_ordinary (jetImageMap I) a
 have hfI:ordinaryIncl f∈I:=by
  change f∈I.comap ordinaryIncl
  rw[hcontract]
  exact Ideal.mem_span_singleton_self f
 have hvars:v.vars.Nonempty:=by
  by_contra! h
  have hc:=vars_eq_empty_iff_eq_C.mp h
  have hn:v.coeff 0≠0:=fun hz=>hv (by rw[hc,hz,map_zero])
  have hu:IsUnit (F (ordinaryIncl f)):=by
   rw[hfe f, ←show v=seedView f from rfl,hc,map_C]
   exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e (ordinate_injective I hI)).mpr hn)).map C
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem F hfI) hu)
 obtain⟨i,hi⟩:=hvars
 have hi':0<v.degreeOf i:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
 have hlt:v.degreeOf i<p:=
  ((degreeOf_le_totalDegree v i).trans (seedView_degree_le f)).trans_lt hdeg
 let:CharP FX p:=charP_of_injective_ringHom seedEmbedding.injective p
 let:CharP (Polynomial FX) p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=FX)) p
 have hcast:(v.degreeOf i:(Polynomial FX))≠0:=by
  intro h
  exact(not_le_of_gt hlt) (Nat.le_of_dvd hi' ((CharP.cast_eq_zero_iff _ _ _).mp h))
 have hn:=pderiv_ne_zero_of_natCast_ne_zero i v hcast
 have hb:=degreeOf_pderiv_le_sub_one i v
 let g:=seedView.symm (pderiv i v)
 have hg:seedView g=pderiv i v:=seedView.apply_symm_apply _
 refine⟨i, ?_⟩
 intro hm
 change pderiv i (F (ordinaryIncl f))∈P at hm
 rw[hfe,show seedView f=v from rfl,pderiv_map, ←hg, ←hfe] at hm
 change ordinaryIncl g∈P.comap F at hm
 rw[fibre_comap I] at hm
 change g∈I.comap ordinaryIncl at hm
 rw[hcontract,Ideal.mem_span_singleton] at hm
 obtain⟨k,hk⟩:=hm
 have heq:pderiv i v=v*seedView k:=by simpa only[hk,map_mul] using hg.symm
 have hkn:seedView k≠0:=fun hz=>hn (by rw[heq,hz,mul_zero])
 rw[heq,degreeOf_mul_eq hv hkn] at hb
 omega
end
section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem proof:K1_14_2_2_4_3.c2:=by
 intro I hI f hd hf _ hdeg hcontract
 let:I.IsPrime:=hI.prime
 let:(I.comap jetInclude).IsPrime:=Ideal.IsPrime.comap jetInclude
 dsimp only
 let a:=parentLocalMap I
 letI:CommRing (JetQuotient I):=Ideal.Quotient.commRing ((jetImageIdeal I).map a)
 let q:=jetQuotientMap I
 let φ:=q.comp a
 let F:=imageFibreMap I
 let P:=I.map F
 have hF:F=(algebraMap (Reduction I) (GenericFibre I)).comp (reduceJets I):=
  fibre_comp I
 have hfi:ordinaryIncl f∈I:=by
  change f∈I.comap ordinaryIncl
  rw[hcontract]
  exact Ideal.mem_span_singleton_self f
 have hfe:F (ordinaryIncl f)∈P:=Ideal.mem_map_of_mem F hfi
 obtain⟨i,hi⟩:=separant I hI f hf.ne_zero hdeg hcontract
 have hnonzero:F (ordinaryIncl f)≠0:=by
  intro hz
  apply hi
  rw[hz,map_zero]
  exact P.zero_mem
 have hP:P≠ ⊥ := fun he=>hnonzero (Ideal.mem_bot.mp (he ▸ hfe))
 obtain⟨g,hg⟩:=fibre_principal I hI hd hP
 change P=Ideal.span {g} at hg
 obtain⟨b,hb⟩:g∣F (ordinaryIncl f):=Ideal.mem_span_singleton.mp (hg ▸ hfe)
 have hbP:b∉P:=by
  intro h
  apply hi
  change MvPolynomial.pderiv i (F (ordinaryIncl f))∈P
  rw[hb,MvPolynomial.pderiv_mul]
  have hgP:g∈P:=hg.symm ▸ Ideal.mem_span_singleton_self g
  exact P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ hgP)
 have:(jetImageIdeal I).IsPrime:=by
  rw[←reduce_kernel]
  exact RingHom.ker_isPrime _
 have:((jetImageIdeal I).map a).IsPrime:=
  Ideal.isPrime_map_of_isLocalizationAtPrime (S:=ParentLocal I) I (image_le I)
 have:IsDomain (JetQuotient I):=Ideal.Quotient.isDomain _
 have hker:RingHom.ker φ=jetImageIdeal I:=by
  change RingHom.ker ((Ideal.Quotient.mk ((jetImageIdeal I).map a)).comp a)=_
  rw[←RingHom.comap_ker,Ideal.mk_ker]
  exact Ideal.under_map_of_isLocalizationAtPrime (S:=ParentLocal I) I (image_le I)
 have hf':φ (ordinaryIncl f)≠0:=by
  intro hzero
  have hm:=RingHom.mem_ker.mpr hzero
  rw[hker, ←reduce_kernel] at hm
  exact hnonzero (by rw[hF,RingHom.comp_apply,RingHom.mem_ker.mp hm,map_zero])
 change Function.Injective (fun x:JetQuotient I=>φ (ordinaryIncl f)*x) ∧
  (I.map a).map q=Ideal.span {φ (ordinaryIncl f)}
 refine⟨fun _ _ h=>mul_left_cancel₀ hf' h, ?_⟩
 have hunit (x:Ambient) (hx:x∉I):IsUnit (φ x):=
  ((IsLocalization.AtPrime.isUnit_to_map_iff (ParentLocal I) I x).mpr hx).map q
 let φ₀:Reduction I →+* JetQuotient I:=
  (reduceJets I).liftOfSurjective (reduce_surjective I) ⟨φ,by rw[hker,reduce_kernel]⟩
 have hφ₀ (x:Ambient):φ₀ (reduceJets I x)=φ x:=
  RingHom.liftOfSurjective_comp_apply _ _ _ _
 have hu (s:fibreDenominators I):IsUnit (φ₀ s):=by
  obtain⟨d,hd,hds⟩:=s.property
  obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective (I:=I.comap jetInclude) d
  have hs:(s:Reduction I)=reduceJets I (jetInclude y):=by
   rw[←hds,reduceJets,specialize_jetInclude]
  rw[hs,hφ₀]
  exact hunit _ (fun hy=>nonZeroDivisors.ne_zero hd (Ideal.Quotient.eq_zero_iff_mem.mpr hy))
 let l:=IsLocalization.lift (S:=GenericFibre I) (P:=JetQuotient I) hu
 have hl (y:Ambient):l (F y)=φ y:=by
  rw[hF,RingHom.comp_apply]
  exact(IsLocalization.lift_eq (S:=GenericFibre I) (P:=JetQuotient I) hu _).trans (hφ₀ y)
 have hbunit:IsUnit (l b):=by
  obtain⟨n,s,hs⟩:=IsLocalization.exists_mk'_eq (fibreDenominators I) b
  obtain⟨x,rfl⟩:=reduce_surjective I n
  have hx:x∉I:=by
   intro h
   apply hbP
   rw[←hs,IsLocalization.mk'_mem_iff]
   have hfx:=Ideal.mem_map_of_mem F h
   change F x∈P at hfx
   rwa[hF,RingHom.comp_apply] at hfx
  have heq:l b*l (algebraMap (Reduction I) (GenericFibre I) s)=φ x:=by
   rw[←map_mul, ←hs,IsLocalization.mk'_spec]
   exact(congrArg l (RingHom.congr_fun hF x).symm).trans (hl x)
  exact isUnit_of_mul_isUnit_left (heq.symm ▸ hunit x hx)
 have hφ:l.comp F=φ:=RingHom.ext hl
 rw[Ideal.map_map,show q.comp a=l.comp F from hφ.symm, ←Ideal.map_map]
 change P.map l=_
 rw[hg,Ideal.map_span,Set.image_singleton, ←hl,hb,map_mul,
  Ideal.span_singleton_mul_right_unit hbunit]
end
end
end K1_14_2_2_4_3_2
end
section
namespace K1_14_2_2_4_5_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 K1_14_2_2_4_5
open scoped BigOperators
private theorem minimal_of_section{F:Type} [Field F]{φ:Ambient →+* Plane F}
  {k:Fin 4}(chart:SectionChart F φ k){J I:Ideal Ambient}
  [Module.Finite F (PlaneSection φ J)](hI:I.IsPrime)(hIJ:J≤I)
  (hsurv:I.map φ≠ ⊤):I∈J.minimalPrimes:=by
 refine⟨⟨hI,hIJ⟩, ?_⟩
 intro H hH hHI
 have hmap:H.map φ≤I.map φ:=Ideal.map_mono hHI
 have hHsurv:H.map φ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
 obtain⟨hHprime,hHcomap⟩:=chart.prime_over H hH.1 hHsurv
 have hIcomap:=(chart.prime_over I hI hsurv).2
 have hle:J.map φ≤H.map φ:=Ideal.map_mono hH.2
 let:Module.Finite F (PlaneSection φ H):=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
   (Ideal.Quotient.factor_surjective hle)
 let:(H.map φ).IsPrime:=hHprime
 let:IsArtinianRing (PlaneSection φ H):=IsArtinianRing.of_finite F _
 have hmax:(H.map φ).IsMaximal:=
  Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
 have heq:H.map φ=I.map φ:=hmax.eq_of_le hsurv hmap
 exact((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le
theorem proof:K1_14_2_2_4_5.c1:=by
 classical
 intro F _ φ k chart P Q S d hfin hd hlocal
 let:Algebra Ambient (Plane F):=φ.toAlgebra
 let:Module.Flat Ambient (Plane F):=chart.flat
 let J:=RowIdeal P Q
 let:Module.Finite F (PlaneSection φ J):=hfin
 let T:=S.filter fun I=>sectionDegree I k≠0
 have active (I:T):Active (I:Ideal Ambient):=
  (hlocal I (Finset.mem_filter.mp I.property).1).choose
 let point:T ↪ PrimeSpectrum Ambient:=
  ⟨fun I=>⟨I,(active I).prime⟩,fun _ _ h=>Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
 have rank_eq (I:T):Module.finrank F (PlaneSection φ I)=sectionDegree I k:=
  (chart.finite_rank I (active I)).2
 have length_ge (I:T):(d:ℕ∞)≤K1_14_3_4_4.localColength (point I) J:=by
  exact(hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
   (Finset.mem_filter.mp I.property).2
 have survives (I:T):(I:Ideal Ambient).map φ≠ ⊤ := by
  intro htop
  let:Subsingleton (PlaneSection φ I):=Ideal.Quotient.subsingleton_iff.mpr htop
  exact(Finset.mem_filter.mp I.property).2
   ((rank_eq I).symm.trans (Module.finrank_eq_zero_of_subsingleton F _))
 have minimal (I:T):(point I).asIdeal∈J.minimalPrimes:=by
  have hle:J≤(point I).asIdeal:=by
   by_contra hn
   have h:=length_ge I
   rw[K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
   exact hd.not_ge (ENat.natCast_le_natCast.mp (show(d:ℕ∞)≤(0:ℕ) from h))
  exact minimal_of_section chart (active I).prime hle (survives I)
 let qs:=T.attach.map point
 have hmin (q:PrimeSpectrum Ambient) (hq:q∈qs):q.asIdeal∈J.minimalPrimes:=by
  obtain⟨I,_,rfl⟩:=Finset.mem_map.mp hq
  exact minimal I
 have hweighted:=K1_14_3_4_4.weighted_lengths
  (S:=Plane F) (k:=F) J qs hmin J le_rfl
 change (∑q∈qs,K1_14_3_4_4.localColength q J *
  Module.length F (PlaneSection φ q.asIdeal))≤Module.length F (PlaneSection φ J)
  at hweighted
 rw[Module.length_eq_finrank F (PlaneSection φ J),
  show qs=T.attach.map point from rfl,Finset.sum_map] at hweighted
 have hsum:(∑I∈T.attach,(d:ℕ∞)*(sectionDegree (I:Ideal Ambient) k:ℕ∞)) ≤
   (Module.finrank F (PlaneSection φ J):ℕ∞):=by
  refine(Finset.sum_le_sum fun I _=> ?_).trans hweighted
  change _≤K1_14_3_4_4.localColength (point I) J*Module.length F (PlaneSection φ I)
  let:Module.Finite F (PlaneSection φ I):=(chart.finite_rank I (active I)).1
  rw[Module.length_eq_finrank,rank_eq I]
  exact mul_le_mul_left (length_ge I) _
 rw[Finset.sum_attach T (fun I=>(d:ℕ∞)*(sectionDegree I k:ℕ∞)),
  ←Finset.mul_sum] at hsum
 have hmass:(∑I∈T,sectionDegree I k)=mass S k:=Finset.sum_filter_ne_zero _
 rw[←Nat.cast_sum,hmass, ←Nat.cast_mul] at hsum
 exact ENat.natCast_le_natCast.mp hsum
end
end K1_14_2_2_4_5_1
end
end
end Merged_Fast074
end
end
