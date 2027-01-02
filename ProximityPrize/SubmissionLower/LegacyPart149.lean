-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart145
import ProximityPrize.SubmissionLower.LegacyPart146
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
namespace lQg
noncomputable section
open a6C dHs lEQ Polynomial
open MvPolynomial (weightedTotalDegree weightedTotalDegree_mul_le weightedTotalDegree_pow_le restrictWeightedDegree mem_restrictWeightedDegree_iff_weightedTotalDegree_le)
private abbrev meL:Seeds →+* dJB:=dLk.comp dLl
private theorem me8(i:Fin 3):
  dLk (MvPolynomial.X i)=MvPolynomial.X (Fin.castLE (by decide) i):=by
 simp[dLk]
private theorem row_sum(P:Jet):
  toJet P=P.sum fun j g=>
   (g.sum fun i c=>meL c*MvPolynomial.X 2^i)*MvPolynomial.X 3^j:=by
 simp only[toJet,toRoot,coe_eval₂RingHom,eval₂_eq_sum,RingHom.comp_apply,
  Polynomial.sum,map_sum,map_mul,map_pow,meL,me8]
 rfl
private def substitute{F:Type} [Field F][Algebra FX F](x:Fin 4→Plane F):dJB →+* Plane F:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX F)) x
private theorem mfe{F:Type} [Field F][Algebra FX F](x:Fin 4→Plane F)(c:Seeds):
  substitute x (meL c) =
   MvPolynomial.aeval (fun i:Fin 2=>x (Fin.castLE (by decide) i))
    (MvPolynomial.map (algebraMap FX F) c):=by
 have he:(substitute x).comp meL =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX F))
    (fun i:Fin 2=>x (Fin.castLE (by decide) i)):=by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp[substitute,meL,dLl,dLk]
  · intro i
    fin_cases i<;>simp[substitute,meL,dLl,dLk]
 rw[←RingHom.comp_apply,he,MvPolynomial.aeval_def]
 apply(MvPolynomial.eval₂Hom_map_hom (algebraMap FX F) _ MvPolynomial.C c).symm
private theorem me9{F:Type} [Field F][Algebra FX F](w:Fin 2→ℕ)(x:Fin 4→Plane F)
  {P:Jet}{s:Shape}(hP:lE5 P s)(a b c D:ℕ)
  (hseed:∀i:Fin 2,weightedTotalDegree w (x (Fin.castLE (by decide) i))≤a)
  (hy:weightedTotalDegree w (x 2)≤b)(hv:weightedTotalDegree w (x 3)≤c)
  (hcap:∀j i,i+j≤ s.B→j≤ s.J→a*s.U+i*b+j*c≤D):
  weightedTotalDegree w (substitute x (toJet P))≤D:=by
 classical
 have hcoeff (q:Seeds):weightedTotalDegree w (substitute x (meL q)) ≤
   a*q.totalDegree:=by
  rw[mfe]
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
  (∑i∈(P.coeff j).support,substitute x (meL ((P.coeff j).coeff i))*x 2^i) *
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
private theorem mfg{F:Type} [Field F](w:Fin 2→ℕ)(i:Fin 2):
  weightedTotalDegree w (MvPolynomial.X i:Plane F)=w i:=by
 rw[MvPolynomial.X,MvPolynomial.weightedTotalDegree_monomial _ _ _ one_ne_zero,
  Finsupp.weight_single,one_smul]
private theorem mfh{F:Type} [Field F](w:Fin 2→ℕ)(a b:F)(i:Fin 2):
  weightedTotalDegree w (MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X i:Plane F)≤w i:=by
 apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
 apply Submodule.sub_mem
 · simp
 · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
   exact(weightedTotalDegree_mul_le _ _ _).trans (by simp[mfg])
private abbrev lPz:Fin 4→Plane SeedField:=
 ![MvPolynomial.C (dIt 0),MvPolynomial.C (dIt 1),MvPolynomial.X 0,MvPolynomial.X 1]
private abbrev meX:Fin 4→Plane SeedField:=
 ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.C (dIt 0),MvPolynomial.C (dIt 1)]
theorem mfc{P:Jet}{s:Shape}(hP:lE5 P s):
  (lFP (toJet P)).totalDegree≤ s.B:=by
 rw[←MvPolynomial.weightedTotalDegree_one]
 exact me9 (F:=SeedField) 1 lPz hP 0 1 1 s.B
  (fun i=>by fin_cases i<;>simp)
  (by simp[mfg]) (by simp[mfg]) (fun j i hij _=>by simpa using hij)
theorem mfb{P:Jet}{s:Shape}(hP:lE5 P s):
  (lFP (toJet P)).degreeOf 1≤ s.J:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 exact me9 (F:=SeedField) (Pi.single 1 1) lPz hP 0 0 1 s.J
  (fun i=>by fin_cases i<;>simp)
  (by simp[MvPolynomial.degreeOf_X]) (by simp) (fun j i _ hj=>by simpa using hj)
theorem meW{P:Jet}{s:Shape}(hP:lE5 P s):
  (lFO (toJet P)).totalDegree≤ s.U:=by
 rw[←MvPolynomial.weightedTotalDegree_one]
 exact me9 (F:=SeedField) 1 meX hP 1 0 0 s.U
  (fun i=>by fin_cases i<;>simp[mfg])
  (by simp) (by simp) (by simp)
theorem meZ(mixed:Bool){P:Jet}{s:Shape}(hP:lE5 P s):
  (lineMap mixed (toJet P)).degreeOf 0≤ s.U:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 refine me9 (F:=lE7) (Pi.single 0 1) (lT4 mixed) hP 1 0 0 s.U ?_ ?_ ?_ (by simp)
 · intro i
   fin_cases i
   · exact(mfh (Pi.single 0 1) _ _ 0).trans (by simp)
   · simp[lT4]
 · cases mixed
   · simp[lT4]
   · exact(mfh (Pi.single 0 1) _ _ 1).trans (by simp)
 · simp[lT4,MvPolynomial.degreeOf_X]
theorem me4{P:Jet}{s:Shape}(hP:lE5 P s):
  (lineMap false (toJet P)).degreeOf 1≤ s.J:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 refine me9 (F:=lE7) (Pi.single 1 1) (lT4 false) hP 0 0 1 s.J ?_ ?_ ?_ ?_
 · intro i
   fin_cases i
   · exact(mfh (Pi.single 1 1) _ _ 0).trans (by simp)
   · simp[lT4,MvPolynomial.degreeOf_X]
 · simp[lT4]
 · simp[lT4]
 · intro j i _ hj
   simpa using hj
theorem me2{P:Jet}{s:Shape}(hP:lE5 P s):
  (lineMap true (toJet P)).degreeOf 1≤ s.B:=by
 rw[←MvPolynomial.weightedTotalDegree_piSingle]
 refine me9 (F:=lE7) (Pi.single 1 1) (lT4 true) hP 0 1 1 s.B ?_ ?_ ?_ ?_
 · intro i
   fin_cases i
   · exact(mfh (Pi.single 1 1) _ _ 0).trans (by simp)
   · simp[lT4,MvPolynomial.degreeOf_X]
 · exact(mfh (Pi.single 1 1) _ _ 1).trans (by simp)
 · simp[lT4]
 · intro j i hij _
   simpa using hij
end
end lQg
end
section
namespace lQg
noncomputable section
open a6C dHs lEQ lNt
def c1:Prop:=
 ∀(F:Type) [Field F] (φ:dJB →+* Plane F) (k:Fin 4),
  lQX F φ k →
  ∀(P Q:Jet) (S:Finset (Ideal dJB)) (d:ℕ),
   Module.Finite F (lQR φ (lQW P Q))→0<d →
   (∀I∈S, ∃hI:Active I,
    lF2 I k≠0→(d:ℕ∞)≤lNA P Q I hI.prime) →
   d*mass S k≤Module.finrank F (lQR φ (lQW P Q))
def c2:Prop:=
 lQX SeedField lFP 0∧lQX SeedField lFO 3
def c3:Prop:=
 lQX lE7 (lineMap false) 1 ∧
  lQX lE7 (lineMap true) 2
def c4:Prop:=
 ∀(F:Type) [Field F] (f g:Plane F) (a b c e:ℕ),
  IsRelPrime f g→f.degreeOf 0≤a→f.degreeOf 1≤b →
  g.degreeOf 0≤c→ g.degreeOf 1≤e →
  Module.Finite F (lQQ f g) ∧
   Module.finrank F (lQQ f g)≤a*e+c*b
def c5:Prop:=
 ∀(F:Type) [Field F] (f g:Plane F) (b j c e:ℕ),
  IsRelPrime f g→j≤b→e≤c →
  f.totalDegree≤b→f.degreeOf 1≤j→ g.totalDegree≤c→ g.degreeOf 1≤e →
  Module.Finite F (lQQ f g) ∧
   Module.finrank F (lQQ f g)≤b*e+c*j-j*e
private theorem me0{F:Type} [Field F](φ:dJB →+* Plane F)(P Q:Jet):
  (lQW P Q).map φ=Ideal.span {φ (toJet P),φ (toJet Q)}:=by
 rw[Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
theorem dIQ(h1:c1)(h2:c2)(h3:c3)(h4:c4)(h5:c5):
  lNt.c5:=by
 intro P Q s t S k d _ _ hrel hs ht hP hQ hd hlocal
 have apply_cap {F:Type} [Field F] (φ:dJB →+* Plane F) (k:Fin 4)
   (aeX:lQX F φ k)
   (cap:Module.Finite F (lQQ (φ (toJet P)) (φ (toJet Q))) ∧
    Module.finrank F (lQQ (φ (toJet P)) (φ (toJet Q)))≤lNC s t k)
   (hlocal:∀I∈S, ∃hI:Active I,
    lF2 I k≠0→(d:ℕ∞)≤lNA P Q I hI.prime):
   d*mass S k≤lNC s t k:=by
  obtain⟨hfinite,hdim⟩:=cap
  have hmap:=me0 φ P Q
  have hfinite':Module.Finite F (lQR φ (lQW P Q)):=by
   change Module.Finite F (Plane F ⧸ (lQW P Q).map φ)
   rwa[hmap]
  refine(h1 F φ k aeX P Q S d hfinite' hd hlocal).trans ?_
  change Module.finrank F (Plane F ⧸ (lQW P Q).map φ)≤lNC s t k
  rwa[hmap]
 fin_cases k
 · apply apply_cap lFP 0 h2.1 _ hlocal
   exact h5 SeedField _ _ s.B s.J t.B t.J (h2.1.lV6 _ _ hrel) hs ht
    (mfc hP) (mfb hP) (mfc hQ) (mfb hQ)
 · apply apply_cap (lineMap false) 1 h3.1 _ hlocal
   exact h4 lE7 _ _ s.U s.J t.U t.J (h3.1.lV6 _ _ hrel)
    (meZ false hP) (me4 hP)
    (meZ false hQ) (me4 hQ)
 · apply apply_cap (lineMap true) 2 h3.2 _ hlocal
   exact h4 lE7 _ _ s.U s.B t.U t.B (h3.2.lV6 _ _ hrel)
    (meZ true hP) (me2 hP) (meZ true hQ) (me2 hQ)
 · apply apply_cap lFO 3 h2.2 _ hlocal
   have htotalP:=meW hP
   have htotalQ:=meW hQ
   obtain⟨hfinite,hdim⟩:=h5 SeedField _ _ s.U s.U t.U t.U (h2.2.lV6 _ _ hrel)
    le_rfl le_rfl htotalP ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalP)
    htotalQ ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalQ)
   refine⟨hfinite, ?_⟩
   change _≤ s.U*t.U
   simpa[Nat.mul_comm t.U s.U] using hdim
end
end lQg
end
section
namespace mev
noncomputable section
open a6C dHs lEQ lQg
open MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev mez:=MvPolynomial Bool dJB
private abbrev Params:=MvPolynomial (Fin 4) FX
private abbrev lPX:=MvPolynomial (Fin 2) Params
private abbrev Target:=Plane lE7
private def toChart{R:Type} [CommRing R](mixed:Bool):
  MvPolynomial Bool (MvPolynomial (Fin 4) R) →+*
   MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R):=
 eval₂Hom
  (eval₂Hom (C.comp C)
   ![C (MvPolynomial.X 2)-C (MvPolynomial.X 0)*MvPolynomial.X 0,MvPolynomial.X 0,
    if mixed then C (MvPolynomial.X 3)-C (MvPolynomial.X 1)*MvPolynomial.X 1
    else C (MvPolynomial.X 3),MvPolynomial.X 1])
  (fun i=>if i then C (MvPolynomial.X 1) else C (MvPolynomial.X 0))
private def meV{R:Type} [CommRing R](mixed:Bool):
  MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R) →+*
   MvPolynomial Bool (MvPolynomial (Fin 4) R):=
 eval₂Hom
  (eval₂Hom (C.comp C)
   ![MvPolynomial.X false,MvPolynomial.X true,
    C (MvPolynomial.X 0)+MvPolynomial.X false*C (MvPolynomial.X 1),
    if mixed then C (MvPolynomial.X 2)+MvPolynomial.X true*C (MvPolynomial.X 3)
    else C (MvPolynomial.X 2)])
  ![C (MvPolynomial.X 1),C (MvPolynomial.X 3)]
private def aI5{R:Type} [CommRing R](mixed:Bool):
  MvPolynomial Bool (MvPolynomial (Fin 4) R) ≃+*
   MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R):=by
 refine RingEquiv.ofRingHom (toChart mixed) (meV mixed) ?_ ?_
 · apply MvPolynomial.ringHom_ext'
   · apply MvPolynomial.ringHom_ext
     · intro a
       simp[toChart,meV]
     · intro i
       fin_cases i<;>cases mixed<;>simp[toChart,meV]
   · intro i
     fin_cases i<;>simp[toChart,meV]
 · apply MvPolynomial.ringHom_ext'
   · apply MvPolynomial.ringHom_ext
     · intro a
       simp[toChart,meV]
     · intro i
       fin_cases i<;>cases mixed <;>
        simp[toChart,meV, -MvPolynomial.coe_eval₂Hom]
   · intro i
     cases i<;>simp[toChart,meV]
private abbrev lR8:Submonoid lPX:=
 (nonZeroDivisors Params).map C
private abbrev meM(mixed:Bool):mez →+* Target:=
 (algebraMap lPX Target).comp (aI5 mixed).toRingHom
private theorem meY(mixed:Bool):
  lineMap mixed=(meM mixed).comp C:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   change lineMap mixed (C a) =
    MvPolynomial.map (algebraMap Params lE7) (toChart mixed (C (C a)))
   simp[lineMap,toChart]
   rfl
 · intro i
   change lineMap mixed (MvPolynomial.X i) =
    MvPolynomial.map (algebraMap Params lE7) (toChart mixed (C (MvPolynomial.X i)))
   fin_cases i<;>cases mixed <;>
    simp[lineMap,lT4,toChart,lGe]
private theorem lPi{R:Type} [CommRing R](I:Ideal R)(hI:I.IsPrime):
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
private theorem meU(mixed:Bool):
  @Module.Flat dJB Target _ _ (@Algebra.toModule _ _ _ _ (lineMap mixed).toAlgebra) ∧
  (∀I:Ideal dJB,I.IsPrime→I.map (lineMap mixed)≠ ⊤ →
   (I.map (lineMap mixed)).IsPrime∧(I.map (lineMap mixed)).comap (lineMap mixed)=I):=by
 let slopeAlgebra:Algebra mez Target:=(meM mixed).toAlgebra
 let _:Algebra mez Target:=slopeAlgebra
 let S:Submonoid mez:=lR8.comap (aI5 mixed).toMulEquiv.toMonoidHom
 let _:IsLocalization S Target:=by
  apply IsLocalization.of_ringEquiv_left (aI5 mixed) (M₁:=lR8)
  · change S.map (aI5 mixed).toMulEquiv.toMonoidHom=lR8
    exact Submonoid.map_comap_eq_of_surjective (aI5 mixed).surjective _
  · intro x
    rfl
 constructor
 · let ambientAlgebra:Algebra dJB Target:=(lineMap mixed).toAlgebra
   let _:Algebra dJB Target:=ambientAlgebra
   let _:Module dJB Target:= @Algebra.toModule _ _ _ _ ambientAlgebra
   let _:Module mez Target:= @Algebra.toModule _ _ _ _ slopeAlgebra
   let _:IsScalarTower dJB mez Target:=
    IsScalarTower.of_algebraMap_eq' (meY mixed)
   let _:Module.Flat mez Target:=IsLocalization.flat Target S
   exact Module.Flat.trans dJB mez Target
 · intro I hI hproper
   rw[meY, ←Ideal.map_map] at hproper ⊢
   rw[←Ideal.comap_comap]
   obtain⟨hprime,hcontract⟩:=lPi I hI
   let J:Ideal mez:=I.map C
   have hd:Disjoint (S:Set mez) (J:Set mez):=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S Target J).mp hproper
   exact⟨IsLocalization.isPrime_of_isPrime_disjoint S Target J hprime hd,
    (congrArg (fun D:Ideal mez=>D.comap C)
     (IsLocalization.under_map_of_isPrime_disjoint S Target hprime hd)).trans hcontract⟩
private theorem me7{R T:Type} [CommRing R][CommRing T]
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
private theorem meK(mixed:Bool):
  (lNQ.lOW mixed).toRingHom.comp lF1=lineMap mixed:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lNQ.lOW,lF1,lineMap,MvPolynomial.algebraMap_eq]
 · intro i
   fin_cases i<;>cases mixed <;>
    simp[lNQ.lOW,lF1,lineMap,lT4]
private theorem meP{A B:Type} [AddCommGroup A][AddCommGroup B]
  [Module lE7 A][Module lE7 B](e:A ≃ₗ[lE7] B)
  (h:Module.Finite lE7 A):
  Module.Finite lE7 B∧Module.finrank lE7 B=Module.finrank lE7 A:=
 letI:=h
 ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq.symm⟩
theorem proof:lQg.c3:=by
 obtain⟨hf₁,hp₁⟩:=meU false
 obtain⟨hf₂,hp₂⟩:=meU true
 refine⟨⟨hf₁, ?_,hp₁,me7 _ hp₁⟩,
  ⟨hf₂, ?_,hp₂,me7 _ hp₂⟩⟩
 · intro I hI
   have e:=(lNQ.lPc I).toLinearEquiv
   have h:=meP e hI.lFY
   change Module.Finite lE7 (lQR
    ((lNQ.lOW false).toRingHom.comp lF1) I) ∧
    Module.finrank lE7 (lQR
     ((lNQ.lOW false).toRingHom.comp lF1) I) =
     Module.finrank lE7 (lE0 I) at h
   rwa[meK] at h
 · intro I hI
   have e:=(lNQ.lO6 I).toLinearEquiv
   have h:=meP e hI.lFR
   change Module.Finite lE7 (lQR
    ((lNQ.lOW true).toRingHom.comp lF1) I) ∧
    Module.finrank lE7 (lQR
     ((lNQ.lOW true).toRingHom.comp lF1) I) =
     Module.finrank lE7 (lEZ I) at h
   rwa[meK] at h
end
end mev
end
section
set_option maxHeartbeats 1000000
namespace mew
noncomputable section
open lQg MvPolynomial
private abbrev meo(F:Type)[Field F]:=MvPolynomial (Option (Fin 1)) F
private abbrev box(F:Type)[Field F]:=
 restrictBidegree (Fin 1) F
variable{F:Type} [Field F]
private theorem mem_box{p:meo F}{i j:ℕ}:
  p∈box F i j↔p.degreeOf none≤ i∧p.degreeOf (some 0)≤j:=by
 simp only[mem_restrictBidegree,degreeOf_le_iff,Finsupp.degree_eq_sum,Fin.sum_univ_one,
  Finsupp.some_apply]
 exact⟨fun h=>⟨fun m hm=>(h m hm).1,fun m hm=>(h m hm).2⟩,
  fun h m hm=>⟨h.1 m hm,h.2 m hm⟩⟩
private theorem meQ(i j:ℕ):
  Module.finrank F (box F i j)=(i+1)*(j+1):=by
 simp[box,finrank_restrictBidegree,Nat.card_eq_fintype_card]
private abbrev multiples(p:meo F)(i j:ℕ):Submodule F (meo F):=
 (box F i j).map (LinearMap.mulLeft F p)
private theorem meR{p:meo F}(hp:p≠0)(i j:ℕ):
  Module.finrank F (multiples p i j)=(i+1)*(j+1):=by
 rw[multiples, ←LinearMap.range_domRestrict,
  LinearMap.finrank_range_of_inj,meQ]
 intro u v huv
 change p*(u:meo F)=p*(v:meo F) at huv
 exact Subtype.ext (mul_left_cancel₀ hp huv)
private theorem me3{p:meo F}(i j:ℕ):
  multiples p i j≤box F (p.degreeOf none+i) (p.degreeOf (some 0)+j):=by
 rintro _ ⟨q,hq,rfl⟩
 exact mul_mem_restrictBidegree (mem_box.mpr ⟨le_rfl,le_rfl⟩) hq
private theorem me5{f g:meo F}
  (hg:g≠0)(hrel:IsRelPrime f g)(i j:ℕ):
  multiples f (g.degreeOf none+i) (g.degreeOf (some 0)+j) ⊓
   multiples g (f.degreeOf none+i) (f.degreeOf (some 0)+j) ≤
   multiples (f*g) i j:=by
 let:UniqueFactorizationMonoid F:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:UniqueFactorizationMonoid (meo F):=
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
private theorem meD{f g:meo F}(hf:f≠0)(hg:g≠0)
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
 let I:Ideal (meo F):=Ideal.span {f,g}
 let T:=quotientBidegreeLE I (a+c+i) (b+e+j)
 let π:=(Ideal.Quotient.mkₐ F I).toLinearMap.domRestrict W
 have hUW:U≤W:=by
  simpa only[U,W,a,b,c,e,Nat.add_assoc] using
   (me3 (p:=f) (c+i) (e+j))
 have hVW:V≤W:=by
  simpa only[V,W,a,b,c,e,Nat.add_left_comm,Nat.add_assoc] using
   (me3 (p:=g) (a+i) (b+j))
 have hW:U⊔V≤W:=sup_le hUW hVW
 have hker:(U⊔V).comap W.subtype≤LinearMap.ker π:=by
  have hUI:U≤I.restrictScalars F:=by
   rintro _ ⟨p,_,rfl⟩
   exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hVI:V≤I.restrictScalars F:=by
   rintro _ ⟨p,_,rfl⟩
   exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  intro x hx
  have hx':(x:meo F)∈U⊔V:=hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((sup_le hUI hVI) hx')
 have hk:=Submodule.finrank_mono hker
 rw[(Submodule.comapSubtypeEquivOfLe hW).finrank_eq] at hk
 have hover:=Submodule.finrank_mono (me5 hg hrel i j)
 rw[meR (mul_ne_zero hf hg)] at hover
 have hsum:=Submodule.finrank_sup_add_finrank_inf_eq U V
 rw[show U=multiples f (c+i) (e+j) from rfl,
  show V=multiples g (a+i) (b+j) from rfl,
  meR hf,meR hg] at hsum
 have hrank:=π.finrank_range_add_finrank_ker
 rw[show LinearMap.range π=T from LinearMap.range_domRestrict _ _] at hrank
 change _+_=Module.finrank F (box F (a+c+i) (b+e+j)) at hrank
 rw[meQ] at hrank
 have htotal:Module.finrank F T+Module.finrank F (U⊔V:Submodule F (meo F)) ≤
   (a+c+i+1)*(b+e+j+1):=
  (Nat.add_le_add_left hk (Module.finrank F T)).trans_eq hrank
 have hpair:(c+i+1)*(e+j+1)+(a+i+1)*(b+j+1) ≤
   Module.finrank F (U⊔V:Submodule F (meo F))+(i+1)*(j+1):=
  hsum.symm.trans_le (Nat.add_le_add_left hover _)
 have harith:
   (a+c+i+1)*(b+e+j+1)+(i+1)*(j+1) =
   (c+i+1)*(e+j+1)+(a+i+1)*(b+j+1)+(a*e+c*b):=by
  ring
 change Module.finrank F T≤a*e+c*b
 omega
private theorem kEW(f g:meo F)(hrel:IsRelPrime f g):
  Module.Finite F (meo F ⧸ Ideal.span {f,g}) ∧
  Module.finrank F (meo F ⧸ Ideal.span {f,g}) ≤
   f.degreeOf none*g.degreeOf (some 0)+g.degreeOf none*f.degreeOf (some 0):=by
 classical
 let I:Ideal (meo F):=Ideal.span {f,g}
 let Q:=meo F ⧸ I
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
  exact hy'.trans (meD hf hg hrel i j)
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
theorem proof:lQg.c4:=by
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
 obtain⟨hfinite,hbound⟩:=kEW (ρ f) (ρ g) hrel'
 let _:=hfinite
 refine⟨Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective, ?_⟩
 refine q.toLinearEquiv.finrank_eq.trans_le (hbound.trans ?_)
 simp only[degree₀,degree₁]
 exact Nat.add_le_add (Nat.mul_le_mul hf₀ hg₁) (Nat.mul_le_mul hg₀ hf₁)
end
end mew
end
section
namespace mex
noncomputable section
open lQg (Plane lQQ)
open MvPolynomial
variable{F:Type} [Field F]
private abbrev cap(F:Type)[Field F](B J:ℕ):Submodule F (Plane F):=
 restrictCappedDegree (Fin 2) F 1 B J
private theorem me1{p:Plane F}{B J:ℕ}:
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
   exact⟨mul_mem_restrictCappedDegree (me1.mpr ⟨le_rfl,le_rfl⟩) hq,⟨q,rfl⟩⟩
 · rintro ⟨hp,q,rfl⟩
   refine⟨q, ?_,rfl⟩
   by_cases hq:q=0
   · rw[hq]
     exact Submodule.zero_mem _
   · rw[me1,totalDegree_mul_of_isDomain hf hq,degreeOf_mul_eq hf hq] at hp
     exact me1.mpr ⟨by omega,by omega⟩
private abbrev hFI(B J:ℕ):ℕ:=
 (cappedDegreeExponents (Fin 2) 1 B J).ncard
private theorem meR{f:Plane F}(hf:f≠0)(B J:ℕ):
  Module.finrank F (multiples f B J)=hFI B J:=by
 rw[multiples, ←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj,
  finrank_restrictCappedDegree]
 intro p q h
 exact Subtype.ext (mul_left_cancel₀ hf h)
private theorem meE(B J b j c e:ℕ)
  (hJB:J≤B)(hjb:j≤b)(hec:e≤c):
  hFI (B+b+c) (J+j+e)+hFI B J =
   hFI (B+c) (J+e)+hFI (B+b) (J+j) +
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
 change 2*hFI B J=_ at h00
 change 2*hFI (B+b) (J+j)=_ at h10
 change 2*hFI (B+c) (J+e)=_ at h01
 change 2*hFI (B+b+c) (J+j+e)=_ at h11
 rw[←h00, ←h10, ←h01, ←h11] at hcalc
 omega
private theorem meN{f g:Plane F}(hf:f≠0)(hg:g≠0)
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
 rw[hUW,meR hf,meR hg,meR (mul_ne_zero hf hg)]
  at hsum
 have hnull:=π.finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,finrank_restrictCappedDegree] at hnull
 change Module.finrank F (V.map q)+Module.finrank F (LinearMap.ker π) =
  hFI (B+f.totalDegree+g.totalDegree) (J+f.degreeOf 1+g.degreeOf 1) at hnull
 rw[Submodule.finrank_map_subtype_eq] at hdim
 have hcount:=meE B J f.totalDegree (f.degreeOf 1) g.totalDegree (g.degreeOf 1)
  hJB (degreeOf_le_totalDegree f 1) (degreeOf_le_totalDegree g 1)
 change Module.finrank F (V.map q)≤_
 omega
private theorem meO{M:Type} [AddCommGroup M][Module F M]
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
private theorem mff(f g:Plane F)(htop:Ideal.span {f,g}= ⊤)(d:ℕ):
  Module.Finite F (lQQ f g)∧Module.finrank F (lQQ f g)≤d:=by
 let:Subsingleton (lQQ f g):=Ideal.Quotient.subsingleton_iff.mpr htop
 exact⟨inferInstance,(Module.finrank_eq_zero_of_subsingleton F _).trans_le (Nat.zero_le d)⟩
theorem proof:lQg.c5:=by
 intro F _ f g b j c e hrel hjb hec hfb hfj hgc hge
 have hfI:f∈Ideal.span ({f,g}:Set (Plane F)):=Ideal.subset_span (by simp)
 have hgI:g∈Ideal.span ({f,g}:Set (Plane F)):=Ideal.subset_span (by simp)
 by_cases hf:f=0
 · have hu:IsUnit g:=hrel (hf ▸ dvd_zero g) dvd_rfl
   exact mff f g (Ideal.eq_top_of_isUnit_mem _ hgI hu) _
 by_cases hg:g=0
 · have hu:IsUnit f:=hrel dvd_rfl (hg ▸ dvd_zero f)
   exact mff f g (Ideal.eq_top_of_isUnit_mem _ hfI hu) _
 let I:Ideal (Plane F):=Ideal.span {f,g}
 let q:=(Ideal.Quotient.mkₐ F I).toLinearMap
 let V (N:ℕ):=
  (cap F (2*N+f.totalDegree+g.totalDegree) (N+f.degreeOf 1+g.degreeOf 1)).map q
 have hmono:Monotone V:=by
  intro N M hNM
  apply Submodule.map_mono
  intro p hp
  obtain⟨ht,hj⟩:=me1.mp hp
  exact me1.mpr ⟨by omega,by omega⟩
 have hex (x:lQQ f g):∃N,x∈V N:=by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  refine⟨p.totalDegree,p,me1.mpr ⟨by omega, ?_⟩,rfl⟩
  have:=degreeOf_le_totalDegree p 1
  omega
 obtain⟨hfin,hle⟩:=meO V hmono hex _ fun N=>
  meN hf hg hrel (2*N) N (by omega)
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
end mex
end
section
namespace meu
noncomputable section
open a6C dHs lEQ lQd lQg
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev mey:=MvPolynomial (Fin 2) Seeds
private abbrev lPA:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 (finSumFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private def mfa:dJB ≃+* mey:=
 ((MvPolynomial.renameEquiv FX lPA).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem mfd:lFP =
  (algebraMap mey lEH).comp mfa.toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lFP,mfa]
   rfl
 · intro i
   rw[RingHom.comp_apply,lFP,MvPolynomial.eval₂Hom_X']
   change _=algebraMap mey lEH
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
     (MvPolynomial.renameEquiv FX lPA (MvPolynomial.X i)))
   rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,MvPolynomial.algebraMap_def]
   trans Sum.elim MvPolynomial.X (fun j=>MvPolynomial.C (dIt j)) (lPA i)
   · fin_cases i<;>rfl
   · cases lPA i<;>simp[dIt]
private abbrev lR8:Submonoid mey:=
 (nonZeroDivisors Seeds).map MvPolynomial.C
private theorem meF(e:dJB ≃+* mey):
  letI:=((algebraMap mey lEH).comp e.toRingHom).toAlgebra
  IsLocalization (lR8.map e.symm) lEH:=
 IsLocalization.isLocalization_of_base_ringEquiv lR8 lEH e.symm
private theorem me6{R S:Type*} [CommRing R][CommRing S][Algebra R S]
  [DecompositionMonoid R](M:Submonoid R)[IsLocalization M S]{a b:R}
  (hab:IsRelPrime a b):IsRelPrime (algebraMap R S a) (algebraMap R S b):=by
 intro d ha hb
 obtain⟨c,u,rfl⟩:=IsLocalization.exists_mk'_eq M d
 have hcu:=IsLocalization.mk'_spec S c u
 have lRA (x:R) (hx:IsLocalization.mk' S c u∣algebraMap R S x):
   ∃t:M,c∣(t:R)*x:=by
  have hmem:algebraMap R S x∈(Ideal.span {c}).map (algebraMap R S):=by
   rw[Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton, ←hcu,
    (IsLocalization.map_units S u).mul_right_dvd]
   exact hx
  obtain⟨t,ht,htx⟩:=
   (IsLocalization.algebraMap_mem_map_algebraMap_iff M S _ _).mp hmem
  exact⟨⟨t,ht⟩,Ideal.mem_span_singleton.mp htx⟩
 obtain⟨m,hm⟩:=lRA a ha
 obtain⟨n,hn⟩:=lRA b hb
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
private theorem meG(φ:dJB →+* lEH)(k:Fin 4)
  (e:dJB ≃+* mey)
  (hφ:φ=(algebraMap mey lEH).comp e.toRingHom)
  (hfinite:∀I:Ideal dJB,Active I →
   Module.Finite SeedField (lQR φ I) ∧
    Module.finrank SeedField (lQR φ I)=lF2 I k):
  lQX SeedField φ k:=by
 subst φ
 let:Algebra dJB lEH:=
  ((algebraMap mey lEH).comp e.toRingHom).toAlgebra
 let M:Submonoid dJB:=lR8.map e.symm
 let:IsLocalization M lEH:=meF e
 refine⟨IsLocalization.flat lEH M,hfinite, ?_, ?_⟩
 · intro I hI hproper
   change I.map (algebraMap dJB lEH)≠ ⊤ at hproper
   change (I.map (algebraMap dJB lEH)).IsPrime ∧
    (I.map (algebraMap dJB lEH)).comap (algebraMap dJB lEH)=I
   have hd:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint M lEH I).mp hproper
   exact⟨IsLocalization.isPrime_of_isPrime_disjoint M lEH I hI hd,
    IsLocalization.under_map_of_isPrime_disjoint M lEH hI hd⟩
 · intro a b hab
   exact me6 M hab
theorem proof:lQg.c2:=by
 constructor
 · refine meG lFP 0 mfa mfd ?_
   intro I hI
   exact⟨hI.lGa,rfl⟩
 · refine meG lFO 3 lWy ?_ ?_
   · exact lUd
   · intro I hI
     exact⟨hI.lFE,rfl⟩
end
end meu
end
section
namespace mes
theorem proof:lNO.c3:=by
 intro F _ P Q u j v k hproper hP₀ hP₁ hQ₀ hQ₁
 let:UniqueFactorizationMonoid F:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:UniqueFactorizationMonoid (lNO.Plane F):=
  MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 have hrel:IsRelPrime P Q:=
  WfDvdMonoid.isRelPrime_of_no_irreducible_factors
   (fun h=>hproper.left_ne h.1) hproper.lFT
 exact mew.proof F P Q u j v k hrel hP₀ hP₁ hQ₀ hQ₁
end mes
end
section
namespace mer
theorem proof:lNO.c2:=by
 intro F _ P Q b j c k hj hk hProper hPb hPj hQc hQk
 have hRel:IsRelPrime P Q:=
  WfDvdMonoid.isRelPrime_of_no_irreducible_factors
   (fun h=>hProper.left_ne h.1) hProper.lFT
 exact mex.proof F P Q b j c k hRel hj hk hPb hPj hQc hQk
end mer
end
section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace l8x
noncomputable section
open a6C dHs dJO
open scoped Polynomial
private theorem meJ{F A B:Type} [Field F][CommRing A][CommRing B]
  [Algebra F A][Algebra F B][IsDomain A][Nontrivial B]
  [Module.Finite F A][Module.Finite F B](f:A →ₐ[F] B):
  ∃g:ℕ,0<g∧Module.finrank F B=Module.finrank F A*g:=by
 let:Field A:=fieldOfFiniteDimensional F A
 let:Algebra A B:=f.toRingHom.toAlgebra
 let:IsScalarTower F A B:=IsScalarTower.of_algebraMap_eq fun r=>(f.commutes r).symm
 let:Module.Finite A B:=Module.Finite.of_restrictScalars_finite F A B
 exact⟨Module.finrank A B,Module.finrank_pos,(Module.finrank_mul_finrank F A B).symm⟩
theorem assemble
  (seedTower:∀I:Ideal dJB,I.IsPrime→Nontrivial (dJM I) →
   IsDomain (dJM I) ∧
   ∃(f:l8E (dLu I) →ₐ[SeedField] lE4 (dLj I))
    (j:lE4 (dLj I) →ₐ[SeedField] dJM I),
    Function.Injective f∧Function.Injective j)
  (planeDegree:∀Q:Seeds,Q≠0 →
   Module.finrank SeedField (l8E (Ideal.span {Q}))=Q.totalDegree)
  (yInclusion:∀I:Ideal dJB,
   ∃j:dHJ (dLj I) →ₐ[SeedField] dJN I,Function.Injective j):
  dJO.c2:=by
 intro I C hI hY hC hImg
 obtain⟨hPrime,_,hFinite,hPositive⟩:=hI
 let:=hPrime
 let:=hFinite
 let:=hY
 have:Nontrivial (dJM I):=(Module.finrank_pos_iff_of_free _ _).mp hPositive
 obtain⟨hDomain,f,j,hf,hj⟩:=seedTower I hPrime inferInstance
 have:=hDomain
 have:IsDomain (lE4 (dLj I)):=hj.isDomain j
 have:IsDomain (l8E (dLu I)):=hf.isDomain f
 have:Module.Finite SeedField (lE4 (dLj I)):=
  Module.Finite.of_injective j.toLinearMap hj
 have:Module.Finite SeedField (l8E (dLu I)):=
  Module.Finite.of_injective f.toLinearMap hf
 have hQ:MvPolynomial.map dKl C≠0:=by
  have hinj:Function.Injective dKl:=
   (IsFractionRing.injective (Polynomial L) FX).comp Polynomial.C_injective
  exact fun h=>hC.ne_zero ((MvPolynomial.map_injective dKl hinj) (h.trans (map_zero _).symm))
 have hD:Module.finrank SeedField (l8E (dLu I))=C.totalDegree:=by
  rw[hImg,planeDegree _ hQ,mbn]
 obtain⟨g,hg,hmul⟩:=meJ f
 rw[hD] at hmul
 obtain⟨y,hy⟩:=yInclusion I
 have hrY:Module.Finite SeedField (dHJ (dLj I)):=
  Module.Finite.of_injective y.toLinearMap hy
 refine⟨g,hg,⟨Ideal.IsPrime.comap dLk,C,hC,hImg,inferInstance,hmul,hrY, ?_⟩, ?_⟩
 · exact LinearMap.finrank_le_finrank_of_injective (f:=y.toLinearMap) hy
 · rw[←hmul]
   exact LinearMap.finrank_le_finrank_of_injective (f:=j.toLinearMap) hj
end
end l8x
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace mep
noncomputable section
open a6C dHs lEQ Polynomial
open scoped BigOperators
private def meA{R:Type*} [CommSemiring R]:
  Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R:=
 (MvPolynomial.finSuccEquiv R 1).symm.toRingHom.comp
  (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)
private theorem meH{R:Type*} [CommSemiring R]
  (P:Polynomial (Polynomial R))(d:Fin 2 →₀ ℕ):
  (meA P).coeff d=(P.coeff (d 0)).coeff (d 1):=by
 let Q:=(P.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)
 change ((MvPolynomial.finSuccEquiv R 1).symm Q).coeff d=_
 rw[←Finsupp.cons_tail d, ←MvPolynomial.finSuccEquiv_coeff_coeff,
  AlgEquiv.apply_symm_apply]
 simp only[Q,Polynomial.coeff_map]
 change ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm (P.coeff (d 0))).coeff d.tail=_
 rw[MvPolynomial.coeff_uniqueAlgEquiv_symm]
 rfl
private theorem meB{R:Type*} [CommSemiring R]:
  Function.Injective (meA (R:=R)):=by
 exact(MvPolynomial.finSuccEquiv R 1).symm.injective.comp
  (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.injective)
private theorem lPP(d:Fin 2 →₀ ℕ):(d.sum fun _ e=>e)=d 1+d 0:=by
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two,Nat.add_comm]
private theorem meC{R:Type*} [CommSemiring R]
  (P:Polynomial (Polynomial R))(B:ℕ):
  (meA P).totalDegree≤B↔
   ∀j i,(P.coeff j).coeff i≠0→i+j≤B:=by
 constructor
 · intro h j i hji
   let d:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![j,i]
   have hd:d∈(meA P).support:=by
    rw[MvPolynomial.mem_support_iff,meH]
    exact hji
   have hsum:=(MvPolynomial.le_totalDegree hd).trans h
   rw[lPP] at hsum
   exact hsum
 · intro h
   unfold MvPolynomial.totalDegree
   apply Finset.sup_le
   intro d hd
   rw[lPP]
   rw[MvPolynomial.mem_support_iff,meH] at hd
   exact h _ _ hd
private theorem meI(G:ODE)(j i:ℕ):
  ((lFw G).coeff j).coeff i=MvPolynomial.C ((G.coeff j).coeff i):=by
 simp only[lFw,lER.lFv,Polynomial.coe_mapRingHom,coeff_map]
private theorem meT(G:ODE):(lFw G).natDegree=G.natDegree:=by
 exact Polynomial.natDegree_map_eq_of_injective
  (Polynomial.map_injective _ (MvPolynomial.C_injective (Fin 2) FX)) G
private theorem meS{P:Jet}{G:ODE}{s:Shape}
  (hP:P≠0)(hCaps:lE5 P s)(hd:lFw G∣P):
  lEU G s.B s.J:=by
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
 have hB:(meA P).totalDegree≤ s.B:=
  (meC P s.B).mpr (fun j i h=>(hCaps j i h).1)
 have hfixedB:(meA (lFw G)).totalDegree≤ s.B:=by
  apply(MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd meA hd) _).trans hB
  exact fun h=>hP (meB (h.trans (map_zero meA).symm))
 refine⟨hG, ?_, ?_⟩
 · rw[←meT G]
   exact(natDegree_le_of_dvd hd hP).trans hJ
 · intro j i hji
   apply(meC (lFw G) s.B).mp hfixedB j i
   rw[meI]
   exact fun h=>hji ((MvPolynomial.C_injective (Fin 2) FX) (h.trans (map_zero _).symm))
private theorem extract(P:Jet):P≠0 →
  ∃(G:ODE) (R:Jet),P=lFw G*R ∧
   ∀D:ODE,Irreducible (lFw D)→ ¬ lFw D∣R:=by
 classical
 refine(wellFounded_dvdNotUnit (α:=Jet)).induction
  (C:=fun P=>P≠0→ ∃(G:ODE)(R:Jet),P=lFw G*R ∧
   ∀D:ODE,Irreducible (lFw D)→ ¬ lFw D∣R) P ?_
 intro P ih hP
 by_cases h:∃D:ODE,Irreducible (lFw D)∧lFw D∣P
 · obtain⟨D,hD,Q,hQ⟩:=h
   have hQ0:Q≠0:=by
    intro hz
    exact hP (by simpa[hz] using hQ)
   have hlt:DvdNotUnit Q P:=⟨hQ0,lFw D,hD.not_isUnit,hQ.trans (mul_comm _ _)⟩
   obtain⟨G,R,hR,hstrip⟩:=ih Q hlt hQ0
   refine⟨D*G,R, ?_,hstrip⟩
   rw[map_mul,mul_assoc, ←hR, ←hQ]
 · refine⟨1,P,by rw[map_one,one_mul], ?_⟩
   exact fun D hD hdiv=>h ⟨D,hD,hdiv⟩
theorem proof:lEQ.c1:=by
 intro P s hP hCaps
 obtain⟨G,R,hfac,hstrip⟩:=extract P hP
 exact⟨⟨G,meS hP hCaps ⟨R,hfac⟩,R,hfac,hstrip⟩⟩
end
end mep
end
end
