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
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace mfm
noncomputable section
open a6C dHs dHu ma9 dHv dHw
open scoped Polynomial
private abbrev mfi:=MvPolynomial (Fin 3) SeedField
private abbrev baseChange:dHH →+* mfi:=
 MvPolynomial.map (algebraMap FX SeedField)
private abbrev lZO(J:Ideal dHH):Ideal mfi:=
 J.map baseChange⊔Ideal.span {dJA 2}
private def mfv(J:Ideal dHH):dHH →+* dHJ J:=
 (Ideal.Quotient.mk (lZO J)).comp baseChange
private theorem mfw(J:Ideal dHH):
  mfv J (MvPolynomial.X 2)=algebraMap SeedField (dHJ J)
   (dHs.dIt 1):=by
 change Ideal.Quotient.mk (lZO J) (baseChange (MvPolynomial.X 2)) =
  Ideal.Quotient.mk (lZO J) (MvPolynomial.C (dHs.dIt 1))
 rw[MvPolynomial.map_X,Ideal.Quotient.mk_eq_mk_iff_sub_mem]
 exact(le_sup_right:Ideal.span {dJA 2}≤lZO J)
  (Ideal.mem_span_singleton_self (dJA 2))
attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem mfI(J:Ideal dHH)
  (d:dHH ⧸ J →+* dHJ J)
  (hd:d.comp (Ideal.Quotient.mk J)=mfv J)
  (q:dHJ J):
  ∃u:dHJ J,IsUnit u∧ ∃p:(Polynomial (dHH ⧸ J)),
   q*u=Polynomial.eval₂RingHom d
    (algebraMap SeedField (dHJ J) (dHs.dIt 0)) p:=by
 let D:=dHH ⧸ J
 let Q:=dHJ J
 let:CommRing D:=Ideal.Quotient.commRing J
 let:CommRing (Polynomial D):=AddMonoidAlgebra.commRing
 let mkQ:=Ideal.Quotient.mk (lZO J)
 let s:Seeds →+* (Polynomial D):=MvPolynomial.eval₂Hom
  (Polynomial.C.comp ((Ideal.Quotient.mk J).comp MvPolynomial.C))
  ![Polynomial.X,Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X 2))]
 let subst:MvPolynomial (Fin 3) Seeds →+* (Polynomial D):=MvPolynomial.eval₂Hom s
  (fun i=>Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X i)))
 let ev:(Polynomial D) →+* Q:=Polynomial.eval₂RingHom d
  (algebraMap SeedField Q (dHs.dIt 0))
 have hs:ev.comp s=(algebraMap SeedField Q).comp (algebraMap Seeds SeedField):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[s,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,ev,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C]
    calc
     _=mfv J (MvPolynomial.C a):=DFunLike.congr_fun hd (MvPolynomial.C a)
     _=_:=by
      change mkQ (baseChange (MvPolynomial.C a)) =
       mkQ (MvPolynomial.C (algebraMap FX SeedField a))
      rw[MvPolynomial.map_C]
  · intro i
    simp only[s,RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
    fin_cases i
    · change ev Polynomial.X=algebraMap SeedField Q (dHs.dIt 0)
      simp[ev]
    · change ev (Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X 2))) =
       algebraMap SeedField Q (dHs.dIt 1)
      simp only[ev,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact(DFunLike.congr_fun hd _).trans (mfw J)
 have hsubst:ev.comp subst=mkQ.comp (algebraMap (MvPolynomial (Fin 3) Seeds) mfi):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change ev (MvPolynomial.eval₂Hom s _ (MvPolynomial.C a)) =
     mkQ (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.C a))
    rw[MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    exact DFunLike.congr_fun hs a
  · intro i
    change ev (MvPolynomial.eval₂Hom s _ (MvPolynomial.X i)) =
     mkQ (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.X i))
    rw[MvPolynomial.eval₂Hom_X',MvPolynomial.map_X]
    change Polynomial.eval₂ d _ (Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X i))) =
     mkQ (MvPolynomial.X i)
    rw[Polynomial.eval₂_C]
    calc
     _=mfv J (MvPolynomial.X i):=DFunLike.congr_fun hd _
     _=_:=by
      change mkQ (baseChange (MvPolynomial.X i))=mkQ (MvPolynomial.X i)
      rw[MvPolynomial.map_X]
 let M:Submonoid (MvPolynomial (Fin 3) Seeds):=(nonZeroDivisors Seeds).map MvPolynomial.C
 let:IsLocalization M mfi:=MvPolynomial.isLocalization (nonZeroDivisors Seeds) SeedField
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective (I:=lZO J) q
 obtain⟨⟨p,u⟩,hp⟩:=IsLocalization.surj M a
 refine⟨mkQ (algebraMap (MvPolynomial (Fin 3) Seeds) mfi u),
  (IsLocalization.map_units mfi u).map mkQ,
  subst p, ?_⟩
 change mkQ a*mkQ (algebraMap (MvPolynomial (Fin 3) Seeds) mfi u)=ev (subst p)
 rw[←map_mul,hp]
 exact(DFunLike.congr_fun hsubst p).symm
private theorem l9n{A F G:Type} [CommRing A][Field F][Field G]
  [Algebra A F][IsFractionRing A F](S:Subfield G)(f:F →+* G)
  (h:∀a:A,f (algebraMap A F a)∈S)(z:F):f z∈S:=by
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective A z
 rw[map_div₀]
 exact S.div_mem (h a) (h b)
private theorem awv{A F:Type} [CommRing A][Field F]
  (S:Subfield F)(f:(Polynomial A) →+* F)
  (hC:∀a,f (Polynomial.C a)∈S)(hX:f Polynomial.X∈S)
  (p:(Polynomial A)):f p∈S:=by
 refine Polynomial.induction_on p hC (fun p q hp hq=> ?_) (fun n a ha=> ?_)
 · rw[map_add]
   exact S.add_mem hp hq
 · rw[pow_succ, ←mul_assoc,map_mul]
   exact S.mul_mem ha hX
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g:ℕ}
private abbrev bGK(R:dHG C₀ J g):=dHv.dIt R
private theorem mgD(R:dHG C₀ J g)(a:FX):
  bGK R (MvPolynomial.C a)=dJh R a:=by
 simp only[dHv.dIt,RingHom.comp_apply,dIu,MvPolynomial.eval₂Hom_C]
 rfl
private theorem mgF(R:dHG C₀ J g):
  bGK R (MvPolynomial.X 2)=dJk R:=by
 simp only[dHv.dIt,RingHom.comp_apply,dIu,MvPolynomial.eval₂Hom_X']
 rfl
private theorem mgE(R:dHG C₀ J g):
  RingHom.ker (bGK R)=J:=by
 ext p
 rw[RingHom.mem_ker]
 change AdjoinRoot.mk (dJi R) (dIu C₀ p)=0↔p∈J
 have h:p∈J↔dIu C₀ p∈Ideal.span {dJi R}:=
  Iff.of_eq (congrArg (fun I:Ideal dHH=>p∈I) R.contraction)
 exact(AdjoinRoot.mk_eq_zero.trans Ideal.mem_span_singleton.symm).trans h.symm
private theorem mg5(R:dHG C₀ J g)
  (S:Subfield (dHN (dHI R)))
  (hroot:∀p:dHH,dJt (dHI R) (bGK R p)∈S)
  (hspare:dJu (dHI R)∈S)
  (z:dHN (dHI R)):z∈S:=by
 let E:=dHI R
 let F:=dHn C₀
 let:Field E:=inferInstanceAs (Field (dHI R))
 let:Field F:=inferInstanceAs (Field (dHn C₀))
 let k:=dJt E
 let kF:F →+* dHN E:=k.comp (AdjoinRoot.of (dJi R))
 have hC:=mba.proof C₀
 let:Algebra (Seeds ⧸ lPy C₀) F:=(mcQ C₀ hC.kernel).toAlgebra
 let:IsFractionRing (Seeds ⧸ lPy C₀) F:=hC.localized
 have hseed (a:F):kF a∈S:=by
  refine l9n (A:=Seeds ⧸ lPy C₀) S kF ?_ a
  intro q
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective q
  have heq:dIu C₀ (dLl p)=Polynomial.C (mbK C₀ p):=by
   have h:=DFunLike.congr_fun mcI p
   change mcH (dLl p)=Polynomial.C p at h
   rw[mbJ,RingHom.comp_apply]
   change (mcH (dLl p)).map (mbK C₀)=_
   rw[h,Polynomial.map_C]
  change dJt (dHI R)
   ((AdjoinRoot.mk (dJi R)) (Polynomial.C (mbK C₀ p)))∈S
  have hp:=hroot (dLl p)
  simpa only[dHv.dIt,RingHom.comp_apply,heq] using hp
 have hconstants (a:E):k a∈S:=by
  obtain⟨p,rfl⟩:=AdjoinRoot.mk_surjective (g:=dJi R) a
  change (k.comp (AdjoinRoot.mk (dJi R))) p∈S
  apply awv S
  · exact hseed
  · change k (dJk R)∈S
    simpa only[mgF] using hroot (MvPolynomial.X 2)
 change (RingHom.id (dHN E)) z∈S
 refine l9n (A:=(Polynomial E)) S (RingHom.id _) ?_ z
 intro p
 exact awv S (algebraMap (Polynomial E) (dHN E)) hconstants hspare p
private theorem mfT{E:Type} [Field E](J:Ideal dHH)
  (ρ:dHH →+* E)(hker:RingHom.ker ρ=J)
  (b:SeedField →+* dHN E)
  (hb:dHr (ρ.comp MvPolynomial.C) (ρ (MvPolynomial.X 2)) b):
  ∃f:dHJ J →+* dHN E,Function.Injective f ∧
   f.comp (algebraMap SeedField (dHJ J))=b ∧
   f.comp (mfv J)=(dJt E).comp ρ:=by
 let Q:=dHJ J
 let k:=dJt E
 let ev:mfi →+* dHN E:=
  MvPolynomial.eval₂Hom b (fun i=>k (ρ (MvPolynomial.X i)))
 have hev:ev.comp baseChange=k.comp ρ:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa only[RingHom.comp_apply,MvPolynomial.map_C,ev,MvPolynomial.eval₂Hom_C,
     k] using hb.1 a
  · intro i
    change MvPolynomial.eval₂Hom b (fun i=>k (ρ (MvPolynomial.X i)))
     (baseChange (MvPolynomial.X i))=k (ρ (MvPolynomial.X i))
    rw[MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
 have hkill:lZO J≤RingHom.ker ev:=by
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hev,
     RingHom.ker_comp_of_injective _ k.injective,hker]
  · apply Ideal.span_le.mpr
    rintro p ⟨rfl⟩
    change ev (dJA 2)=0
    simp only[dJA,map_sub,ev,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C]
    exact sub_eq_zero.mpr hb.2.1.symm
 let f:Q →+* dHN E:=Ideal.Quotient.lift (lZO J) ev
  (fun _ h=>RingHom.mem_ker.mp (hkill h))
 have hfBase:f.comp (algebraMap SeedField Q)=b:=by
  apply RingHom.ext
  intro a
  change ev (MvPolynomial.C a)=b a
  exact MvPolynomial.eval₂Hom_C _ _ _
 have hfAmbient:f.comp (mfv J)=k.comp ρ:=hev
 let D:=dHH ⧸ J
 let:CommRing D:=Ideal.Quotient.commRing J
 let:CommRing (Polynomial D):=AddMonoidAlgebra.commRing
 let j:D →+* E:=Ideal.Quotient.lift J ρ (fun p hp=>
  RingHom.mem_ker.mp (hker.symm ▸ hp))
 have hj:Function.Injective j:=
  RingHom.lift_injective_of_ker_le_ideal J _ hker.le
 let d:D →+* Q:=Ideal.Quotient.lift J (mfv J) (fun p hp=>
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((le_sup_left:J.map baseChange≤lZO J) (Ideal.mem_map_of_mem baseChange hp)))
 have hd:d.comp (Ideal.Quotient.mk J)=mfv J:=rfl
 let t:(Polynomial D) →+* Q:=Polynomial.eval₂RingHom d
  (algebraMap SeedField Q (dHs.dIt 0))
 have hft:f.comp t=(algebraMap (Polynomial E) (dHN E)).comp (Polynomial.mapRingHom j):=by
  apply Polynomial.ringHom_ext'
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    simp only[RingHom.comp_apply,t,Polynomial.coe_eval₂RingHom,Polynomial.coe_mapRingHom]
    rw[Polynomial.eval₂_C,Polynomial.map_C]
    change f (d (Ideal.Quotient.mk J p))=k (ρ p)
    exact DFunLike.congr_fun hfAmbient p
  · change f (Polynomial.eval₂RingHom d
     (algebraMap SeedField Q (dHs.dIt 0)) Polynomial.X)=_
    rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
    rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_X]
    exact(DFunLike.congr_fun hfBase _).trans hb.2.2
 have htinj:Function.Injective (f.comp t):=by
  rw[hft]
  exact(IsFractionRing.injective (Polynomial E) (dHN E)).comp (Polynomial.map_injective j hj)
 have hfinj:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro q hq
  obtain⟨u,hu,p,hp⟩:=mfI J d hd q
  have hpzero:(f.comp t) p=0:=by
   change f (t p)=0
   rw[←show q*u=t p from hp,map_mul,hq,zero_mul]
  have hp0:p=0:=(injective_iff_map_eq_zero (f.comp t)).mp htinj p hpzero
  have hp':q*u=t p:=hp
  rw[hp0,map_zero] at hp'
  exact(hu.mul_left_eq_zero).mp hp'
 exact⟨f,hfinj,hfBase,hfAmbient⟩
theorem proof:dHw.c2:=by
 intro C₀ hC J g R hfinite b hb
 let Q:=dHJ J
 have hb':dHr ((bGK R).comp MvPolynomial.C) (bGK R (MvPolynomial.X 2)) b:=by
  refine⟨fun a=> ?_, ?_,hb.2.2⟩
  · simpa only[RingHom.comp_apply,mgD] using hb.1 a
  · simpa only[mgF] using hb.2.1
 obtain⟨f,hfinj,hfBase,hfAmbient⟩:=mfT J (bGK R) (mgE R) b hb'
 let:IsDomain Q:=hfinj.isDomain f
 let:Module.Finite SeedField Q:=hfinite
 let:Field Q:=(IsField.of_isDomain_of_finite SeedField Q).toField
 have hsurj:Function.Surjective f:=by
  intro z
  apply RingHom.mem_fieldRange.mp
  apply mg5 R f.fieldRange _ _ z
  · intro p
    exact⟨mfv J p,DFunLike.congr_fun hfAmbient p⟩
  · exact⟨algebraMap SeedField Q (dHs.dIt 0),
     (DFunLike.congr_fun hfBase _).trans hb.2.2⟩
 exact⟨RingEquiv.ofBijective f ⟨hfinj,hsurj⟩,hfBase⟩
end
end mfm
end
namespace mfn
noncomputable section
open a6C dHu dJQ lYh MvPolynomial
section
def mgW{n:ℕ}(i:Fin n):dJ1 n:=
 algebraMap (dJW n) (dJ1 n) (MvPolynomial.X i)
def mgX(n:ℕ):MvPolynomial (Fin n) (dJ1 n):=
 ∑i,MvPolynomial.C (mgW i)*MvPolynomial.X i
private theorem eval₂_scale{k E σ:Type*} [Field k][Field E][Fintype σ]
  (f:k →+* E)(x:σ→E)(t:E){p:MvPolynomial σ k}{d:ℕ}
  (hp:p.IsHomogeneous d):
  eval₂ f (fun i=>t*x i) p=t^d*eval₂ f x p:=by
 classical
 rw[eval₂_eq',eval₂_eq',Finset.mul_sum]
 refine Finset.sum_congr rfl fun e he=> ?_
 have hd:e.degree=d:=by
  by_contra h
  exact(mem_support_iff.mp he) (hp.coeff_eq_zero h)
 rw[show(∏i:σ,(t*x i)^e i)=t^d * ∏i:σ,x i^e i by
  simp only[mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
   ←Finsupp.degree_eq_sum,hd]]
 ring
private theorem mgj{k E σ:Type*} [Field k][Field E]
  (f:k →+* E)(I:Ideal (MvPolynomial σ k)){p:MvPolynomial σ k}{d:ℕ}
  (hp:p∈I)(hd:p.totalDegree≤d):
  MvPolynomial.map f (homogeneousComponent d p)∈lYq (I.map (MvPolynomial.map f)):=by
 have he:MvPolynomial.map f (homogeneousComponent d p) =
   homogeneousComponent d (MvPolynomial.map f p):=by
  ext e
  by_cases h:e.degree=d <;>
   simp only[coeff_homogeneousComponent,coeff_map,h,ite_true,ite_false,map_zero]
 refine Ideal.subset_span ⟨MvPolynomial.map f p,d,Ideal.mem_map_of_mem _ hp, ?_,he⟩
 exact(Finset.sup_mono (support_map_subset f p)).trans hd
private theorem mfE{k σ:Type*} [Field k][Finite σ]
  [LinearOrder σ][WellFoundedGT σ](I:Ideal (MvPolynomial σ k))
  (hI:(affineHilbertPolynomial I).natDegree≤1)(i:σ):
  (affineHilbertPolynomial (lYo I i)).natDegree=0:=by
 rcases eq_or_lt_of_le hI with h | h
 · exact lYg.lYp I h i
 · apply Nat.eq_zero_of_le_zero
   have hcut:lYq I≤lYo I i:=le_sup_left
   refine(natDegree_affineHilbertPolynomial_le_of_le hcut).trans ?_
   rw[lYg.lYx]
   omega
private abbrev mft(n:ℕ):=AlgebraicClosure (dJ1 n)
private theorem mgs{n:ℕ}(I:Ideal (dJW n))
  {x:Fin n→mft n}
  (hx:x∈zeroLocus (mft n)
   (lYq (I.map (MvPolynomial.map (algebraMap FX (dJ1 n))))))
  {i:Fin n}(hi:x i≠0):
  (fun j=>(x i)⁻¹*x j)∈zeroLocus (mft n) (lYo I i):=by
 change lYo I i≤RingHom.ker (eval₂Hom (algebraMap FX (mft n))
  (fun j=>(x i)⁻¹*x j))
 apply sup_le
 · apply Ideal.span_le.mpr
   rintro _ ⟨p,d,hp,hd,rfl⟩
   have he:=hx _ (mgj (algebraMap FX (dJ1 n)) I hp hd)
   rw[aeval_def,eval₂_map, ←IsScalarTower.algebraMap_eq] at he
   change eval₂ (algebraMap FX (mft n)) (fun j=>(x i)⁻¹*x j)
    (homogeneousComponent d p)=0
   rw[eval₂_scale _ x ((x i)⁻¹) (homogeneousComponent_isHomogeneous _ _),he,mul_zero]
 · apply Ideal.span_le.mpr
   rintro _ (rfl:_=MvPolynomial.X i-1)
   change eval₂ (algebraMap FX (mft n)) (fun j=>(x i)⁻¹*x j)
    (MvPolynomial.X i-1)=0
   rw[eval₂_sub,eval₂_X,eval₂_one,inv_mul_cancel₀ hi,sub_self]
private theorem mfH{k E σ:Type*} [Field k][Field E][Algebra k E]
  [Finite σ](J:Ideal (MvPolynomial σ k))(hJ:(affineHilbertPolynomial J).natDegree=0)
  {x:σ→E}(hx:x∈zeroLocus E J)(j:σ):IsAlgebraic k (x j):=by
 let:Module.Finite k (MvPolynomial σ k ⧸ J):=
  moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hJ
 let e:(MvPolynomial σ k ⧸ J) →ₐ[k] E:=Ideal.Quotient.liftₐ J (aeval x) hx
 have h:=(Algebra.IsIntegral.isIntegral (R:=k) (Ideal.Quotient.mk J (MvPolynomial.X j))).map e
 change IsIntegral k (aeval x (MvPolynomial.X j)) at h
 rw[aeval_X] at h
 exact h.isAlgebraic
theorem mgY{n:ℕ}(I:Ideal (dJW n))
  (hI:(affineHilbertPolynomial I).natDegree≤1):
  lYn (I.map (MvPolynomial.map (algebraMap FX (dJ1 n)))) (mgX n):=by
 classical
 have hl:(mgX n).IsHomogeneous 1:=
  (homogeneousSubmodule (Fin n) (dJ1 n) 1).sum_mem
   fun j _=>isHomogeneous_C_mul_X (mgW j) j
 apply lYg.lYR (K:=mft n) _ hl
 intro x hx hz
 funext i
 change x i=0
 by_contra hi
 let E:=mft n
 let u (j:Fin n):E:=algebraMap (dJ1 n) E (mgW j)
 have hu₀:AlgebraicIndependent FX (@mgW n):=
  (algebraicIndependent_X (Fin n) FX).map'
   (f:=IsScalarTower.toAlgHom FX (dJW n) (dJ1 n))
   (IsFractionRing.injective _ _)
 have hu:AlgebraicIndependent FX u:=
  hu₀.map' (f:=IsScalarTower.toAlgHom FX (dJ1 n) E) (algebraMap (dJ1 n) E).injective
 let A:=algebraicClosure FX E
 have hlin:LinearIndependent A u:=hu.algebraicClosure.linearIndependent
 have hb:=mgs I hx hi
 let b (j:Fin n):A:=⟨(x i)⁻¹*x j,mem_algebraicClosure_iff.mpr
  (mfH _ (mfE I hI i) hb j)⟩
 have hsum: ∑j,u j*x j=0:=by
  simpa only[mgX,map_sum,map_mul,aeval_C,aeval_X,u] using hz
 have hs: ∑j,b j•u j=0:=by
  change ∑j,((x i)⁻¹*x j)*u j=0
  simp_rw [mul_assoc,mul_comm (x _) (u _)]
  rw[←Finset.mul_sum,hsum,mul_zero]
 have hzero:=(Fintype.linearIndependent_iff.mp hlin b hs) i
 have hbi:(x i)⁻¹*x i=(0:E):=congrArg Subtype.val hzero
 rw[inv_mul_cancel₀ hi] at hbi
 exact one_ne_zero hbi
end
section
open scoped dJQ
private def mgv{n:ℕ}(B:Ideal (dHi n)):Ideal (dJW n):=
 B.comap (dK5 n)
private theorem mgw{n:ℕ}(B:Ideal (dHi n)):
  (affineHilbertPolynomial (mgv B)).natDegree ≤
   (affineHilbertPolynomial B).natDegree:=by
 let f:dJW n →ₐ[FX] dHi n:=MvPolynomial.rename Sum.inr
 let g:(dJW n ⧸ mgv B) →ₐ[FX] Base B:=
  Ideal.quotientMapₐ B f le_rfl
 exact natDegree_affineHilbertPolynomial_le_of_injective g
  (Ideal.quotientMap_injective (I:=B) (f:=f.toRingHom))
private abbrev mfQ{n:ℕ}(B:Ideal (dHi n)):
  Ideal (MvPolynomial (Fin n) (dJ1 n)):=
 (mgv B).map (MvPolynomial.map (algebraMap FX (dJ1 n)))
private def mfK{n:ℕ}(B:Ideal (dHi n)):
  (MvPolynomial (Fin n) (dJ1 n) ⧸ mfQ B) →ₐ[dJ1 n]
   dJJ B:=by
 apply Ideal.Quotient.liftₐ _ (dK3 B)
 change mfQ B≤RingHom.ker (dK3 B).toRingHom
 apply Ideal.map_le_iff_le_comap.mpr
 intro q hq
 have hq':dK5 n q∈B:=hq
 change dK3 B (MvPolynomial.map (algebraMap FX (dJ1 n)) q)=0
 rw[dK4 B,Ideal.Quotient.eq_zero_iff_mem.mpr hq',map_zero]
private theorem mfN{n:ℕ}(B:Ideal (dHi n)):
  mfK B (Ideal.Quotient.mk (mfQ B) (mgX n)) =
   dKF B:=by
 change dK3 B (mgX n)=dKF B
 unfold mgX dKF
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro i _
 simp only[map_mul,dK3,aeval_C,aeval_X,mgW]
 exact(Algebra.smul_def (A:=dJJ B) _ _).symm
private theorem mgk{n:ℕ}(B:Ideal (dHi n))(d:ℕ):
  (quotientDegreeLE (mfQ B) d).map (mfK B).toLinearMap =
   dK2 B d:=by
 rw[quotientDegreeLE, ←Submodule.map_comp,dK2]
 congr 1
private theorem mgz{F A:Type} [Field F][CommRing A][Algebra F A]
  (a:A)(W:Submodule F A)(k:ℕ):dLd a W k≤dLd a W (k+1):=by
 induction k with
 | zero=>exact le_sup_left
 | succ k ih=>
  exact sup_le_sup le_rfl (Submodule.map_mono ih)
private theorem mfu{F A:Type} [Field F][CommRing A][Algebra F A]
  (a:A)(W:Submodule F A)(k:ℕ){x y:A}
  (hx:x∈dLd a W k)(hy:y∈dLd a W k):
  x+a*y∈dLd a W (k+1):=by
 refine Submodule.add_mem _ (mgz a W k hx) ?_
 change a*y∈W⊔(dLd a W k).map (LinearMap.mulLeft F a)
 exact Submodule.mem_sup.mpr ⟨0,W.zero_mem,a*y,⟨y,hy,rfl⟩,zero_add _⟩
private theorem mgl{F A σ:Type} [Field F][CommRing A][Algebra F A]
  {I:Ideal (MvPolynomial σ F)}{ℓ:MvPolynomial σ F}
  (φ:(MvPolynomial σ F ⧸ I) →ₐ[F] A)(h:lYn I ℓ):
  ∃D:ℕ, ∀k:ℕ,(quotientDegreeLE I (D+k)).map φ.toLinearMap ≤
   dLd (φ (Ideal.Quotient.mk I ℓ)) ((quotientDegreeLE I D).map φ.toLinearMap) k:=by
 obtain⟨D,hD⟩:=h
 refine⟨D, ?_⟩
 intro k
 induction k with
 | zero=>exact le_rfl
 | succ k ih=>
  intro z hz
  obtain⟨w,hw,rfl⟩:=Submodule.mem_map.mp hz
  obtain⟨x,hx,y,hy,hxy⟩:=hD (D+k) (Nat.le_add_right D k) w hw
  change φ w∈_
  rw[hxy,map_add,map_mul]
  exact mfu _ _ _
   (ih (Submodule.mem_map_of_mem hx)) (ih (Submodule.mem_map_of_mem hy))
theorem proof:dJQ.c1:=by
 intro n B _ hdim
 have h:=mgY (mgv B) ((mgw B).trans hdim)
 obtain⟨D,hD⟩:=mgl (mfK B) h
 refine⟨D,fun k=> ?_⟩
 simpa only[mgk,mfN] using hD k
end
end
end mfn
section
namespace dJS
noncomputable section
open K1 a6C dHt MvPolynomial
open dJT (dKp)
open scoped Polynomial BigOperators
variable{n:ℕ}
private abbrev incl:=algebraMap (Polynomial L) FX
theorem mfL(S:(Polynomial K)):(S.map dLt).eval center=atX S:=by
 rw[Polynomial.eval_map]
 change S.eval₂ (incl.comp (Polynomial.C.comp (algebraMap K L))) (incl Polynomial.X) =
  incl (S.map (algebraMap K L))
 rw[←Polynomial.hom_eval₂, ←Polynomial.eval₂_map,Polynomial.eval₂_C_X]
theorem factorial_ne_zero{i:ℕ}(hi:i<p):(i.factorial:FX)≠0:=by
 let:CharP FX p:=charP_of_injective_ringHom dLt.injective p
 induction i with
 | zero=>simp
 | succ i ih=>
  have hc:((i+1:ℕ):FX)≠0:=by
   intro h
   exact(not_le_of_gt hi) (Nat.le_of_dvd (Nat.succ_pos i) ((CharP.cast_eq_zero_iff FX p _).mp h))
  simpa only[Nat.factorial_succ,Nat.cast_mul] using mul_ne_zero hc (ih (Nat.lt_of_succ_lt hi))
end
end dJS
end
end
namespace mfo
noncomputable section
section
open a6C dHs Polynomial
abbrev GenericClosure:=AlgebraicClosure SeedField
def toGenericClosure:Seeds →+* GenericClosure:=
 (algebraMap SeedField GenericClosure).comp (algebraMap Seeds SeedField)
def mfZ(y v:GenericClosure):dJB →+* GenericClosure:=
 MvPolynomial.eval₂Hom (algebraMap FX GenericClosure)
  ![algebraMap SeedField GenericClosure (dHs.dIt 0),
   algebraMap SeedField GenericClosure (dHs.dIt 1),y,v]
def mfY(a b:GenericClosure):dJB →+* GenericClosure:=
 MvPolynomial.eval₂Hom (algebraMap FX GenericClosure)
  ![a,b,algebraMap SeedField GenericClosure (dHs.dIt 0),
   algebraMap SeedField GenericClosure (dHs.dIt 1)]
def lEX(I:Ideal dJB)(y v:GenericClosure):Prop:=
 RingHom.ker (mfZ y v)=I
def mfs(I:Ideal dJB):Prop:=
 ∃a b,RingHom.ker (mfY a b)=I ∧
  IsSeparable SeedField a∧IsSeparable SeedField b
def mfl(I:Ideal dJB)(P:Jet)(m:ℕ):Prop:=
 ∀a b:ℕ,a+b< m →
  toJet (lF7 0 a (lF7 1 b P))∈I
def lFs(P:Jet):Polynomial (Polynomial GenericClosure):=
 P.map (Polynomial.mapRingHom toGenericClosure)
def mfk(P:Jet)(y v:GenericClosure)(m:ℕ):Prop:=
 ∀a b:ℕ,a+b< m →
  (hasseDeriv a ((hasseDeriv b (lFs P)).eval (C v))).eval y=0
end
section
open K1 a6C dHs Polynomial
def c2:Prop:=
 ∀(I:Ideal dJB),mfs I →
  ∀(P:Jet) (m:ℕ),m<p→mfl I P m →
  ∀y v,lEX I y v→mfk P y v m
end
end
end mfo
section
set_option autoImplicit false
namespace mfp
noncomputable section
open K1 a6C dHs mfo
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev lNJ:=MvPolynomial (Fin 2) Seeds
private def mfF(e:Fin 4 ≃ Fin 2 ⊕ Fin 2):dJB ≃+* lNJ:=
 ((MvPolynomial.renameEquiv FX e).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private abbrev lPA:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private abbrev lOH:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 (finSumFinEquiv (m:=2) (n:=2)).symm
private theorem mfG(e:Fin 4 ≃ Fin 2 ⊕ Fin 2):
  (algebraMap lNJ lEH).comp (mfF e).toRingHom =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
    (Sum.elim MvPolynomial.X (fun i=>MvPolynomial.C (dIt i)) ∘ e):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[mfF]
   rfl
 · intro i
   rw[RingHom.comp_apply,MvPolynomial.eval₂Hom_X',Function.comp_apply]
   change algebraMap lNJ lEH
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
     (MvPolynomial.renameEquiv FX e (MvPolynomial.X i)))=_
   rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,MvPolynomial.algebraMap_def]
   cases e i<;>simp[dIt]
theorem dYC:lFP =
  (algebraMap lNJ lEH).comp (mfF lPA).toRingHom:=by
 rw[mfG]
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[lFP,MvPolynomial.eval₂Hom_C]
 · intro i
   simp only[lFP,MvPolynomial.eval₂Hom_X',Function.comp_apply]
   fin_cases i<;>rfl
theorem lTu:lFO =
  (algebraMap lNJ lEH).comp (mfF lOH).toRingHom:=by
 rw[mfG]
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[lFO,MvPolynomial.eval₂Hom_C]
 · intro i
   simp only[lFO,MvPolynomial.eval₂Hom_X',Function.comp_apply]
   fin_cases i<;>rfl
private theorem lWK(E:Type)[Field E][Algebra SeedField E]
  [Module.Finite SeedField E](hsize:Module.finrank SeedField E<p)(x:E):
  IsSeparable SeedField x:=by
 let:CharP SeedField p:=charP_of_injective_ringHom
  ((algebraMap FX SeedField).comp dLt).injective p
 have hx:IsIntegral SeedField x:=Algebra.IsIntegral.isIntegral x
 let f:=minpoly SeedField x
 have hpos:0<f.natDegree:=minpoly.natDegree_pos hx
 have hlt:f.natDegree<p:=(minpoly.natDegree_le x).trans_lt hsize
 have hcast:(f.natDegree:SeedField)≠0:=by
  intro h
  exact(not_le_of_gt hlt) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff SeedField p _).mp h))
 change f.Separable
 apply(Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hx)).2
 intro hzero
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hpos.ne'
 apply hcast
 have hcoeff:=congrArg (fun q:Polynomial SeedField=>q.coeff n) hzero
 change f.derivative.coeff n=(0:Polynomial SeedField).coeff n at hcoeff
 have hmonic:f.coeff f.natDegree=1:=(minpoly.monic hx).leadingCoeff
 rw[hn] at hmonic
 rw[Polynomial.coeff_derivative,Polynomial.coeff_zero, ←Nat.cast_succ,
  ←hn,hmonic,one_mul] at hcoeff
 exact hcoeff
theorem mfS(g:dJB →+* lEH)(e:dJB ≃+* lNJ)
  (hg:g=(algebraMap lNJ lEH).comp e.toRingHom)
  (I:Ideal dJB)(hI:I.IsPrime)[Module.Finite SeedField (lEH ⧸ I.map g)]
  (hpos:0<Module.finrank SeedField (lEH ⧸ I.map g))
  (hsize:Module.finrank SeedField (lEH ⧸ I.map g)<p):
  ∃f:lEH →ₐ[SeedField] GenericClosure,
   RingHom.ker (f.toRingHom.comp g)=I∧ ∀x,IsSeparable SeedField (f x):=by
 let S:Submonoid lNJ:=(nonZeroDivisors Seeds).map MvPolynomial.C
 let J:Ideal lEH:=I.map g
 let I':Ideal lNJ:=I.map e.toRingHom
 have hJ:J=I'.map (algebraMap lNJ lEH):=by
  rw[Ideal.map_map, ←hg]
 have hI':I'.IsPrime:=by
  change (I.map (e:dJB →+* lNJ)).IsPrime
  rw[Ideal.map_comap_of_equiv e]
  exact hI.comap _
 have hproper:J≠ ⊤ := by
  intro ht
  let:Subsingleton (lEH ⧸ J):=Ideal.Quotient.subsingleton_iff.mpr ht
  exact hpos.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (lEH ⧸ J))
 have hd:Disjoint (S:Set lNJ) (I':Set lNJ):=
  (IsLocalization.map_algebraMap_ne_top_iff_disjoint S lEH I').mp (hJ ▸ hproper)
 have hcontract:(I'.map (algebraMap lNJ lEH)).comap
   (algebraMap lNJ lEH)=I':=
  IsLocalization.under_map_of_isPrime_disjoint S lEH hI' hd
 let:J.IsPrime:=hJ ▸ IsLocalization.isPrime_of_isPrime_disjoint S lEH I' hI' hd
 let:Field (lEH ⧸ J):=fieldOfFiniteDimensional SeedField _
 let:Module.IsTorsionFree SeedField (lEH ⧸ J):=
  DivisionSemiring.to_moduleIsTorsionFree
 let emb:(lEH ⧸ J) →ₐ[SeedField] GenericClosure:=IsAlgClosed.lift
 refine⟨emb.comp (Ideal.Quotient.mkₐ SeedField J), ?_, ?_⟩
 · change RingHom.ker (emb.toRingHom.comp ((Ideal.Quotient.mk J).comp g))=I
   rw[RingHom.ker_comp_of_injective _ emb.injective, ←RingHom.comap_ker,Ideal.mk_ker,
    hg, ←Ideal.comap_comap,hJ,hcontract]
   exact Ideal.comap_map_of_bijective _ e.bijective
 · intro x
   exact(lWK (lEH ⧸ J) hsize (Ideal.Quotient.mk J x)).map
    emb emb.injective
theorem mgM(f:lEH →ₐ[SeedField] GenericClosure):
  mfZ (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) =
   f.toRingHom.comp lFP:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[mfZ,lFP,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   change algebraMap FX GenericClosure c =
    f (algebraMap SeedField lEH (algebraMap FX SeedField c))
   rw[f.commutes, ←IsScalarTower.algebraMap_apply FX SeedField GenericClosure]
 · intro i
   fin_cases i<;>simp[mfZ,lFP, ←MvPolynomial.algebraMap_eq]
theorem mge(f:lEH →ₐ[SeedField] GenericClosure):
  mfY (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) =
   f.toRingHom.comp lFO:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[mfY,lFO,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   change algebraMap FX GenericClosure c =
    f (algebraMap SeedField lEH (algebraMap FX SeedField c))
   rw[f.commutes, ←IsScalarTower.algebraMap_apply FX SeedField GenericClosure]
 · intro i
   fin_cases i<;>simp[mfY,lFO, ←MvPolynomial.algebraMap_eq]
end
end mfp
end
namespace mfq
noncomputable section
section
open a6C dHs mfo
open scoped BigOperators nonZeroDivisors
private abbrev Dual:=TrivSqZeroExt GenericClosure GenericClosure
private def d4o(j:Fin 2):Seeds →+* Dual:=
 MvPolynomial.eval₂Hom
  ((TrivSqZeroExt.inlHom GenericClosure GenericClosure).comp (algebraMap FX GenericClosure))
  (fun i=>⟨algebraMap SeedField GenericClosure (dIt i),if i=j then 1 else 0⟩)
private abbrev residue:Dual →+* GenericClosure:=
 (TrivSqZeroExt.fstHom GenericClosure GenericClosure GenericClosure).toRingHom
private theorem mfB(j:Fin 2)(x:FX):
  d4o j (MvPolynomial.C x)=TrivSqZeroExt.inl (algebraMap FX GenericClosure x):=
 MvPolynomial.eval₂Hom_C _ _ _
private theorem mfC(i j:Fin 2):
  d4o j (MvPolynomial.X i) =
   ⟨algebraMap SeedField GenericClosure (dIt i),if i=j then 1 else 0⟩:=
 MvPolynomial.eval₂Hom_X' _ _ _
private theorem mgC(j:Fin 2):
  residue.comp (d4o j)=toGenericClosure:=by
 apply MvPolynomial.ringHom_ext
 · intro x
   rw[RingHom.comp_apply,mfB]
   change algebraMap FX GenericClosure x =
    algebraMap SeedField GenericClosure (algebraMap Seeds SeedField (algebraMap FX Seeds x))
   exact(IsScalarTower.algebraMap_apply FX Seeds GenericClosure x).trans
    (IsScalarTower.algebraMap_apply Seeds SeedField GenericClosure _)
 · intro i
   rw[RingHom.comp_apply,mfC]
   rfl
private theorem mfD(j:Fin 2)(s:Seeds⁰):IsUnit (d4o j s):=by
 apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
 apply isUnit_iff_ne_zero.mpr
 change residue (d4o j s)≠0
 rw[←RingHom.comp_apply,mgC]
 have hi:Function.Injective toGenericClosure:=
  (algebraMap SeedField GenericClosure).injective.comp (IsFractionRing.injective Seeds SeedField)
 intro hz
 exact nonZeroDivisors.ne_zero s.property (hi (hz.trans (map_zero toGenericClosure).symm))
private def mfy(j:Fin 2):SeedField →+* Dual:=
 IsLocalization.lift (mfD j)
private theorem mgB(j:Fin 2):
  residue.comp (mfy j)=algebraMap SeedField GenericClosure:=by
 apply IsLocalization.ringHom_ext Seeds⁰
 apply RingHom.ext
 intro s
 simp only[RingHom.comp_apply,mfy,IsLocalization.lift_eq]
 change residue (d4o j s)=toGenericClosure s
 exact DFunLike.congr_fun (mgC j) s
private theorem mfz(j:Fin 2)(x:FX):
  mfy j (algebraMap FX SeedField x) =
   TrivSqZeroExt.inl (algebraMap FX GenericClosure x):=by
 rw[IsScalarTower.algebraMap_apply FX Seeds SeedField,mfy,IsLocalization.lift_eq]
 exact mfB j x
private theorem mfA(i j:Fin 2):
  mfy j (dIt i) =
   ⟨algebraMap SeedField GenericClosure (dIt i),if i=j then 1 else 0⟩:=by
 rw[show mfy j (dIt i)=d4o j (MvPolynomial.X i) from
  IsLocalization.lift_eq (mfD j) _]
 exact mfC i j
private theorem dO1(a b:GenericClosure)
  (ha:IsSeparable SeedField a)(hb:IsSeparable SeedField b)(j:Fin 2):
  ∃e:dJB →+* Dual,residue.comp e=mfY a b ∧
   (∀x,e (MvPolynomial.C x)=TrivSqZeroExt.inl (algebraMap FX GenericClosure x)) ∧
   (e (MvPolynomial.X 2)).snd=(if j=0 then 1 else 0) ∧
   (e (MvPolynomial.X 3)).snd=(if j=1 then 1 else 0) ∧
   RingHom.ker (mfY a b)≤RingHom.ker e:=by
 let E:=separableClosure SeedField GenericClosure
 let a':E:=⟨a,ha⟩
 let b':E:=⟨b,hb⟩
 let:Algebra SeedField Dual:=(mfy j).toAlgebra
 let red:Dual →ₐ[SeedField] GenericClosure:=
  { residue with commutes':=fun x=>DFunLike.congr_fun (mgB j) x }
 have hred:Function.Surjective red:=fun x=>⟨TrivSqZeroExt.inl x,rfl⟩
 have hnil:IsNilpotent (RingHom.ker red.toRingHom):=
  ⟨2,TrivSqZeroExt.kerIdeal_sq GenericClosure GenericClosure⟩
 let:Algebra.FormallyEtale SeedField E:=Algebra.FormallyEtale.of_isSeparable _ _
 let ext:E →ₐ[SeedField] Dual:=
  Algebra.FormallySmooth.liftOfSurjective E.val red hred hnil
 have hext (x:E):residue (ext x)=E.val x:=
  Algebra.FormallySmooth.liftOfSurjective_apply E.val red hred hnil x
 let point:dJB →+* E:=
  MvPolynomial.eval₂Hom (algebraMap FX E)
   ![a',b',algebraMap SeedField E (dHs.dIt 0),algebraMap SeedField E (dHs.dIt 1)]
 have hpoint:E.val.toRingHom.comp point=mfY a b:=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp[point,mfY]
  · intro i
    fin_cases i<;>simp[point,mfY,a',b']
 refine⟨ext.toRingHom.comp point, ?_, ?_, ?_, ?_, ?_⟩
 · apply RingHom.ext
   intro Q
   exact(hext (point Q)).trans (DFunLike.congr_fun hpoint Q)
 · intro x
   change ext (point (MvPolynomial.C x))=_
   rw[show point (MvPolynomial.C x)=algebraMap FX E x from MvPolynomial.eval₂Hom_C ..,
    IsScalarTower.algebraMap_apply FX SeedField E,AlgHom.commutes]
   exact mfz j x
 · change (ext (point (MvPolynomial.X 2))).snd=_
   rw[show point (MvPolynomial.X 2)=algebraMap SeedField E (dHs.dIt 0) by simp[point],
    AlgHom.commutes]
   change (mfy j (dHs.dIt 0)).snd=_
   rw[mfA]
   simp[eq_comm]
 · change (ext (point (MvPolynomial.X 3))).snd=_
   rw[show point (MvPolynomial.X 3)=algebraMap SeedField E (dHs.dIt 1) by simp[point],
    AlgHom.commutes]
   change (mfy j (dHs.dIt 1)).snd=_
   rw[mfA]
   simp[eq_comm]
 · intro Q hQ
   rw[RingHom.mem_ker] at hQ ⊢
   have hp:E.val (point Q)=0:=(DFunLike.congr_fun hpoint Q).trans hQ
   change ext (point Q)=0
   rw[E.val.injective (hp.trans (map_zero E.val).symm),map_zero]
private theorem chain(e:dJB →+* Dual)(g:dJB →+* GenericClosure)
  (hg:residue.comp e=g)
  (hc:∀x,e (MvPolynomial.C x)=TrivSqZeroExt.inl (algebraMap FX GenericClosure x))
  (Q:dJB):
  (e Q).snd= ∑i:Fin 4,g (MvPolynomial.pderiv i Q)*(e (MvPolynomial.X i)).snd:=by
 have hf (P:dJB):(e P).fst=g P:=DFunLike.congr_fun hg P
 induction Q using MvPolynomial.induction_on with
 | C x=>simp[hc]
 | add P Q hP hQ=>simp[hP,hQ,add_mul,Finset.sum_add_distrib]
 | mul_X P j hP=>
   simp only[map_mul,TrivSqZeroExt.snd_mul,hf,hP,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,MvPolynomial.pderiv_mul,
    map_add,add_mul,Finset.sum_add_distrib, ←Finset.mul_sum,mul_assoc]
   have hs:(∑i:Fin 4,
     g (MvPolynomial.pderiv i (MvPolynomial.X j))*(e (MvPolynomial.X i)).snd) =
     (e (MvPolynomial.X j)).snd:=by
    rw[Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp[MvPolynomial.pderiv_X_of_ne hij.symm]
    · simp
   rw[hs]
   rw[add_comm]
   congr 1
   rw[Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   ring
theorem mg6{I:Ideal dJB}(hI:mfs I)
  {Q:dJB}(hQ:Q∈I)(h0:MvPolynomial.pderiv 0 Q∈I)
  (h1:MvPolynomial.pderiv 1 Q∈I):
  MvPolynomial.pderiv 2 Q∈I∧MvPolynomial.pderiv 3 Q∈I:=by
 obtain⟨a,b,hker,ha,hb⟩:=hI
 subst I
 let g:=mfY a b
 have hzero (j:Fin 2):
   (if j=0 then g (MvPolynomial.pderiv 2 Q) else 0) +
    (if j=1 then g (MvPolynomial.pderiv 3 Q) else 0)=0:=by
  obtain⟨e,he,hC,h2,h3,hker⟩:=dO1 a b ha hb j
  have key:=chain e g he hC Q
  rw[RingHom.mem_ker.mp (hker hQ)] at key
  rw[Fin.sum_univ_four] at key
  rw[RingHom.mem_ker.mp h0,RingHom.mem_ker.mp h1,h2,h3] at key
  fin_cases j<;>simpa using key.symm
 exact⟨RingHom.mem_ker.mpr (by simpa using hzero 0),
  RingHom.mem_ker.mpr (by simpa using hzero 1)⟩
end
section
open K1 a6C dHs mfo Polynomial
abbrev mfJ(i:Fin 4):dJB→dJB:=MvPolynomial.pderiv i
private theorem derivative_eval{R:Type*} [CommRing R]
  (f:dJB →+* (Polynomial R))(i:Fin 4)
  (hC:∀x,derivative (f (MvPolynomial.C x))=0)
  (hX:∀j,derivative (f (MvPolynomial.X j))=f (mfJ i (MvPolynomial.X j))):
  Function.Semiconj f (mfJ i) derivative:=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C x=>simp[mfJ,hC]
 | add P Q hP hQ=>
  simpa only[mfJ,map_add,derivative_add] using congrArg₂ (· + ·) hP hQ
 | mul_X P j hP=>
  simp only[mfJ,MvPolynomial.pderiv_mul,map_add,map_mul,derivative_mul,hP,hX]
def mgL(i:Fin 2):Fin 4:=Fin.castLE (by decide) i
private def translation(i:Fin 4):dJB →+* (Polynomial dJB):=
 MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
  (fun j=>C (MvPolynomial.X j:dJB)+if j=i then Polynomial.X (R:=dJB) else 0)
private theorem mhj(i:Fin 4)(Q:dJB):
  (translation i Q).coeff 0=Q:=by
 have h:(evalRingHom (0:dJB)).comp (translation i)=RingHom.id dJB:=by
  apply MvPolynomial.ringHom_ext
  · simp[translation]
  · intro j
    by_cases hj:j=i<;>simp[translation,hj]
 rw[coeff_zero_eq_eval_zero]
 exact DFunLike.congr_fun h Q
private theorem mhg(i:Fin 4):
  Function.Semiconj (translation i) (mfJ i) derivative:=by
 apply derivative_eval
 · simp[translation]
 · intro j
   by_cases h:j=i<;>simp[translation,mfJ,h]
private def lWs:Seeds →+* dJB:=dLk.comp dLl
private theorem me8(k:Fin 3):
  dLk (MvPolynomial.X k)=MvPolynomial.X (Fin.castLE (by decide) k):=by
 simp[dLk]
private theorem toJet_sum(P:Jet):
  toJet P=P.sum fun j g=>
   (g.sum fun k c=>lWs c*MvPolynomial.X 2^k)*MvPolynomial.X 3^j:=by
 simp only[toJet,toRoot,coe_eval₂RingHom,eval₂_eq_sum,RingHom.comp_apply,
  Polynomial.sum,map_sum,map_mul,map_pow,lWs,me8]
 rfl
private theorem mhh(i:Fin 2)(c:Seeds):
  translation (mgL i) (lWs c)=(lGj i c).map lWs:=by
 have h:(translation (mgL i)).comp lWs =
   (mapRingHom lWs).comp (lGj i):=by
  apply MvPolynomial.ringHom_ext
  · simp[translation,lGj,lWs,dLk,dLl]
  · intro j
    fin_cases i<;>fin_cases j <;>
     simp[translation,lGj,lWs,dLk,dLl,mgL]
 exact DFunLike.congr_fun h c
private theorem mhi(i:Fin 2)(r:ℕ)(P:Jet):
  (translation (mgL i) (toJet P)).coeff r=toJet (lF7 i r P):=by
 have hY:translation (mgL i) (MvPolynomial.X 2)=C (MvPolynomial.X 2):=by
  fin_cases i<;>simp[translation,mgL]
 have hV:translation (mgL i) (MvPolynomial.X 3)=C (MvPolynomial.X 3):=by
  fin_cases i<;>simp[translation,mgL]
 have hYpow (k:ℕ):
   translation (mgL i) (MvPolynomial.X 2^k)=C (MvPolynomial.X 2^k):=by
  rw[map_pow,hY, ←C_pow]
 have hVpow (j:ℕ):
   translation (mgL i) (MvPolynomial.X 3^j)=C (MvPolynomial.X 3^j):=by
  rw[map_pow,hV, ←C_pow]
 have hm (j k:ℕ) (c:Seeds):
   toJet (monomial j (monomial k c))=lWs c*MvPolynomial.X 2^k *
    MvPolynomial.X 3^j:=by
  simp[toJet,toRoot,eval₂_monomial,lWs,me8]
 conv_lhs=>rw[toJet_sum]
 simp only[lF7,Polynomial.sum,map_sum,map_mul,hm,hYpow,hVpow,
  finsetSum_coeff,coeff_mul_C,mhh,coeff_map,Finset.sum_mul]
theorem mgT(i:Fin 2)(r:ℕ)(P:Jet):
  (mfJ (mgL i))^[r] (toJet P)=r.factorial•toJet (lF7 i r P):=by
 have h:=(mhg (mgL i)).iterate_right r (toJet P)
 have hc:=congrArg (fun Q:(Polynomial dJB)=>Q.coeff 0) h
 simpa only[mhj,coeff_iterate_derivative,Nat.zero_add,
  Nat.descFactorial_self,mhi] using hc
private def mhn(v:GenericClosure):dJB →+* (Polynomial GenericClosure):=
 MvPolynomial.eval₂Hom (C.comp (algebraMap FX GenericClosure))
  ![C (algebraMap SeedField GenericClosure (dHs.dIt 0)),
   C (algebraMap SeedField GenericClosure (dHs.dIt 1)),Polynomial.X,C v]
private def mhk:dJB →+* Polynomial (Polynomial GenericClosure):=
 MvPolynomial.eval₂Hom (C.comp (C.comp (algebraMap FX GenericClosure)))
  ![C (C (algebraMap SeedField GenericClosure (dHs.dIt 0))),
   C (C (algebraMap SeedField GenericClosure (dHs.dIt 1))),C (Polynomial.X (R:=GenericClosure)),Polynomial.X]
private theorem mho(v:GenericClosure):
  Function.Semiconj (mhn v) (mfJ 2) derivative:=by
 apply derivative_eval
 · simp[mhn]
 · intro j
   fin_cases j<;>simp[mhn,mfJ,MvPolynomial.pderiv_X]
private theorem mhl:
  Function.Semiconj mhk (mfJ 3) derivative:=by
 apply derivative_eval
 · simp[mhk]
 · intro j
   fin_cases j<;>simp[mhk,mfJ,MvPolynomial.pderiv_X]
private theorem mfP(y v:GenericClosure):
  (evalRingHom y).comp (mhn v)=mfZ y v:=by
 apply MvPolynomial.ringHom_ext
 · simp[mhn,mfZ]
 · intro j
   fin_cases j<;>simp[mhn,mfZ]
private theorem mfO(v:GenericClosure):
  (evalRingHom (C v)).comp mhk=mhn v:=by
 apply MvPolynomial.ringHom_ext
 · simp[mhn,mhk]
 · intro j
   fin_cases j<;>simp[mhn,mhk]
private theorem mhm(P:Jet):mhk (toJet P)=lFs P:=by
 have hs:mhk.comp lWs=C.comp (C.comp toGenericClosure):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp[mhk,lWs,dLk,dLl,toGenericClosure,
     ←IsScalarTower.algebraMap_apply]
    exact IsScalarTower.algebraMap_apply FX Seeds GenericClosure x
  · intro j
    fin_cases j<;>simp[mhk,lWs,dLk,dLl,toGenericClosure,dIt]
 have hy:mhk.comp (dLk.comp toRoot)=C.comp (mapRingHom toGenericClosure):=by
  apply Polynomial.ringHom_ext
  · intro c
    change mhk (dLk (toRoot (C c)))=_
    simpa[toRoot,lWs] using DFunLike.congr_fun hs c
  · simp[toRoot,mhk,me8]
 change mhk (P.eval₂ (dLk.comp toRoot) (MvPolynomial.X 3))=_
 rw[Polynomial.hom_eval₂,hy,show mhk (MvPolynomial.X 3)=Polynomial.X by simp[mhk]]
 rfl
theorem mfM(P:Jet)(a b:ℕ)(y v:GenericClosure):
  mfZ y v ((mfJ 2)^[a] ((mfJ 3)^[b] (toJet P))) =
   a.factorial•b.factorial •
    (hasseDeriv a ((hasseDeriv b (lFs P)).eval (C v))).eval y:=by
 rw[←mfP,RingHom.comp_apply,
  (mho v).iterate_right a,
  ←mfO,RingHom.comp_apply,
  mhl.iterate_right b,mhm]
 rw[←factorial_smul_hasseDeriv, ←factorial_smul_hasseDeriv]
 simp only[LinearMap.coe_smul,Pi.smul_apply,map_nsmul,coe_evalRingHom]
 exact smul_comm _ _ _
end
end
end mfq
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
namespace mfr
noncomputable section
open a6C lER dHs Polynomial
local notation "SF" => lER.SeedField
def mga:Seeds ≃+* lEN:=
 ((MvPolynomial.renameEquiv FX (Equiv.swap (0:Fin 2) 1)).trans
  (MvPolynomial.finSuccEquiv FX 1)).toRingEquiv.trans
  (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingEquiv)
private theorem mgb(x:FX):
  mga (MvPolynomial.C x)=C (C x):=by
 change (MvPolynomial.finSuccEquiv FX 1
  (MvPolynomial.rename (Equiv.swap (0:Fin 2) 1) (MvPolynomial.C x))).map
   (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom=_
 simp[MvPolynomial.finSuccEquiv_apply]
private theorem mgc:
  mga (MvPolynomial.X 0)=C (Polynomial.X (R:=FX)):=by
 change (MvPolynomial.finSuccEquiv FX 1
  (MvPolynomial.rename (Equiv.swap (0:Fin 2) 1) (MvPolynomial.X 0))).map
   (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom=_
 rw[MvPolynomial.rename_X,Equiv.swap_apply_left]
 rw[show(1:Fin 2)=(0:Fin 1).succ from rfl,MvPolynomial.finSuccEquiv_X_succ]
 simp
private theorem mgd:
  mga (MvPolynomial.X 1)=Polynomial.X:=by
 change (MvPolynomial.finSuccEquiv FX 1
  (MvPolynomial.rename (Equiv.swap (0:Fin 2) 1) (MvPolynomial.X 1))).map
   (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom=_
 rw[MvPolynomial.rename_X,Equiv.swap_apply_right,MvPolynomial.finSuccEquiv_X_zero,map_X]
def mfW:JetField ≃+* SF:=
 IsFractionRing.ringEquivOfRingEquiv (A:=lEN) (K:=JetField)
  (B:=Seeds) (L:=SF) mga.symm
private abbrev toJetField:=algebraMap lEN JetField
private abbrev toSeedField:Seeds →+* SF:=algebraMap Seeds SF
private theorem mfX(x:lEN):
  mfW (toJetField x)=toSeedField (mga.symm x):=
 IsFractionRing.ringEquivOfRingEquiv_algebraMap (A:=lEN) (K:=JetField)
  (B:=Seeds) (L:=SF) mga.symm x
set_option backward.isDefEq.respectTransparency true
private theorem mgh{T:Type*} [CommSemiring T]{g h:Jet →+* T}
  (hc:∀x:FX,g (C (C (MvPolynomial.C x)))=h (C (C (MvPolynomial.C x))))
  (hs:∀i:Fin 2,g (C (C (MvPolynomial.X i)))=h (C (C (MvPolynomial.X i))))
  (hy:g (C (Polynomial.X (R:=Seeds)))=h (C (Polynomial.X (R:=Seeds))))
  (hv:g Polynomial.X=h Polynomial.X):g=h:=by
 apply Polynomial.ringHom_ext' _ hv
 apply Polynomial.ringHom_ext' _ hy
 exact MvPolynomial.ringHom_ext (fun x=>hc x) (fun i=>hs i)
@[simp] theorem toJet_C (x:FX):
  toJet (C (C (MvPolynomial.C x)))=MvPolynomial.C x:=by
 simp[toJet,toRoot,dLk,dLl]
@[simp] theorem toJet_seed (i:Fin 2):
  toJet (C (C (MvPolynomial.X i)))=MvPolynomial.X (Fin.castLE (by decide) i):=by
 fin_cases i<;>simp[toJet,toRoot,dLk,dLl]
@[simp] theorem toJet_y:
  toJet (C (Polynomial.X (R:=Seeds)))=MvPolynomial.X 2:=by
 simp[toJet,toRoot,dLk]
@[simp] theorem toJet_v:
  toJet (Polynomial.X (R:=Equation))=MvPolynomial.X 3:=by
 simp[toJet]
private theorem toJet_surjective:Function.Surjective toJet:=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C x=>exact⟨C (C (MvPolynomial.C x)),toJet_C x⟩
 | add P Q hP hQ=>
  obtain⟨P',rfl⟩:=hP
  obtain⟨Q',rfl⟩:=hQ
  exact⟨P'+Q',map_add _ _ _⟩
 | mul_X P i hP=>
  obtain⟨P',rfl⟩:=hP
  have hX:∃j,toJet j=MvPolynomial.X i:=by
   fin_cases i
   · exact⟨_,toJet_seed 0⟩
   · exact⟨_,toJet_seed 1⟩
   · exact⟨_,toJet_y⟩
   · exact⟨_,toJet_v⟩
  obtain⟨j,hj⟩:=hX
  exact⟨P'*j,by rw[map_mul,hj]⟩
theorem mgK(x:FX):
  lF6 (MvPolynomial.C x)=algebraMap FX lE9 x:=by
 change algebraMap SF lE9 (algebraMap Seeds SF (algebraMap FX Seeds x))=_
 rw[←IsScalarTower.algebraMap_apply Seeds SF lE9,
  ←IsScalarTower.algebraMap_apply FX Seeds lE9]
theorem mgP(y v:lE9):
  (mfo.mfZ y v).comp toJet=lF5 y v:=by
 apply mgh
 · intro x
   simp[mfo.mfZ,lF5,mgK]
 · intro i
   fin_cases i <;>
    simp[mfo.mfZ,lF5,lF6,dHs.dIt]
 · simp[mfo.mfZ,lF5]
 · simp[mfo.mfZ,lF5]
theorem mgQ{q:hEX}{y v:lE9}(h:lEX q y v):
  (RingHom.ker (mfo.mfZ y v)).comap toJet=q.asIdeal:=by
 rw[RingHom.comap_ker,mgP,h]
theorem mf0(x:FX):mga.symm (C (C x))=MvPolynomial.C x:=
 mga.symm_apply_eq.mpr (mgb x).symm
theorem mf2:mga.symm (C (Polynomial.X (R:=FX)))=MvPolynomial.X 0:=
 mga.symm_apply_eq.mpr mgc.symm
theorem mf1:mga.symm (Polynomial.X (R:=Polynomial FX)) =
  MvPolynomial.X 1:=
 mga.symm_apply_eq.mpr mgd.symm
theorem mgg{q:hEX}(h:Parent q){y v:lE9}
  (hyv:lEX q y v):
  mfo.mfs (RingHom.ker (mfo.mfZ y v)):=by
 obtain⟨g,hg,hker,hsep⟩:=h.lFG
 let:Algebra JetField SF:=mfW.toRingHom.toAlgebra
 let l:lEL →ₐ[JetField] lE9:=
  IsAlgClosed.lift (R:=JetField) (S:=lEL) (M:=lE9)
 let a (i:Fin 2):=l (g (C (C (MvPolynomial.X i))))
 have hmap (x:lEN):
   l (g (lFv x))=lF6 (mga.symm x):=by
  rw[show g (lFv x)=lFB x from DFunLike.congr_fun hg x]
  change l (algebraMap JetField lEL (toJetField x))=_
  rw[l.commutes,IsScalarTower.algebraMap_apply JetField SF lE9]
  change algebraMap SF lE9 (mfW (toJetField x))=_
  exact congrArg (algebraMap SF lE9) (mfX x)
 have hchart:(mfo.mfY (a 0) (a 1)).comp toJet =
   l.toRingHom.comp g:=by
  apply mgh
  · intro x
    simpa[mfo.mfY,lFv,mf0,mgK] using
     (hmap (C (C x))).symm
  · intro i
    fin_cases i<;>simp[mfo.mfY,a]
  · simpa[mfo.mfY,lFv,mf2,
     lF6,dHs.dIt] using
     (hmap (C (Polynomial.X (R:=FX)))).symm
  · simpa[mfo.mfY,lFv,mf1,
     lF6,dHs.dIt] using
     (hmap (Polynomial.X (R:=Polynomial FX))).symm
 have hsep' (x:lEL) (hx:IsSeparable JetField x):IsSeparable SF (l x):=by
  have hx':(minpoly JetField x).Separable:=hx
  apply(hx'.map (f:=mfW.toRingHom)).of_dvd
  apply minpoly.dvd
  rw[aeval_def,Polynomial.eval₂_map]
  change (minpoly JetField x).eval₂
   ((algebraMap SF lE9).comp (algebraMap JetField SF)) (l x)=0
  rw[←IsScalarTower.algebraMap_eq JetField SF lE9, ←aeval_def,
   aeval_algHom_apply l,minpoly.aeval,map_zero]
 refine⟨a 0,a 1, ?_,hsep' _ (hsep 0),hsep' _ (hsep 1)⟩
 have hc:(RingHom.ker (mfo.mfY (a 0) (a 1))).comap toJet =
   (RingHom.ker (mfo.mfZ y v)).comap toJet:=by
  rw[mgQ hyv,RingHom.comap_ker,hchart,RingHom.ker_comp_of_injective _ l.injective,
   hker]
 ext Q
 obtain⟨P,rfl⟩:=toJet_surjective Q
 exact Iff.of_eq (congrArg (fun I:Ideal Jet=>P∈I) hc)
end
end mfr
end
section
namespace mfq
noncomputable section
open K1 a6C dHs mfo
private theorem mgx(i j:Fin 4):Function.Commute (mfJ i) (mfJ j):=by
 intro Q
 by_cases hij:i=j
 · subst j
   rfl
 apply MvPolynomial.ext
 intro d
 simp only[mfJ,MvPolynomial.coeff_pderiv,Finsupp.add_apply,Finsupp.single_apply,
  ite_eq_right hij,ite_eq_right (Ne.symm hij),add_zero]
 rw[add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
 ring
private def mixed(P:Jet)(a b c d:ℕ):dJB:=
 (mfJ 2)^[c] ((mfJ 3)^[d] ((mfJ 0)^[a] ((mfJ 1)^[b] (toJet P))))
private theorem mgq(P:Jet)(a b c d:ℕ):
  mfJ 0 (mixed P a b c d)=mixed P (a+1) b c d:=by
 unfold mixed
 rw[((mgx 0 2).iterate_right c).eq,((mgx 0 3).iterate_right d).eq,
  Function.iterate_succ_apply']
private theorem mgr(P:Jet)(a b c d:ℕ):
  mfJ 1 (mixed P a b c d)=mixed P a (b+1) c d:=by
 unfold mixed
 rw[((mgx 1 2).iterate_right c).eq,((mgx 1 3).iterate_right d).eq,
  ((mgx 1 0).iterate_right a).eq,Function.iterate_succ_apply']
private theorem mgp(P:Jet)(a b c d:ℕ):
  mfJ 3 (mixed P a b c d)=mixed P a b c (d+1):=by
 unfold mixed
 rw[((mgx 3 2).iterate_right c).eq,Function.iterate_succ_apply']
private theorem mgn(P:Jet)(a b:ℕ):
  mixed P a b 0 0=b.factorial•a.factorial•toJet (lF7 0 a (lF7 1 b P)):=by
 have hcomm:Function.Commute (fun Q:dJB=>b.factorial•Q) (mfJ 0):=
  fun Q=>(map_nsmul (MvPolynomial.pderiv (R:=FX) (0:Fin 4)) b.factorial Q).symm
 have h0 (Q:Jet):
   (mfJ 0)^[a] (toJet Q)=a.factorial•toJet (lF7 0 a Q):=mgT 0 a Q
 have h1:
   (mfJ 1)^[b] (toJet P)=b.factorial•toJet (lF7 1 b P):=mgT 1 b P
 simp only[mixed,Function.iterate_zero_apply,h1, ←(hcomm.iterate_right a).eq,h0]
private theorem mgo{I:Ideal dJB}(hI:mfs I)
  {P:Jet}{m:ℕ}(hP:mfl I P m):
  ∀a b c d,a+b+c+d< m→mixed P a b c d∈I:=by
 suffices ∀k a b c d,c+d=k→a+b+c+d< m→mixed P a b c d∈I by
  exact fun a b c d h=>this (c+d) a b c d rfl h
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  have step (a b c d:ℕ) (hk:c+d<k) (ht:a+b+c+d+1< m):
    mfJ 2 (mixed P a b c d)∈I∧mfJ 3 (mixed P a b c d)∈I:=by
   apply mg6 hI (ih (c+d) hk a b c d rfl (by omega))
   · change mfJ 0 (mixed P a b c d)∈I
     rw[mgq]
     exact ih (c+d) hk (a+1) b c d rfl (by omega)
   · change mfJ 1 (mixed P a b c d)∈I
     rw[mgr]
     exact ih (c+d) hk a (b+1) c d rfl (by omega)
  intro a b c d hk ht
  cases c with
  | succ c=>
   have h:=(step a b c d (by omega) (by omega)).1
   simpa only[mixed,Function.iterate_succ_apply'] using h
  | zero=>
   cases d with
   | zero=>
    rw[mgn]
    exact nsmul_mem (nsmul_mem (hP a b (by omega)) _) _
   | succ d=>
    exact(mgp P a b 0 d) ▸ (step a b 0 d (by omega) (by omega)).2
theorem proof:mfo.c2:=by
 intro I hI P m hm hP y v hy a b hab
 have h:=mgo hI hP 0 0 a b (by omega)
 have hev:mfZ y v ((mfJ 2)^[a] ((mfJ 3)^[b] (toJet P)))=0:=by
  apply RingHom.mem_ker.mp
  rw[show RingHom.ker (mfZ y v)=I from hy]
  simpa only[mixed,Function.iterate_zero_apply] using h
 rw[mfM] at hev
 simp only[nsmul_eq_mul] at hev
 let:CharP GenericClosure p:=charP_of_injective_ringHom (algebraMap K GenericClosure).injective p
 have hp:=CharP.char_is_prime_of_two_le K p (by decide)
 have hfac (n:ℕ) (hn:n<p):(n.factorial:GenericClosure)≠0:=by
  intro hz
  exact(not_le_of_gt hn) (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff GenericClosure p _).mp hz))
 exact(mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (hfac a (by omega)))).resolve_left
  (hfac b (by omega))
end
end mfq
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace l8x
noncomputable section
open a6C dHs Polynomial
open scoped BigOperators
private abbrev mgi:Seeds →+* MvPolynomial (Fin 2) SeedField:=
 MvPolynomial.map (algebraMap FX SeedField)
private def kXI:(Polynomial SeedField):=
 Polynomial.C (dHs.dIt 1)-Polynomial.C (dHs.dIt 0)*Polynomial.X
private def substitute:MvPolynomial (Fin 2) SeedField →ₐ[SeedField] (Polynomial SeedField):=
 MvPolynomial.aeval ![kXI,Polynomial.X]
private def mgU(P:Seeds):(Polynomial SeedField):=substitute (mgi P)
private theorem mgZ:
  Function.Injective (Polynomial.eval₂RingHom (algebraMap FX SeedField) (-dHs.dIt 0)):=by
 let f:(Polynomial FX) →+* Seeds:=Polynomial.eval₂RingHom MvPolynomial.C (-MvPolynomial.X 0)
 let g:Seeds →+* (Polynomial FX):=
  MvPolynomial.eval₂Hom Polynomial.C ![-Polynomial.X,0]
 have hfg:g.comp f=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  · intro r
    simp[f,g,Polynomial.coe_eval₂RingHom]
  · simp[f,g,Polynomial.coe_eval₂RingHom]
 have hf:Function.LeftInverse g f:=fun x=>RingHom.congr_fun hfg x
 have he:(algebraMap Seeds SeedField).comp f =
   Polynomial.eval₂RingHom (algebraMap FX SeedField) (-dHs.dIt 0):=by
  apply Polynomial.ringHom_ext
  · intro r
    simp only[RingHom.comp_apply,f,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    rw[IsScalarTower.algebraMap_apply FX Seeds SeedField]
    rfl
  · simp[f,Polynomial.coe_eval₂RingHom,dIt]
 rw[←he]
 exact(IsFractionRing.injective Seeds SeedField).comp hf.injective
private theorem lPP(m:Fin 2 →₀ ℕ):m.sum (fun _ n=>n)=m 0+m 1:=by
 simp[Finsupp.sum_of_support_subset m (Finset.subset_univ m.support)]
private theorem mgV(P:Seeds)(hP:P≠0):
  (mgU P).natDegree=P.totalDegree:=by
 classical
 let d:=P.totalDegree
 let term (m:Fin 2 →₀ ℕ):=
  Polynomial.C (algebraMap FX SeedField (P.coeff m))*kXI^m 0*Polynomial.X^m 1
 have hsum:mgU P= ∑m∈P.support,term m:=by
  conv_lhs=>rw[mgU,P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw[MvPolynomial.map_monomial]
  simp only[substitute,MvPolynomial.aeval_def,MvPolynomial.eval₂_monomial,
   term,Polynomial.algebraMap_eq]
  rw[Finsupp.prod_fintype _ _ (fun i=>pow_zero _),Fin.prod_univ_two]
  simp[mul_assoc]
 have hi:kXI.natDegree≤1:=by
  unfold kXI
  have hm:(Polynomial.C (dHs.dIt 0)*Polynomial.X).natDegree≤1:=
   (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  simpa using Polynomial.natDegree_sub_le_of_le (p:=Polynomial.C (dHs.dIt 1))
   (show(Polynomial.C (dHs.dIt 1)).natDegree≤1 from by simp) hm
 have hi₁:kXI.coeff 1= -dHs.dIt 0:=by
  simp[kXI]
 have hterm (m:Fin 2 →₀ ℕ):(term m).natDegree≤ m 0+m 1:=by
  apply Polynomial.natDegree_mul_le_of_le
  · exact(Polynomial.natDegree_C_mul_le _ _).trans
     (by simpa using Polynomial.natDegree_pow_le_of_le (m 0) hi)
  · simp
 have hle (m:Fin 2 →₀ ℕ) (hm:m∈P.support):m 0+m 1≤d:=by
  simpa only[lPP] using MvPolynomial.le_totalDegree hm
 refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
 · rw[hsum]
   exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm=>(hterm m).trans (hle m hm))
 let top:=P.support.filter (fun m=>m 0+m 1=d)
 let slopePoly:(Polynomial FX):= ∑m∈top,Polynomial.C (P.coeff m)*Polynomial.X^m 0
 have hcoeff:
   (mgU P).coeff d=Polynomial.eval₂RingHom (algebraMap FX SeedField) (-dHs.dIt 0) slopePoly:=by
  dsimp only[slopePoly,top]
  rw[hsum,Polynomial.finsetSum_coeff,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases he:m 0+m 1=d
  · rw[ite_eq_left he, ←he]
    dsimp only[term]
    rw[Polynomial.coeff_mul_X_pow,Polynomial.coeff_C_mul]
    have hp:=Polynomial.coeff_pow_of_natDegree_le (m:=m 0) hi
    rw[mul_one] at hp
    rw[hp,hi₁]
    simp[Polynomial.coe_eval₂RingHom]
  · rw[ite_eq_right he,Polynomial.coeff_eq_zero_of_natDegree_lt
     ((hterm m).trans_lt (lt_of_le_of_ne (hle m hm) he))]
 obtain⟨e,he,hed⟩:=Finset.exists_mem_eq_sup P.support
  (MvPolynomial.support_nonempty.mpr hP) (fun m=>m.sum (fun _ n=>n))
 have ht:e∈top:=Finset.mem_filter.mpr ⟨he,by
  change e 0+e 1=P.support.sup (fun m=>m.sum (fun _ n=>n))
  rw[←lPP,hed]⟩
 have hslope:slopePoly≠0:=by
  have hc:slopePoly.coeff (e 0)=P.coeff e:=by
   dsimp only[slopePoly]
   rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem e ht]
   · simp
   · intro m hm hme
     have hi0:e 0≠m 0:=by
      intro he0
      have he1:e 1=m 1:=by
       have h₁:=(Finset.mem_filter.mp ht).2
       have h₂:=(Finset.mem_filter.mp hm).2
       omega
      apply hme
      ext i
      fin_cases i
      · exact he0.symm
      · exact he1.symm
     simp[hi0]
  exact fun hz=>MvPolynomial.mem_support_iff.mp he (by rw[←hc,hz,Polynomial.coeff_zero])
 rw[hcoeff]
 exact fun hz=>hslope (mgZ (hz.trans (map_zero _).symm))
private def fB0(P:Seeds):
  l8E (Ideal.span {P}) ≃ₐ[SeedField] ((Polynomial SeedField) ⧸ Ideal.span {mgU P}):=by
 let J:Ideal (MvPolynomial (Fin 2) SeedField):=
  (Ideal.span {P}).map mgi⊔Ideal.span {lF8 0 1}
 let A:=MvPolynomial (Fin 2) SeedField ⧸ J
 let B:=(Polynomial SeedField) ⧸ Ideal.span {mgU P}
 let j:=Ideal.Quotient.mkₐ SeedField J
 let k:=Ideal.Quotient.mkₐ SeedField (Ideal.span {mgU P})
 have h0:substitute (MvPolynomial.X 0)=kXI:=by simp[substitute]
 have h1:substitute (MvPolynomial.X 1)=Polynomial.X:=by simp[substitute]
 have hline:substitute (lF8 0 1)=0:=by
  simp only[lF8,map_sub,map_add,map_mul,MvPolynomial.algHom_C,
   h0,h1,Polynomial.algebraMap_eq,kXI,sub_add_cancel,sub_self]
 have hmap:J=Ideal.span {mgi P}⊔Ideal.span {lF8 0 1}:=by
  change (Ideal.span {P}).map mgi⊔_=_
  rw[Ideal.map_span,Set.image_singleton]
 have hjP:j (mgi P)=0:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw[hmap]
  exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
 have hjLine:j (lF8 0 1)=0:=by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
 let f:A →ₐ[SeedField] B:=Ideal.Quotient.liftₐ J (k.comp substitute) (by
  intro x hx
  have h:J≤RingHom.ker (k.comp substitute).toRingHom:=by
   rw[hmap]
   refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
   · rintro x (rfl:x=mgi P)
     exact RingHom.mem_ker.mpr (Ideal.Quotient.mk_singleton_self _)
   · rintro x (rfl:x=lF8 0 1)
     apply RingHom.mem_ker.mpr
     change k (substitute _)=0
     rw[hline,map_zero]
  exact h hx)
 let p:(Polynomial SeedField) →ₐ[SeedField] A:=Polynomial.aeval (j (MvPolynomial.X 1))
 have hp:p.comp substitute=j:=by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change p (substitute (MvPolynomial.X 0))=j (MvPolynomial.X 0)
    rw[h0]
    simp only[p,kXI,map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
    simp only[lF8,map_sub,map_add,map_mul,MvPolynomial.algHom_C] at hjLine
    rw[sub_eq_zero] at hjLine
    exact sub_eq_of_eq_add hjLine.symm
  · change p (substitute (MvPolynomial.X 1))=j (MvPolynomial.X 1)
    rw[h1]
    exact Polynomial.aeval_X _
 let g:B →ₐ[SeedField] A:=Ideal.Quotient.liftₐ _ p (by
  intro x hx
  have h:Ideal.span {mgU P}≤RingHom.ker p.toRingHom:=by
   apply Ideal.span_le.mpr
   rintro x (rfl:x=mgU P)
   exact RingHom.mem_ker.mpr ((DFunLike.congr_fun hp (mgi P)).trans hjP)
  exact h hx)
 apply AlgEquiv.ofAlgHom f g
 · apply AlgHom.ext
   intro x
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
   have h:(f.comp g).comp k=k:=by
    apply Polynomial.algHom_ext
    simp only[AlgHom.comp_apply]
    have hg:g (k Polynomial.X)=j (MvPolynomial.X 1):=by
     change p Polynomial.X=j (MvPolynomial.X 1)
     exact Polynomial.aeval_X _
    rw[hg]
    change k (substitute (MvPolynomial.X 1))=_
    rw[h1]
   exact DFunLike.congr_fun h x
 · apply AlgHom.ext
   intro x
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
   exact DFunLike.congr_fun hp x
theorem mgy(P:Seeds)(hP:P≠0):
  Module.finrank SeedField (l8E (Ideal.span {P}))=P.totalDegree:=by
 calc
  _=Module.finrank SeedField ((Polynomial SeedField) ⧸ Ideal.span {mgU P}):=
   (fB0 P).toLinearEquiv.finrank_eq
  _=_:=finrank_quotient_span_eq_natDegree.trans (mgV P hP)
end
end l8x
end
section
namespace mdp
noncomputable section
open a6C Polynomial MvPolynomial
private abbrev Flat:=MvPolynomial (Option (Fin 2)) FX
def flatten:Equation ≃ₐ[FX] Flat:=(optionEquivLeft FX (Fin 2)).symm
def mgN:Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX):=
 flatten.trans (optionEquivRight FX (Fin 2))
def a8L(f:Equation):ℕ:=(mgN f).totalDegree
theorem mgO(f:Equation)(i:ℕ)(d:Fin 2 →₀ ℕ):
  ((mgN f).coeff d).coeff i=(f.coeff i).coeff d:=by
 change ((optionEquivRight FX (Fin 2) (flatten f)).coeff d).coeff i=_
 rw[optionEquivRight_coeff_coeff, ←optionEquivLeft_coeff_coeff]
 simp[flatten]
theorem mgH(f:Equation)(u:ℕ):
  a8L f≤u↔lE8 f u:=by
 unfold a8L lE8
 simp only[MvPolynomial.totalDegree,Finset.sup_le_iff]
 constructor
 · intro h i d hd
   apply h d
   rw[MvPolynomial.mem_support_iff] at hd ⊢
   intro hz
   apply hd
   rw[←mgO,hz,Polynomial.coeff_zero]
 · intro h d hd
   obtain⟨i,hi⟩:=Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
   apply h i d
   rwa[MvPolynomial.mem_support_iff, ←mgO, ←Polynomial.mem_support_iff]
theorem lPw{f g:Equation}(hf:f≠0)(hg:g≠0):
  a8L (f*g)=a8L f+a8L g:=by
 unfold a8L
 rw[map_mul,totalDegree_mul_of_isDomain (by simpa using hf) (by simpa using hg)]
theorem mgJ{f:Equation}(hf:f≠0)(n:ℕ):
  a8L (f^n)=n*a8L f:=by
 induction n with
 | zero=>simp[a8L]
 | succ n ih=>rw[pow_succ,lPw (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
end
end mdp
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 850000
namespace lNK
noncomputable section
open K1 a6C dHs lEQ lNt Polynomial
open scoped Classical
private def unflatten:dJB →+* Jet:=
 MvPolynomial.eval₂Hom (C.comp (C.comp MvPolynomial.C))
  ![C (C (MvPolynomial.X 0)),C (C (MvPolynomial.X 1)),
   C (Polynomial.X (R:=Seeds)),Polynomial.X (R:=Equation)]
private theorem to_from:toJet.comp unflatten=RingHom.id dJB:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[unflatten,toJet,toRoot,dLk,dLl]
 · intro i
   fin_cases i<;>simp[unflatten,toJet,toRoot,dLk,dLl]
private theorem from_to:unflatten.comp toJet=RingHom.id Jet:=by
 apply Polynomial.ringHom_ext
 · intro f
   suffices h:(unflatten.comp toJet).comp C=(RingHom.id Jet).comp C from
    DFunLike.congr_fun h f
   apply Polynomial.ringHom_ext
   · intro a
     suffices h:((unflatten.comp toJet).comp C).comp C =
       ((RingHom.id Jet).comp C).comp C from DFunLike.congr_fun h a
     apply MvPolynomial.ringHom_ext
     · intro c
       simp[unflatten,toJet,toRoot,dLk,dLl]
     · intro i
       fin_cases i<;>simp[unflatten,toJet,toRoot,dLk,dLl]
   · simp[unflatten,toJet,toRoot,dLk,dLl]
 · simp[unflatten,toJet]
theorem toJet_relPrime_of_properPair{P Q:Jet}(h:lES.lE3 P Q):
  IsRelPrime (toJet P) (toJet Q):=by
 have hrel:IsRelPrime P Q:=WfDvdMonoid.isRelPrime_of_no_irreducible_factors
  (fun hp=>h.left_ne hp.1) (fun d hi hd=>h.lFT d hi hd)
 intro d hdP hdQ
 have un (a:Jet):unflatten (toJet a)=a:=DFunLike.congr_fun from_to a
 have hd:IsUnit (unflatten d):=
  hrel (by simpa only[un] using map_dvd unflatten hdP)
     (by simpa only[un] using map_dvd unflatten hdQ)
 have hD:toJet (unflatten d)=d:=DFunLike.congr_fun to_from d
 rw[←hD]
 exact hd.map toJet
private theorem mdd(f:Equation)(i:ℕ):
  (f.coeff i).totalDegree≤a8L f:=by
 by_cases h:i∈f.support
 · exact Finset.le_sup (f:=fun j=>(f.coeff j).totalDegree) h
 · simp[Polynomial.notMem_support_iff.mp h]
private theorem mfx(f:Equation):a8L f=mdp.a8L f:=by
 apply le_antisymm
 · exact Finset.sup_le fun i _=>(mdp.mgH f _).mp le_rfl i
 · exact(mdp.mgH f _).mpr (mdd f)
private def mf5(f:Equation)(j:ℕ):Shape:=⟨1,f.natDegree,j,a8L f⟩
private theorem mfR(f:Equation)(j:ℕ):lE5 (C f) (mf5 f j):=by
 intro v y hy
 cases v with
 | zero=>
  rw[coeff_C_zero] at hy ⊢
  exact⟨by simpa[mf5] using le_natDegree_of_ne_zero hy,Nat.zero_le _,mdd _ _⟩
 | succ v=>simp[coeff_C_succ] at hy
private theorem order_one{I:Ideal dJB}{P:Jet}(hi:I.IsPrime)(h:toJet P∈I):
  lFU I P 1:=by
 refine⟨1,hi.one_notMem, ?_⟩
 rw[one_mul,pow_one]
 exact Ideal.mem_sup_left h
private theorem mf6(lengths:lNt.c4)(sections:lNt.c5)
  {P Q:Jet}{f:Equation}(hf:Irreducible f)(hpos:0<f.natDegree)
  (hsmall:f.natDegree<p)(hP:C f∣P)(hQ:C f∣Q)
  (S:Finset (Ideal dJB))
  (hS:∀I∈S,Active I∧lNZ P Q I∧toJet (C f)∈I)(k:Fin 4):
  mass S k≤lNy (a8L f) f.natDegree k:=by
 obtain⟨g,a,ha,hp,_⟩:=lNR.lPa f hf hpos hsmall
 have hc:lE5 (lNR.lN0 g) (mf5 f 1):=
  lNR.lN1 hp.left_ne (mfR f 1) le_rfl (dvd_refl _) ha
 have h:=sections (C f) (lNR.lN0 g) (mf5 f 0) (mf5 f 1)
  S k 1 hp.left_ne hp.right_ne (toJet_relPrime_of_properPair hp) (Nat.zero_le _) hpos (mfR f 0) hc
  (by decide) (by
    intro I hI
    obtain⟨active,comp,hon⟩:=hS I hI
    have hc':=comp f hf hpos hP hQ hon g a ha
    refine⟨active,fun _=> ?_⟩
    simpa using lengths _ _ I active 1 (by decide)
     (order_one active.prime hon) (order_one active.prime hc'))
 fin_cases k<;>simpa[mf5,lNC,lNy,two_mul,Nat.add_mul] using h
private theorem mf7(x z y w:ℕ)(k:Fin 4):
  lNy x z k+lNy y w k≤lNy (x+y) (z+w) k:=by
 fin_cases k<;>simp[lNy]<;>nlinarith
private theorem mf9(r x z:ℕ)(k:Fin 4):
  lNz r k*lNy x z k=lNy (r*x) (r*z) k:=by
 fin_cases k<;>simp[lNy,lNz]<;>ring
private theorem aHJ{R:Type*} [CommMonoidWithZero R][UniqueFactorizationMonoid R]
  {e f T:R}{r:ℕ}(h:IsRelPrime e f)(hd:e^r∣f^r*T):e^r∣T:=
 h.pow.dvd_of_dvd_mul_left hd
private theorem mgA{e f T:Equation}{r:ℕ}(h:IsRelPrime e f)
  (hd:e^r∣f^r*T):e^r∣T:=by
 let:UniqueFactorizationMonoid FX:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid
 exact aHJ h hd
theorem mf8(lengths:lNt.c4)(sections:lNt.c5)
  (H:Equation)(P Q:Jet)(S:Finset (Ideal dJB))(r:ℕ)
  (hH:H≠0)(hp:H.natDegree<p)(hr:0<r)
  (hP:C H∣P)(hQ:C H∣Q)
  (hS:∀I∈S,Active I∧lNZ P Q I∧lNs H r I)(k:Fin 4):
  lNz r k*mass S k≤lNy (a8L H) H.natDegree k:=by
 classical
 by_cases hs:S.Nonempty
 · obtain⟨I,hI⟩:=hs
   obtain⟨f,hf,hpos,hpow,_⟩:=(hS I hI).2.2
   obtain⟨T,hfac⟩:=hpow
   have hT:T≠0:=by
    intro hz
    exact hH (by simp[hfac,hz])
   have hdeg:H.natDegree=r*f.natDegree+T.natDegree:=by
    rw[hfac,natDegree_mul (pow_ne_zero _ hf.ne_zero) hT,natDegree_pow]
   have hseed:a8L H=r*a8L f+a8L T:=by
    simp only[mfx,hfac,mdp.lPw (pow_ne_zero _ hf.ne_zero) hT,
     mdp.mgJ hf.ne_zero]
   have hfd:f∣H:=(dvd_pow_self f hr.ne').trans ⟨T,hfac⟩
   have hTd:T∣H:=⟨f^r,hfac.trans (mul_comm _ _)⟩
   let on (J:Ideal dJB):=toJet (C f)∈J
   have hg:=mf6 lengths sections hf hpos ((natDegree_le_of_dvd hfd hH).trans_lt hp)
    ((_root_.map_dvd (C:Equation →+* Jet) hfd).trans hP) ((_root_.map_dvd (C:Equation →+* Jet) hfd).trans hQ) (S.filter on)
    (fun J hJ=>by
     obtain⟨hm,ho⟩:=Finset.mem_filter.mp hJ
     exact⟨(hS J hm).1,(hS J hm).2.1,ho⟩) k
   have ht:=mf8 lengths sections T P Q (S.filter fun J=> ¬ on J) r hT
    ((natDegree_le_of_dvd hTd hH).trans_lt hp) hr
    ((_root_.map_dvd (C:Equation →+* Jet) hTd).trans hP) ((_root_.map_dvd (C:Equation →+* Jet) hTd).trans hQ) (by
     intro J hJ
     obtain⟨hm,ho⟩:=Finset.mem_filter.mp hJ
     obtain⟨active,comp,e,he,hy,hd,hmem⟩:=hS J hm
     have hcop:IsRelPrime e f:=he.isRelPrime_iff_not_dvd.mpr (by
      rintro ⟨b,hb⟩
      apply ho
      change toJet (C f)∈J
      rw[hb,map_mul,map_mul]
      exact J.mul_mem_right _ hmem)
     refine⟨active,comp,e,he,hy,mgA hcop ?_,hmem⟩
     simpa only[←hfac] using hd) k
   have hadd:mass (S.filter on) k+mass (S.filter fun J=> ¬ on J) k=mass S k:=
    Finset.sum_filter_add_sum_filter_not _ _ _
   rw[←hadd,Nat.mul_add,hseed,hdeg]
   exact(Nat.add_le_add (Nat.mul_le_mul_left _ hg) ht).trans
    (by rw[mf9];exact mf7 _ _ _ _ _)
 · simp[Finset.not_nonempty_iff_eq_empty.mp hs,mass]
termination_by H.natDegree
decreasing_by
 have hpos':=Nat.mul_pos hr hpos
 omega
end
end lNK
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace lQf
noncomputable section
open K1 a6C dHs lEQ lNt Polynomial
open scoped nonZeroDivisors
private theorem mgG(f:Equation):a8L f=mdp.a8L f:=by
 apply le_antisymm
 · refine Finset.sup_le fun j _=> ?_
   exact((mdp.mgH _ _).mp le_rfl) j
 · apply(mdp.mgH _ _).mpr
   intro j
   by_cases hj:f.coeff j=0
   · simp[hj]
   · exact Finset.le_sup (f:=fun j=>(f.coeff j).totalDegree) (mem_support_iff.mpr hj)
private theorem mgI{f H:Equation}(hH:H≠0)(h:f∣H):
  a8L f≤a8L H:=by
 obtain⟨g,rfl⟩:=h
 rw[mgG,mgG,
  mdp.lPw (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
 exact Nat.le_add_right _ _
private theorem mgR(a:Seeds):
  lFP (lUx (C a))=MvPolynomial.C (algebraMap Seeds SeedField a):=by
 have he:lFP.comp (dLk.comp dLl) =
   MvPolynomial.C.comp (algebraMap Seeds SeedField):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,dLk,dLl,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,MvPolynomial.rename_C,lFP,MvPolynomial.eval₂Hom_C]
    rw[IsScalarTower.algebraMap_apply FX Seeds SeedField,MvPolynomial.algebraMap_eq]
  · intro i
    fin_cases i<;>simp[dLk,dLl,lFP,dIt]
 simpa[toJet,toRoot] using RingHom.congr_fun he a
private theorem mgS{I:Ideal dJB}(hI:Active I){a:Seeds}
  (ha:a≠0):lUx (C a)∉I:=by
 intro h
 have hunit:IsUnit (lFP (lUx (C a))):=by
  rw[mgR]
  exact(isUnit_iff_ne_zero.mpr (fun hz=>ha ((IsFractionRing.injective _ _)
   (hz.trans (map_zero (algebraMap Seeds SeedField)).symm)))).map
   MvPolynomial.C
 have htop:I.map lFP= ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h) hunit
 let:Subsingleton (lE1 I):=Ideal.Quotient.subsingleton_iff.mpr htop
 exact hI.lGc.1.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (lE1 I))
attribute [local instance] Polynomial.algebra in
theorem mgt{I:Ideal dJB}(hI:Active I)
  (hP:I.comap lUx≠ ⊥):
  ∃f:Equation,Irreducible f∧0<f.natDegree ∧
   I.comap lUx=Ideal.span {f}:=by
 let P:Ideal Equation:=I.comap lUx
 have:I.IsPrime:=hI.prime
 have:P.IsPrime:=Ideal.comap_isPrime lUx I
 let S:Submonoid Equation:=(nonZeroDivisors Seeds).map (C:Seeds →+* Equation)
 have:=Polynomial.isLocalization (nonZeroDivisors Seeds) SeedField
 have hdisj:Disjoint (S:Set Equation) (P:Set Equation):=by
  rw[Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ h
  exact mgS hI (mem_nonZeroDivisors_iff_ne_zero.mp ha) h
 let Q:=P.map (algebraMap Equation (Polynomial SeedField))
 have:Q.IsPrime:=
  IsLocalization.isPrime_of_isPrime_disjoint S (Polynomial SeedField) P inferInstance hdisj
 have hle:=Ideal.height_le_ringKrullDim_of_isPrime (I:=Q)
 have hdim:ringKrullDim (Polynomial SeedField)=1:=by simp[ringKrullDim_eq_zero_of_field]
 rw[hdim] at hle
 have hheight:Ideal.height (R:=(Polynomial SeedField)) Q=Ideal.height (R:=Equation) P:=
  IsLocalization.height_map_of_disjoint (R:=Equation) (S:=(Polynomial SeedField)) S P hdisj
 have hle':Ideal.height (R:=Equation) P≤1:=
  hheight ▸ WithBot.coe_le_coe.mp hle
 have hge:1≤Ideal.height (R:=Equation) P:=by
  have hlt:(⊥ : Ideal Equation)<P:=bot_lt_iff_ne_bot.mpr hP
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime hlt
 obtain⟨f,hf⟩:=(UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (p:=P)
  (le_antisymm hle' hge)).principal
 change P=Ideal.span {f} at hf
 have hf0:f≠0:=by
  intro h
  exact hP (by simpa[h] using hf)
 have hprime:(Ideal.span ({f}:Set Equation)).IsPrime:=by
  rw[←hf]
  infer_instance
 have hmem:lUx f∈I:=by
  change f∈P
  rw[hf]
  exact Ideal.mem_span_singleton_self f
 have hdeg:0<f.natDegree:=by
  by_contra! h
  have hfC:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  exact mgS hI (fun hz=>hf0 (hfC.trans (by rw[hz,map_zero])))
   (hfC ▸ hmem)
 exact⟨f,((Ideal.span_singleton_prime hf0).mp hprime).irreducible,hdeg,hf⟩
theorem mgu{I:Ideal dJB}(hI:Active I){H:Equation}(hH:H≠0)
  {r:ℕ}(hhigh:¬ lNs H r I)(hmem:lUx H∈I):
  ∃(f g:Equation) (e:ℕ),H=f^e*g∧e<r ∧
   Irreducible f∧0<f.natDegree∧f.natDegree≤H.natDegree ∧
   a8L f≤a8L H∧I.comap lUx=Ideal.span {f} ∧
   lUx g∉I:=by
 have hP:I.comap lUx≠ ⊥ := by
  intro hp
  change H∈I.comap lUx at hmem
  exact hH (Ideal.mem_bot.mp (hp ▸ hmem))
 obtain⟨f,hf,hpos,hcontract⟩:=mgt hI hP
 have hfI:lUx f∈I:=by
  change f∈I.comap lUx
  rw[hcontract]
  exact Ideal.mem_span_singleton_self f
 have hnot:¬ f^r∣H:=fun h=>hhigh ⟨f,hf,hpos,h,hfI⟩
 have hdvd:f∣H:=by
  change H∈I.comap lUx at hmem
  rwa[hcontract,Ideal.mem_span_singleton] at hmem
 classical
 let ex:∃n:ℕ, ¬ f^n∣H:=⟨r,hnot⟩
 have hminpos:0<Nat.find ex:=by
  by_contra! h
  have hn:=Nat.find_spec ex
  rw[Nat.eq_zero_of_le_zero h,pow_zero] at hn
  exact hn (one_dvd _)
 obtain⟨e,he⟩:=Nat.exists_eq_succ_of_ne_zero hminpos.ne'
 have her:e<r:=by
  have hh:=Nat.find_min' ex hnot
  omega
 have hediv:f^e∣H:=by
  by_contra hn
  exact Nat.find_min ex (show e<Nat.find ex by omega) hn
 obtain⟨g,hg⟩:=hediv
 refine⟨f,g,e,hg,her,hf,hpos,natDegree_le_of_dvd hdvd hH,
  mgI hH hdvd,hcontract, ?_⟩
 intro hgI
 change g∈I.comap lUx at hgI
 rw[hcontract,Ideal.mem_span_singleton] at hgI
 obtain⟨v,hv⟩:=hgI
 apply Nat.find_spec ex
 use v
 rw[he,pow_succ,hg,hv,mul_assoc]
end
end lQf
end
section
namespace mdp
noncomputable section
open a6C Polynomial Finset
section Filtration
variable{F A:Type*} [Field F][CommRing A][Algebra F A]
private def filtered(V:Submodule F (Polynomial A))(n:ℕ):Submodule F (Polynomial A):=
 V⊓(degreeLT A n).restrictScalars F
theorem mgm{V:Submodule F (Polynomial A)}{P:(Polynomial A)}{n:ℕ}:
  P∈filtered V n↔P∈V∧P.degree<n:=
 and_congr_right fun _=>mem_degreeLT
def mf3(V:Submodule F (Polynomial A))(j:ℕ):
  filtered V (j+1) →ₗ[F] A:=
 ((lcoeff A j).restrictScalars F).comp (filtered V (j+1)).subtype
private theorem mf4(V:Submodule F (Polynomial A))(j:ℕ):
  Module.rank F (mf3 V j).ker=Module.rank F (filtered V j):=by
 have heq:(mf3 V j).ker.map (filtered V (j+1)).subtype=filtered V j:=by
  apply Submodule.ext
  intro P
  constructor
  · rintro ⟨⟨Q,hQ⟩,hker,rfl⟩
    obtain⟨hV,hd⟩:=mgm.mp hQ
    refine mgm.mpr ⟨hV,(degree_lt_iff_coeff_zero _ _).2 ?_⟩
    intro i hi
    by_cases hij:i=j
    · subst i
      exact hker
    · exact(degree_lt_iff_coeff_zero _ _).1 hd i (by omega)
  · intro hP
    obtain⟨hV,hd⟩:=mgm.mp hP
    have hP':P∈filtered V (j+1):=
     mgm.mpr ⟨hV,hd.trans (by norm_cast;omega)⟩
    exact⟨⟨P,hP'⟩,coeff_eq_zero_of_degree_lt hd,rfl⟩
 rw[←heq,rank_map_eq (filtered V (j+1)).injective_subtype]
private theorem mfU(V:Submodule F (Polynomial A))(g:ℕ→ℕ)
  (h:∀j,Module.rank F (mf3 V j).range≤(↑(g j):Cardinal))(n:ℕ):
  Module.rank F (filtered V n)≤(↑(∑j∈range n,g j):Cardinal):=by
 induction n with
 | zero=>
  have hzero:filtered V 0= ⊥ := by
   apply bot_unique
   intro P hp
   rw[Submodule.mem_bot]
   by_contra hn
   have h:=(natDegree_lt_iff_degree_lt hn).2 (mgm.mp hp).2
   omega
  rw[hzero]
  simp
 | succ n ih=>
  rw[←(mf3 V n).rank_range_add_rank_ker,mf4,sum_range_succ,
   Nat.cast_add,add_comm]
  exact add_le_add ih (h n)
theorem mfV(V:Submodule F (Polynomial A))(g:ℕ→ℕ)(n:ℕ)
  (h:∀j,Module.rank F (mf3 V j).range≤(↑(g j):Cardinal))
  (hdeg:∀P∈V,P.degree<n):
  Module.finrank F V≤ ∑j∈range n,g j:=by
 have heq:filtered V n=V:=
  inf_eq_left.mpr fun P hp=>mem_degreeLT.mpr (hdeg P hp)
 have hr:=mfU V g h n
 rw[heq] at hr
 exact Module.finrank_le_of_rank_le hr
end Filtration
end
end mdp
end
end
