import ProximityPrize.SubmissionLower.GenericSections19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace K1_14_2_2_3
noncomputable section
open K1_14 K1_14_2
def seedPresentation:Ambient ≃+* MvPolynomial (Fin 2) Seeds:=
 ((MvPolynomial.renameEquiv FX (finSumFinEquiv (m:=2) (n:=2)).symm).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
def jetInclude:Seeds →+* Ambient:=
 (MvPolynomial.rename (Fin.natAdd 2:Fin 2→Fin 4)).toRingHom
def specializeJets{A:Type*} [CommRing A](a:Seeds →+* A):
  Ambient →+* MvPolynomial (Fin 2) A:=
 (MvPolynomial.map a).comp seedPresentation.toRingHom
abbrev JetImageRing(I:Ideal Ambient):=CoordinateRing (I.comap jetInclude)
abbrev JetImageField(I:Ideal Ambient):=FractionRing (JetImageRing I)
def jetImageMap(I:Ideal Ambient):Seeds →+* JetImageField I:=
 (algebraMap (JetImageRing I) (JetImageField I)).comp
  (Ideal.Quotient.mk (I.comap jetInclude))
def imageFibreMap(I:Ideal Ambient):
  Ambient →+* MvPolynomial (Fin 2) (JetImageField I):=
 specializeJets (jetImageMap I)
def partialWord{A:Type*} [CommRing A](f:MvPolynomial (Fin 2) A):
  List (Fin 2)→MvPolynomial (Fin 2) A
 | []=>f
 | i :: t=>MvPolynomial.pderiv i (partialWord f t)
def fibreContact{A:Type*} [CommRing A](J:Ideal (MvPolynomial (Fin 2) A))
  (f:MvPolynomial (Fin 2) A)(r:ℕ):Prop:=
 ∀t:List (Fin 2),t.length≤r→partialWord f t∈J
end
end K1_14_2_2_3
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
section
open MvPolynomial (pderiv)
@[simp] theorem seedPresentation_C (c:FX):
  seedPresentation (MvPolynomial.C c)=MvPolynomial.C (MvPolynomial.C c):=by
 simp[seedPresentation]
@[simp] theorem seedPresentation_seed (i:Fin 2):
  seedPresentation (MvPolynomial.X (Fin.castAdd 2 i))=MvPolynomial.X i:=by
 change MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
  (MvPolynomial.renameEquiv FX (finSumFinEquiv (m:=2) (n:=2)).symm
   (MvPolynomial.X (Fin.castAdd 2 i)))=_
 rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
  finSumFinEquiv_symm_apply_castAdd,MvPolynomial.sumAlgEquiv_X_inl]
@[simp] theorem seedPresentation_jet (i:Fin 2):
  seedPresentation (MvPolynomial.X (Fin.natAdd 2 i))=MvPolynomial.C (MvPolynomial.X i):=by
 change MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
  (MvPolynomial.renameEquiv FX (finSumFinEquiv (m:=2) (n:=2)).symm
   (MvPolynomial.X (Fin.natAdd 2 i)))=_
 rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
  finSumFinEquiv_symm_apply_natAdd,MvPolynomial.sumAlgEquiv_X_inr]
@[simp] theorem specialize_C {A:Type*} [CommRing A] (a:Seeds →+* A) (c:FX):
  specializeJets a (MvPolynomial.C c)=MvPolynomial.C (a (MvPolynomial.C c)):=by
 simp[specializeJets]
@[simp] theorem specialize_seed_var {A:Type*} [CommRing A] (a:Seeds →+* A) (i:Fin 2):
  specializeJets a (MvPolynomial.X (Fin.castAdd 2 i))=MvPolynomial.X i:=by
 change MvPolynomial.map a (seedPresentation (MvPolynomial.X (Fin.castAdd 2 i)))=_
 rw[seedPresentation_seed,MvPolynomial.map_X]
@[simp] theorem specialize_jet_var {A:Type*} [CommRing A] (a:Seeds →+* A) (i:Fin 2):
  specializeJets a (MvPolynomial.X (Fin.natAdd 2 i))=MvPolynomial.C (a (MvPolynomial.X i)):=by
 change MvPolynomial.map a (seedPresentation (MvPolynomial.X (Fin.natAdd 2 i)))=_
 rw[seedPresentation_jet,MvPolynomial.map_C]
theorem mapGenericJets_eq:mapGenericJets=specializeJets (algebraMap Seeds SeedField):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[specialize_C,mapGenericJets,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   exact congrArg MvPolynomial.C (IsScalarTower.algebraMap_apply FX Seeds SeedField c)
 · intro i
   obtain⟨i | i,rfl⟩:=(finSumFinEquiv (m:=2) (n:=2)).surjective i
   · rw[finSumFinEquiv_apply_left,specialize_seed_var]
     fin_cases i<;>simp[mapGenericJets]
   · rw[finSumFinEquiv_apply_right,specialize_jet_var]
     fin_cases i<;>simp[mapGenericJets,generic]
private theorem seed_coeff_zero(i:Fin 2)(c:Seeds):
  (translateSeed i c).coeff 0=c:=by
 have h:(constantCoeff:Polynomial Seeds →+* Seeds).comp (translateSeed i)=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[translateSeed]
  · intro j
    by_cases hji:j=i<;>simp[translateSeed,hji]
 exact DFunLike.congr_fun h c
private theorem seed_coeff_one(i:Fin 2)(c:Seeds):
  (translateSeed i c).coeff 1=pderiv i c:=by
 classical
 induction c using MvPolynomial.induction_on with
 | C a=>simp[translateSeed]
 | add a b ha hb=>simp[map_add,ha,hb]
 | mul_X a j ha=>
  have hx:translateSeed i (MvPolynomial.X j) =
    C (MvPolynomial.X j:Seeds)+if j=i then Polynomial.X else 0:=by
   simp[translateSeed]
  rw[map_mul,hx,MvPolynomial.pderiv_mul]
  by_cases hji:j=i
  · subst j
    have hcoef:(translateSeed i a*Polynomial.X).coeff 1=(translateSeed i a).coeff 0:=
     coeff_mul_X (translateSeed i a) 0
    rw[ite_eq_left rfl,mul_add,coeff_add,coeff_mul_C,hcoef,
     ha,seed_coeff_zero,MvPolynomial.pderiv_X_self,mul_one]
  · rw[ite_eq_right hji,add_zero,coeff_mul_C,ha,MvPolynomial.pderiv_X_of_ne hji,
     mul_zero,add_zero]
private theorem specialize_seed{A:Type*} [CommRing A](a:Seeds →+* A):
  (specializeJets a).comp (rootIncl.comp rootSeeds) =
   MvPolynomial.map (a.comp MvPolynomial.C):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[rootIncl,rootSeeds,specializeJets]
 · intro i
   have hidx:Fin.castLE (by decide:3≤4) (Fin.castLE (by decide:2≤3) i) =
     Fin.castAdd 2 i:=rfl
   simp only[RingHom.comp_apply,rootIncl,rootSeeds,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,MvPolynomial.rename_X,MvPolynomial.map_X]
   rw[hidx,specialize_seed_var]
private theorem pderiv_eval_at_const{A R:Type*} [CommSemiring A][Semiring R]
  (i:Fin 2)(g:R →+* MvPolynomial (Fin 2) A)(x:A)(f:(Polynomial R)):
  pderiv i (f.eval₂ g (MvPolynomial.C x)) =
   f.sum (fun j c=>pderiv i (g c)*(MvPolynomial.C x)^j):=by
 simp[eval₂_eq_sum,Polynomial.sum,map_sum,mul_comm]
theorem specialize_seedHasse_one{A:Type*} [CommRing A](a:Seeds →+* A)
  (i:Fin 2)(P:Jet):
  specializeJets a (toJet (seedHasse i 1 P)) =
   pderiv i (specializeJets a (toJet P)):=by
 let t:=specializeJets a
 let e:Seeds →+* MvPolynomial (Fin 2) A:=MvPolynomial.map (a.comp MvPolynomial.C)
 let y:A:=a (MvPolynomial.X 0)
 let v:A:=a (MvPolynomial.X 1)
 let b:Equation →+* MvPolynomial (Fin 2) A:=eval₂RingHom e (MvPolynomial.C y)
 have hroot:t.comp (rootIncl.comp toRoot)=b:=by
  apply Polynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,toRoot,b,coe_eval₂RingHom,eval₂_C]
    exact RingHom.congr_fun (specialize_seed a) c
  · simp only[RingHom.comp_apply,toRoot,b,coe_eval₂RingHom,eval₂_X,rootIncl,
     AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.rename_X]
    rw[show Fin.castLE (by decide:3≤4) (2:Fin 3)=Fin.natAdd 2 (0:Fin 2) from rfl]
    exact specialize_jet_var a 0
 have hjetHom:t.comp toJet=eval₂RingHom b (MvPolynomial.C v):=by
  apply Polynomial.ringHom_ext
  · intro Q
    simpa only[RingHom.comp_apply,toJet,coe_eval₂RingHom,eval₂_C] using
     RingHom.congr_fun hroot Q
  · simp only[RingHom.comp_apply,toJet,coe_eval₂RingHom,eval₂_X]
    rw[show(3:Fin 4)=Fin.natAdd 2 (1:Fin 2) from rfl]
    exact specialize_jet_var a 1
 have hjet (Q:Jet):t (toJet Q) =
   Q.eval₂ b (MvPolynomial.C v):=
  RingHom.congr_fun hjetHom Q
 have hInner (Q:Equation):
   (Q.sum fun k c=>monomial k ((translateSeed i c).coeff 1)).eval₂
    e (MvPolynomial.C y)=pderiv i (Q.eval₂ e (MvPolynomial.C y)):=by
  refine Eq.trans ?_ (pderiv_eval_at_const i e y Q).symm
  rw[eval₂_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only[eval₂_monomial,seed_coeff_one,e,MvPolynomial.pderiv_map]
 calc
  t (toJet (seedHasse i 1 P))=(seedHasse i 1 P).eval₂
    b (MvPolynomial.C v):=hjet _
  _=P.sum (fun j Q=>pderiv i (b Q)*(MvPolynomial.C v)^j):=by
   rw[seedHasse,eval₂_sum]
   apply Finset.sum_congr rfl
   intro j hj
   simp only[eval₂_monomial,b,coe_eval₂RingHom,hInner]
  _=pderiv i (P.eval₂ b (MvPolynomial.C v)):=by
   simp[eval₂_eq_sum,Polynomial.sum,map_sum]
   exact Finset.sum_congr rfl fun x _=>mul_comm _ _
  _=pderiv i (t (toJet P)):=congrArg (pderiv i) (hjet P).symm
def shiftedWord(P:Jet):List (Fin 2)→Jet
 | []=>P
 | i :: t=>seedHasse i 1 (shiftedWord P t)
theorem shift_word{h:ℕ}{rows:Banks}{s:Shape}
  (hshift:K1_14_3.SeedShift h rows s){W:ℕ}{P:Jet}(hP:P∈rows s W)
  (t:List (Fin 2)):
  shiftedWord P t∈rows s (W+2*h*t.length):=by
 induction t with
 | nil=>simpa[shiftedWord] using hP
 | cons i t ih=>
  have hs:=hshift _ _ ih i 1
  simpa[shiftedWord,Nat.mul_succ,Nat.add_assoc] using hs
theorem specialize_shiftedWord{A:Type*} [CommRing A](a:Seeds →+* A)
  (P:Jet)(t:List (Fin 2)):
  specializeJets a (toJet (shiftedWord P t)) =
   partialWord (specializeJets a (toJet P)) t:=by
 induction t with
 | nil=>rfl
 | cons i t ih=>simp only[shiftedWord,partialWord,specialize_seedHasse_one,ih]
end
section
open scoped nonZeroDivisors
private theorem presentation_jetInclude:
  seedPresentation.toRingHom.comp jetInclude=MvPolynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[jetInclude]
 · intro i
   change seedPresentation ((MvPolynomial.rename (Fin.natAdd 2)) (MvPolynomial.X i))=_
   rw[MvPolynomial.rename_X]
   exact seedPresentation_jet i
private theorem specialize_jetInclude{A:Type*} [CommRing A](q:Seeds →+* A)(s:Seeds):
  specializeJets q (jetInclude s)=MvPolynomial.C (q s):=by
 have h:=RingHom.congr_fun presentation_jetInclude s
 change seedPresentation (jetInclude s)=MvPolynomial.C s at h
 simp[specializeJets,h]
private def odeCoeff:ODE →+* Seeds:=
 eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
private theorem odeCoeff_surjective:Function.Surjective odeCoeff:=by
 let e:Seeds →+* ODE:=
  MvPolynomial.eval₂Hom (C.comp C) ![C (Polynomial.X:Polynomial FX),Polynomial.X]
 have he:odeCoeff.comp e=RingHom.id Seeds:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[e,odeCoeff]
  · intro i
    fin_cases i<;>simp[e,odeCoeff]
 intro s
 exact⟨e s,RingHom.congr_fun he s⟩
private theorem jetPlaneIncl_eq:jetPlaneIncl=jetInclude.comp odeCoeff:=by
 apply Polynomial.ringHom_ext
 · intro f
   have h:jetPlaneIncl.comp C=(jetInclude.comp odeCoeff).comp C:=by
    apply Polynomial.ringHom_ext
    · intro c
      simp[jetPlaneIncl,fixedIncl,K1_14_3.fixedEmbedding,toJet,toRoot,
       rootIncl,rootSeeds,jetInclude,odeCoeff]
    · simp[jetPlaneIncl,fixedIncl,K1_14_3.fixedEmbedding,toJet,toRoot,
       rootIncl,jetInclude,odeCoeff,AlgHom.toRingHom_eq_coe]
   exact RingHom.congr_fun h f
 · simp[jetPlaneIncl,fixedIncl,K1_14_3.fixedEmbedding,toJet,jetInclude,odeCoeff]
theorem imageIdeal_eq(I:Ideal Ambient):
  (I.comap jetPlaneIncl).map jetPlaneIncl=(I.comap jetInclude).map jetInclude:=by
 rw[jetPlaneIncl_eq, ←Ideal.comap_comap, ←Ideal.map_map,
  Ideal.map_comap_of_surjective _ odeCoeff_surjective]
private theorem specialize_ker{A:Type*} [CommRing A](q:Seeds →+* A):
  RingHom.ker (specializeJets q)=(RingHom.ker q).map jetInclude:=by
 rw[specializeJets, ←RingHom.comap_ker,MvPolynomial.ker_map, ←presentation_jetInclude,
  ←Ideal.map_map,
  Ideal.comap_map_of_bijective seedPresentation.toRingHom seedPresentation.bijective]
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem clear_denominators{A:Type*} [CommRing A][Nontrivial A]
  (q:Seeds →+* A)(hq:Function.Surjective q)(J:Ideal Ambient)(f:Ambient)
  (hf:specializeJets ((algebraMap A (FractionRing A)).comp q) f ∈
   J.map (specializeJets ((algebraMap A (FractionRing A)).comp q))):
  ∃s:Seeds,q s≠0∧jetInclude s*f∈J⊔(RingHom.ker q).map jetInclude:=by
 let e:=specializeJets q
 let a:=algebraMap (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) (FractionRing A))
 have he:Function.Surjective e:=
  (MvPolynomial.map_surjective _ hq).comp seedPresentation.surjective
 have hcomp:specializeJets ((algebraMap A (FractionRing A)).comp q)=a.comp e:=by
  apply RingHom.ext
  intro f
  change MvPolynomial.map ((algebraMap A (FractionRing A)).comp q) (seedPresentation f)=_
  rw[←MvPolynomial.map_map]
  rfl
 rw[hcomp, ←Ideal.map_map] at hf
 change a (e f)∈(J.map e).map a at hf
 obtain⟨_,⟨d,hd,rfl⟩,hmem⟩:=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff
   ((nonZeroDivisors A).map (MvPolynomial.C (σ:=Fin 2))) _ (J.map e) (e f)).mp hf
 obtain⟨s,hs⟩:=hq d
 rw[←hs, ←specialize_jetInclude, ←map_mul] at hmem
 rw[←Ideal.mem_comap,Ideal.comap_map_of_surjective _ he,
  ←RingHom.ker_eq_comap_bot,specialize_ker] at hmem
 exact⟨s,hs.symm ▸ nonZeroDivisors.ne_zero hd,hmem⟩
theorem clear_dual{I:Ideal Ambient}(hd:dual I){m:ℕ}{P:Jet}
  (hf:mapGenericJets (toJet P)∈(I.map mapGenericJets)^m):
  orderOn I P m:=by
 have hproper:I.map mapGenericJets≠ ⊤ := by
  intro ht
  have hsub:Subsingleton (OverJets I):=by
   change Subsingleton (CoordinateRing (I.map mapGenericJets))
   rw[ht]
   infer_instance
  exact(Nat.ne_of_gt hd) Module.finrank_zero_of_subsingleton
 rw[←Ideal.map_pow,mapGenericJets_eq] at hf
 have h:=clear_denominators (RingHom.id Seeds) Function.surjective_id (I^m) (toJet P)
  (by simpa only[RingHom.comp_id] using hf)
 obtain⟨s,hs,hmem⟩:=h
 have hnot:jetInclude s∉I:=by
  intro hin
  apply hproper
  have hm:=Ideal.mem_map_of_mem mapGenericJets hin
  rw[mapGenericJets_eq,specialize_jetInclude] at hm
  rw[mapGenericJets_eq]
  apply Ideal.eq_top_of_isUnit_mem _ hm
  have hz:algebraMap Seeds SeedField s≠0:=by
   intro he
   apply hs
   exact(IsFractionRing.injective Seeds SeedField)
    (he.trans ((algebraMap Seeds SeedField).map_zero).symm)
  exact(isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C
 refine⟨jetInclude s,hnot, ?_⟩
 simpa[hd,RingHom.ker_eq_comap_bot] using hmem
end
end
end K1_14_2_2_3
end
section
namespace K1_14_2_2_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2
def c1:Prop:=
 ∀I:Ideal Ambient,I.IsPrime →
  Module.Finite SeedField (OverJets I)→dual I →
  Module.finrank SeedField (OverJets I)<p →
  ∀(f:FibreRing) (r:ℕ),r<p →
   fibreContact (I.map mapGenericJets) f r →
   f∈(I.map mapGenericJets)^(r+1)
end
end K1_14_2_2_3
end
section
namespace K1_14_2_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 MvPolynomial
open scoped nonZeroDivisors
private theorem natCast_ne_zero{A:Type*} [Field A][CharP A p]{n:ℕ}
  (hpos:0<n)(hlt:n<p):(n:A)≠0:=by
 intro h
 exact(not_le_of_gt hlt) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff _ _ _).mp h))
private theorem separable_of_small_rank{A E:Type*} [Field A][Field E][CharP A p]
  [Algebra A E][Module.Finite A E](hsize:Module.finrank A E<p):
  Algebra.IsSeparable A E:=by
 constructor
 intro x
 have hx:IsIntegral A x:=Algebra.IsIntegral.isIntegral x
 let f:=minpoly A x
 have hpos:0<f.natDegree:=minpoly.natDegree_pos hx
 have hlt:f.natDegree<p:=(minpoly.natDegree_le x).trans_lt hsize
 change f.Separable
 apply(Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hx)).2
 intro hzero
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hpos.ne'
 have hcoeff:=congrArg (fun q:Polynomial A=>q.coeff n) hzero
 change f.derivative.coeff n=(0:Polynomial A).coeff n at hcoeff
 have hmonic:f.coeff f.natDegree=1:=(minpoly.monic hx).leadingCoeff
 rw[hn] at hmonic
 rw[Polynomial.coeff_derivative,Polynomial.coeff_zero, ←Nat.cast_succ,
  ←hn,hmonic,one_mul] at hcoeff
 exact natCast_ne_zero hpos hlt hcoeff
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem jet_fibre_prime{I:Ideal Ambient}(hI:I.IsPrime)(hd:dual I):
  (I.map mapGenericJets).IsPrime:=by
 let R:=MvPolynomial (Fin 2) Seeds
 let S:Submonoid R:=(nonZeroDivisors Seeds).map MvPolynomial.C
 let J:=I.map seedPresentation.toRingHom
 have hJ:J.IsPrime:=by
  change (I.map (seedPresentation:Ambient →+* R)).IsPrime
  rw[Ideal.map_comap_of_equiv seedPresentation]
  exact hI.comap _
 have hm:I.map mapGenericJets=J.map (algebraMap R FibreRing):=by
  rw[Ideal.map_map,mapGenericJets_eq]
  rfl
 have hproper:I.map mapGenericJets≠ ⊤ := by
  intro ht
  let:Subsingleton (OverJets I):=Ideal.Quotient.subsingleton_iff.mpr ht
  exact(Nat.ne_of_gt hd) (Module.finrank_eq_zero_of_subsingleton SeedField (OverJets I))
 have hdisj:Disjoint (S:Set R) (J:Set R):=
  (IsLocalization.map_algebraMap_ne_top_iff_disjoint S FibreRing J).mp (hm ▸ hproper)
 rw[hm]
 exact IsLocalization.isPrime_of_isPrime_disjoint S FibreRing J hJ hdisj
private def translate{A:Type*} [CommRing A](a:Fin 2→ A):
  MvPolynomial (Fin 2) A →+* MvPolynomial (Fin 2) A:=
 eval₂Hom C (fun i=>MvPolynomial.X i+C (a i))
private theorem translate_partial{A:Type*} [CommRing A](a:Fin 2→ A)
  (f:MvPolynomial (Fin 2) A)(i:Fin 2):
  translate a (pderiv i f)=pderiv i (translate a f):=by
 classical
 induction f using MvPolynomial.induction_on with
 | C c=>simp[translate]
 | add f g hf hg=>simp[hf,hg]
 | mul_X f j hf=>
  rw[pderiv_mul,map_add,map_mul,map_mul,hf,map_mul,pderiv_mul]
  by_cases hj:j=i
  · subst j
    simp[translate]
  · simp[translate,pderiv_X_of_ne hj]
private theorem translate_word{A E:Type*} [CommRing A][CommRing E]
  (c:A →+* E)(a:Fin 2→E)(f:MvPolynomial (Fin 2) A)(t:List (Fin 2)):
  partialWord (translate a (map c f)) t=translate a (map c (partialWord f t)):=by
 induction t with
 | nil=>rfl
 | cons i t ih=>rw[partialWord,partialWord,ih, ←translate_partial,pderiv_map]
theorem partial_append{A:Type*} [CommRing A](f:MvPolynomial (Fin 2) A)
  (i:Fin 2)(t:List (Fin 2)):
  partialWord f (t ++ [i])=partialWord (pderiv i f) t:=by
 induction t with
 | nil=>rfl
 | cons j t ih=>simp only[List.cons_append,partialWord,ih]
private theorem origin_order{E:Type*} [CommRing E]
  (hunit:∀n:ℕ,0<n→n<p→IsUnit (n:E))(r:ℕ)
  (hr:r<p)(f:MvPolynomial (Fin 2) E)
  (hf:∀t:List (Fin 2),t.length≤r→(partialWord f t).coeff 0=0):
  f∈idealOfVars (Fin 2) E^(r+1):=by
 classical
 induction r generalizing f with
 | zero=>
  apply(mem_pow_idealOfVars_iff' _ _).mpr
  intro m hm
  have hz:m=0:=(Finsupp.degree_eq_zero_iff m).mp (by omega)
  subst m
  exact hf [] (by simp)
 | succ r ih=>
  apply(mem_pow_idealOfVars_iff' _ _).mpr
  intro m hm
  by_cases hz:m=0
  · subst m
    exact hf [] (by simp)
  obtain⟨i,hi⟩:=Finsupp.ne_iff.mp hz
  change m i≠0 at hi
  have hs:Finsupp.single i 1≤ m:=Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  obtain⟨k,hk⟩:=le_iff_exists_add'.mp hs
  have hdeg:m.degree=k.degree+1:=by rw[hk,map_add,Finsupp.degree_single]
  have hsmall:k.degree<r+1:=by omega
  have hmem:=ih (Nat.lt_of_succ_lt hr) (pderiv i f) (fun t ht=>by
   rw[←partial_append]
   apply hf
   simpa using Nat.succ_le_succ ht)
  have hc:=(mem_pow_idealOfVars_iff' _ _).mp hmem k hsmall
  rw[coeff_pderiv, ←hk] at hc
  have hcast:IsUnit ((k i:E)+1):=by
   rw[←Nat.cast_succ]
   apply hunit _ (Nat.succ_pos _)
   have hle:=Finsupp.le_degree i k
   omega
  exact hcast.mul_left_eq_zero.mp hc
set_option maxHeartbeats 500000 in
private theorem contact_of_formallySmooth{A:Type*} [Field A][CharP A p]
  (J:Ideal (MvPolynomial (Fin 2) A))
  [Algebra.FormallySmooth A (MvPolynomial (Fin 2) A ⧸ J)]
  (f:MvPolynomial (Fin 2) A)(r:ℕ)(hr:r<p)(hf:fibreContact J f r):
  f∈J^(r+1):=by
 let R:=MvPolynomial (Fin 2) A
 let E:=R ⧸ J
 let B:=R ⧸ J^(r+1)
 let q:R →ₐ[A] E:=Ideal.Quotient.mkₐ A J
 let b:R →ₐ[A] B:=Ideal.Quotient.mkₐ A (J^(r+1))
 have hle:J^(r+1)≤J:=Ideal.pow_le_self (Nat.succ_ne_zero r)
 let g:B →ₐ[A] E:=Ideal.Quotient.factorₐ A hle
 have hker:RingHom.ker g=J.map b:=by
  change RingHom.ker (Ideal.Quotient.factor hle)=J.map (Ideal.Quotient.mk _)
  calc
   _=(RingHom.ker (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk (J^(r+1))):=
    Ideal.ker_quotient_lift (Ideal.Quotient.mk J) _
   _=_:=by rw[Ideal.mk_ker]
 have hnil:(RingHom.ker g)^(r+1)= ⊥ := by
  rw[hker, ←Ideal.map_pow]
  exact Ideal.map_quotient_self (J^(r+1))
 have hn:IsNilpotent (RingHom.ker g):=⟨r+1,hnil⟩
 have hg:Function.Surjective g:=Ideal.Quotient.factor_surjective hle
 let s:=Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) g hg hn
 have hs (x:E):g (s x)=x:=
  Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A E) g hg hn x
 let a (i:Fin 2):=q (MvPolynomial.X i)
 let F:=translate a (map (algebraMap A E) f)
 have he:(constantCoeff.comp ((translate a).comp (map (algebraMap A E))))=q.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[translate,q,E,R, ←MvPolynomial.algebraMap_eq]
  · intro i
    simp[translate,a]
 have hunit (n:ℕ) (hpos:0<n) (hlt:n<p):IsUnit (n:E):=by
  rw[←map_natCast (algebraMap A E)]
  exact(isUnit_iff_ne_zero.mpr (natCast_ne_zero hpos hlt:(n:A)≠0)).map (algebraMap A E)
 have hF:F∈idealOfVars (Fin 2) E^(r+1):=by
  refine origin_order hunit r hr F ?_
  intro t ht
  change constantCoeff (partialWord F t)=0
  rw[show F=translate a (map (algebraMap A E) f) from rfl,translate_word]
  change (constantCoeff.comp ((translate a).comp (map (algebraMap A E)))) (partialWord f t)=0
  rw[he]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf t ht)
 let w (i:Fin 2):=b (MvPolynomial.X i)-s (a i)
 let ev:MvPolynomial (Fin 2) E →+* B:=eval₂Hom s.toRingHom w
 have hw:(idealOfVars (Fin 2) E).map ev≤RingHom.ker g:=by
  rw[Ideal.map_le_iff_le_comap,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  change g (ev (MvPolynomial.X i))=0
  rw[show ev (MvPolynomial.X i)=w i by simp[ev]]
  change g (b (MvPolynomial.X i)-s (a i))=0
  rw[map_sub,hs]
  exact sub_self (a i)
 have hzero:ev F=0:=by
  have hm:=Ideal.mem_map_of_mem ev hF
  rw[Ideal.map_pow] at hm
  have hm':ev F∈(RingHom.ker g)^(r+1):=(pow_left_mono (r+1) hw) hm
  rw[hnil] at hm'
  exact Ideal.mem_bot.mp hm'
 have hcomp:(ev.comp (translate a)).comp (map (algebraMap A E))=b.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,map_C,translate,ev,eval₂Hom_C]
    change s (algebraMap A E c)=b (C c)
    rw[s.commutes, ←MvPolynomial.algebraMap_eq,b.commutes]
  · intro i
    simp[translate,ev,w]
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 change b f=0
 exact(RingHom.congr_fun hcomp f).symm.trans hzero
theorem proof:K1_14_2_2_3.c1:=by
 intro I hI hfinite hd hsize f r hr hf
 let J:=I.map mapGenericJets
 let:J.IsPrime:=jet_fibre_prime hI hd
 let:Module.Finite SeedField (FibreRing ⧸ J):=hfinite
 let:Field (FibreRing ⧸ J):=fieldOfFiniteDimensional SeedField _
 let:CharP SeedField p:=charP_of_injective_ringHom
  ((algebraMap FX SeedField).comp seedEmbedding).injective p
 let:Algebra.IsSeparable SeedField (FibreRing ⧸ J):=separable_of_small_rank hsize
 let:Algebra.FormallyEtale SeedField (FibreRing ⧸ J):=
  Algebra.FormallyEtale.of_isSeparable SeedField (FibreRing ⧸ J)
 exact contact_of_formallySmooth J f r hr hf
end
end K1_14_2_2_3_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
section
namespace K1_14_2_2_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
def ordinatePolynomial(G:ODE):(Polynomial SectionField):=
 G.map (eval₂RingHom (algebraMap FX SectionField) (sliceParameter 3))
def mixedPolynomial(G:ODE):(Polynomial SectionField):=
 G.eval₂
  (eval₂RingHom (Polynomial.C.comp (algebraMap FX SectionField))
   (Polynomial.C (sliceParameter 3)-Polynomial.C (sliceParameter 1) *
    (Polynomial.X:(Polynomial SectionField))))
  (Polynomial.X:(Polynomial SectionField))
abbrev JetImage(I:Ideal Ambient):=
 CoordinateRing (R:=ODE) (I.comap jetPlaneIncl)
def seedLineLift(I:Ideal Ambient):
  MvPolynomial (Fin 3) (JetImage I) →+* MvPolynomial (Fin 2) (CoordinateRing I):=
 MvPolynomial.eval₂Hom
  (MvPolynomial.C.comp (Ideal.quotientMap I jetPlaneIncl le_rfl))
  ![MvPolynomial.X 0,MvPolynomial.X 1,
   MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X 0)) +
    MvPolynomial.X 0*MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X 1))]
end
end K1_14_2_2_5
end
section
set_option maxHeartbeats 800000
namespace K1_14_2_2_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open scoped BigOperators
theorem parameter_eval_injective(i:Fin 4):
  Function.Injective (eval₂RingHom (algebraMap FX SectionField) (sliceParameter i)):=by
 let e:(Polynomial FX) →+* MvPolynomial (Fin 4) FX:=eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
 let r:MvPolynomial (Fin 4) FX →+* (Polynomial FX):=MvPolynomial.eval₂Hom Polynomial.C fun _=>(Polynomial.X:(Polynomial FX))
 have hr:r.comp e=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[r,e]
  · simp[r,e]
 have hh:eval₂RingHom (algebraMap FX SectionField) (sliceParameter i) =
   (algebraMap (MvPolynomial (Fin 4) FX) SectionField).comp e:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,e,coe_eval₂RingHom,eval₂_C]
    exact IsScalarTower.algebraMap_apply FX (MvPolynomial (Fin 4) FX) SectionField a
  · simp[e,sliceParameter]
 have he:Function.Injective e:=
  (show Function.LeftInverse r e from fun p=>RingHom.congr_fun hr p).injective
 rw[hh]
 exact(IsFractionRing.injective (MvPolynomial (Fin 4) FX) SectionField).comp he
theorem ordinatePolynomial_natDegree(G:ODE):
  (ordinatePolynomial G).natDegree=G.natDegree:=
 natDegree_map_eq_of_injective (parameter_eval_injective 3) _
theorem mixedPolynomial_monomial_le{G:ODE}(hG:G≠0){j i:ℕ}
  (hij:(G.coeff j).coeff i≠0):i+j≤(mixedPolynomial G).natDegree:=by
 classical
 let k:=algebraMap FX SectionField
 let a:=sliceParameter 1
 let b:=sliceParameter 3
 let z:(Polynomial SectionField):=C b-C a*(Polynomial.X:(Polynomial SectionField))
 let e:(Polynomial FX) →+* (Polynomial SectionField):=eval₂RingHom (C.comp k) z
 have ha:a≠0:=by
  have h:=(parameter_eval_injective 1).ne (X_ne_zero (R:=FX))
  simpa[a] using h
 have hz:z.natDegree=1:=by
  change (C b-C a*(Polynomial.X:(Polynomial SectionField))).natDegree=1
  rw[sub_eq_add_neg,add_comm, ←neg_mul, ←RingHom.map_neg]
  exact natDegree_linear (neg_ne_zero.mpr ha)
 have hz':z.leadingCoeff= -a:=by
  rw[leadingCoeff,hz]
  simp[z,coeff_mul_X]
 have he (p:(Polynomial FX)):e p=(p.map k).comp z:=by
  change p.eval₂ (C.comp k) z=_
  rw[Polynomial.comp,eval₂_map]
 have hd (p:(Polynomial FX)):(e p).natDegree=p.natDegree:=by
  rw[he,natDegree_comp,hz,mul_one,natDegree_map_eq_of_injective k.injective]
 have hcoeff (p:(Polynomial FX)) (n:ℕ) (hpn:p.natDegree≤n):
   (e p).coeff n=k (p.coeff n*(-1)^n)*a^n:=by
  by_cases hp:p.natDegree=n
  · subst n
    calc
     (e p).coeff p.natDegree=(e p).leadingCoeff:=by rw[leadingCoeff,hd]
     _=k (p.coeff p.natDegree)*(-a)^p.natDegree:=by
      rw[he,leadingCoeff_comp (by simp[hz]),hz',leadingCoeff_map,
       natDegree_map_eq_of_injective k.injective,coeff_natDegree]
     _=k (p.coeff p.natDegree*(-1)^p.natDegree)*a^p.natDegree:=by
      rw[map_mul,map_pow,map_neg,map_one,mul_assoc, ←mul_pow,neg_one_mul]
  · have hp':p.natDegree<n:=lt_of_le_of_ne hpn hp
    rw[coeff_eq_zero_of_natDegree_lt (by rwa[hd]),coeff_eq_zero_of_natDegree_lt hp']
    simp
 let D:=G.support.sup (fun v=>(G.coeff v).natDegree+v)
 have hD (v:ℕ) (hv:v∈G.support):(G.coeff v).natDegree+v≤D:=
  Finset.le_sup (f:=fun v=>(G.coeff v).natDegree+v) hv
 obtain⟨v₀,hv₀,hD₀⟩:=G.support.exists_mem_eq_sup (support_nonempty.mpr hG)
  (fun v=>(G.coeff v).natDegree+v)
 change D=(G.coeff v₀).natDegree+v₀ at hD₀
 set top:(Polynomial FX):= ∑v∈G.support,
  monomial (D-v) ((G.coeff v).coeff (D-v)*(-1)^(D-v)) with htopDef
 have htop:top≠0:=by
  have htop':top.coeff (D-v₀)≠0:=by
   rw[htopDef,finsetSum_coeff,Finset.sum_eq_single_of_mem v₀ hv₀]
   · rw[coeff_monomial_same,show D-v₀=(G.coeff v₀).natDegree by omega,
      coeff_natDegree]
     exact mul_ne_zero (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hv₀))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
   · intro v hv hne
     have:=hD v hv
     exact coeff_monomial_of_ne _ (by omega)
  intro h
  exact htop' (by simp[h])
 let t:=eval₂RingHom k a
 have ht:t top≠0:=by
  have h:t top≠t 0:=(parameter_eval_injective 1).ne htop
  simpa only[map_zero] using h
 have hcoeffD:(mixedPolynomial G).coeff D=t top:=by
  change (G.eval₂ e (Polynomial.X:(Polynomial SectionField))).coeff D=t top
  rw[eval₂_eq_sum,Polynomial.sum,finsetSum_coeff,htopDef,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hb:=hD v hv
  rw[coeff_mul_X_pow',ite_eq_left (show v≤D by omega),hcoeff _ _ (by omega)]
  simp[t,eval₂_monomial]
 have hDle:D≤(mixedPolynomial G).natDegree:=
  le_natDegree_of_ne_zero (hcoeffD.trans_ne ht)
 have hj:j∈G.support:=by
  apply mem_support_iff.mpr
  intro h
  exact hij (by simp[h])
 exact((Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans (hD _ hj)).trans hDle
end
end K1_14_2_2_5
end
section
namespace K1_14_2_2_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open scoped nonZeroDivisors
private def jetCoords:Seeds →+* Ambient:=
 (MvPolynomial.rename (fun i:Fin 2=>(Fin.castLE (by decide:2≤4) i)+2)).toRingHom
private def toODE:Seeds →+* ODE:=
 MvPolynomial.eval₂Hom
  ((Polynomial.C:(Polynomial FX) →+* ODE).comp (Polynomial.C:FX →+* (Polynomial FX)))
  ![(Polynomial.C:(Polynomial FX) →+* ODE) (Polynomial.X:(Polynomial FX)),(Polynomial.X:ODE)]
private theorem jetPlane_C(f:(Polynomial FX)):
  jetPlaneIncl (C f)= ordinateIncl f:=by
 have h:(rootIncl.comp toRoot).comp (Polynomial.mapRingHom MvPolynomial.C) =
   ordinateIncl:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[ordinateIncl,rootIncl,toRoot,rootSeeds]
  · simp[ordinateIncl,rootIncl,toRoot]
 simpa[jetPlaneIncl,toJet,fixedIncl,K1_14_3.fixedEmbedding] using
  RingHom.congr_fun h f
private theorem jetPlane_X:jetPlaneIncl (Polynomial.X:ODE)=MvPolynomial.X 3:=by
 change ((Polynomial.X:ODE).map (Polynomial.mapRingHom MvPolynomial.C)).eval₂
  (rootIncl.comp toRoot) (MvPolynomial.X 3)=_
 rw[Polynomial.map_X,Polynomial.eval₂_X]
private theorem jetCoords_eq:jetCoords=jetPlaneIncl.comp toODE:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[jetCoords,toODE,jetPlane_C,ordinateIncl]
 · intro i
   fin_cases i<;>simp[jetCoords,toODE,jetPlane_C,jetPlane_X,ordinateIncl]
private theorem jetCoords_injective:Function.Injective jetCoords:=
 MvPolynomial.rename_injective _ (by
  intro i j h
  fin_cases i<;>fin_cases j<;>first | rfl | contradiction)
private abbrev ParentField(I:Ideal Ambient):=FractionRing (Ambient ⧸ I)
private def parentMap(I:Ideal Ambient):Ambient →+* ParentField I:=by
 let q:Ambient →+* (Ambient ⧸ I):=Ideal.Quotient.mk I
 let f:(Ambient ⧸ I) →+* ParentField I:=algebraMap _ _
 exact f.comp q
private theorem comap_ne_bot{I:Ideal Ambient}(hI:Active I)(hn:¬ dual I):
  I.comap jetPlaneIncl≠ ⊥ := by
 intro hz
 have:I.IsPrime:=hI.prime
 let q:=parentMap I
 have hq:Function.Injective ((Ideal.Quotient.mk I).comp jetCoords):=by
  have hjet:Function.Injective ((Ideal.Quotient.mk I).comp jetPlaneIncl):=by
   apply(RingHom.injective_iff_ker_eq_bot _).2
   simpa[←RingHom.comap_ker,Ideal.mk_ker] using hz
  rw[jetCoords_eq, ←RingHom.comp_assoc]
  refine hjet.comp ?_
  intro x y hxy
  apply jetCoords_injective
  rw[jetCoords_eq]
  exact congrArg jetPlaneIncl hxy
 have hj:Function.Injective (q.comp jetCoords):=
  (IsFractionRing.injective (Ambient ⧸ I) (ParentField I)).comp hq
 let t:SeedField →+* ParentField I:=IsFractionRing.lift hj
 let e:FibreRing →+* ParentField I:=
  MvPolynomial.eval₂Hom t ![q (MvPolynomial.X 0),q (MvPolynomial.X 1)]
 have hC (a:FX):t (algebraMap FX SeedField a)=q (MvPolynomial.C a):=by
  rw[IsScalarTower.algebraMap_apply FX Seeds SeedField]
  simp[t,jetCoords]
 have hX (i:Fin 2):t (generic i)=q (MvPolynomial.X
   (Fin.castLE (by decide:2≤4) i+2)):=by
  simp[t,generic,jetCoords]
 have he:e.comp mapGenericJets=q:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa[e,mapGenericJets] using hC c
  · intro i
    fin_cases i<;>simp[e,mapGenericJets,hX]
 have:Module.Finite SeedField (OverJets I):=hI.jet_finite
 have hzero:Module.finrank SeedField (OverJets I)=0:=Nat.eq_zero_of_not_pos hn
 have:Subsingleton (OverJets I):=
  (Module.finrank_eq_zero_iff_of_free SeedField (OverJets I)).mp hzero
 have htop:(1:FibreRing)∈I.map mapGenericJets:=
  Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
 have hle:I.map mapGenericJets≤RingHom.ker e:=by
  rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,he]
  intro x hx
  change q x=0
  simp[q,parentMap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
 have hbad:e 1=0:=RingHom.mem_ker.mp (hle htop)
 rw[map_one] at hbad
 exact(one_ne_zero:(1:ParentField I)≠0) hbad
attribute [local instance] Polynomial.algebra in
theorem jet_image_principal{I:Ideal Ambient}(hI:Active I)(hn:¬ dual I):
  ∃G:ODE,G≠0∧I.comap jetPlaneIncl=Ideal.span {G}:=by
 let P:=I.comap jetPlaneIncl
 have:I.IsPrime:=hI.prime
 have:P.IsPrime:=Ideal.comap_isPrime jetPlaneIncl I
 let F:=FractionRing ((Polynomial FX))
 let M:Submonoid ODE:=(nonZeroDivisors ((Polynomial FX))).map (Polynomial.C:(Polynomial FX) →+* ODE)
 have:=Polynomial.isLocalization (nonZeroDivisors ((Polynomial FX))) F
 have hdisj:Disjoint (M:Set ODE) (P:Set ODE):=by
  rw[Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ h
  change jetPlaneIncl (C a)∈I at h
  rw[jetPlane_C] at h
  have hq:((Ideal.Quotient.mk I).comp ordinateIncl) a=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact(mem_nonZeroDivisors_iff_ne_zero.mp ha)
   (hI.ordinate_dominant (hq.trans (map_zero _).symm))
 let Q:=P.map (algebraMap ODE (Polynomial F))
 have:Q.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial F) P inferInstance hdisj
 have hle₀:=Ideal.height_le_ringKrullDim_of_isPrime (I:=Q)
 have hdim:ringKrullDim (Polynomial F)=1:=by simp[ringKrullDim_eq_zero_of_field]
 rw[hdim] at hle₀
 have hle:P.height≤1:=by
  rw[←IsLocalization.height_map_of_disjoint (S:=(Polynomial F)) M P hdisj]
  exact WithBot.coe_le_coe.mp hle₀
 have hp:P≠ ⊥ := comap_ne_bot hI hn
 have hone:1≤P.height:=by
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp)
 obtain⟨G,hG⟩:=(UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  (le_antisymm hle hone)).principal
 refine⟨G, ?_,hG⟩
 intro hzero
 exact hp (by simpa[hzero] using hG)
end
end K1_14_2_2_5
end
end
section
namespace K1_14_2_2_5
noncomputable section
open K1_14_2 K1_14_2_2 Polynomial
open scoped BigOperators
private theorem caps_one:ODECaps (1:ODE) 0 0:=by
 refine⟨one_ne_zero,by simp, ?_⟩
 intro j i h
 by_cases hj:j=0
 · subst j
   by_cases hi:i=0
   · simp[hi]
   · simp[coeff_one,hi] at h
 · simp[coeff_one,hj] at h
private theorem caps_mul{F G:ODE}{B J B' J':ℕ}
  (hF:ODECaps F B J)(hG:ODECaps G B' J'):
  ODECaps (F*G) (B+B') (J+J'):=by
 classical
 refine⟨mul_ne_zero hF.1 hG.1,natDegree_mul_le_of_le hF.2.1 hG.2.1, ?_⟩
 intro j i h
 by_contra! hdeg
 apply h
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro v hv
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro y hy
 have hv':=Finset.HasAntidiagonal.mem_antidiagonal.mp hv
 have hy':=Finset.HasAntidiagonal.mem_antidiagonal.mp hy
 by_cases h1:(F.coeff v.1).coeff y.1=0
 · rw[h1,zero_mul]
 by_cases h2:(G.coeff v.2).coeff y.2=0
 · rw[h2,mul_zero]
 have hF':=hF.2.2 _ _ h1
 have hG':=hG.2.2 _ _ h2
 omega
theorem product_caps{α:Type*}(S:Finset α)(g:α→ODE)(b j:α→ℕ)
  (h:∀i∈S,ODECaps (g i) (b i) (j i)):
  ODECaps (∏i∈S,g i) (∑i∈S,b i) (∑i∈S,j i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using caps_one
 | @insert a S ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha,Finset.sum_insert ha]
  exact caps_mul (h _ (Finset.mem_insert_self _ _))
   (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
theorem product_fixedOn{α:Type*}{S:Finset α}{a:α}(ha:a∈S)
  (g:α→ODE){I:Ideal Ambient}(h:fixedOn (g a) I):
  fixedOn (∏i∈S,g i) I:=by
 obtain⟨q,hq⟩:=Finset.dvd_prod_of_mem g ha
 change jetPlaneIncl (∏i∈S,g i)∈I
 rw[hq,map_mul,mul_comm]
 exact I.mul_mem_left _ h
end
end K1_14_2_2_5
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_5
noncomputable section
open K1_14_2 K1_14_2_2 Polynomial
open scoped BigOperators
def c1:Prop:=
 ∀(I:Ideal Ambient) (G:ODE),Active I→G≠0 →
  I.comap jetPlaneIncl=Ideal.span {G} →
  Function.Injective (seedLineLift I)
def c2:Prop:=
 ∀(I:Ideal Ambient) (G:ODE),
  I.comap jetPlaneIncl=Ideal.span {G}→Function.Injective (seedLineLift I) →
  (∃f:((Polynomial SectionField) ⧸ Ideal.span {ordinatePolynomial G}) →ₗ[SectionField]
   OverOrdinate I,Function.Injective f) ∧
  (∃f:((Polynomial SectionField) ⧸ Ideal.span {mixedPolynomial G}) →ₗ[SectionField]
   OverMixed I,Function.Injective f)
theorem parent_caps(h1:c1)(h2:c2){I:Ideal Ambient}
  (hI:Active I)(hn:¬ dual I):
  ∃G:ODE,ODECaps G (sectionDegree I 2) (sectionDegree I 1)∧fixedOn G I:=by
 obtain⟨G,hG,hi⟩:=jet_image_principal hI hn
 obtain⟨⟨f,hf⟩,⟨g,hg⟩⟩:=h2 I G hi (h1 I G hI hG hi)
 have:=hI.ordinate_finite
 have:=hI.mixed_finite
 have ho:=LinearMap.finrank_le_finrank_of_injective (f:=f) hf
 have hm:=LinearMap.finrank_le_finrank_of_injective (f:=g) hg
 rw[finrank_quotient_span_eq_natDegree,ordinatePolynomial_natDegree] at ho
 rw[finrank_quotient_span_eq_natDegree] at hm
 refine⟨G,⟨hG,ho,fun j i h=>(mixedPolynomial_monomial_le hG h).trans hm⟩, ?_⟩
 change G∈I.comap jetPlaneIncl
 rw[hi]
 exact Ideal.subset_span rfl
end
end K1_14_2_2_5
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace K1_14_2_2_5_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_5 Polynomial
private abbrev seedIncl:Seeds →+* Ambient:=rootIncl.comp rootSeeds
private theorem seed_dominant{I:Ideal Ambient}(hI:Active I):
  Function.Injective ((Ideal.Quotient.mk I).comp seedIncl):=by
 let q:=(Ideal.Quotient.mk (I.map mapGenericSeed)).comp mapGenericSeed
 let e:SeedField →+* OverSeeds I:=algebraMap SeedField (OverSeeds I)
 have he:q.comp seedIncl=e.comp (algebraMap Seeds SeedField):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply]
    rw[←MvPolynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply FX Seeds SeedField]
    simp[q,rootIncl,rootSeeds,mapGenericSeed]
    rfl
  · intro i
    fin_cases i<;>simp[q,seedIncl,rootIncl,rootSeeds,mapGenericSeed,e,generic]<;>rfl
 let:Nontrivial (OverSeeds I):=Module.nontrivial_of_finrank_pos hI.seed_size.1
 apply(injective_iff_map_eq_zero ((Ideal.Quotient.mk I).comp seedIncl)).2
 intro f hf
 have hmem:seedIncl f∈I:=Ideal.Quotient.eq_zero_iff_mem.mp hf
 have hz:q (seedIncl f)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem mapGenericSeed hmem)
 have hzero:(e.comp (algebraMap Seeds SeedField)) f=0:=by
  rw[←he]
  exact hz
 have hinj:Function.Injective (e.comp (algebraMap Seeds SeedField)):=
  e.injective.comp (IsFractionRing.injective Seeds SeedField)
 exact hinj (hzero.trans (map_zero (e.comp (algebraMap Seeds SeedField))).symm)
private theorem jetPlane_C(f:(Polynomial FX)):
  jetPlaneIncl (C f)= ordinateIncl f:=by
 have h:(rootIncl.comp toRoot).comp (Polynomial.mapRingHom MvPolynomial.C) =
   ordinateIncl:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[ordinateIncl,rootIncl,toRoot,rootSeeds]
  · simp[ordinateIncl,rootIncl,toRoot]
 simpa[jetPlaneIncl,toJet,fixedIncl,K1_14_3.fixedEmbedding] using
  RingHom.congr_fun h f
private instance jetImagePrime (I:Ideal Ambient)[I.IsPrime]:
  (I.comap jetPlaneIncl).IsPrime:=
 (inferInstance:I.IsPrime).comap jetPlaneIncl
private abbrev JetField(I:Ideal Ambient):=FractionRing (JetImage I)
private abbrev ParentField(I:Ideal Ambient):=FractionRing (CoordinateRing I)
private def jetMap(I:Ideal Ambient):ODE →+* JetField I:=
 (algebraMap (JetImage I) (JetField I)).comp (Ideal.Quotient.mk _)
private def parentMap(I:Ideal Ambient):Ambient →+* ParentField I:=
 (algebraMap (CoordinateRing I) (ParentField I)).comp (Ideal.Quotient.mk I)
private def jetToParent(I:Ideal Ambient)[I.IsPrime]:JetField I →+* ParentField I:=
 IsFractionRing.lift (K:=JetField I)
  (g:=(algebraMap (CoordinateRing I) (ParentField I)).comp
   (Ideal.quotientMap I jetPlaneIncl le_rfl))
  ((IsFractionRing.injective (CoordinateRing I) (ParentField I)).comp
   Ideal.quotientMap_injective)
private theorem jetToParent_jetMap(I:Ideal Ambient)[I.IsPrime](f:ODE):
  jetToParent I (jetMap I f)=parentMap I (jetPlaneIncl f):=by
 simp[jetToParent,jetMap,parentMap,Ideal.quotientMap_mk]
private theorem ordinate_injective{I:Ideal Ambient} [I.IsPrime](hI:Active I):
  Function.Injective ((jetMap I).comp (C:(Polynomial FX) →+* ODE)):=by
 intro f g h
 apply hI.ordinate_dominant
 have h':=congrArg (jetToParent I) h
 simp only[RingHom.comp_apply,jetToParent_jetMap,jetPlane_C,parentMap] at h'
 exact IsFractionRing.injective (CoordinateRing I) (ParentField I) h'
private theorem jet_trdeg{I:Ideal Ambient} [I.IsPrime](hI:Active I)
  {G:ODE}(hG:G≠0)(hGI:G∈I.comap jetPlaneIncl):
  Algebra.trdeg FX (JetField I)=1:=by
 let:FaithfulSMul ((Polynomial FX)) (JetField I):=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (ordinate_injective hI)
 let v:=jetMap I (Polynomial.X:ODE)
 have hπ:(aeval v:ODE →ₐ[(Polynomial FX)] JetField I).toRingHom=jetMap I:=by
  apply Polynomial.ringHom_ext
  · intro a
    change aeval v (C a)=_
    rw[aeval_C]
    rfl
  · change aeval v (Polynomial.X:ODE)=jetMap I (Polynomial.X:ODE)
    exact aeval_X v
 have hv:IsAlgebraic ((Polynomial FX)) v:=by
  refine⟨G,hG, ?_⟩
  change (aeval v:ODE →ₐ[(Polynomial FX)] JetField I).toRingHom G=0
  rw[hπ]
  change algebraMap (JetImage I) (JetField I) (Ideal.Quotient.mk _ G)=0
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr hGI,map_zero]
 have hpoly (f:ODE):IsAlgebraic ((Polynomial FX)) (jetMap I f):=by
  rw[←hπ]
  exact(Algebra.isAlgebraic_adjoin_singleton_iff.mpr hv) _
   (Polynomial.aeval_mem_adjoin_singleton _ _)
 let:Algebra.IsAlgebraic ((Polynomial FX)) (JetField I):=by
  constructor
  intro z
  obtain⟨f,g, -,rfl⟩:=IsFractionRing.div_surjective (JetImage I) z
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective f
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective g
  rw[div_eq_mul_inv]
  exact(hpoly f).mul (hpoly g).inv
 rw[←trdeg_add_eq FX ((Polynomial FX)),
  Polynomial.trdeg_of_isDomain,trdeg_eq_zero (R:=(Polynomial FX)),add_zero]
private theorem jetBase_toParent(I:Ideal Ambient)[I.IsPrime](a:FX):
  jetToParent I (algebraMap FX (JetField I) a)=parentMap I (MvPolynomial.C a):=by
 change jetToParent I (jetMap I (C (C a)))=_
 rw[jetToParent_jetMap,jetPlane_C]
 simp[ordinateIncl]
private theorem not_both_algebraic{k M E:Type} [Field k][Field M][Field E]
  [Algebra k M][Algebra M E](hM:Algebra.trdeg k M=1)(x y:E)
  (hseed:Function.Injective
   (MvPolynomial.eval₂Hom ((algebraMap M E).comp (algebraMap k M)) (![x,y]:Fin 2→E))):
  ¬ (IsAlgebraic M x∧IsAlgebraic M y):=by
 intro h
 let F:=algebraicClosure M E
 let:Algebra k F:=((algebraMap M F).comp (algebraMap k M)).toAlgebra
 let:IsScalarTower k M F:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let t:Fin 2→F:=
  ![⟨x,mem_algebraicClosure_iff.mpr h.1⟩,⟨y,mem_algebraicClosure_iff.mpr h.2⟩]
 let f:MvPolynomial (Fin 2) k →ₐ[k] F:=MvPolynomial.aeval t
 have he:F.subtype.comp f.toRingHom =
   MvPolynomial.eval₂Hom ((algebraMap M E).comp (algebraMap k M)) ![x,y]:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change F.subtype (MvPolynomial.aeval t (MvPolynomial.C a))=_
    rw[MvPolynomial.aeval_C,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    rfl
  · intro i
    change F.subtype (MvPolynomial.aeval t (MvPolynomial.X i))=_
    rw[MvPolynomial.aeval_X,MvPolynomial.eval₂Hom_X']
    fin_cases i<;>rfl
 have hinj:Function.Injective f:=by
  intro p q hpq
  apply hseed
  rw[←he]
  exact congrArg F.subtype hpq
 have htr:=trdeg_le_of_injective f hinj
 rw[←trdeg_add_eq k M (A:=F),hM,trdeg_eq_zero (R:=M),add_zero,
  MvPolynomial.trdeg_of_isDomain] at htr
 have hbad:(2:Cardinal.{0})≤1:=by
  simpa only[Cardinal.lift_id,Cardinal.mk_fin,Nat.cast_ofNat] using htr
 have hn:(2:ℕ)≤1:=by exact_mod_cast hbad
 omega
theorem proof:K1_14_2_2_5.c1:=by
 intro I G hI hG he
 let:I.IsPrime:=hI.prime
 let:Algebra (JetField I) (ParentField I):=(jetToParent I).toAlgebra
 let:Infinite (JetField I):=Infinite.of_injective _ (ordinate_injective hI)
 have hGI:G∈I.comap jetPlaneIncl:=by
  rw[he]
  exact Ideal.subset_span rfl
 let x:=parentMap I (MvPolynomial.X 0)
 let y:=parentMap I (MvPolynomial.X 1)
 let m:JetImage I →+* JetField I:=algebraMap _ _
 let n:CoordinateRing I →+* ParentField I:=algebraMap _ _
 have hcomp:(MvPolynomial.map n).comp (seedLineLift I) =
   (genericLine (M:=JetField I) x y).comp (MvPolynomial.map m):=by
  letI:AddMonoidHomClass (MvPolynomial (Fin 2) (CoordinateRing I) →+* MvPolynomial (Fin 2) (ParentField I)) (MvPolynomial (Fin 2) (CoordinateRing I)) (MvPolynomial (Fin 2) (ParentField I)):=RingHomClass.toAddMonoidHomClass
  letI:MonoidHomClass (MvPolynomial (Fin 2) (CoordinateRing I) →+* MvPolynomial (Fin 2) (ParentField I)) (MvPolynomial (Fin 2) (CoordinateRing I)) (MvPolynomial (Fin 2) (ParentField I)):=RingHomClass.toMonoidHomClass
  apply MvPolynomial.ringHom_ext
  · intro b
    simp[seedLineLift,genericLine,m,n,jetToParent,RingHom.algebraMap_toAlgebra]
  · intro i
    fin_cases i<;>simp[seedLineLift,genericLine,x,y,n,parentMap]
 have hseed:MvPolynomial.eval₂Hom
   ((algebraMap (JetField I) (ParentField I)).comp (algebraMap FX (JetField I)))
    (![x,y]:Fin 2→ ParentField I)=(parentMap I).comp seedIncl:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    change jetToParent I (algebraMap FX (JetField I) a) =
     parentMap I (seedIncl (MvPolynomial.C a))
    rw[jetBase_toParent]
    simp[seedIncl,rootIncl,rootSeeds]
  · intro i
    fin_cases i<;>simp[x,y,seedIncl,rootIncl,rootSeeds]
 have hseed_inj:Function.Injective (MvPolynomial.eval₂Hom
   ((algebraMap (JetField I) (ParentField I)).comp (algebraMap FX (JetField I)))
    (![x,y]:Fin 2→ ParentField I)):=by
  rw[hseed]
  exact(IsFractionRing.injective (CoordinateRing I) (ParentField I)).comp (seed_dominant hI)
 have ht:¬ (IsAlgebraic (JetField I) x∧IsAlgebraic (JetField I) y):=
  not_both_algebraic (k:=FX) (M:=JetField I) (E:=ParentField I)
   (jet_trdeg hI hG hGI) x y hseed_inj
 have hinj:Function.Injective ((MvPolynomial.map n).comp (seedLineLift I)):=by
  rw[hcomp]
  exact(genericLine_injective (M:=JetField I) (E:=ParentField I) x y ht).comp
   (MvPolynomial.map_injective m (IsFractionRing.injective (JetImage I) (JetField I)))
 intro p q hpq
 apply hinj
 exact congrArg (MvPolynomial.map n) hpq
end
end K1_14_2_2_5_1
end
section
namespace K1_14_2_2_4_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2
abbrev Plane(F:Type) [Field F]:=MvPolynomial (Fin 2) F
abbrev PlaneSection{F:Type} [Field F] (φ:Ambient →+* Plane F) (I:Ideal Ambient):=
 Plane F ⧸ I.map φ
abbrev RowIdeal(P Q:Jet):Ideal Ambient:=Ideal.span {toJet P,toJet Q}
abbrev PlaneIntersection{F:Type} [Field F] (f g:Plane F):=
 Plane F ⧸ Ideal.span {f,g}
def lineValues(mixed:Bool):Fin 4→ Plane SectionField:=
 ![MvPolynomial.C (sliceParameter 2)-MvPolynomial.C (sliceParameter 0)*MvPolynomial.X 0,
  MvPolynomial.X 0,
  if mixed then
   MvPolynomial.C (sliceParameter 3)-MvPolynomial.C (sliceParameter 1)*MvPolynomial.X 1
  else MvPolynomial.C (sliceParameter 3),
  MvPolynomial.X 1]
def lineMap(mixed:Bool):Ambient →+* Plane SectionField:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SectionField)) (lineValues mixed)
structure SectionChart(F:Type) [Field F] (φ:Ambient →+* Plane F) (k:Fin 4):Prop where
 flat:letI:=φ.toAlgebra;Module.Flat Ambient (Plane F)
 finite_rank:∀I:Ideal Ambient,Active I →
  Module.Finite F (PlaneSection φ I) ∧
   Module.finrank F (PlaneSection φ I)=sectionDegree I k
 prime_over:∀I:Ideal Ambient,I.IsPrime→I.map φ≠ ⊤ →
  (I.map φ).IsPrime∧(I.map φ).comap φ=I
 relPrime:∀a b:Ambient,IsRelPrime a b→IsRelPrime (φ a) (φ b)
end
end K1_14_2_2_4_5
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_4_3
open K1_14 K1_14_2 K1_14_2_2 Polynomial
noncomputable def ordinaryIncl:Equation →+* Ambient:=toJet.comp C
@[simp] theorem ordinaryIncl_apply (f:Equation):
  ordinaryIncl f=toJet (C f):=rfl
abbrev ParentLocal(I:Ideal Ambient) [I.IsPrime]:=Localization.AtPrime I
noncomputable abbrev parentLocalMap(I:Ideal Ambient)[I.IsPrime]:
  Ambient →+* ParentLocal I:=algebraMap Ambient (ParentLocal I)
noncomputable def jetImageIdeal(I:Ideal Ambient):Ideal Ambient:=
 (I.comap jetPlaneIncl).map jetPlaneIncl
noncomputable abbrev JetQuotient(I:Ideal Ambient)[I.IsPrime]:=
 let R:=ParentLocal I
 letI:CommRing R:=inferInstanceAs (CommRing (Localization.AtPrime I))
 let J:Ideal R:=(jetImageIdeal I).map (parentLocalMap I)
 R ⧸ (J:Submodule R R)
noncomputable abbrev jetQuotientMap(I:Ideal Ambient)[I.IsPrime]:
  ParentLocal I →+* JetQuotient I:=Ideal.Quotient.mk _
end K1_14_2_2_4_3
end
end
