-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart151
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
set_option autoImplicit true
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 8
namespace lQf
noncomputable section
open a6C dHs lEQ Polynomial
theorem mhO{R:Type*} [CommRing R]{M:Ideal R}{f a:R}{n:ℕ}
  (hM:M=Ideal.span {f})(hf:Function.Injective (fun x:R=>f*x))
  (h:f*a∈M^(n+1)):a∈M^n:=by
 rw[pow_succ',show M*M^n=Ideal.span {f}*M^n from congrArg (· * M^n) hM] at h
 obtain⟨b,hb,he⟩:=Ideal.mem_span_singleton_mul.mp h
 exact(hf he) ▸ hb
private theorem mhZ{R:Type*} [CommRing R]{M F T:Ideal R}
  (hM:M=F⊔T)(n:ℕ):M^(n+1)≤F*M^n⊔T^(n+1):=by
 induction n with
 | zero=>simpa using hM.le
 | succ n ih=>
  have hTM:T≤M:=hM ▸ le_sup_right
  calc
   M^(n+1+1)=(F⊔T)*M^(n+1):=by rw[pow_succ', ←hM]
   _=F*M^(n+1)⊔T*M^(n+1):=Ideal.sup_mul F T _
   _≤F*M^(n+1)⊔T*(F*M^n⊔T^(n+1)):=
    sup_le_sup_left (Ideal.mul_mono_right ih) _
   _≤F*M^(n+1)⊔T^(n+1+1):=by
    rw[Ideal.mul_sup, ←mul_assoc T F,mul_comm T F,mul_assoc, ←pow_succ' T]
    apply sup_le le_sup_left (sup_le ?_ le_sup_right)
    rw[pow_succ' M]
    exact(Ideal.mul_mono_right (Ideal.mul_mono_left hTM)).trans le_sup_left
theorem mhN{R:Type*} [CommRing R][IsDomain R]{M:Ideal R}
  {f t a:R}{n:ℕ}(hf:Prime f)(hM:M=Ideal.span {f,t})
  (h:f*a∈M^(n+1)):a∈M^n:=by
 let F:Ideal R:=Ideal.span {f}
 let T:Ideal R:=Ideal.span {t}
 have hs:M=F⊔T:=hM.trans (Ideal.span_insert _ _)
 have hinj:Function.Injective (fun x:R=>f*x):=fun _ _ h=>mul_left_cancel₀ hf.ne_zero h
 by_cases ht:f∣t
 · have hTF:T≤F:=Ideal.span_singleton_le_span_singleton.mpr ht
   exact mhO (hs.trans (sup_eq_left.mpr hTF)) hinj h
 have hparts:=mhZ hs n h
 obtain⟨b,hb,c,hc,he⟩:=Submodule.mem_sup.mp hparts
 obtain⟨x,hx,rfl⟩:=Ideal.mem_span_singleton_mul.mp hb
 change c∈(Ideal.span ({t}:Set R))^(n+1) at hc
 rw[Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hc
 obtain⟨y,rfl⟩:=hc
 have hdiv:f∣t^(n+1)*y:=⟨a-x,by
  rw[mul_sub, ←he,add_sub_cancel_left]⟩
 obtain⟨z,rfl⟩:=(hf.dvd_or_dvd hdiv).resolve_left (fun hd=>ht (hf.dvd_of_dvd_pow hd))
 have ha:x+t^(n+1)*z=a:=hinj (by
  change f*(x+t^(n+1)*z)=f*a
  rw[mul_add, ←mul_left_comm (t^(n+1)) f]
  exact he)
 have htM:t∈M:=hM ▸ Ideal.subset_span (by simp)
 rw[←ha]
 exact(M^n).add_mem hx ((M^n).mul_mem_right _
  (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow htM (n+1))))
theorem mhW(I:Ideal dJB)[I.IsPrime](hd:dual I)(P:Jet)(n:ℕ):
  lFU I P n↔lVb I (toJet P)∈(I.map (lVb I))^n:=by
 simp only[lFU,ite_eq_left hd,sup_bot_eq]
 rw[←Ideal.map_pow,IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (lQO I)]
 rfl
theorem mhX(I:Ideal dJB)[I.IsPrime](hd:¬ dual I)(P:Jet)(n:ℕ):
  lFU I P n↔lTD I (lVb I (toJet P)) ∈
   ((I.map (lVb I)).map (lTD I))^n:=by
 simp only[lFU,ite_eq_right hd]
 rw[←Ideal.map_pow (lTD I) (I.map (lVb I)) n,
  Ideal.mem_quotient_iff_mem_sup, ←Ideal.map_pow, ←Ideal.map_sup,
  IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (lQO I)]
 rfl
theorem mhV{I:Ideal dJB}{P:Jet}{a b:ℕ}(hab:a≤b)
  (h:lFU I P b):lFU I P a:=by
 classical
 obtain⟨s,hs,h⟩:=h
 let J:Ideal dJB:=if dual I then ⊥ else lTp I
 have hle:I^b⊔J≤I^a⊔J:=sup_le_sup_right (Ideal.pow_le_pow_right hab) J
 exact⟨s,hs,hle h⟩
theorem mhP{I:Ideal dJB}(hp:I.IsPrime){g:Equation}{P:Jet}{m:ℕ}
  (hg:lUx g∉I)(h:lFU I (C g*P) m):lFU I P m:=by
 obtain⟨a,ha,h⟩:=h
 refine⟨a*lUx g,fun hz=>(hp.mem_or_mem hz).elim ha hg, ?_⟩
 simpa only[map_mul,lUy,mul_assoc] using h
theorem aHJ{I:Ideal dJB}{f:Equation}{P:Jet}{m r e:ℕ}
  (cancel:∀Q n,lFU I (C f*Q) (n+1)→lFU I Q n)(he:e<r)
  (hm:r≤ m)(h:lFU I (C (f^e)*P) m):lFU I P (m+1-r):=by
 let n:=m+1-r
 have hne:n+e≤ m:=by omega
 have h':=mhV hne h
 clear h hne he hm
 induction e with
 | zero=>simpa using h'
 | succ e ih=>
  apply ih
  apply cancel
  simpa only[pow_succ',map_mul,mul_assoc,Nat.add_assoc,Nat.succ_eq_add_one] using h'
end
end lQf
end
section
namespace lYY
noncomputable section
open lEO lYl MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem mhQ{σ:Type}(s:σ→Fin 5)(a:σ →₀ ℕ):
  (Finsupp.weight (l1v s) a).degree=a.degree:=by
 have h:Finsupp.degree.comp (Finsupp.weight (l1v s))=Finsupp.degree:=by
  ext j
  simp[Finsupp.weight_single,l1v,l1L]
 exact DFunLike.congr_fun h a
private theorem mhY{σ:Type} [Finite σ](s:σ→Fin 5)(t:Grade):
  (d4m s t).FG:=by
 change (weightedHomogeneousSubmodule lEJ (l1v s) t).FG
 rw[weightedHomogeneousSubmodule_eq_finsupp_supported, ←Module.Finite.iff_fg]
 have hs:{a:σ →₀ ℕ | Finsupp.weight (l1v s) a=t}.Finite:=by
  refine(Finsupp.finite_of_degree_eq t.degree).subset ?_
  intro a ha
  change Finsupp.weight (l1v s) a=t at ha
  change a.degree=t.degree
  exact(mhQ s a).symm.trans (congrArg Finsupp.degree ha)
 have:=hs.to_subtype
 exact Module.Finite.of_basis
  (basisRestrictSupport lEJ {a:σ →₀ ℕ | Finsupp.weight (l1v s) a=t})
abbrev mh5{σ:Type} (s:σ→Fin 5) (J:Ideal (MvPolynomial σ lEJ))
  (t:Grade):=
 (d4m s t).map (Ideal.Quotient.mkₐ lEJ J).toLinearMap
instance {σ:Type} [Finite σ] (s:σ→Fin 5) (J:Ideal (MvPolynomial σ lEJ))
  (t:Grade):Module.Finite lEJ (mh5 s J t):=
 Module.Finite.iff_fg.mpr ((mhY s t).map _)
theorem mhS{σ:Type} [Finite σ](s:σ→Fin 5)
  (J:Ideal (MvPolynomial σ lEJ))(hJ:J.IsHomogeneous (d4m s))
  (i:Fin 5)(g:MvPolynomial σ lEJ)(hg:g∈d4m s (l1L i)):
  (J⊔Ideal.span {g}).IsHomogeneous (d4m s) ∧
   ∀t:Grade,l0a s (J⊔Ideal.span {g}) (t+l1L i) +
    l0a s (J.colon {g}) t=l0a s J (t+l1L i):=by
 have hspan:(Ideal.span {g}).IsHomogeneous (d4m s):=
  Ideal.homogeneous_span _ _ (by
   intro x hx
   obtain rfl:x=g:=hx
   exact⟨l1L i,hg⟩)
 refine⟨hJ.sup hspan, ?_⟩
 intro t
 let K:=J⊔Ideal.span {g}
 let A:=J.colon {g}
 let e:=l1L i
 let q:=Ideal.Quotient.factorₐ lEJ (show J≤K from le_sup_left)
 let cut:mh5 s J (t+e) →ₗ[lEJ] mh5 s K (t+e):=
  (q.toLinearMap.domRestrict _).codRestrict _ fun y=>by
   obtain⟨b,hb,hby⟩:=y.property
   exact⟨b,hb,by simpa[q] using congrArg q hby⟩
 have hsurj:Function.Surjective cut:=by
  intro y
  obtain⟨b,hb,hby⟩:=y.property
  exact⟨⟨Ideal.Quotient.mk J b,⟨b,hb,rfl⟩⟩,Subtype.ext (by simpa[cut,q] using hby)⟩
 let mu:=(kXU J g).restrictScalars lEJ
 let emb:mh5 s A t →ₗ[lEJ] mh5 s J (t+e):=
  (mu.domRestrict _).codRestrict _ fun y=>by
   obtain⟨b,hb,hby⟩:=y.property
   have hbg:b*g∈d4m s (t+e):=
    IsWeightedHomogeneous.mul hb hg
   refine⟨b*g,hbg, ?_⟩
   change Ideal.Quotient.mk J (b*g)=mu y.val
   change Ideal.Quotient.mk A b=y.val at hby
   rw[←hby]
   exact(kXX J g b).symm
 have hInj:Function.Injective emb:=fun y z h=>
  Subtype.ext (kXW J g (congrArg Subtype.val h))
 have hker:LinearMap.ker cut=LinearMap.range emb:=by
  ext y
  obtain⟨b,hb,hby⟩:=y.property
  have hy:y=⟨Ideal.Quotient.mk J b,⟨b,hb,rfl⟩⟩:=Subtype.ext hby.symm
  rw[hy,LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hz
    have hkb:b∈K:=by
     apply Ideal.Quotient.eq_zero_iff_mem.mp
     simpa[cut,q] using congrArg Subtype.val hz
    obtain⟨a,ha,c,hc,hac⟩:=Submodule.mem_sup.mp hkb
    obtain⟨d,rfl⟩:=Ideal.mem_span_singleton'.mp hc
    let m:=weightedHomogeneousComponent (l1v s) t d
    have hm:m∈d4m s t:=weightedHomogeneousComponent_mem _ _ _
    have ha':=weightedHomogeneousComponent_mem_of_mem _ _ hJ ha (t+e)
    have hb':b.IsWeightedHomogeneous (l1v s) (t+e):=hb
    have hdecomp:=congrArg (weightedHomogeneousComponent (l1v s) (t+e)) hac
    rw[map_add,lZu s hg,weightedHomogeneousComponent_eq_self hb'] at hdecomp
    refine⟨⟨Ideal.Quotient.mk A m,⟨m,hm,rfl⟩⟩,Subtype.ext ?_⟩
    change kXU J g (Ideal.Quotient.mk A m)=Ideal.Quotient.mk J b
    rw[kXX, ←hdecomp,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha',zero_add]
  · rintro ⟨z,hz⟩
    obtain⟨a,_,haz⟩:=z.property
    apply Subtype.ext
    change Ideal.Quotient.mk K b=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm:a*g∈K:=
     Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩)
    have he:=congrArg Subtype.val hz
    change mu z.val=Ideal.Quotient.mk J b at he
    rw[←haz] at he
    change kXU J g (Ideal.Quotient.mk A a)=Ideal.Quotient.mk J b at he
    rw[kXX,Ideal.Quotient.eq] at he
    have hsub:a*g-(a*g-b)∈K:=K.sub_mem hm ((show J≤K from le_sup_left) he)
    rwa[sub_sub_cancel] at hsub
 have hrank:=cut.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hsurj,finrank_top,hker,LinearMap.finrank_range_of_inj hInj] at hrank
 exact hrank
end
end lYY
end
end
section
set_option maxHeartbeats 350000
set_option maxSynthPendingDepth 8
namespace kW6
noncomputable section
open K1 a6C dHs lEQ
open IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev mhL:=MvPolynomial (Fin 2) Seeds
private abbrev lPA:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private def mfa:dJB ≃+* mhL:=
 ((MvPolynomial.renameEquiv FX lPA).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem dYC:
  lFP=(algebraMap mhL lEH).comp mfa.toRingHom:=by
 have hChart:
   (algebraMap mhL lEH).comp mfa.toRingHom =
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
     (Sum.elim MvPolynomial.X (fun i=>MvPolynomial.C (dIt i)) ∘ lPA):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[mfa]
    rfl
  · intro i
    rw[RingHom.comp_apply,MvPolynomial.eval₂Hom_X',Function.comp_apply]
    change algebraMap mhL lEH
     (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
      (MvPolynomial.renameEquiv FX lPA (MvPolynomial.X i)))=_
    rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,MvPolynomial.algebraMap_def]
    cases lPA i<;>simp[dIt]
 rw[hChart]
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[lFP,MvPolynomial.eval₂Hom_C]
 · intro i
   simp only[lFP,MvPolynomial.eval₂Hom_X',Function.comp_apply]
   fin_cases i<;>rfl
private theorem mhR{F:Type*} [Field F]
  (J:Ideal (MvPolynomial (Fin 2) F))[J.IsMaximal]:J.height=2:=by
 let e:=(MvPolynomial.finSuccEquiv F 1).toRingEquiv
 let P:=J.map e.toRingHom
 let A:=MvPolynomial (Fin 1) F
 have hP:P.IsMaximal:=Ideal.map_isMaximal_of_equiv e
 let q:=P.comap (Polynomial.C:A →+* Polynomial A)
 have hq:q.IsMaximal:=Polynomial.isMaximal_comap_C_of_isJacobsonRing P
 have hdim:q.height=1:=by
  let e₁:=(MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv
  let q':=q.map e₁.toRingHom
  have hq':q'.IsMaximal:=Ideal.map_isMaximal_of_equiv e₁
  exact(e₁.height_map q).symm.trans
   (IsPrincipalIdealRing.height_eq_one_of_isMaximal q' (Polynomial.not_isField F))
 have hqP:P.LiesOver q:=⟨rfl⟩
 calc
  J.height=P.height:=(e.height_map J).symm
  _=q.height+1:=Polynomial.height_eq_height_add_one q P
  _=2:=by rw[hdim,one_add_one_eq_two]
private theorem mhU{A F:Type*} [CommRing A][Field F]
  [Algebra A (MvPolynomial (Fin 2) F)](S:Submonoid A)
  [IsLocalization S (MvPolynomial (Fin 2) F)]
  (P:Ideal A)[P.IsPrime]
  (hproper:P.map (algebraMap A (MvPolynomial (Fin 2) F))≠ ⊤)
  (hfin:Module.Finite F
   (MvPolynomial (Fin 2) F ⧸ P.map (algebraMap A (MvPolynomial (Fin 2) F)))):
  P.height=2:=by
 let B:=MvPolynomial (Fin 2) F
 let Q:=P.map (algebraMap A B)
 have hd:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint S B P).mp hproper
 have hQ:Q.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint S B P inferInstance hd
 let:Field (B ⧸ Q):=fieldOfFiniteDimensional F _
 have:Q.IsMaximal:=Ideal.Quotient.maximal_of_isField Q (Field.toIsField _)
 exact(IsLocalization.height_map_of_disjoint S P hd).symm.trans (mhR Q)
theorem mhM{I:Ideal dJB}(hI:Active I):I.height=2:=by
 let S:Submonoid mhL:=(nonZeroDivisors Seeds).map MvPolynomial.C
 let P:=I.map mfa.toRingHom
 let J:=I.map lFP
 have hJ:J=P.map (algebraMap mhL lEH):=by
  rw[Ideal.map_map, ←dYC]
 have hP:P.IsPrime:=by
  change (I.map (mfa:dJB →+* mhL)).IsPrime
  rw[Ideal.map_comap_of_equiv mfa]
  exact hI.prime.comap _
 have hproper:J≠ ⊤ := by
  intro ht
  let:Subsingleton (lEH ⧸ J):=Ideal.Quotient.subsingleton_iff.mpr ht
  exact hI.lGc.1.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (lEH ⧸ J))
 have hfin:Module.Finite SeedField (lEH ⧸ J):=hI.lGa
 have hproperP:P.map (algebraMap mhL lEH)≠ ⊤ := by
  rw[←hJ]
  exact hproper
 have hfinP:Module.Finite SeedField (lEH ⧸ P.map (algebraMap mhL lEH)):=by
  rw[←hJ]
  exact hfin
 have hlocal:IsLocalization S lEH:=
  MvPolynomial.isLocalization (nonZeroDivisors Seeds) SeedField
 have hPheight:P.height=2:=by
  exact mhU (A:=mhL) (F:=SeedField) S P hproperP hfinP
 rw[←RingEquiv.height_map mfa I]
 exact hPheight
theorem mhT{I:Ideal dJB} [I.IsPrime]
  {J:Ideal dJB}{f:dJB}{n:ℕ}
  (h:∃a:dJB,a∉I∧a*f∈I^n⊔J):
  algebraMap dJB (Localization.AtPrime I) f ∈
   (maximalIdeal (Localization.AtPrime I))^n ⊔
    J.map (algebraMap dJB (Localization.AtPrime I)):=by
 let R:=Localization.AtPrime I
 let φ:=algebraMap dJB R
 obtain⟨a,ha,haf⟩:=h
 have hb:=Ideal.mem_map_of_mem φ haf
 rw[Ideal.map_sup,Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal,map_mul] at hb
 let B:=(maximalIdeal R)^n⊔J.map φ
 have hu:IsUnit (φ a):=(IsLocalization.AtPrime.isUnit_to_map_iff R I a).mpr ha
 obtain⟨u,hu⟩:=hu
 change φ a*φ f∈B at hb
 rw[←hu] at hb
 simpa[←mul_assoc] using B.mul_mem_left (↑u⁻¹:R) hb
end
end kW6
end
section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
namespace kW6
noncomputable section
open K1 a6C dHs lEQ lNt
open IsLocalRing
theorem proof:lNt.c4:=by
 classical
 intro P Q I hI n hn hP hQ
 let:I.IsPrime:=hI.prime
 let R:=Localization.AtPrime I
 let:CommRing R:=inferInstanceAs (CommRing (Localization.AtPrime I))
 let φ:=algebraMap dJB R
 have hdim:ringKrullDim R=2:=by
  rw[IsLocalization.AtPrime.ringKrullDim_eq_height I R,mhM hI]
  rfl
 change (↑(if dual I then n^2 else n:ℕ):ℕ∞) ≤
  Module.length R (R ⧸ ((Ideal.span {toJet P,toJet Q}).map φ:Submodule R R))
 rw[Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
 by_cases hD:dual I
 · rw[ite_eq_left hD]
   rw[lFU,ite_eq_left hD] at hP hQ
   have hp:=mhT hP
   have hq:=mhT hQ
   have hbase:IsRegularRing FX:=inferInstance
   have hambient:IsRegularRing dJB:=MvPolynomial.isRegularRing_of_isRegularRing FX
   have hregular:IsRegularLocalRing R:=
    IsRegularRing.isRegularLocalRing_localization (R:=dJB) I
   have hfactor:UniqueFactorizationMonoid dJB:=
    MvPolynomial.uniqueFactorizationMonoid (Fin 4)
   have hlocalFactor:UniqueFactorizationMonoid R:=
    UniqueFactorizationMonoid.of_isLocalization I.primeCompl R
   have hdomain:IsDomain R:=inferInstanceAs (IsDomain (Localization.AtPrime I))
   exact kX3 (maximalIdeal R) (kX1 (R:=R) hdim)
    hn (by simpa only[Ideal.map_bot,sup_bot_eq] using hp)
    (by simpa only[Ideal.map_bot,sup_bot_eq] using hq)
 · rw[ite_eq_right hD]
   rw[lFU,ite_eq_right hD] at hP hQ
   obtain⟨G,_,hG⟩:=lQh.lTJ hI hD
   have hGI:lFD G∈I:=by
    change G∈I.comap lFD
    rw[hG]
    exact Ideal.mem_span_singleton_self G
   have hX:φ (lFD G)∈maximalIdeal R:=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R I _).mpr hGI
   have hM:1<(maximalIdeal R).height:=by
    have h:=maximalIdeal_height_eq_ringKrullDim (R:=R)
    rw[hdim] at h
    have he:(maximalIdeal R).height=2:=WithBot.coe_injective h
    rw[he]
    decide
   have hp:=mhT hP
   have hq:=mhT hQ
   simp only[hG,Ideal.map_span,Set.image_singleton] at hp hq
   exact kXK hX hM hp hq
end
end kW6
end
end
