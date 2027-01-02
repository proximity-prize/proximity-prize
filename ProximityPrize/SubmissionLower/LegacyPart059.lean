-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart058
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace lvB
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open k4t gfm gfn k8T
open gfq gfo lcD lc8
open ge0 gfs geV
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
section CurveDiffAndAdjunction
private lemma lvK
  {A E B L:Type*} [CommRing A][IsDedekindDomain A][Field E][Algebra A E][IsFractionRing A E]
  [CommRing B][IsDedekindDomain B][Field L][Algebra B L][IsFractionRing B L]
  [Algebra A B][Algebra E L][Algebra A L][IsScalarTower A E L][IsScalarTower A B L]
  [IsIntegralClosure B A L][Module.Finite A B][Module.IsTorsionFree A B]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  (p:HeightOneSpectrum A)(P:HeightOneSpectrum B)[P.asIdeal.LiesOver p.asIdeal]:
  P.asIdeal.ramificationIdx A-1 ≤
   (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count P.asIdeal:=by
 let:Algebra (FractionRing A) (FractionRing B):=FractionRing.liftAlgebra A (FractionRing B)
 have:IsScalarTower A (FractionRing A) (FractionRing B):=
  FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
 have:Algebra.IsSeparable (FractionRing A) (FractionRing B):=
  ge2.k3n (A:=A) (E:=E) (B:=B) (L:=L)
 have hp':p.asIdeal.map (algebraMap A B)≠ ⊥ :=
  (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr p.ne_bot
 obtain⟨Q,_,hmap_eq⟩:=Ideal.eq_prime_pow_mul_coprime hp' P.asIdeal
 rw[←Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal P.asIdeal hp'] at hmap_eq
 have hdvd1:P.asIdeal^(P.asIdeal.ramificationIdx A-1)∣differentIdeal A B:=
  pow_sub_one_dvd_differentIdeal A P.asIdeal (P.asIdeal.ramificationIdx A) p.ne_bot ⟨Q,hmap_eq⟩
 have hdiff_ne:differentIdeal A B≠ ⊥ := by
  intro hbot
  have h0:((differentIdeal A B:Ideal B):FractionalIdeal (nonZeroDivisors B) L)=0:=by simp[hbot]
  rw[coeIdeal_differentIdeal A E L B,inv_eq_zero] at h0
  exact FractionalIdeal.dual_ne_zero A E (one_ne_zero:(1:FractionalIdeal (nonZeroDivisors B) L)≠0) h0
 have hle:=(UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
  (pow_ne_zero _ P.ne_bot) hdiff_ne).mp hdvd1
 rw[UniqueFactorizationMonoid.normalizedFactors_pow,
  UniqueFactorizationMonoid.normalizedFactors_irreducible P.prime.irreducible,
  normalize_eq,Multiset.nsmul_singleton] at hle
 simpa using Multiset.le_iff_count.mp hle P.asIdeal
omit [IsAlgClosed C] in
theorem lvJ{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (ge2.k1y C) L]
  [IsScalarTower (ge2.k1y C) (RatFunc C) L]
  [IsScalarTower C (ge2.k1y C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (v:ge2.Place C L):
  (ge2.Place.ramificationIdx C L v:ℤ)-1≤ge2.gfz C L v:=by
 have he_pos:1≤ge2.Place.ramificationIdx C L v:=ge2.Place.ramificationIdx_pos C L v
 have hnat:ge2.Place.ramificationIdx C L v-1≤ge2.k17 C L v:=by
  cases v with
  | inl w=>
   have hunder_ne:w.asIdeal.under C[X]≠ ⊥ := by
    intro hbot
    have:Algebra.IsIntegral C[X] (ge2.gfb C L):=IsIntegralClosure.isIntegral_algebra C[X] L
    exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
   let p:HeightOneSpectrum C[X]:=⟨w.asIdeal.under C[X],inferInstance,hunder_ne⟩
   have:w.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
   exact lvK
    (A:=C[X]) (E:=RatFunc C) (B:=ge2.gfb C L) (L:=L) p w
  | inr w=>
   have:=ge2.k2M C L w
   exact lvK
    (A:=ge2.k1y C) (E:=RatFunc C) (B:=ge2.k1A C L) (L:=L)
    (ge2.k2K C) w
 rw[ge2.k16]
 have hz:((ge2.Place.ramificationIdx C L v-1:ℕ):ℤ)≤(ge2.k17 C L v:ℤ):=
  Int.ofNat_le.mpr hnat
 omega
omit [IsAlgClosed C] in
theorem lvE{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (ge2.k1y C) L]
  [IsScalarTower (ge2.k1y C) (RatFunc C) L]
  [IsScalarTower C (ge2.k1y C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (v:ge2.Place C L):
  (∀c:C,1≤ge2.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c) →
   ge2.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c)-1 ≤
    ge2.gfz C L v) ∧
  (1≤ge2.Place.ord C L v (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹) →
   ge2.Place.ord C L v (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹)-1 ≤
    ge2.gfz C L v):=by
 have hmain:=lvJ (C:=C) (L:=L) v
 constructor
 · intro c hpos
   cases v with
   | inl w=>
    have hsub_eq:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c =
      algebraMap C[X] L (Polynomial.X-Polynomial.C c):=by
     rw[map_sub,IsScalarTower.algebraMap_apply C[X] (RatFunc C) L,
      IsScalarTower.algebraMap_apply C C[X] L];rfl
    have hinj_CX:Function.Injective (algebraMap C[X] L):=by
     rw[IsScalarTower.algebraMap_eq C[X] (RatFunc C) L]
     exact(algebraMap (RatFunc C) L).injective.comp (IsFractionRing.injective C[X] (RatFunc C))
    have hsub_ne:algebraMap C[X] L (Polynomial.X-Polynomial.C c)≠0:=
     (map_ne_zero_iff _ hinj_CX).mpr (Polynomial.X_sub_C_ne_zero c)
    have hval_lt:w.valuation L (algebraMap C[X] L (Polynomial.X-Polynomial.C c))<1:=by
     have h:=ge2.Place.ggk C L (Sum.inl w) (hsub_eq.symm ▸ hsub_ne)
     change w.valuation L _=_ at h
     rw[hsub_eq] at h hpos;rw[h, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
    have hmem_p:Polynomial.X-Polynomial.C c∈w.asIdeal.under C[X]:=by
     rw[Ideal.mem_under, ←HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ←HeightOneSpectrum.valuation_of_algebraMap (K:=L)]
     change w.valuation L (algebraMap (ge2.gfb C L) L
      (algebraMap C[X] (ge2.gfb C L) (Polynomial.X-Polynomial.C c)))<1
     rw[←IsScalarTower.algebraMap_apply C[X] (ge2.gfb C L) L]
     exact hval_lt
    have hp_max:(Ideal.span ({Polynomial.X-Polynomial.C c}:Set C[X])).IsMaximal:=
     PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
    have hunder_eq:w.asIdeal.under C[X]=Ideal.span ({Polynomial.X-Polynomial.C c}:Set C[X]):=
     (hp_max.eq_of_le (Ideal.IsPrime.comap _).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hmem_p)).symm
    have hmap_ne:(w.asIdeal.under C[X]).map (algebraMap C[X] (ge2.gfb C L))≠ ⊥ := by
     rw[hunder_eq,Ideal.map_span,Set.image_singleton]
     intro hbot
     have h0:algebraMap C[X] (ge2.gfb C L) (Polynomial.X-Polynomial.C c)=0:=
      Ideal.span_singleton_eq_bot.mp hbot
     exact hsub_ne (by rw[IsScalarTower.algebraMap_apply C[X] (ge2.gfb C L) L,h0,map_zero])
    have hord_eq:ge2.Place.ord C L (Sum.inl w) (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c) =
      (ge2.Place.ramificationIdx C L (Sum.inl w):ℤ):=by
     have h1:=ge2.Place.ggk C L (Sum.inl w) (hsub_eq.symm ▸ hsub_ne)
     change w.valuation L _=_ at h1
     conv_lhs at h1=>
      rw[hsub_eq,IsScalarTower.algebraMap_apply C[X] (ge2.gfb C L) L,
       HeightOneSpectrum.valuation_of_algebraMap,
       w.intValuation_if_neg (fun h0=>hsub_ne (by rw[IsScalarTower.algebraMap_apply C[X] (ge2.gfb C L) L,h0,map_zero]))]
     have hspan_eq:Ideal.span ({algebraMap C[X] (ge2.gfb C L) (Polynomial.X-Polynomial.C c)}:Set _) =
       (w.asIdeal.under C[X]).map (algebraMap C[X] (ge2.gfb C L)):=by
      rw[hunder_eq,Ideal.map_span,Set.image_singleton]
     rw[hspan_eq,Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot,
      ←Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (w.asIdeal.under C[X]) w.asIdeal hmap_ne] at h1
     have hinj:=WithZero.exp_inj.mp h1
     change -(w.asIdeal.ramificationIdx C[X]:ℤ) =
      - ge2.Place.ord C L (Sum.inl w) (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c) at hinj
     have hram:ge2.Place.ramificationIdx C L (Sum.inl w)=w.asIdeal.ramificationIdx C[X]:=rfl
     omega
    rw[hord_eq];exact hmain
   | inr w=>
    exfalso
    have hX_inv_lt:w.valuation L (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹)<1:=by
     have h1:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹ =
       algebraMap (ge2.k1y C) L (ge2.k39 C):=
      (IsScalarTower.algebraMap_apply (ge2.k1y C) (RatFunc C) L (ge2.k39 C)).symm
     rw[h1,IsScalarTower.algebraMap_apply (ge2.k1y C) (ge2.k1A C L) L,
      HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_lt_one_iff_mem]
     have:=ge2.k2M C L w
     have ht:ge2.k39 C∈(ge2.k2K C).asIdeal:=by
      rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem, ←HeightOneSpectrum.valuation_of_algebraMap (K:=RatFunc C)]
      change (ge2.k2K C).valuation (RatFunc C) (RatFunc.X:RatFunc C)⁻¹<1
      rw[ge2.k2L,ge2.k2W]
      rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega
     rw[Ideal.LiesOver.over (P:=w.asIdeal) (p:=(ge2.k2K C).asIdeal)] at ht
     exact ht
    have hX_gt1:1<w.valuation L (algebraMap (RatFunc C) L RatFunc.X):=by
     rw[map_inv₀,map_inv₀] at hX_inv_lt
     have hX0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)≠0:=
      (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
     have hv0:w.valuation L (algebraMap (RatFunc C) L RatFunc.X)≠0:=
      (Valuation.ne_zero_iff _).mpr hX0
     exact(inv_lt_one₀ (WithZero.pos_iff_ne_zero.mpr hv0)).mp hX_inv_lt
    have hc_le1:w.valuation L (algebraMap C L c)≤1:=by
     rcases eq_or_ne c 0 with rfl | hc0
     · simp
     · exact le_of_eq (ge2.Place.k4h C L (Sum.inr w) hc0)
    have hsub_gt1:1<w.valuation L (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c):=by
     have hne:w.valuation L (algebraMap (RatFunc C) L RatFunc.X)≠w.valuation L (-algebraMap C L c):=by
      rw[Valuation.map_neg];exact ne_of_gt (lt_of_le_of_lt hc_le1 hX_gt1)
     rw[sub_eq_add_neg,Valuation.map_add_of_distinct_val _ hne,Valuation.map_neg,
      max_eq_left (le_of_lt (lt_of_le_of_lt hc_le1 hX_gt1))]
     exact hX_gt1
    have hsub_ne:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c≠0:=fun h0=>by
     rw[h0,map_zero] at hsub_gt1;exact not_lt_of_ge zero_le hsub_gt1
    have hval:=ge2.Place.ggk C L (Sum.inr w) hsub_ne
    change w.valuation L _=_ at hval
    rw[hval, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hsub_gt1
    omega
 · intro hpos
   cases v with
   | inl w=>
    exfalso
    have hX_le1:w.valuation L (algebraMap (RatFunc C) L RatFunc.X)≤1:=by
     have:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C) =
       algebraMap (ge2.gfb C L) L (algebraMap C[X] (ge2.gfb C L) Polynomial.X):=by
      rw[←IsScalarTower.algebraMap_apply C[X] (ge2.gfb C L) L,
       IsScalarTower.algebraMap_apply C[X] (RatFunc C) L];rfl
     rw[this];exact w.valuation_le_one _
    have hX0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)≠0:=
     (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
    have hXinv0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹≠0:=by
     rw[map_inv₀];exact inv_ne_zero hX0
    have hval:=ge2.Place.ggk C L (Sum.inl w) hXinv0
    change w.valuation L _=_ at hval
    have hlt:w.valuation L (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹)<1:=by
     rw[hval, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
    rw[map_inv₀,map_inv₀] at hlt
    have hgt:1<w.valuation L (algebraMap (RatFunc C) L RatFunc.X):=
     (inv_lt_one₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hX0))).mp hlt
    exact not_lt_of_ge hX_le1 hgt
   | inr w=>
    have hX0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)≠0:=
     (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
    have h1:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹ =
      algebraMap (ge2.k1y C) L (ge2.k39 C):=
     (IsScalarTower.algebraMap_apply (ge2.k1y C) (RatFunc C) L (ge2.k39 C)).symm
    have hord_eq:ge2.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹) =
      (ge2.Place.ramificationIdx C L (Sum.inr w):ℤ):=by
     have ht_ne:algebraMap (ge2.k1y C) (ge2.k1A C L) (ge2.k39 C)≠0:=fun h0=>by
      have:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹=0:=by
       rw[h1,IsScalarTower.algebraMap_apply (ge2.k1y C) (ge2.k1A C L) L,h0,map_zero]
      rw[map_inv₀] at this;exact inv_ne_zero hX0 this
     have hXinv0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹≠0:=by
      rw[map_inv₀];exact inv_ne_zero hX0
     have hval:=ge2.Place.ggk C L (Sum.inr w) hXinv0
     change w.valuation L _=_ at hval
     conv_lhs at hval=>
      rw[h1,IsScalarTower.algebraMap_apply (ge2.k1y C) (ge2.k1A C L) L,
       HeightOneSpectrum.valuation_of_algebraMap,w.intValuation_if_neg ht_ne]
     have hmax_span:(ge2.k2K C).asIdeal=Ideal.span ({ge2.k39 C}:Set _):=by
      ext u;rw[Ideal.mem_span_singleton]
      have hiff:u∈(ge2.k2K C).asIdeal↔ge2.k2S C u.1≤WithZero.exp (-1):=by
       rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem, ←HeightOneSpectrum.valuation_of_algebraMap (K:=RatFunc C)]
       change (ge2.k2K C).valuation (RatFunc C) u.1<1↔_
       rw[ge2.k2L]
       constructor
       · intro hlt
         by_cases hu0:u.1=0
         · rw[hu0,map_zero];exact zero_le
         · obtain⟨m,hm⟩:=WithZero.ne_zero_iff_exists.mp (((ge2.k2S C).ne_zero_iff).mpr hu0)
           rw[←hm] at hlt ⊢
           have h2:Multiplicative.toAdd m<0:=WithZero.coe_lt_coe.mp hlt
           exact WithZero.coe_le_coe.mpr (show Multiplicative.toAdd m≤ -1 by omega)
       · intro hle;exact lt_of_le_of_lt hle (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
      rw[hiff];constructor
      · intro hle
        have hq:u.1*RatFunc.X∈ge2.k1y C:=by
         change ge2.k2S C (u.1*RatFunc.X)≤1
         rw[map_mul,ge2.k2V]
         have h2:=mul_le_mul_right hle (WithZero.exp (1:ℤ))
         rw[←WithZero.exp_add,add_neg_cancel,WithZero.exp_zero] at h2
         rwa[mul_comm]
        refine⟨⟨u.1*RatFunc.X,hq⟩,Subtype.ext ?_⟩
        change u.1=(RatFunc.X:RatFunc C)⁻¹*(u.1*RatFunc.X)
        have hX0':(RatFunc.X:RatFunc C)≠0:=RatFunc.X_ne_zero
        rw[←mul_assoc,mul_comm (RatFunc.X:RatFunc C)⁻¹,mul_assoc,inv_mul_cancel₀ hX0',mul_one]
      · rintro ⟨q,rfl⟩
        change ge2.k2S C ((RatFunc.X:RatFunc C)⁻¹*q.1)≤WithZero.exp (-1)
        rw[map_mul,ge2.k2W];exact mul_le_of_le_one_right' q.2
     have hspan_eq:Ideal.span ({algebraMap (ge2.k1y C) (ge2.k1A C L) (ge2.k39 C)}:Set _) =
       (ge2.k2K C).asIdeal.map (algebraMap (ge2.k1y C) (ge2.k1A C L)):=by
      rw[hmax_span,Ideal.map_span,Set.image_singleton]
     have hmap_ne:(ge2.k2K C).asIdeal.map (algebraMap (ge2.k1y C) (ge2.k1A C L))≠ ⊥ := by
      rw[←hspan_eq];intro hbot;exact ht_ne (Ideal.span_singleton_eq_bot.mp hbot)
     have:=ge2.k2M C L w
     rw[hspan_eq,Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot,
      ←Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (ge2.k2K C).asIdeal w.asIdeal hmap_ne] at hval
     have hinj:=WithZero.exp_inj.mp hval
     change -(w.asIdeal.ramificationIdx (ge2.k1y C):ℤ) =
      - ge2.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹) at hinj
     have hram:ge2.Place.ramificationIdx C L (Sum.inr w)=w.asIdeal.ramificationIdx (ge2.k1y C):=rfl
     omega
    rw[hord_eq];exact hmain
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma ldX(S:k6J C K)
  (P:S.toProjModel.k6E){C₁ C₂:S.toProjModel.gfg}(hne:C₁≠C₂):
  let S':=k89 S P
  let hdom:=k9e S P
  let C_st₁:=laa S' S hdom C₁
  let C_st₂:=laa S' S hdom C₂
  let E:=k9n S P
  let hne':C_st₁≠C_st₂:=fun h=>hne (lab S' S hdom h)
  ∑Q∈((lap S' hne').toFinset).filter (fun Q=>Q.k7O E),
   laJ S' Q C_st₁ C_st₂+k9H P.1 (kZy S P C₁)*k9H P.1 (kZy S P C₂) =
   laJ S P C₁ C₂:=by
 dsimp only
 let S':=k89 S P
 let hdom:=k9e S P
 let C_st₁:=laa S' S hdom C₁
 let C_st₂:=laa S' S hdom C₂
 let E:=k9n S P
 have hne':C_st₁≠C_st₂:=fun h=>hne (lab S' S hdom h)
 have hglob:(la1 S' C_st₁ C_st₂:ℤ) =
   (la1 S C₁ C₂:ℤ) -
    (k9H P.1 (kZy S P C₁):ℤ)*(k9H P.1 (kZy S P C₂):ℤ):=by
  have h:=laF S P C₁ C₂
  dsimp only at h
  rw[laE S' C_st₁ C_st₂,one_mul,one_mul,la8 S' hne',
   laE S C₁ C₂,one_mul,one_mul,la8 S hne] at h
  exact h
 have hglob_nat:la1 S' C_st₁ C_st₂ +
   k9H P.1 (kZy S P C₁)*k9H P.1 (kZy S P C₂)=la1 S C₁ C₂:=by omega
 let T':=(lap S' hne').toFinset
 let T:=(lap S hne).toFinset
 have hsplit':la1 S' C_st₁ C_st₂ =
   (∑Q∈T'.filter (fun Q=>Q.k7O E),laJ S' Q C_st₁ C_st₂) +
   (∑Q∈T'.filter (fun Q=> ¬ Q.k7O E),laJ S' Q C_st₁ C_st₂):=by
  unfold la1;rw[dite_eq_right hne']
  exact(Finset.sum_filter_add_sum_filter_not T' (fun Q:S'.toProjModel.k6E=>Q.k7O E) _).symm
 have hsplit:la1 S C₁ C₂ =
   laJ S P C₁ C₂ + ∑R∈T.erase P,laJ S R C₁ C₂:=by
  by_cases hP_in:P∈T
  · unfold la1;rw[dite_eq_right hne]
    exact(Finset.add_sum_erase T (fun R=>laJ S R C₁ C₂) hP_in).symm
  · have hnot:¬ (P.k7O C₁∧P.k7O C₂):=fun h=>hP_in ((lap S hne).mem_toFinset.mpr h)
    have hloc0:laJ S P C₁ C₂=0:=by
     by_contra h0;exact hnot ((laR S P hne).mp (by omega))
    rw[hloc0,zero_add,Finset.erase_eq_of_notMem hP_in]
    unfold la1;rw[dite_eq_right hne]
 have hoff_eq: ∑Q∈T'.filter (fun Q=> ¬ Q.k7O E),laJ S' Q C_st₁ C_st₂ =
   ∑R∈T.erase P,laJ S R C₁ C₂:=by
  refine Finset.sum_bij (fun Q _=>k8B hdom Q) ?_ ?_ ?_ ?_
  · intro Q hQ
    have hQT':Q∈T':=(Finset.mem_filter.mp hQ).1
    have hQ_notE:¬ Q.k7O E:=(Finset.mem_filter.mp hQ).2
    have hne_P:k8B hdom Q≠P:=by
     intro hmap
     have hP_le:P.1≤Q.1:=by have h:=k8D hdom Q;rwa[congr_arg Subtype.val hmap] at h
     have hdomPQ:ProjModel.k6G P.1 Q.1:=ProjModel.k6E.k7t P Q hP_le
     obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
     obtain⟨k,m',hm',hQ_eq⟩:=Q.2
     have hk_le:(k9a S P).k6K k≤Q.1:=
      hQ_eq.symm ▸ @k7z C K _ _ _ ((k9a S P).k6K k) m' hm'.isPrime
     obtain⟨_,hQ_loc⟩:=Q.k7a k hk_le
     rcases k9c S P hmax Q.1 hdomPQ k hk_le hQ_loc with
      ⟨_,hu_in,hEq⟩ | ⟨_,hv_in,hEq⟩
     · apply hQ_notE;change Q.1≤E.1;rw[k9r S P hmax,hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
     · apply hQ_notE;have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
       change Q.1≤E.1;rw[k9r S P hmax',hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
    have hQ1:Q.1=(k8B hdom Q).1:=
     (k9f S P (k8B hdom Q) hne_P).1 Q (k8D hdom Q)
    obtain⟨hQ1on,hQ2on⟩:=(lap S' hne').mem_toFinset.mp hQT'
    refine Finset.mem_erase.mpr ⟨hne_P,(lap S hne).mem_toFinset.mpr ⟨?_, ?_⟩⟩
    · change (k8B hdom Q).1≤C₁.1;rw[←hQ1, ←lad S' S hdom C₁];exact hQ1on
    · change (k8B hdom Q).1≤C₂.1;rw[←hQ1, ←lad S' S hdom C₂];exact hQ2on
  · intro Q₁ hQ₁ Q₂ hQ₂ hEq
    have hQ₁_notE:¬ Q₁.k7O E:=(Finset.mem_filter.mp hQ₁).2
    have hne_P:k8B hdom Q₁≠P:=by
     intro hmap
     have hP_le:P.1≤Q₁.1:=by have h:=k8D hdom Q₁;rwa[congr_arg Subtype.val hmap] at h
     have hdomPQ:ProjModel.k6G P.1 Q₁.1:=ProjModel.k6E.k7t P Q₁ hP_le
     obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
     obtain⟨k,m',hm',hQ_eq⟩:=Q₁.2
     have hk_le:(k9a S P).k6K k≤Q₁.1:=
      hQ_eq.symm ▸ @k7z C K _ _ _ ((k9a S P).k6K k) m' hm'.isPrime
     obtain⟨_,hQ_loc⟩:=Q₁.k7a k hk_le
     rcases k9c S P hmax Q₁.1 hdomPQ k hk_le hQ_loc with
      ⟨_,hu_in,hEq'⟩ | ⟨_,hv_in,hEq'⟩
     · apply hQ₁_notE;change Q₁.1≤E.1;rw[k9r S P hmax,hEq']
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
     · apply hQ₁_notE;have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
       change Q₁.1≤E.1;rw[k9r S P hmax',hEq']
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
    have h1:=(k9f S P (k8B hdom Q₁) hne_P).1 Q₁ (k8D hdom Q₁)
    have h2:=(k9f S P (k8B hdom Q₂) (hEq ▸ hne_P)).1 Q₂ (k8D hdom Q₂)
    exact Subtype.ext (h1.trans (by rw[hEq];exact h2.symm))
  · intro R hR
    obtain⟨hne_P,hRT⟩:=Finset.mem_erase.mp hR
    obtain⟨hR1,hR2⟩:=(lap S hne).mem_toFinset.mp hRT
    obtain⟨Q,hQ1⟩:=(k9f S P R hne_P).2
    have hQmap:k8B hdom Q=R:=k8C hdom (hQ1 ▸ le_rfl)
    have hQ_notE:¬ Q.k7O E:=fun hQE=>hne_P (hQmap.symm.trans (k9B S P Q hQE))
    have hQ_T':Q∈T':=(lap S' hne').mem_toFinset.mpr
     ⟨by change Q.1≤C_st₁.1;rw[hQ1,lad S' S hdom C₁];exact hR1,
     by change Q.1≤C_st₂.1;rw[hQ1,lad S' S hdom C₂];exact hR2⟩
    exact⟨Q,Finset.mem_filter.mpr ⟨hQ_T',hQ_notE⟩,hQmap⟩
  · intro Q hQ
    have hQ_notE:¬ Q.k7O E:=(Finset.mem_filter.mp hQ).2
    have hne_P:k8B hdom Q≠P:=by
     intro hmap
     have hP_le:P.1≤Q.1:=by have h:=k8D hdom Q;rwa[congr_arg Subtype.val hmap] at h
     have hdomPQ:ProjModel.k6G P.1 Q.1:=ProjModel.k6E.k7t P Q hP_le
     obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
     obtain⟨k,m',hm',hQ_eq⟩:=Q.2
     have hk_le:(k9a S P).k6K k≤Q.1:=
      hQ_eq.symm ▸ @k7z C K _ _ _ ((k9a S P).k6K k) m' hm'.isPrime
     obtain⟨_,hQ_loc⟩:=Q.k7a k hk_le
     rcases k9c S P hmax Q.1 hdomPQ k hk_le hQ_loc with
      ⟨_,hu_in,hEq⟩ | ⟨_,hv_in,hEq⟩
     · apply hQ_notE;change Q.1≤E.1;rw[k9r S P hmax,hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
     · apply hQ_notE;have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
       change Q.1≤E.1;rw[k9r S P hmax',hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
    have hQ1:=(k9f S P (k8B hdom Q) hne_P).1 Q (k8D hdom Q)
    exact laN hQ1 (lad S' S hdom C₁) (lad S' S hdom C₂)
 dsimp only[S',hdom,C_st₁,C_st₂,E,T',T] at hglob_nat hsplit' hsplit hoff_eq ⊢
 omega
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lvM(S:k6J C K)
  (P:S.toProjModel.k6E)(D_j:S.toProjModel.gfg)(hPD:P.k7O D_j)
  {a:P.1}(ha0:a≠0)(ha_ord:S.k7P D_j a.1=0):
  let S':=k89 S P
  let hdom:=k9e S P
  let D_st:=laa S' S hdom D_j
  let overP:=(lap S' (lbe S P D_j)).toFinset
  (∑Q∈overP.attach,
   (k4t.k4H Q.1.1
    ⟨a.1,(k9B S P Q.1 ((lap S' (lbe S P D_j)).mem_toFinset.mp Q.2).2 ▸ k8D hdom Q.1) a.2⟩
    (kZy S' Q.1 D_st):ℤ)) =
   (k4t.k4H P.1 a (kZy S P D_j):ℤ):=by
 dsimp only
 let S':=k89 S P
 let hdom:=k9e S P
 let D_st:=laa S' S hdom D_j
 let E:=k9n S P
 let overP:=(lap S' (lbe S P D_j)).toFinset
 have ha1:a.1≠0:=fun h=>ha0 (Subtype.ext h)
 let T:Finset S.toProjModel.gfg:=((S.k7R ha1).toFinset).filter fun W=>P.k7O W
 have hD_not_T:D_j∉T:=fun h=>(S.k7R ha1).mem_toFinset.mp (Finset.mem_filter.mp h).1 ha_ord
 have hT_ord_nn:∀W∈T,0≤S.k7P W a.1:=fun W hW=>
  (k64 W.1 ha1).mpr ((Finset.mem_filter.mp hW).2 a.2)
 let T':Finset S'.toProjModel.gfg:=insert E (T.image (laa S' S hdom))
 have hQ_expand:∀Q:{Q // Q∈overP},
   (k4t.k4H Q.1.1
    ⟨a.1,(k9B S P Q.1 ((lap S' (lbe S P D_j)).mem_toFinset.mp Q.2).2 ▸ k8D hdom Q.1) a.2⟩
    (kZy S' Q.1 D_st):ℤ) =
    S'.k7P E a.1*(laJ S' Q.1 E D_st:ℤ) +
    ∑W∈T,S.k7P W a.1*(laJ S' Q.1 (laa S' S hdom W) D_st:ℤ):=by
  intro Q
  obtain⟨hQ_Dst,hQ_E⟩:=(lap S' (lbe S P D_j)).mem_toFinset.mp Q.2
  have hP_le_Q:P.1≤Q.1.1:=k9B S P Q.1 hQ_E ▸ k8D hdom Q.1
  let aQ:Q.1.1:=⟨a.1,hP_le_Q a.2⟩
  have haQ0:aQ≠0:=fun h=>ha1 (congr_arg Subtype.val h)
  have haQ_ord:S'.k7P D_st aQ.1=0:=by
   rw[laW (lad S' S hdom D_j)];exact ha_ord
  have hT':∀W':S'.toProjModel.gfg,Q.1.k7O W'→ S'.k7P W' aQ.1≠0→ W'∈T':=by
   intro W' hQW' hord
   by_cases hWE:W'=E
   · subst hWE;exact Finset.mem_insert_self _ _
   · obtain⟨W,rfl⟩:=laj S P hWE
     apply Finset.mem_insert_of_mem
     refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
     · rw[(S.k7R ha1).mem_toFinset]
       rwa[laW (lad S' S hdom W)] at hord
     · change P.1≤W.1;rw[←lad S' S hdom W];exact hP_le_Q.trans hQW'
  rw[laK S' Q.1 D_st hQ_Dst haQ0 haQ_ord T' hT']
  have hE_not_im:E∉T.image (laa S' S hdom):=by
   intro hmem;obtain⟨W,_,hEq⟩:=Finset.mem_image.mp hmem
   exact(lbe S P W) hEq
  rw[Finset.sum_insert hE_not_im,Finset.sum_image (fun W₁ _ W₂ _ h=>lab S' S hdom h)]
  congr 1
  refine Finset.sum_congr rfl fun W _=> ?_
  rw[laW (lad S' S hdom W)]
 have hordE_eq:S'.k7P E a.1= ∑W∈T,S.k7P W a.1*(k9H P.1 (kZy S P W):ℤ):=by
  rw[k9O S P ha0]
  obtain⟨u,hu⟩:=k8j S P ha0
  have h1:S'.k7P E a.1=S'.k7P E (u:P.1).1 +
    ∑W∈T,(S.k7P W a.1).toNat*S'.k7P E (kZy S P W).1:=by
   have hprod_ne:∀s:Finset S.toProjModel.gfg,
     (∏W∈s,(kZy S P W).1^(S.k7P W a.1).toNat)≠0:=fun s=>
    Finset.prod_ne_zero_iff.mpr fun W _=>pow_ne_zero _ (fun h=>k8x S P W (Subtype.ext h))
   have hu_ne:(u:P.1).1≠0:=fun h0=>by
    have h1':(u:P.1)*(u⁻¹:P.1ˣ).1=1:=Units.mul_inv u
    have h2:=congr_arg Subtype.val h1';rw[Subalgebra.coe_mul,h0,zero_mul] at h2;exact zero_ne_one h2
   have hcoe:a.1=(u:P.1).1 * ∏W∈T,(kZy S P W).1^(S.k7P W a.1).toNat:=by
    have h:=congr_arg Subtype.val hu
    simpa[T,Subalgebra.coe_mul,Subalgebra.coe_prod,Subalgebra.coe_pow] using h
   conv_lhs=>rw[hcoe]
   rw[lco S' E hu_ne (hprod_ne T)]
   congr 1
   have hsum_prod:∀s:Finset S.toProjModel.gfg,
     S'.k7P E (∏W∈s,(kZy S P W).1^(S.k7P W a.1).toNat) =
      ∑W∈s,(S.k7P W a.1).toNat*S'.k7P E (kZy S P W).1:=by
    intro s;induction s using Finset.induction_on with
    | empty=>simp[lcq]
    | insert W s hWs ih=>
     rw[Finset.prod_insert hWs,Finset.sum_insert hWs,
      lco S' E (pow_ne_zero _ (fun h=>k8x S P W (Subtype.ext h))) (hprod_ne s),
      lcr S' E (fun h=>k8x S P W (Subtype.ext h)),ih]
   exact hsum_prod T
  have hu_ord0:S'.k7P E (u:P.1).1=0:=by
   rw[k9O S P (by intro h0;have:=u.mul_inv;rw[h0,zero_mul] at this;exact zero_ne_one this),
    (k9I (by intro h0;have:=u.mul_inv;rw[h0,zero_mul] at this;exact zero_ne_one this)).mpr u.isUnit]
   rfl
  rw[k9O S P ha0] at h1
  rw[h1,hu_ord0,zero_add]
  refine Finset.sum_congr rfl fun W hW=> ?_
  rw[k9O S P (k8x S P W),Int.toNat_of_nonneg (hT_ord_nn W hW)]
 rw[Finset.sum_congr rfl (fun Q _=>hQ_expand Q),Finset.sum_add_distrib, ←Finset.mul_sum,Finset.sum_comm]
 have hsum_E: ∑Q∈overP.attach,(laJ S' Q.1 E D_st:ℤ)=(k9H P.1 (kZy S P D_j):ℤ):=by
  have h1:=laG S P D_j
  rw[laE S' D_st E,one_mul,one_mul,la8 S' (lbe S P D_j)] at h1
  rw[←h1]
  unfold la1;rw[dite_eq_right (lbe S P D_j),Nat.cast_sum, ←Finset.sum_attach overP]
  refine Finset.sum_congr rfl fun Q _=>by rw[laM]
 rw[hsum_E,hordE_eq,Finset.sum_mul, ←Finset.sum_add_distrib]
 rw[laK S P D_j hPD ha0 ha_ord T (fun W hPW hne=>
  Finset.mem_filter.mpr ⟨(S.k7R ha1).mem_toFinset.mpr hne,hPW⟩)]
 refine Finset.sum_congr rfl fun W hW=> ?_
 have hWD:W≠D_j:=fun hEq=>hD_not_T (hEq ▸ hW)
 have hdrop:=ldX S P hWD
 have hsum_W: ∑Q∈overP.attach,(laJ S' Q.1 (laa S' S hdom W) D_st:ℤ) =
   (laJ S P W D_j:ℤ)-(k9H P.1 (kZy S P W):ℤ)*(k9H P.1 (kZy S P D_j):ℤ):=by
  have hne':laa S' S hdom W≠laa S' S hdom D_j:=
   fun h=>hWD (lab S' S hdom h)
  have hsub:((lap S' hne').toFinset).filter
    (fun Q=>Q.k7O E)⊆overP:=fun Q hQ=>by
   obtain⟨hQ_WD,hQ_E⟩:=Finset.mem_filter.mp hQ
   have hQ_D:=((lap S' hne').mem_toFinset.mp hQ_WD).2
   exact(lap S' (lbe S P D_j)).mem_toFinset.mpr ⟨hQ_D,hQ_E⟩
  have hsum_nat: ∑Q∈overP,laJ S' Q (laa S' S hdom W) D_st =
    ∑Q∈((lap S' hne').toFinset).filter
     (fun Q=>Q.k7O E),laJ S' Q (laa S' S hdom W) D_st:=by
   symm;refine Finset.sum_subset hsub fun Q hQ hnot=> ?_
   obtain⟨hQ_D,hQ_E⟩:=(lap S' (lbe S P D_j)).mem_toFinset.mp hQ
   have hnotW:¬ Q.k7O (laa S' S hdom W):=fun hQW=>
    hnot (Finset.mem_filter.mpr ⟨(lap S' hne').mem_toFinset.mpr ⟨hQW,hQ_D⟩,hQ_E⟩)
   exact laP S' Q hnotW D_st
  have hcast_eq:(∑x∈overP.attach,(laJ S' x.1 (laa S' S hdom W) D_st:ℤ)) =
    ((∑Q∈overP,laJ S' Q (laa S' S hdom W) D_st:ℕ):ℤ):=by
   rw[Nat.cast_sum];exact Finset.sum_attach overP (fun Q=>(laJ S' Q (laa S' S hdom W) D_st:ℤ))
  rw[hcast_eq,hsum_nat,Nat.cast_sum]
  have hdropZ:(∑Q∈((lap S' (fun h=>hWD (lab S' S hdom h))).toFinset).filter
    (fun Q=>Q.k7O E),(laJ S' Q (laa S' S hdom W) D_st:ℤ)) +
    (k9H P.1 (kZy S P W):ℤ)*(k9H P.1 (kZy S P D_j):ℤ)=(laJ S P W D_j:ℤ):=by
   exact_mod_cast hdrop
  linarith
 rw[←Finset.mul_sum,hsum_W];ring
def lvC(S:k6J C K)(D_j:S.toProjModel.gfg)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]:ℤ:=
 inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) -
  (2*(ge2.k2z C (IsLocalRing.ResidueField D_j.1):ℤ)-2)
theorem lvD(S:k6J C K)(D_j:S.toProjModel.gfg)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]:
  0≤lvC S D_j:=by
 let L:=IsLocalRing.ResidueField D_j.1
 suffices ∀(n:ℕ) (S':k6J C K) (D':S'.toProjModel.gfg),
   D'.1=D_j.1→ldZ S' D'≤n →
   2*(ge2.k2z C L:ℤ)-2 ≤
    inter S' (k1G S'+Finsupp.single D' 1) (Finsupp.single D' 1) by
  have h:=this (ldZ S D_j) S D_j rfl le_rfl
  dsimp only[L] at h
  unfold lvC;omega
 intro n
 induction n with
 | zero=>
  intro S' D' hEq h0
  have hsm:lcC S' D':=fun P hP=>by
   apply ldM S' D' P hP
   by_contra hd_ne0
   have hmem:P∈(ldD S' D').toFinset:=
    (ldD S' D').mem_toFinset.mpr ⟨hP,hd_ne0⟩
   have hle:ldk S' D' P hP≤ldZ S' D':=by
    unfold ldZ
    have hterm:=Finset.single_le_sum
     (f:=fun Q:S'.toProjModel.k6E=>if hQ:Q.k7O D' then ldk S' D' Q hQ else 0)
     (fun _ _=>Nat.zero_le _) hmem
    rwa[dite_eq_left hP] at hterm
   omega
  cases D' with
  | mk R' hR'=>
   dsimp only at hEq;subst hEq
   exact le_of_eq (lcZ S' ⟨D_j.1,hR'⟩ hsm).symm
 | succ k ih=>
  intro S' D' hEq hle
  by_cases hsm:lcC S' D'
  · cases D' with
    | mk R' hR'=>
     dsimp only at hEq;subst hEq
     exact le_of_eq (lcZ S' ⟨D_j.1,hR'⟩ hsm).symm
  · unfold lcC at hsm;push Not at hsm
    obtain⟨P,hP,hne1⟩:=hsm
    have hpos:1≤k9H P.1 (kZy S' P D'):=
     (k9K (k8x S' P D')).mpr
      (IsLocalRing.le_maximalIdeal (k8z S' P D' hP ▸ (k8H S' P D' hP).1).ne_top
       (Ideal.subset_span rfl))
    have hm2:2≤k9H P.1 (kZy S' P D'):=by omega
    have hdrop_delta:ldZ (k89 S' P)
      (laa (k89 S' P) S' (k9e S' P) D')≤k:=by
     have:=ld0 S' D' P hP hm2;omega
    have hih:=ih (k89 S' P) _ ((lad _ _ _ D').trans hEq) hdrop_delta
    have hdrop_adj:=lbi S' P D'
    have hm_nn:(0:ℤ)≤(k9H P.1 (kZy S' P D'):ℤ)*((k9H P.1 (kZy S' P D'):ℤ)-1):=by
     have:(1:ℤ)≤(k9H P.1 (kZy S' P D'):ℤ):=by exact_mod_cast hpos
     nlinarith
    linarith
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lvH(S:k6J C K)(P:S.toProjModel.k6E){f:K}
  (hno:lgd S f):
  lgd (k89 S P) f:=fun Q=>by
 have hle:(k8B (k9e S P) Q).1≤Q.1:=k8D _ Q
 rcases hno (k8B (k9e S P) Q) with h1 | h2
 · exact Or.inl (hle h1)
 · exact Or.inr (hle h2)
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lvI(S:k6J C K)(P:S.toProjModel.k6E)
  {f:K}(hf0:f≠0)(hno:lgd S f):
  lgV (k89 S P) f=k8J (k89 S P) S (lgV S f):=by
 let S':=k89 S P
 let hdom:=k9e S P
 let E:=k9n S P
 ext D'
 by_cases hDE:D'=E
 · subst hDE
   rcases hno P with hfP | hfinvP
   ·
    have hordE_nn:0≤S'.k7P E f:=by
     have hP_le_E:P.1≤E.1:=by
      obtain⟨Q,hQE⟩:=ProjModel.gfg.k7e S'.toProjModel E
      exact(k9B S P Q hQE ▸ k8D hdom Q).trans hQE
     exact(k64 E.1 hf0).mpr (hP_le_E hfP)
    have hLHS:lgV S' f E=0:=by rw[lgZ];omega
    have hRHS:k8J S' S (lgV S f) E=0:=by
     have hnot:∀W∈(lgV S f).support, ¬ P.k7O W:=fun W hW hPW=>by
      have hne:=Finsupp.mem_support_iff.mp hW;rw[lgZ] at hne
      have hnn:0≤S.k7P W f:=(k64 W.1 hf0).mpr (hPW hfP)
      omega
     conv_lhs=>rw[←Finsupp.sum_single (lgV S f)]
     rw[Finsupp.sum,map_sum,lu7]
     refine Finset.sum_eq_zero fun W hW=> ?_
     rw[show Finsupp.single W (lgV S f W)=lgV S f W•Finsupp.single W 1 from by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,Finsupp.smul_apply,
      lba S P (hnot W hW),
      Finsupp.single_eq_of_ne (lbe S P W).symm,smul_zero]
    rw[hLHS,hRHS]
   ·
    have hnot:∀W∈(lhl S f).support, ¬ P.k7O W:=fun W hW hPW=>by
     have hne:=Finsupp.mem_support_iff.mp hW;rw[lhm] at hne
     have hnn:0≤S.k7P W f⁻¹:=(k64 W.1 (inv_ne_zero hf0)).mpr (hPW hfinvP)
     rw[lcj S W hf0] at hnn;omega
    have hzd_pull:k8J S' S (lhl S f) E=0:=by
     conv_lhs=>rw[←Finsupp.sum_single (lhl S f)]
     rw[Finsupp.sum,map_sum,lu7]
     refine Finset.sum_eq_zero fun W hW=> ?_
     rw[show Finsupp.single W (lhl S f W)=lhl S f W•Finsupp.single W 1 from by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,Finsupp.smul_apply,
      lba S P (hnot W hW),
      Finsupp.single_eq_of_ne (lbe S P W).symm,smul_zero]
    have hordE_le:S'.k7P E f≤0:=by
     have hP_le_E:P.1≤E.1:=by
      obtain⟨Q,hQE⟩:=ProjModel.gfg.k7e S'.toProjModel E
      exact(k9B S P Q hQE ▸ k8D hdom Q).trans hQE
     have hnn:0≤S'.k7P E f⁻¹:=(k64 E.1 (inv_ne_zero hf0)).mpr (hP_le_E hfinvP)
     rw[lcj S' E hf0] at hnn;omega
    have hprin:=lg3 S hf0
    have hpull_prin:=k8L S' S f
    have h1:k8J S' S (lgV S f) E= - S'.k7P E f:=by
     have hsub:lgV S f=lhl S f-S.k3D f:=by rw[hprin];abel
     rw[hsub,map_sub,Finsupp.sub_apply,hzd_pull,hpull_prin,S'.k3E hf0];ring
    rw[h1,lgZ];change max 0 (-S'.k7P E f)= -S'.k7P E f;omega
 · obtain⟨D,rfl⟩:=laj S P hDE
   rw[lcB S P (lgV S f) D,lgZ,lgZ,
    laW (lad S' S hdom D)]
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lvG(S:k6J C K)(P:S.toProjModel.k6E)
  {f:K}(hf0:f≠0)(hno:lgd S f)(D:S.toProjModel.gfg):
  inter (k89 S P) (lgV (k89 S P) f)
   (Finsupp.single (laa (k89 S P) S (k9e S P) D) 1) =
  inter S (lgV S f) (Finsupp.single D 1):=by
 let S':=k89 S P
 let hdom:=k9e S P
 rw[lvI S P hf0 hno]
 have hst:Finsupp.single (laa S' S hdom D) 1 =
   k8J S' S (Finsupp.single D 1)-(k9H P.1 (kZy S P D):ℤ)•Finsupp.single (k9n S P) 1:=by
  rw[k9g S P D];abel
 rw[hst,map_sub,map_zsmul,laB S P,laC S P,smul_zero,sub_zero]
theorem lvF(S:k6J C K)
  (D_j:S.toProjModel.gfg)(hnoZ:lgd S (zk C K)):
  ∃(S':k6J C K) (hdom:k73 S'.toProjModel S.toProjModel),
   let D_st:=laa S' S hdom D_j
   lcC S' D_st ∧
   lgd S' (zk C K) ∧
   inter S' (gf1 S') (Finsupp.single D_st 1)=inter S (gf1 S) (Finsupp.single D_j 1) ∧
   inter S' (k1G S'+Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
    inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
   (∀(P:S.toProjModel.k6E)(_hPD:P.k7O D_j),
    ∃(overP:Finset {Q:S'.toProjModel.k6E // Q.k7O D_st∧k8B hdom Q=P}),
     (∀(Q:S'.toProjModel.k6E)(hQ:Q.k7O D_st∧k8B hdom Q=P),⟨Q,hQ⟩∈overP) ∧
     (∀(a:P.1),a≠0→ S.k7P D_j a.1=0 →
      ∑Q∈overP,
       (k4t.k4H Q.1.1
        ⟨a.1,(Q.2.2 ▸ k8D hdom Q.1) a.2⟩
        (kZy S' Q.1 D_st):ℤ) =
       (k4t.k4H P.1 a (kZy S P D_j):ℤ))):=by
 suffices ∀(n:ℕ) (S:k6J C K) (D_j:S.toProjModel.gfg),
   ldZ S D_j≤n→lgd S (zk C K) →
   ∃(S':k6J C K) (hdom:k73 S'.toProjModel S.toProjModel),
    let D_st:=laa S' S hdom D_j
    lcC S' D_st ∧
    lgd S' (zk C K) ∧
    inter S' (gf1 S') (Finsupp.single D_st 1)=inter S (gf1 S) (Finsupp.single D_j 1) ∧
    inter S' (k1G S'+Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
     inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
    (∀(P:S.toProjModel.k6E)(_hPD:P.k7O D_j),
     ∃(overP:Finset {Q:S'.toProjModel.k6E // Q.k7O D_st∧k8B hdom Q=P}),
      (∀(Q:S'.toProjModel.k6E)(hQ:Q.k7O D_st∧k8B hdom Q=P),⟨Q,hQ⟩∈overP) ∧
      (∀(a:P.1),a≠0→ S.k7P D_j a.1=0 →
       ∑Q∈overP,
        (k4t.k4H Q.1.1
         ⟨a.1,(Q.2.2 ▸ k8D hdom Q.1) a.2⟩
         (kZy S' Q.1 D_st):ℤ) =
        (k4t.k4H P.1 a (kZy S P D_j):ℤ))) by
  exact this (ldZ S D_j) S D_j le_rfl hnoZ
 have hbase:∀(S:k6J C K) (D_j:S.toProjModel.gfg),
   lcC S D_j→lgd S (zk C K) →
   ∃(S':k6J C K) (hdom:k73 S'.toProjModel S.toProjModel),
    let D_st:=laa S' S hdom D_j
    lcC S' D_st∧lgd S' (zk C K) ∧
    inter S' (gf1 S') (Finsupp.single D_st 1)=inter S (gf1 S) (Finsupp.single D_j 1) ∧
    inter S' (k1G S'+Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
     inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
    (∀(P:S.toProjModel.k6E)(_hPD:P.k7O D_j),
     ∃(overP:Finset {Q:S'.toProjModel.k6E // Q.k7O D_st∧k8B hdom Q=P}),
      (∀(Q:S'.toProjModel.k6E)(hQ:Q.k7O D_st∧k8B hdom Q=P),⟨Q,hQ⟩∈overP) ∧
      (∀(a:P.1),a≠0→ S.k7P D_j a.1=0 →
       ∑Q∈overP,
        (k4t.k4H Q.1.1
         ⟨a.1,(Q.2.2 ▸ k8D hdom Q.1) a.2⟩
         (kZy S' Q.1 D_st):ℤ) =
        (k4t.k4H P.1 a (kZy S P D_j):ℤ))):=by
  intro S D_j hsm hnoZ
  have hst_eq:laa S S (k73.refl S.toProjModel) D_j=D_j:=
   Subtype.ext (lad S S (k73.refl S.toProjModel) D_j)
  refine⟨S,k73.refl S.toProjModel, ?_,hnoZ,by rw[hst_eq],by rw[hst_eq], ?_⟩
  · rwa[hst_eq]
  · intro P hPD
    have hmap_self:k8B (k73.refl S.toProjModel) P=P:=
     k8C (k73.refl S.toProjModel) le_rfl
    refine⟨{⟨P,hst_eq.symm ▸ hPD,hmap_self⟩}, ?_, ?_⟩
    · intro Q ⟨hQD,hmapQ⟩
      have hQP:Q=P:=by
       have h1:k8B (k73.refl S.toProjModel) Q=Q:=
        k8C (k73.refl S.toProjModel) le_rfl
       exact h1.symm.trans hmapQ
      subst hQP;exact Finset.mem_singleton_self _
    · intro a _ _
      rw[Finset.sum_singleton]
      exact congr_arg (fun D=>(k4t.k4H P.1 a (kZy S P D):ℤ)) hst_eq
 intro n
 induction n with
 | zero=>
  intro S D_j h0 hnoZ
  have hsm:lcC S D_j:=fun P hP=>by
   apply ldM S D_j P hP
   by_contra hd_ne0
   have hmem:P∈(ldD S D_j).toFinset:=
    (ldD S D_j).mem_toFinset.mpr ⟨hP,hd_ne0⟩
   have hle:ldk S D_j P hP≤ldZ S D_j:=by
    unfold ldZ
    have hterm:=Finset.single_le_sum
     (f:=fun Q:S.toProjModel.k6E=>if hQ:Q.k7O D_j then ldk S D_j Q hQ else 0)
     (fun _ _=>Nat.zero_le _) hmem
    rwa[dite_eq_left hP] at hterm
   omega
  exact hbase S D_j hsm hnoZ
 | succ k ih=>
  intro S D_j hle hnoZ
  by_cases hsm:lcC S D_j
  · exact hbase S D_j hsm hnoZ
  · unfold lcC at hsm;push Not at hsm
    obtain⟨P₀,hP₀,hne1⟩:=hsm
    have hpos:1≤k9H P₀.1 (kZy S P₀ D_j):=
     (k9K (k8x S P₀ D_j)).mpr
      (IsLocalRing.le_maximalIdeal (k8z S P₀ D_j hP₀ ▸ (k8H S P₀ D_j hP₀).1).ne_top
       (Ideal.subset_span rfl))
    have hm2:2≤k9H P₀.1 (kZy S P₀ D_j):=by omega
    let S₁:=k89 S P₀
    let hdom₁:=k9e S P₀
    let D₁:=laa S₁ S hdom₁ D_j
    have hdrop_delta:ldZ S₁ D₁≤k:=by
     dsimp only[S₁,hdom₁,D₁];have:=ld0 S D_j P₀ hP₀ hm2;omega
    have hnoZ₁:lgd S₁ (zk C K):=lvH S P₀ hnoZ
    obtain⟨S',hdom₂,hsm',hnoZ',hB',hadj',hover₂⟩:=ih S₁ D₁ hdrop_delta hnoZ₁
    let hdom:k73 S'.toProjModel S.toProjModel:=k73.trans hdom₂ hdom₁
    have hD_eq:laa S' S hdom D_j=laa S' S₁ hdom₂ D₁:=
     Subtype.ext ((lad S' S hdom D_j).trans
      ((lad S₁ S hdom₁ D_j).symm.trans (lad S' S₁ hdom₂ D₁).symm))
    have hmap_comp:∀Q:S'.toProjModel.k6E,
      k8B hdom Q=k8B hdom₁ (k8B hdom₂ Q):=fun Q=>
     k8C hdom ((k8D hdom₁ _).trans (k8D hdom₂ Q))
    refine⟨S',hdom,hD_eq ▸ hsm',hnoZ', ?_, ?_, ?_⟩
    · rw[hD_eq,hB', ←lg1 S₁, ←lg1 S]
      exact lvG S P₀ lvz hnoZ D_j
    · rw[hD_eq]
      have hdrop:=lbi S P₀ D_j
      have hm_nn:(0:ℤ)≤(k9H P₀.1 (kZy S P₀ D_j):ℤ)*((k9H P₀.1 (kZy S P₀ D_j):ℤ)-1):=by
       have:(1:ℤ)≤(k9H P₀.1 (kZy S P₀ D_j):ℤ):=by exact_mod_cast hpos
       nlinarith
      linarith
    · intro P hPD
      by_cases hPP₀:P=P₀
      · subst P
        let over₁:=(lap S₁ (lbe S P₀ D_j)).toFinset
        have hstep2:∀R:{R // R∈over₁},
          ∃overR:Finset {Q:S'.toProjModel.k6E // Q.k7O (laa S' S₁ hdom₂ D₁)∧k8B hdom₂ Q=R.1},
           (∀(Q:S'.toProjModel.k6E)(hQ:Q.k7O (laa S' S₁ hdom₂ D₁)∧k8B hdom₂ Q=R.1),⟨Q,hQ⟩∈overR) ∧
           (∀(a:R.1.1),a≠0→ S₁.k7P D₁ a.1=0 →
            ∑Q∈overR,(k4t.k4H Q.1.1
             ⟨a.1,(Q.2.2 ▸ k8D hdom₂ Q.1) a.2⟩
             (kZy S' Q.1 (laa S' S₁ hdom₂ D₁)):ℤ) =
            (k4t.k4H R.1.1 a (kZy S₁ R.1 D₁):ℤ)):=fun R=>
         hover₂ R.1 ((lap S₁ (lbe S P₀ D_j)).mem_toFinset.mp R.2).1
        let liftQ:∀R:{R // R∈over₁},
          {Q:S'.toProjModel.k6E // Q.k7O (laa S' S₁ hdom₂ D₁)∧k8B hdom₂ Q=R.1} →
          {Q:S'.toProjModel.k6E // Q.k7O (laa S' S hdom D_j)∧k8B hdom Q=P₀}:=
         fun R Q=>⟨Q.1,hD_eq.symm ▸ Q.2.1,by
          rw[hmap_comp,Q.2.2]
          exact k9B S P₀ R.1
           ((lap S₁ (lbe S P₀ D_j)).mem_toFinset.mp R.2).2⟩
        let overP:Finset {Q:S'.toProjModel.k6E // Q.k7O (laa S' S hdom D_j)∧k8B hdom Q=P₀}:=
         over₁.attach.biUnion fun R=>((hstep2 R).choose).image (liftQ R)
        refine⟨overP, ?_, ?_⟩
        · intro Q ⟨hQD',hQmap⟩
          let R:=k8B hdom₂ Q
          have hR_map:k8B hdom₁ R=P₀:=(hmap_comp Q).symm.trans hQmap
          have hR_D₁:R.k7O D₁:=by
           change R.1≤D₁.1;rw[←lad S' S₁ hdom₂ D₁]
           exact(k8D hdom₂ Q).trans (hD_eq ▸ hQD')
          have hR_E:R.k7O (k9n S P₀):=by
           have hP_le:P₀.1≤R.1:=hR_map ▸ k8D hdom₁ R
           have hdomPR:ProjModel.k6G P₀.1 R.1:=ProjModel.k6E.k7t P₀ R hP_le
           obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P₀.1)
           obtain⟨j,m',hm',hR_eq⟩:=R.2
           have hj_le:(k9a S P₀).k6K j≤R.1:=
            hR_eq.symm ▸ @k7z C K _ _ _ ((k9a S P₀).k6K j) m' hm'.isPrime
           obtain⟨_,hR_loc⟩:=R.k7a j hj_le
           rcases k9c S P₀ hmax R.1 hdomPR j hj_le hR_loc with
            ⟨_,hu_in,hEq⟩ | ⟨_,hv_in,hEq⟩
           · change R.1≤(k9n S P₀).1;rw[k9r S P₀ hmax,hEq]
             rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
           · have hmax':maximalIdeal P₀.1=Ideal.span ({v,u}:Set P₀.1):=by rw[hmax,Set.pair_comm]
             change R.1≤(k9n S P₀).1;rw[k9r S P₀ hmax',hEq]
             rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
          have hR_mem:R∈over₁:=(lap S₁ (lbe S P₀ D_j)).mem_toFinset.mpr ⟨hR_D₁,hR_E⟩
          refine Finset.mem_biUnion.mpr ⟨⟨R,hR_mem⟩,Finset.mem_attach _ _,Finset.mem_image.mpr ?_⟩
          exact⟨⟨Q,hD_eq ▸ hQD',rfl⟩,(hstep2 ⟨R,hR_mem⟩).choose_spec.1 Q ⟨hD_eq ▸ hQD',rfl⟩,Subtype.ext rfl⟩
        · intro a ha0 ha_ord
          have hdisj:(over₁.attach:Set {R // R∈over₁}).PairwiseDisjoint (fun R=>((hstep2 R).choose).image (liftQ R)):=by
           intro R₁ _ R₂ _ hne
           change Disjoint (((hstep2 R₁).choose).image (liftQ R₁)) (((hstep2 R₂).choose).image (liftQ R₂))
           rw[Finset.disjoint_left]
           intro Q hQ₁ hQ₂
           obtain⟨Q₁,_,hEq₁⟩:=Finset.mem_image.mp hQ₁
           obtain⟨Q₂,_,hEq₂⟩:=Finset.mem_image.mp hQ₂
           have hQ12:Q₁.1=Q₂.1:=(congr_arg (fun x=>x.1) hEq₁).trans (congr_arg (fun x=>x.1) hEq₂).symm
           apply hne;apply Subtype.ext
           exact Q₁.2.2.symm.trans ((congr_arg (k8B hdom₂) hQ12).trans Q₂.2.2)
          rw[Finset.sum_biUnion hdisj]
          have hstep1:=lvM S P₀ D_j hPD ha0 ha_ord
          rw[←hstep1]
          refine Finset.sum_congr rfl fun R _=> ?_
          have hinj:Function.Injective (liftQ R):=fun Q₁ Q₂ h=>Subtype.ext (congr_arg (fun x=>x.1) h)
          rw[Finset.sum_image (fun _ _ _ _ h=>hinj h)]
          let aR:R.1.1:=⟨a.1,(k9B S P₀ R.1
           ((lap S₁ (lbe S P₀ D_j)).mem_toFinset.mp R.2).2 ▸
            k8D hdom₁ R.1) a.2⟩
          have haR0:aR≠0:=fun h=>ha0 (Subtype.ext (congr_arg (fun x=>x.1) h))
          have haR_ord:S₁.k7P D₁ aR.1=0:=by
           rw[laW (lad S₁ S hdom₁ D_j)];exact ha_ord
          have h2:=(hstep2 R).choose_spec.2 aR haR0 haR_ord
          rw[←h2]
          refine Finset.sum_congr rfl fun Q _=> ?_
          dsimp only[liftQ];congr 1
          exact congr_arg (k4t.k4H Q.1.1 _) (by rw[hD_eq])
      ·
       obtain⟨R₀,hR₀_eq⟩:=(k9f S P₀ P hPP₀).2
       have hR₀_map:k8B hdom₁ R₀=P:=k8C hdom₁ (hR₀_eq ▸ le_rfl)
       have hR₀_D₁:R₀.k7O D₁:=by
        change R₀.1≤D₁.1;rw[hR₀_eq,lad S₁ S hdom₁ D_j];exact hPD
       obtain⟨overR,hoverR_all,hoverR_sum⟩:=hover₂ R₀ hR₀_D₁
       let liftQ:{Q:S'.toProjModel.k6E // Q.k7O (laa S' S₁ hdom₂ D₁)∧k8B hdom₂ Q=R₀} →
         {Q:S'.toProjModel.k6E // Q.k7O (laa S' S hdom D_j)∧k8B hdom Q=P}:=
        fun Q=>⟨Q.1,hD_eq.symm ▸ Q.2.1,by rw[hmap_comp,Q.2.2,hR₀_map]⟩
       refine⟨overR.image liftQ, ?_, ?_⟩
       · intro Q ⟨hQD',hQmap⟩
         have hR_eq:k8B hdom₂ Q=R₀:=by
          have hmap1:k8B hdom₁ (k8B hdom₂ Q)=P:=(hmap_comp Q).symm.trans hQmap
          have h1:=(k9f S P₀ P hPP₀).1 (k8B hdom₂ Q) (hmap1 ▸ k8D hdom₁ _)
          exact Subtype.ext (h1.trans hR₀_eq.symm)
         exact Finset.mem_image.mpr ⟨⟨Q,hD_eq ▸ hQD',hR_eq⟩,hoverR_all Q ⟨hD_eq ▸ hQD',hR_eq⟩,Subtype.ext rfl⟩
       · intro a ha0 ha_ord
         have hinj:Function.Injective liftQ:=fun Q₁ Q₂ h=>Subtype.ext (congr_arg (fun x=>x.1) h)
         rw[Finset.sum_image (fun _ _ _ _ h=>hinj h)]
         let aR:R₀.1:=⟨a.1,hR₀_eq.symm ▸ a.2⟩
         have haR0:aR≠0:=fun h=>ha0 (Subtype.ext (show a.1=0 from congr_arg Subtype.val h))
         have haR_ord:S₁.k7P D₁ aR.1=0:=by
          rw[laW (lad S₁ S hdom₁ D_j)];exact ha_ord
         have h2:=hoverR_sum aR haR0 haR_ord
         have hlen_eq:k4t.k4H R₀.1 aR (kZy S₁ R₀ D₁) =
           k4t.k4H P.1 a (kZy S P D_j):=by
          have hlen_congr:∀(A B:Subalgebra C K) (hAB:A=B) (I₁:Ideal A) (I₂:Ideal B),
            (∀x:K,(∃h:x∈A,(⟨x,h⟩:A)∈I₁)↔(∃h:x∈B,(⟨x,h⟩:B)∈I₂)) →
            Module.length A (A ⧸ I₁)=Module.length B (B ⧸ I₂):=by
           intro A B hAB;subst hAB;intro I₁ I₂ hiff
           have hI:I₁=I₂:=by
            ext ⟨x,hx⟩;constructor
            · intro h1;obtain⟨_,h2⟩:=(hiff x).mp ⟨hx,h1⟩;exact h2
            · intro h2;obtain⟨_,h1⟩:=(hiff x).mpr ⟨hx,h2⟩;exact h1
           rw[hI]
          unfold k4t.k4H
          apply congr_arg ENat.toNat
          apply hlen_congr R₀.1 P.1 hR₀_eq
          have hD1:D₁.1=D_j.1:=lad S₁ S hdom₁ D_j
          have hmem_D_iff:∀x:K,(∃h:x∈R₀.1,(⟨x,h⟩:R₀.1)∈Ideal.span ({kZy S₁ R₀ D₁}:Set R₀.1))↔
            (∃h:x∈P.1,(⟨x,h⟩:P.1)∈Ideal.span ({kZy S P D_j}:Set P.1)):=by
           intro x
           rw[←k8z S₁ R₀ D₁ hR₀_D₁, ←k8z S P D_j hPD]
           have h_m_iff:∀(A B:Subalgebra C K) [IsLocalRing A] [IsLocalRing B] (hAB:A=B) (y:K),
             (∃h:y∈A,(⟨y,h⟩:A)∈maximalIdeal A)↔(∃h:y∈B,(⟨y,h⟩:B)∈maximalIdeal B):=by
            intro A B _ _ hAB;subst hAB;intro y;rfl
           constructor
           · rintro ⟨hxR,hxm⟩
             refine⟨hR₀_eq ▸ hxR, ?_⟩
             obtain⟨_,hm⟩:=(h_m_iff D₁.1 D_j.1 hD1 x).mp ⟨hR₀_D₁ hxR,hxm⟩
             exact hm
           · rintro ⟨hxP,hxm⟩
             refine⟨hR₀_eq.symm ▸ hxP, ?_⟩
             obtain⟨_,hm⟩:=(h_m_iff D₁.1 D_j.1 hD1 x).mpr ⟨hPD hxP,hxm⟩
             exact hm
          intro x
          rw[k8T.k97,k8T.k97]
          constructor
          · rintro ⟨hxR,hmem⟩
            obtain⟨u₁,hu₁,u₂,hu₂,hu_eq⟩:=Submodule.mem_sup.mp hmem
            obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hu₁
            obtain⟨hu₂P,hu₂'⟩:=(hmem_D_iff u₂.1).mp ⟨u₂.2,hu₂⟩
            refine⟨hR₀_eq ▸ hxR,Submodule.mem_sup.mpr ⟨⟨r.1,hR₀_eq ▸ r.2⟩*a,
             Ideal.mem_span_singleton.mpr ⟨⟨r.1,hR₀_eq ▸ r.2⟩,by ring⟩,
             ⟨u₂.1,hu₂P⟩,hu₂',Subtype.ext (by
              have:=congr_arg Subtype.val hu_eq
              simpa[aR,mul_comm] using this)⟩⟩
          · rintro ⟨hxP,hmem⟩
            obtain⟨u₁,hu₁,u₂,hu₂,hu_eq⟩:=Submodule.mem_sup.mp hmem
            obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hu₁
            obtain⟨hu₂R,hu₂'⟩:=(hmem_D_iff u₂.1).mpr ⟨u₂.2,hu₂⟩
            refine⟨hR₀_eq.symm ▸ hxP,Submodule.mem_sup.mpr ⟨⟨r.1,hR₀_eq.symm ▸ r.2⟩*aR,
             Ideal.mem_span_singleton.mpr ⟨⟨r.1,hR₀_eq.symm ▸ r.2⟩,by ring⟩,
             ⟨u₂.1,hu₂R⟩,hu₂',Subtype.ext (by
              have:=congr_arg Subtype.val hu_eq
              simpa[aR,mul_comm] using this)⟩⟩
         rw[←hlen_eq, ←h2]
         refine Finset.sum_congr rfl fun Q _=> ?_
         dsimp only[liftQ];congr 1
         exact congr_arg (k4t.k4H Q.1.1 _) (by rw[hD_eq])
theorem lvL{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  {D_j:S.toProjModel.gfg}(hDj_supp:D_j∈(lu9 S).support)
  (hDj_z0:S.k7P D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.k7P D_j (zk C K-algebraMap C K c)=0)
  (hzbar_nc:IsLocalRing.residue D_j.1 ⟨zk C K,(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_z:FiniteDimensional (RatFunc C) (lgc hzbar_nc))
  (hsep_z:Algebra.IsSeparable (RatFunc C) (lgc hzbar_nc))
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hunr:∀i∈I,lu1 S (z i)):
  ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   inter S (Finsupp.single D_j 1) (gfB S+lvo S):=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(lg4 hzbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((lg4 hzbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (ge2.k1y C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
 have:IsScalarTower (ge2.k1y C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (ge2.k1y C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c =
   algebraMap (RatFunc C) L (algebraMap (ge2.k1y C) (RatFunc C)
    (algebraMap C (ge2.k1y C) c))
  rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C),
   ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_z
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_z
 obtain⟨S',hdom,hsm',hnoZ',hB',hadj',hover⟩:=lvF S D_j hnoZ
 let D_st:=laa S' S hdom D_j
 have hD_val:D_st.1=D_j.1:=lad S' S hdom D_j
 have hplace_bij_aux:∀(D':S'.toProjModel.gfg) (hD:D'.1=D_j.1),lcC S' D' →
   ∃e:{Q:S'.toProjModel.k6E // Q.k7O D'} ≃ ge2.Place C L,
    ∀(Q:{Q:S'.toProjModel.k6E // Q.k7O D'}) (a:Q.1.1),
     a≠0→ S'.k7P D' a.1=0 →
     (k4t.k4H Q.1.1 a (kZy S' Q.1 D'):ℤ) =
      ge2.Place.ord C L (e Q) (IsLocalRing.residue D_j.1 ⟨a.1,hD ▸ Q.2 a.2⟩):=by
  intro D' hD hsmD
  cases D' with
  | mk R' hR'=>
   dsimp only at hD;subst hD
   obtain⟨e,_,hlen⟩:=lcD.lc4 S' ⟨D_j.1,hR'⟩ hsmD
   exact⟨e,hlen⟩
 obtain⟨e,he_len⟩:=hplace_bij_aux D_st hD_val hsm'
 have hBD_eq:inter S (gf1 S) (Finsupp.single D_j 1)=(Module.finrank (RatFunc C) L:ℤ):=by
  obtain⟨hzbar_nc',_,hdeg_z⟩:=lgO S (geV.ljw (C:=C) (K:=K))
   hnoZ hDj_z0 hDj_zhoriz
  rw[lg1 S] at hdeg_z
  exact hdeg_z
 have hdeg_diff:ge2.Divisor.deg C L (ge2.gfz C L) =
   2*(ge2.k2z C L:ℤ)-2+2*inter S (gf1 S) (Finsupp.single D_j 1):=by
  rw[hBD_eq]
  exact ge2.k3S C L
 have hDj_ne_C:∀i∈I,D_j≠C_i i:=fun i hi hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[lva] at hne
  rw[lvk hnoZ (hG i hi),ite_eq_right (by omega)] at hne;exact hne rfl
 have hDj_R_pos:1≤gfB S D_j:=by
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[lva] at hne
  have hnn:=lu8 (liP S) D_j
  by_cases hB:0< inter S (gf1 S) (Finsupp.single D_j 1)
  · rw[ite_eq_left hB] at hne;omega
  · rw[ite_eq_right hB] at hne;exact(hne rfl).elim
 have hper_i:∀i∈I,
   ∃V_i:Finset (ge2.Place C L),
    (∀v∈V_i,1≤ge2.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i))) ∧
    inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
     ∑v∈V_i,ge2.gfz C L v:=by
  intro i hi
  have hne:D_j≠C_i i:=hDj_ne_C i hi
  let pts:=(lap S hne).toFinset
  have hper_P:∀P:{P // P∈pts},
    ∃V_P:Finset (ge2.Place C L),
     (∀v∈V_P,1≤ge2.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i)) ∧
      k8B hdom (e.symm v).1=P.1) ∧
     (laJ S P.1 D_j (C_i i):ℤ)≤ ∑v∈V_P,ge2.gfz C L v:=by
   intro P
   obtain⟨hPD,hPC⟩:=(lap S hne).mem_toFinset.mp P.2
   obtain⟨x,hx_form,hmax⟩:=lvm hnoX (hG i hi) P.1 hPC
   have hRC0:gfB S (C_i i)=0:=lvf (hG i hi) (hunr i hi)
   obtain⟨_,hderZ_u_ne0,hinv_mem,hord_R,g,hg_val,hDu_g,hDu_eq,_⟩:=
    lvn hnoZ (hG i hi) hRC0 P.1 hPC hx_form hmax
   set u:P.1.1:=kZy S P.1 (C_i i)
   have hg_mP:g∈maximalIdeal P.1.1:=by
    have hrP_ord:1≤S.k7P D_j (lbB C K u.1)⁻¹:=by rw[hord_R D_j hPD];exact hDj_R_pos
    have hrP_m:(⟨(lbB C K u.1)⁻¹,hinv_mem⟩:P.1.1)∈maximalIdeal P.1.1:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
     have hpos:0<S.k7P D_j (lbB C K u.1)⁻¹:=by omega
     have hne0:(lbB C K u.1)⁻¹≠0:=inv_ne_zero hderZ_u_ne0
     exact(IsLocalRing.mem_maximalIdeal _).mp ((k67 D_j.1 hne0).mp hpos).2
      (hu.map (Subalgebra.inclusion hPD).toRingHom)
    have hu_m:u∈maximalIdeal P.1.1:=hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hgeq:g=⟨(lbB C K u.1)⁻¹,hinv_mem⟩-u*⟨lbB C K g.1/lbB C K u.1,hDu_g⟩:=
     Subtype.ext (by change g.1=(lbB C K u.1)⁻¹-u.1*(lbB C K g.1/lbB C K u.1);linear_combination -hDu_eq)
    rw[hgeq];exact(maximalIdeal P.1.1).sub_mem hrP_m ((maximalIdeal P.1.1).mul_mem_right _ hu_m)
   have hu_ne0:u≠0:=k8x S P.1 (C_i i)
   have hu_ordD:S.k7P D_j u.1=0:=k8F S P.1 hPD hne.symm
   have k8r:g≠0:=fun h0=>by
    have h0':g.1=0:=congr_arg Subtype.val h0
    exact lvA (z i) (by rw[hg_val,h0',mul_zero])
   have hg_ordD:S.k7P D_j g.1=0:=by
    have h1:S.k7P D_j (zk C K-algebraMap C K (z i))=S.k7P D_j u.1+S.k7P D_j g.1:=by
     rw[hg_val,lco S D_j (fun h=>hu_ne0 (Subtype.ext h)) (fun h=>k8r (Subtype.ext h))]
    rw[hDj_zhoriz (z i),hu_ordD,zero_add] at h1;exact h1.symm
   obtain⟨overP,hoverP_all,hoverP_sum⟩:=hover P.1 hPD
   let toV:{Q:S'.toProjModel.k6E // Q.k7O D_st∧k8B hdom Q=P.1}→ ge2.Place C L:=
    fun Q=>e ⟨Q.1,Q.2.1⟩
   have htoV_inj:Function.Injective toV:=fun Q₁ Q₂ h=>
    Subtype.ext (congr_arg (fun x=>x.1) (e.injective h))
   refine⟨overP.image toV, ?_, ?_⟩
   · intro v hv
     obtain⟨Q,_,rfl⟩:=Finset.mem_image.mp hv
     have hP_le_Q:P.1.1≤Q.1.1:=
      (le_of_eq (congr_arg (fun x=>x.1) Q.2.2).symm).trans (k8D hdom Q.1)
     have hdomPQ:ProjModel.k6G P.1.1 Q.1.1:=ProjModel.k6E.k7t P.1 Q.1 hP_le_Q
     let uQ:Q.1.1:=⟨u.1,hP_le_Q u.2⟩
     let gQ:Q.1.1:=⟨g.1,hP_le_Q g.2⟩
     let zQ:Q.1.1:=⟨zk C K-algebraMap C K (z i),hP_le_Q (P.1.1.mul_mem u.2 g.2 |> fun h=>hg_val.symm ▸ h)⟩
     have hzQ_ne0:zQ≠0:=fun h=>lvA (z i) (congr_arg Subtype.val h)
     have hzQ_ord0:S'.k7P D_st zQ.1=0:=by rw[laW hD_val];exact hDj_zhoriz (z i)
     have hgQ_mQ:gQ∈maximalIdeal Q.1.1:=hdomPQ.2 g hg_mP
     have hzQ_mQ:zQ∈maximalIdeal Q.1.1:=by
      have heq:zQ=uQ*gQ:=Subtype.ext hg_val
      rw[heq];exact(maximalIdeal Q.1.1).mul_mem_left uQ hgQ_mQ
     have hlen_zQ:1≤k4t.k4H Q.1.1 zQ (kZy S' Q.1 D_st):=by
      have hI_le:Ideal.span ({zQ,kZy S' Q.1 D_st}:Set Q.1.1)≤ maximalIdeal Q.1.1:=by
       rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       exact⟨hzQ_mQ,IsLocalRing.le_maximalIdeal (k8z S' Q.1 D_st Q.2.1 ▸ (k8H S' Q.1 D_st Q.2.1).1).ne_top
        (Ideal.subset_span rfl)⟩
      have hcop:∀(p:Ideal Q.1.1) [p.IsPrime],p.height=1→ ¬ (zQ∈p∧kZy S' Q.1 D_st∈p):=
       lsp S' D_st Q.2.1 hzQ_ne0 hzQ_ord0
      have hne_top:Ideal.span ({zQ,kZy S' Q.1 D_st}:Set Q.1.1)≠ ⊤ := fun htop=>
       (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ,kZy S' Q.1 D_st}:Set Q.1.1))≠ ⊤ :=
       k4t.k4G hzQ_ne0 hcop
      have hnt:Nontrivial (Q.1.1 ⧸ Ideal.span ({zQ,kZy S' Q.1 D_st}:Set Q.1.1)):=
       Ideal.Quotient.nontrivial_iff.mpr hne_top
      have hne0:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ,kZy S' Q.1 D_st}:Set Q.1.1))≠0:=
       ne_of_gt (Module.length_pos_iff.mpr hnt)
      have htoNat:(Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ,kZy S' Q.1 D_st}:Set Q.1.1))).toNat≠0:=
       fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      unfold k4t.k4H;omega
     have hord_zQ:=he_len ⟨Q.1,Q.2.1⟩ zQ hzQ_ne0 hzQ_ord0
     dsimp only at hord_zQ
     have hzk_in:zk C K∈D_j.1:=(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)
     have hres_eq:IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩ =
       algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i):=by
      have h1:algebraMap (RatFunc C) L RatFunc.X =
        IsLocalRing.residue D_j.1 ⟨zk C K,hzk_in⟩:=by
       change lg4 hzbar_nc RatFunc.X=_
       exact lg5 hzbar_nc
      rw[h1]
      change IsLocalRing.residue D_j.1 (⟨zk C K,hzk_in⟩-algebraMap C D_j.1 (z i))=_
      rw[map_sub];rfl
     rw[hres_eq] at hord_zQ
     have hlen_zQ_Z:(1:ℤ)≤(k4t.k4H Q.1.1 zQ (kZy S' Q.1 D_st):ℤ):=
      by exact_mod_cast hlen_zQ
     refine⟨by dsimp only[toV];omega, ?_⟩
     dsimp only[toV];rw[e.symm_apply_apply];exact Q.2.2
   · rw[Finset.sum_image (fun _ _ _ _ h=>htoV_inj h)]
     have hloc_comm:(laJ S P.1 D_j (C_i i):ℤ) =
       (k4t.k4H P.1.1 u (kZy S P.1 D_j):ℤ):=by
      unfold laJ;rw[k4t.k4I]
     rw[hloc_comm, ←hoverP_sum u hu_ne0 hu_ordD]
     refine Finset.sum_le_sum fun Q _=> ?_
     have hP_le_Q:P.1.1≤Q.1.1:=
      (le_of_eq (congr_arg (fun x=>x.1) Q.2.2).symm).trans (k8D hdom Q.1)
     have hdomPQ:ProjModel.k6G P.1.1 Q.1.1:=ProjModel.k6E.k7t P.1 Q.1 hP_le_Q
     let uQ:Q.1.1:=⟨u.1,hP_le_Q u.2⟩
     let gQ:Q.1.1:=⟨g.1,hP_le_Q g.2⟩
     let zQ:Q.1.1:=⟨zk C K-algebraMap C K (z i),hP_le_Q (hg_val.symm ▸ P.1.1.mul_mem u.2 g.2)⟩
     have huQ0:uQ≠0:=fun h=>hu_ne0 (Subtype.ext (show u.1=0 from congr_arg Subtype.val h))
     have hgQ0:gQ≠0:=fun h=>k8r (Subtype.ext (show g.1=0 from congr_arg Subtype.val h))
     have hzQ0:zQ≠0:=fun h=>lvA (z i) (congr_arg Subtype.val h)
     have huQ_ord:S'.k7P D_st uQ.1=0:=by rw[laW hD_val];exact hu_ordD
     have hgQ_ord:S'.k7P D_st gQ.1=0:=by rw[laW hD_val];exact hg_ordD
     have hzQ_ord:S'.k7P D_st zQ.1=0:=by rw[laW hD_val];exact hDj_zhoriz (z i)
     have hord_u:=he_len ⟨Q.1,Q.2.1⟩ uQ huQ0 huQ_ord
     have hord_g:=he_len ⟨Q.1,Q.2.1⟩ gQ hgQ0 hgQ_ord
     have hord_z:=he_len ⟨Q.1,Q.2.1⟩ zQ hzQ0 hzQ_ord
     dsimp only at hord_u hord_g hord_z
     have hgQ_pos:1≤k4t.k4H Q.1.1 gQ (kZy S' Q.1 D_st):=by
      have hgQ_mQ:gQ∈maximalIdeal Q.1.1:=hdomPQ.2 g hg_mP
      have hI_le:Ideal.span ({gQ,kZy S' Q.1 D_st}:Set Q.1.1)≤ maximalIdeal Q.1.1:=by
       rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       exact⟨hgQ_mQ,IsLocalRing.le_maximalIdeal (k8z S' Q.1 D_st Q.2.1 ▸ (k8H S' Q.1 D_st Q.2.1).1).ne_top
        (Ideal.subset_span rfl)⟩
      have hcop:∀(p:Ideal Q.1.1) [p.IsPrime],p.height=1→ ¬ (gQ∈p∧kZy S' Q.1 D_st∈p):=
       lsp S' D_st Q.2.1 hgQ0 hgQ_ord
      have hne_top:Ideal.span ({gQ,kZy S' Q.1 D_st}:Set Q.1.1)≠ ⊤ := fun htop=>
       (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ,kZy S' Q.1 D_st}:Set Q.1.1))≠ ⊤ :=
       k4t.k4G hgQ0 hcop
      have hnt:Nontrivial (Q.1.1 ⧸ Ideal.span ({gQ,kZy S' Q.1 D_st}:Set Q.1.1)):=
       Ideal.Quotient.nontrivial_iff.mpr hne_top
      have hne0:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ,kZy S' Q.1 D_st}:Set Q.1.1))≠0:=
       ne_of_gt (Module.length_pos_iff.mpr hnt)
      have htoNat:(Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ,kZy S' Q.1 D_st}:Set Q.1.1))).toNat≠0:=
       fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      unfold k4t.k4H;omega
     have hres_u0:IsLocalRing.residue D_j.1 ⟨uQ.1,hD_val ▸ Q.2.1 uQ.2⟩≠0:=fun h0=>by
      have hpos:0<S.k7P D_j u.1:=
       (k67 D_j.1 (fun h=>hu_ne0 (Subtype.ext h))).mpr ⟨hD_val ▸ Q.2.1 uQ.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
     have hres_g0:IsLocalRing.residue D_j.1 ⟨gQ.1,hD_val ▸ Q.2.1 gQ.2⟩≠0:=fun h0=>by
      have hpos:0<S.k7P D_j g.1:=
       (k67 D_j.1 (fun h=>k8r (Subtype.ext h))).mpr ⟨hD_val ▸ Q.2.1 gQ.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
     have hres_mul:IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩ =
       IsLocalRing.residue D_j.1 ⟨uQ.1,hD_val ▸ Q.2.1 uQ.2⟩ *
        IsLocalRing.residue D_j.1 ⟨gQ.1,hD_val ▸ Q.2.1 gQ.2⟩:=by
      rw[←map_mul];congr 1;exact Subtype.ext hg_val
     have hord_add:ge2.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩) =
       ge2.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨uQ.1,hD_val ▸ Q.2.1 uQ.2⟩) +
       ge2.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨gQ.1,hD_val ▸ Q.2.1 gQ.2⟩):=by
      rw[hres_mul];exact ge2.Place.ord_mul C L (toV Q) hres_u0 hres_g0
     have hzk_in:zk C K∈D_j.1:=(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)
     have hres_z_eq:IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩ =
       algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i):=by
      have h1:algebraMap (RatFunc C) L RatFunc.X =
        IsLocalRing.residue D_j.1 ⟨zk C K,hzk_in⟩:=
       lg5 hzbar_nc
      rw[h1];change IsLocalRing.residue D_j.1 (⟨zk C K,hzk_in⟩-algebraMap C D_j.1 (z i))=_
      rw[map_sub];rfl
     have hgQ_pos_Z:(1:ℤ)≤(k4t.k4H Q.1.1 gQ (kZy S' Q.1 D_st):ℤ):=
      by exact_mod_cast hgQ_pos
     have hdiff_ge:=(lvE (C:=C) (L:=L) (toV Q)).1 (z i) (by
      dsimp only[toV] at hord_add ⊢;rw[←hres_z_eq];omega)
     rw[←hres_z_eq] at hdiff_ge
     change (k4t.k4H Q.1.1 uQ (kZy S' Q.1 D_st):ℤ)≤_
     rw[hord_u];dsimp only[toV] at hord_add hdiff_ge ⊢;omega
  let V_i:=pts.attach.biUnion fun P=>(hper_P P).choose
  refine⟨V_i, ?_, ?_⟩
  · intro v hv
    obtain⟨P,_,hvP⟩:=Finset.mem_biUnion.mp hv
    exact((hper_P P).choose_spec.1 v hvP).1
  · have hdisjP:(pts.attach:Set {P // P∈pts}).PairwiseDisjoint (fun P=>(hper_P P).choose):=by
     intro P₁ _ P₂ _ hneP
     change Disjoint ((hper_P P₁).choose) ((hper_P P₂).choose)
     rw[Finset.disjoint_left];intro v hv₁ hv₂
     have h1:=((hper_P P₁).choose_spec.1 v hv₁).2
     have h2:=((hper_P P₂).choose_spec.1 v hv₂).2
     exact hneP (Subtype.ext (h1.symm.trans h2))
    rw[Finset.sum_biUnion hdisjP,laE S D_j (C_i i),one_mul,one_mul,la8 S hne]
    unfold la1;rw[dite_eq_right hne,Nat.cast_sum, ←Finset.sum_attach pts]
    exact Finset.sum_le_sum fun P _=>(hper_P P).choose_spec.2
 let V_all:Finset (ge2.Place C L):=I.attach.biUnion fun i=>(hper_i i.1 i.2).choose
 have hdisjI:(I.attach:Set {i // i∈I}).PairwiseDisjoint (fun i=>(hper_i i.1 i.2).choose):=by
  intro i _ j _ hne
  change Disjoint ((hper_i i.1 i.2).choose) ((hper_i j.1 j.2).choose)
  rw[Finset.disjoint_left];intro v hvi hvj
  have hzi:1≤ge2.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1)):=
   (hper_i i.1 i.2).choose_spec.1 v hvi
  have hzj:1≤ge2.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1)):=
   (hper_i j.1 j.2).choose_spec.1 v hvj
  have hz_ne:z i.1≠z j.1:=fun h=>hne (Subtype.ext (hz_inj i.2 j.2 h))
  have hne_i:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1)≠0:=by
   intro h0
   have h1:algebraMap (RatFunc C) L RatFunc.X=algebraMap C L (z i.1):=sub_eq_zero.mp h0
   exact hzbar_nc ⟨z i.1,(lg5 hzbar_nc).symm.trans h1 |>.symm⟩
  have hne_j:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1)≠0:=by
   intro h0
   have h1:algebraMap (RatFunc C) L RatFunc.X=algebraMap C L (z j.1):=sub_eq_zero.mp h0
   exact hzbar_nc ⟨z j.1,(lg5 hzbar_nc).symm.trans h1 |>.symm⟩
  have hvi_lt:ge2.Place.val C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1))<1:=by
   rw[ge2.Place.ggk C L v hne_i, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
  have hvj_lt:ge2.Place.val C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1))<1:=by
   rw[ge2.Place.ggk C L v hne_j, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
  have hdiff_lt:ge2.Place.val C L v (algebraMap C L (z j.1-z i.1))<1:=by
   have hrew:algebraMap C L (z j.1-z i.1) =
     (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1)) -
     (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1)):=by rw[map_sub];ring
   rw[hrew];exact(Valuation.map_sub _ _ _).trans_lt (max_lt hvi_lt hvj_lt)
  rw[ge2.Place.k4h C L v (sub_ne_zero.mpr hz_ne.symm)] at hdiff_lt
  exact lt_irrefl 1 hdiff_lt
 have hsum_le_diff: ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   ge2.Divisor.deg C L (ge2.gfz C L):=by
  calc ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1)
    = ∑i∈I.attach,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i.1) 1):=(Finset.sum_attach I _).symm
   _≤ ∑i∈I.attach, ∑v∈(hper_i i.1 i.2).choose,ge2.gfz C L v:=
      Finset.sum_le_sum fun i _=>(hper_i i.1 i.2).choose_spec.2
   _= ∑v∈V_all,ge2.gfz C L v:=(Finset.sum_biUnion hdisjI).symm
   _≤ ∑v∈V_all ∪ (ge2.gfz C L).support,ge2.gfz C L v:=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _=>ge2.gfA C L v)
   _=ge2.Divisor.deg C L (ge2.gfz C L):=by
      unfold ge2.Divisor.deg;rw[Finsupp.sum]
      rw[←Finset.sum_subset Finset.subset_union_right (fun v _ hnot=>by
       rw[Finsupp.notMem_support_iff.mp hnot])]
      refine Finset.sum_congr rfl fun v _=>by
       rw[ge2.Place.k1T C L v,Nat.cast_one,mul_one]
 have hdef_nn:0≤lvC S D_j:=lvD S D_j
 unfold lvC at hdef_nn
 have hAD_nn:0≤ inter S (gf0 S) (Finsupp.single D_j 1):=by
  rw[←lgY S];exact lgP S geV.liu D_j
 have hDsub_nn:0≤ inter S (Finsupp.single D_j 1) (lvo S-Finsupp.single D_j 1):=by
  have heff:0≤lvo S-Finsupp.single D_j 1:=fun W=>by
   rw[Finsupp.zero_apply,Finsupp.sub_apply,lvp]
   by_cases hW:W=D_j
   · subst hW;rw[ite_eq_left hDj_supp,Finsupp.single_eq_same];omega
   · rw[Finsupp.single_eq_of_ne hW];split_ifs<;>omega
  have hdisj:Disjoint (Finsupp.single D_j (1:ℤ)).support (lvo S-Finsupp.single D_j 1).support:=
   Finset.disjoint_of_subset_left Finsupp.support_single_subset
    (Finset.disjoint_singleton_left.mpr fun hmem=>by
     have hne:=Finsupp.mem_support_iff.mp hmem
     rw[Finsupp.sub_apply,lvp,ite_eq_left hDj_supp,Finsupp.single_eq_same,sub_self] at hne
     exact hne rfl)
  exact lvc (Finsupp.single_nonneg.mpr (by omega)) heff hdisj
 have hRHS_eq:inter S (Finsupp.single D_j 1) (gfB S+lvo S) =
   inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) +
   2*inter S (gf1 S) (Finsupp.single D_j 1) +
   2*inter S (gf0 S) (Finsupp.single D_j 1) +
   inter S (Finsupp.single D_j 1) (lvo S-Finsupp.single D_j 1):=by
  unfold gfB
  simp only[map_add,map_sub,map_zsmul,LinearMap.add_apply,smul_eq_mul,
   inter_comm S (Finsupp.single D_j 1) (k1G S),
   inter_comm S (Finsupp.single D_j 1) (gf0 S),
   inter_comm S (Finsupp.single D_j 1) (gf1 S)]
  ring
 linarith
end CurveDiffAndAdjunction
end
end lvB
