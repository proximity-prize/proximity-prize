import ProximityPrize.SubmissionLower.LegacyPart047
import ProximityPrize.SubmissionLower.LegacyPart052
import Mathlib.RingTheory.Localization.Away.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace BranchContactCore7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000 EmbeddedSNC7000
open CurveFiberDeg7000 TameJung7000 ProjNoetherP27000 P2CechHodge7000
variable{C K:Type*} [Field C][Field K][Algebra C K]
lemma div_finset_sum_apply{α M ι:Type*} [AddCommMonoid M]
  (s:Finset ι)(f:ι→α →₀ M)(a:α):
  (∑i∈s,f i) a= ∑i∈s,f i a:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>rw[Finset.sum_insert hi,Finset.sum_insert hi,Finsupp.add_apply,ih]
lemma linear_combo_notMem_sq{R:Type*} [CommRing R][IsSmoothLocal2D R]
  {u v:R}(hmax:maximalIdeal R=Ideal.span ({u,v}:Set R))
  {a b:R}(hab:a∉maximalIdeal R∨b∉maximalIdeal R):
  a*u+b*v∉maximalIdeal R^2:=by
 intro hmem
 have hsum:(∑k:Fin 2,(if k.1=0 then a else b)*u^(1-k.1)*v^k.1)∈maximalIdeal R^2:=by
  convert hmem using 1;simp[Fin.sum_univ_two]
 have hcoeff:=coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 (fun k=>if k.1=0 then a else b) hsum
 rcases hab with ha | hb
 · exact ha (by simpa using hcoeff ⟨0,by omega⟩)
 · exact hb (by simpa using hcoeff ⟨1,by omega⟩)
lemma param_left_multAt_one{R:Type*} [CommRing R][IsSmoothLocal2D R]
  {u v:R}(hmax:maximalIdeal R=Ideal.span ({u,v}:Set R)):
  u≠0∧multAt R u=1:=by
 have h1_not_m:(1:R)∉maximalIdeal R:=fun h1=>
  (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
 have hu_not2:u∉maximalIdeal R^2:=by
  have h:=linear_combo_notMem_sq hmax (a:=1) (b:=0) (Or.inl h1_not_m)
  simpa using h
 have hu0:u≠0:=fun h0=>hu_not2 (h0 ▸ zero_mem _)
 have h1:1≤ multAt R u:=(multAt_pos_iff_mem_maximalIdeal hu0).mpr
  (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
 have h2:multAt R u≤1:=by
  by_contra hgt
  exact hu_not2 ((Ideal.pow_le_pow_right (by omega:2≤ multAt R u)) (mem_pow_multAt hu0))
 exact⟨hu0,by omega⟩
lemma ideal_isMaximal_of_isSimpleModule_quot{R:Type*} [CommRing R]{I:Ideal R}
  (h:IsSimpleModule R (R ⧸ I)):I.IsMaximal:=by
 have hne:(⊥ : Submodule R (R ⧸ I))≠ ⊤ := bot_ne_top
 refine Ideal.isMaximal_iff.mpr ⟨fun h1=>hne (eq_top_iff.mpr fun q _=> ?_),fun J x hIJ hxI hxJ=> ?_⟩
 · obtain⟨r,rfl⟩:=Ideal.Quotient.mk_surjective q
   have hr:r∈I:=by rw[←mul_one r];exact I.mul_mem_left r h1
   exact(Submodule.mem_bot R).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
 · let Q:Submodule R (R ⧸ I):=Submodule.map I.mkQ J
   rcases h.eq_bot_or_eq_top Q with hbot | htop
   · exfalso
     have h0:I.mkQ x=0:=(Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hxJ)
     exact hxI ((Submodule.Quotient.mk_eq_zero I).mp h0)
   · have hmem:I.mkQ 1∈Q:=htop ▸ Submodule.mem_top
     obtain⟨j,hjJ,hjeq⟩:=Submodule.mem_map.mp hmem
     have hsub:1-j∈I:=(Submodule.Quotient.mk_eq_zero I).mp (by
      change I.mkQ (1-j)=0;rw[map_sub,hjeq,sub_self])
     have hEq:(1:R)=(1-j)+j:=by ring
     rw[hEq];exact J.add_mem (hIJ hsub) hjJ
lemma inv_mem_of_notMem_maximalIdeal_pt{P:Subalgebra C K} [IsLocalRing P]
  {x:P}(hnot:x∉maximalIdeal P):x.1⁻¹∈P:=by
 have hu:IsUnit x:=by by_contra hnu;exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 obtain⟨u,hu'⟩:=hu
 have h1:x.1*(u⁻¹:Pˣ).1.1=1:=
  congr_arg Subtype.val (show x*(u⁻¹:Pˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
 have hx0:x.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
 have h2:x.1⁻¹=(u⁻¹:Pˣ).1.1:=by apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0,h1]
 exact h2 ▸ (u⁻¹:Pˣ).1.2
abbrev Xk(C K:Type*) [Field C] [Field K] [Algebra (K0Field C) K]:K:=
 algebraMap (K0Field C) K (K0Field.X0 C)
abbrev zk(C K:Type*) [Field C] [Field K] [Algebra (K0Field C) K]:K:=
 algebraMap (K0Field C) K (K0Field.z0 C)
omit [Algebra C K] in
lemma Xk_ne_zero[Algebra (K0Field C) K]:Xk C K≠0:=
 (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
omit [Algebra C K] in
lemma zk_ne_zero[Algebra (K0Field C) K]:zk C K≠0:=
 (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
lemma Xk_notMem_range[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]:
  Xk C K∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:K0Field.X0 C=algebraMap C (K0Field C) c:=by
  apply(algebraMap (K0Field C) K).injective
  rw[←IsScalarTower.algebraMap_apply C (K0Field C) K];exact hc.symm
 have hder:=congr_arg (derX0 C) h1
 rw[nbh3,Derivation.map_algebraMap] at hder
 exact one_ne_zero hder
lemma zk_notMem_range[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]:
  zk C K∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:K0Field.z0 C=algebraMap C (K0Field C) c:=by
  apply(algebraMap (K0Field C) K).injective
  rw[←IsScalarTower.algebraMap_apply C (K0Field C) K];exact hc.symm
 have hder:=congr_arg (derZ0 C) h1
 rw[nbh4,Derivation.map_algebraMap] at hder
 exact one_ne_zero hder
lemma Xk_sub_const_ne_zero[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K](c:C):
  Xk C K-algebraMap C K c≠0:=
 fun h=>Xk_notMem_range ⟨c,(sub_eq_zero.mp h).symm⟩
lemma zk_sub_const_ne_zero[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K](c:C):
  zk C K-algebraMap C K c≠0:=
 fun h=>zk_notMem_range ⟨c,(sub_eq_zero.mp h).symm⟩
variable[IsAlgClosed C]
omit [IsAlgClosed C] in
lemma div_nonneg_apply{S:SmoothProjSurface C K}{D:S.Div}(h:0≤D)
  (W:S.toProjModel.PrimeDiv):0≤D W:=by
 simpa using h W
lemma coprime_localEq_of_ordVal_zero(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {P:S.toProjModel.ClosedPt}(hPE:P.onDiv E)
  {a:P.1}(ha0:a≠0)(ha_ordE:S.ordVal E a.1=0):
  ∀(p:Ideal P.1) [p.IsPrime],p.height=1→ ¬ (a∈p∧localEq S P E∈p):=by
 intro p hp hht ⟨hap,heP⟩
 have hq:=primeDiv_comap_height_one S P E hPE
 have hq_span:=localEq_span_of_onDiv S P E hPE
 have hpr:(Ideal.span ({localEq S P E}:Set P.1)).IsPrime:=hq_span ▸ hq.1
 have hne_bot:Ideal.span ({localEq S P E}:Set P.1)≠ ⊥ := hq_span ▸ hq.2.1
 have hle:Ideal.span ({localEq S P E}:Set P.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr heP
 have hp_lt_max:p< maximalIdeal P.1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2
 have hEq_p:p=Ideal.span ({localEq S P E}:Set P.1):=
  (IsSmoothLocal2D.eq_of_prime_lt_prime hne_bot hp_lt_max hle).symm
 rw[hEq_p] at hap
 obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
 have hq0:q.1≠0:=fun h0=>ha0 (by
  have hq_zero:q=0:=Subtype.ext h0
  rw[hq_zero,mul_zero] at hq_eq;exact hq_eq)
 have hval:a.1=(localEq S P E).1*q.1:=congr_arg Subtype.val hq_eq
 rw[hval,ordVal_mul S E (localEq_val_ne_zero S P E) hq0,ordVal_localEq_self S P E hPE] at ha_ordE
 have hq_nn:0≤S.ordVal E q.1:=(dvrOrd_nonneg_iff E.1 hq0).mpr (hPE q.2)
 omega
section RatLiftGraphs
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
def IsRatLiftGraph(S:SmoothProjSurface C K)(z_i:C)(C_i:S.toProjModel.PrimeDiv):Prop:=
 0<S.ordVal C_i (zk C K-algebraMap C K z_i) ∧
  inter S (poleDivX S) (Finsupp.single C_i 1)=1
def IsUnramifiedShift(S:SmoothProjSurface C K)(z_i:C):Prop:=
 ∀W:S.toProjModel.PrimeDiv,
  0<S.ordVal W (zk C K-algebraMap C K z_i) →
  0< inter S (poleDivX S) (Finsupp.single W 1) →
  differentDiv S W=0
lemma isUnramifiedShift_differentDiv_zero{S:SmoothProjSurface C K}{z_i:C}
  {C_i:S.toProjModel.PrimeDiv}
  (hG:IsRatLiftGraph S z_i C_i)(hunr:IsUnramifiedShift S z_i):
  differentDiv S C_i=0:=
 hunr C_i hG.1 (by rw[hG.2];omega)
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma ratLiftGraph_inter_B_eq_zero{S:SmoothProjSurface C K}
  (hnoZ:NoBasePt S (zk C K)){z_i:C}{C_i:S.toProjModel.PrimeDiv}
  (hG:IsRatLiftGraph S z_i C_i):
  inter S (poleDivZ S) (Finsupp.single C_i 1)=0:=by
 rw[←poleDiv_z0_eq S]
 exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C:=C) (K:=K)) hnoZ
  (Or.inr ⟨z_i,hG.1⟩)
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma disjoint_of_distinct_fiber {S : SmoothProjSurface C K} {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {D₁ D₂ : S.toProjModel.PrimeDiv} {c₁ c₂ : C} (hne_c : c₁ ≠ c₂)
    (h₁ : 0 < S.ordVal D₁ (f - algebraMap C K c₁))
    (h₂ : 0 < S.ordVal D₂ (f - algebraMap C K c₂)) :
    D₁ ≠ D₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂)) ∧
      inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1) = 0 := by
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h => hf_nc ⟨c, (sub_eq_zero.mp h).symm⟩
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hne : D₁ ≠ D₂ := by
    rintro rfl
    obtain ⟨h1_in, h1_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h₁
    obtain ⟨h2_in, h2_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₂)).mp h₂
    have hdiff_m : (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) ∈ maximalIdeal D₁.1 := by
      have heq : (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) =
          ⟨f - algebraMap C K c₁, h1_in⟩ - ⟨f - algebraMap C K c₂, h2_in⟩ :=
        Subtype.ext (by change algebraMap C K (c₂ - c₁) = (f - algebraMap C K c₁) - (f - algebraMap C K c₂)
                        rw [map_sub]; ring)
      rw [heq]; exact (maximalIdeal D₁.1).sub_mem h1_m h2_m
    have hu : IsUnit (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) :=
      isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₂ - c₁)⁻¹, D₁.1.algebraMap_mem _⟩,
        Subtype.ext (by change algebraMap C K (c₂ - c₁) * algebraMap C K (c₂ - c₁)⁻¹ = 1
                        rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne_c.symm), map_one])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
  have hdisj : ∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂) := by
    intro P ⟨hP1, hP2⟩
    have hcontra_fP : f ∈ P.1 → False := fun hfP => by
      have hf1_P : (⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h₁
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP1).toRingHom)
      have hf2_P : (⟨f - algebraMap C K c₂, P.1.sub_mem hfP (P.1.algebraMap_mem c₂)⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₂.1 (hfc c₂)).mp h₂
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP2).toRingHom)
      have hdiff_m : (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) ∈ maximalIdeal P.1 := by
        have heq : (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) =
            ⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ -
            ⟨f - algebraMap C K c₂, P.1.sub_mem hfP (P.1.algebraMap_mem c₂)⟩ :=
          Subtype.ext (by change algebraMap C K (c₂ - c₁) = (f - algebraMap C K c₁) - (f - algebraMap C K c₂)
                          rw [map_sub]; ring)
        rw [heq]; exact (maximalIdeal P.1).sub_mem hf1_P hf2_P
      have hu : IsUnit (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₂ - c₁)⁻¹, P.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K (c₂ - c₁) * algebraMap C K (c₂ - c₁)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne_c.symm), map_one])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
    rcases hno P with hfP | hfinvP
    · exact hcontra_fP hfP
    · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨f⁻¹, hfinvP⟩ : P.1)) hnot
        rw [inv_inv] at h; exact hcontra_fP h
      let w : P.1 := ⟨1 - algebraMap C K c₁ * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP)⟩
      have hw_not_m : w ∉ maximalIdeal P.1 := by
        intro hwm
        have hcf : (⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
          (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₁) hfinv_m
        have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
          have heq : (1 : P.1) = w + ⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c₁ * f⁻¹) + algebraMap C K c₁ * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
      have hsub_inv_P : (f - algebraMap C K c₁)⁻¹ ∈ P.1 := by
        have heq : (f - algebraMap C K c₁)⁻¹ = f⁻¹ * w.1⁻¹ := by
          change (f - algebraMap C K c₁)⁻¹ = f⁻¹ * (1 - algebraMap C K c₁ * f⁻¹)⁻¹
          have h1 : f - algebraMap C K c₁ = f * (1 - algebraMap C K c₁ * f⁻¹) := by
            rw [mul_sub, mul_one, ← mul_assoc, mul_comm f, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
          rw [h1, mul_inv, mul_comm]
        rw [heq]; exact P.1.mul_mem hfinvP hwinv
      have hnn : 0 ≤ S.ordVal D₁ (f - algebraMap C K c₁)⁻¹ :=
        (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero (hfc c₁))).mpr (hP1 hsub_inv_P)
      rw [ordVal_inv S D₁ (hfc c₁)] at hnn; omega
  refine ⟨hne, hdisj, ?_⟩
  rw [inter_single_single S D₁ D₂, one_mul, one_mul, primeInter_of_ne S hne]
  suffices primeInterDistinct S D₁ D₂ = 0 by rw [this]; rfl
  rw [primeInterDistinct_eq_sum_of_subset S hne ∅ (fun P h1 h2 => (hdisj P ⟨h1, h2⟩).elim)]
  simp
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma disjoint_of_fin_and_inf_fiber{S:SmoothProjSurface C K}{f:K}
  (hf_nc:f∉Set.range (algebraMap C K))(hno:NoBasePt S f)
  {D₁ D₂:S.toProjModel.PrimeDiv}{c₁:C}
  (h₁:0<S.ordVal D₁ (f-algebraMap C K c₁))
  (h₂:S.ordVal D₂ f<0):
  D₁≠D₂∧(∀P:S.toProjModel.ClosedPt, ¬ (P.onDiv D₁∧P.onDiv D₂)) ∧
   inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1)=0:=by
 have hf0:f≠0:=fun h=>hf_nc ⟨0,by rw[map_zero,h]⟩
 have hfc:f-algebraMap C K c₁≠0:=fun h=>hf_nc ⟨c₁,(sub_eq_zero.mp h).symm⟩
 have hne:D₁≠D₂:=by
  rintro rfl
  have h1_in:f-algebraMap C K c₁∈D₁.1:=((dvrOrd_pos_iff D₁.1 hfc).mp h₁).1
  have hf_in:f∈D₁.1:=by
   have:f=(f-algebraMap C K c₁)+algebraMap C K c₁:=by ring
   rw[this];exact D₁.1.add_mem h1_in (D₁.1.algebraMap_mem c₁)
  have hnn:0≤S.ordVal D₁ f:=(dvrOrd_nonneg_iff D₁.1 hf0).mpr hf_in
  omega
 have hdisj:∀P:S.toProjModel.ClosedPt, ¬ (P.onDiv D₁∧P.onDiv D₂):=by
  intro P ⟨hP1,hP2⟩
  rcases hno P with hfP | hfinvP
  · have hnn:0≤S.ordVal D₂ f:=(dvrOrd_nonneg_iff D₂.1 hf0).mpr (hP2 hfP)
    omega
  · have hfinv_m:(⟨f⁻¹,hfinvP⟩:P.1)∈maximalIdeal P.1:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
     have hpos:0<S.ordVal D₂ f⁻¹:=by rw[ordVal_inv S D₂ hf0];omega
     obtain⟨_,hmD⟩:=(dvrOrd_pos_iff D₂.1 (inv_ne_zero hf0)).mp hpos
     exact(IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP2).toRingHom)
    let w:P.1:=⟨1-algebraMap C K c₁*f⁻¹,P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP)⟩
    have hw_not_m:w∉maximalIdeal P.1:=by
     intro hwm
     have hcf:(⟨algebraMap C K c₁*f⁻¹,P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩:P.1)∈maximalIdeal P.1:=
      (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₁) hfinv_m
     have h1m:(1:P.1)∈maximalIdeal P.1:=by
      have heq:(1:P.1)=w+⟨algebraMap C K c₁*f⁻¹,P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩:=
       Subtype.ext (by change (1:K)=(1-algebraMap C K c₁*f⁻¹)+algebraMap C K c₁*f⁻¹;ring)
      rw[heq];exact(maximalIdeal P.1).add_mem hwm hcf
     exact(IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    have hwinv:w.1⁻¹∈P.1:=inv_mem_of_notMem_maximalIdeal_pt hw_not_m
    have hsub_inv_P:(f-algebraMap C K c₁)⁻¹∈P.1:=by
     have heq:(f-algebraMap C K c₁)⁻¹=f⁻¹*w.1⁻¹:=by
      change (f-algebraMap C K c₁)⁻¹=f⁻¹*(1-algebraMap C K c₁*f⁻¹)⁻¹
      have h1:f-algebraMap C K c₁=f*(1-algebraMap C K c₁*f⁻¹):=by
       rw[mul_sub,mul_one, ←mul_assoc,mul_comm f,mul_assoc,mul_inv_cancel₀ hf0,mul_one]
      rw[h1,mul_inv,mul_comm]
     rw[heq];exact P.1.mul_mem hfinvP hwinv
    have hnn:0≤S.ordVal D₁ (f-algebraMap C K c₁)⁻¹:=
     (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero hfc)).mpr (hP1 hsub_inv_P)
    rw[ordVal_inv S D₁ hfc] at hnn;omega
 refine⟨hne,hdisj, ?_⟩
 rw[inter_single_single S D₁ D₂,one_mul,one_mul,primeInter_of_ne S hne]
 suffices primeInterDistinct S D₁ D₂=0 by rw[this];rfl
 rw[primeInterDistinct_eq_sum_of_subset S hne ∅ (fun P h1 h2=>(hdisj P ⟨h1,h2⟩).elim)]
 simp
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma ratLiftGraph_disjoint{S:SmoothProjSurface C K}
  (hnoZ:NoBasePt S (zk C K)){z₁ z₂:C}(hne:z₁≠z₂)
  {C₁ C₂:S.toProjModel.PrimeDiv}
  (h₁:IsRatLiftGraph S z₁ C₁)(h₂:IsRatLiftGraph S z₂ C₂):
  C₁≠C₂∧(∀P:S.toProjModel.ClosedPt, ¬ (P.onDiv C₁∧P.onDiv C₂)) ∧
   inter S (Finsupp.single C₁ 1) (Finsupp.single C₂ 1)=0:=
 disjoint_of_distinct_fiber (zk_notMem_range (C:=C) (K:=K)) hnoZ hne h₁.1 h₂.1
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma vertical_iff_inter_poleDiv_eq_zero(S:SmoothProjSurface C K){f:K}
  (hf_nc:f∉Set.range (algebraMap C K))(hno:NoBasePt S f)
  (D:S.toProjModel.PrimeDiv):
  (S.ordVal D f<0∨ ∃c₀:C,0<S.ordVal D (f-algebraMap C K c₀))↔
   inter S (poleDiv S f) (Finsupp.single D 1)=0:=by
 have hf0:f≠0:=fun h=>hf_nc ⟨0,by rw[map_zero,h]⟩
 have hfc:∀c:C,f-algebraMap C K c≠0:=fun c h=>hf_nc ⟨c,(sub_eq_zero.mp h).symm⟩
 constructor
 · exact inter_poleDiv_single_vertical_eq_zero S hf_nc hno
 · intro hinter0
   by_contra hnot
   push Not at hnot
   obtain⟨hge0,hle0⟩:=hnot
   have hfD0:S.ordVal D f=0:=by
    have hle:=hle0 0;rw[map_zero,sub_zero] at hle;omega
   have hhoriz:∀c:C,S.ordVal D (f-algebraMap C K c)=0:=fun c=>by
    have hf_in:f∈D.1:=(dvrOrd_nonneg_iff D.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfD0;omega)
    have hge:0≤S.ordVal D (f-algebraMap C K c):=
     (dvrOrd_nonneg_iff D.1 (hfc c)).mpr (D.1.sub_mem hf_in (D.1.algebraMap_mem c))
    have hle:=hle0 c;omega
   obtain⟨hfbar_nc,hfin,hEq⟩:=inter_poleDiv_single_horiz_eq_finrank S hf_nc hno hfD0 hhoriz
   have:FiniteDimensional (RatFunc C) (LxOf hfbar_nc):=hfin
   have hpos:0<Module.finrank (RatFunc C) (LxOf hfbar_nc):=Module.finrank_pos
   omega
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
theorem ratLiftGraph_local_x_param{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K)){z_i:C}{C_i:S.toProjModel.PrimeDiv}
  (hG:IsRatLiftGraph S z_i C_i)(P:S.toProjModel.ClosedPt)(hPC:P.onDiv C_i):
  ∃(x:P.1),
   ((∃x₀:C,x.1=Xk C K-algebraMap C K x₀)∨x.1=(Xk C K)⁻¹) ∧
   maximalIdeal P.1=Ideal.span ({localEq S P C_i,x}:Set P.1):=by
 have hX0_ne:Xk C K≠0:=Xk_ne_zero
 have hX_nc:Xk C K∉Set.range (algebraMap C K):=Xk_notMem_range
 have hC_horiz:S.ordVal C_i (Xk C K)=0∧ ∀c:C,S.ordVal C_i (Xk C K-algebraMap C K c)=0:=by
  have hnv:¬ (S.ordVal C_i (Xk C K)<0∨ ∃c₀:C,0<S.ordVal C_i (Xk C K-algebraMap C K c₀)):=by
   rw[vertical_iff_inter_poleDiv_eq_zero S hX_nc hnoX C_i,poleDiv_X0_eq S,hG.2];omega
  push Not at hnv
  have h0:S.ordVal C_i (Xk C K)=0:=by have:=hnv.2 0;rw[map_zero,sub_zero] at this;omega
  refine⟨h0,fun c=> ?_⟩
  have hin:Xk C K∈C_i.1:=(dvrOrd_nonneg_iff C_i.1 hX0_ne).mp (by unfold SmoothProjSurface.ordVal at h0;omega)
  have hge:0≤S.ordVal C_i (Xk C K-algebraMap C K c):=
   (dvrOrd_nonneg_iff C_i.1 (Xk_sub_const_ne_zero c)).mpr (C_i.1.sub_mem hin (C_i.1.algebraMap_mem c))
  have:=hnv.2 c;omega
 have hfinish:∀(x:P.1),x∈maximalIdeal P.1→x≠0→ S.ordVal C_i x.1=0 →
   inter S (zeroDiv S x.1) (Finsupp.single C_i 1)=1 →
   maximalIdeal P.1=Ideal.span ({localEq S P C_i,x}:Set P.1):=by
  intro x hxm hx0 hx_ord hinter1
  have hx1:x.1≠0:=fun h=>hx0 (Subtype.ext h)
  let T:Finset S.toProjModel.PrimeDiv:=(zeroDiv S x.1).support
  have hT:∀D:S.toProjModel.PrimeDiv,P.onDiv D→ S.ordVal D x.1≠0→D∈T:=fun D hPD hne=>by
   have hnn:0≤S.ordVal D x.1:=(dvrOrd_nonneg_iff D.1 hx1).mpr (hPD x.2)
   exact Finsupp.mem_support_iff.mpr (by rw[zeroDiv_apply];omega)
  have hlen_sum:=localInterLength_eq_sum_ordVal S P C_i hPC hx0 hx_ord T hT
  have hsum_le: ∑D∈T,S.ordVal D x.1*(localInter S P D C_i:ℤ) ≤
    inter S (zeroDiv S x.1) (Finsupp.single C_i 1):=by
   rw[inter_single_one_right,Finsupp.sum]
   refine Finset.sum_le_sum fun D hD=> ?_
   have hD_pos:0<S.ordVal D x.1:=by
    have:=Finsupp.mem_support_iff.mp hD;rw[zeroDiv_apply] at this;omega
   have hDC:D≠C_i:=fun hEq=>by subst hEq;omega
   have hzd:zeroDiv S x.1 D=S.ordVal D x.1:=by rw[zeroDiv_apply];omega
   rw[hzd,primeInter_of_ne S hDC]
   refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hD_pos)
   by_cases hPD:P.onDiv D
   · exact_mod_cast (by
      unfold primeInterDistinct;rw[dite_eq_right hDC]
      exact Finset.single_le_sum (f:=fun Q=>localInter S Q D C_i) (fun _ _=>Nat.zero_le _)
       ((finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD,hPC⟩):localInter S P D C_i≤primeInterDistinct S D C_i)
   · rw[localInter_eq_zero_of_not_onDiv_left S P hPD C_i];exact Nat.cast_nonneg _
  have hlen_le1:LocalSurface2D7000.localInterLength P.1 x (localEq S P C_i)≤1:=by omega
  have hcop:∀(p:Ideal P.1) [p.IsPrime],p.height=1→ ¬ (x∈p∧localEq S P C_i∈p):=
   coprime_localEq_of_ordVal_zero S C_i hPC hx0 hx_ord
  have hI_le:Ideal.span ({x,localEq S P C_i}:Set P.1)≤ maximalIdeal P.1:=by
   rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
   exact⟨hxm,IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C_i hPC ▸ (primeDiv_comap_height_one S P C_i hPC).1).ne_top
    (Ideal.subset_span rfl)⟩
  have hI_ne_top:Ideal.span ({x,localEq S P C_i}:Set P.1)≠ ⊤ := fun htop=>
   (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
  have hlen_ne:Module.length P.1 (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1))≠ ⊤ :=
   LocalSurface2D7000.length_quotient_span_pair_ne_top hx0 hcop
  have hlen_pos:0<LocalSurface2D7000.localInterLength P.1 x (localEq S P C_i):=by
   unfold LocalSurface2D7000.localInterLength
   have hnt:Nontrivial (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1)):=
    Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
   have hne0:Module.length P.1 (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1))≠0:=
    ne_of_gt (Module.length_pos_iff.mpr hnt)
   have:(Module.length P.1 (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1))).toNat≠0:=
    fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
   omega
  have hlen1:Module.length P.1 (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1))=1:=by
   unfold LocalSurface2D7000.localInterLength at hlen_le1 hlen_pos
   have htoNat:(Module.length P.1 (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1))).toNat=1:=by omega
   rw[←ENat.natCast_toNat hlen_ne,htoNat];rfl
  have hsimple:IsSimpleModule P.1 (P.1 ⧸ Ideal.span ({x,localEq S P C_i}:Set P.1)):=
   Module.length_eq_one_iff.mp hlen1
  have hI_max:(Ideal.span ({x,localEq S P C_i}:Set P.1)).IsMaximal:=
   ideal_isMaximal_of_isSimpleModule_quot hsimple
  rw[Set.pair_comm]
  exact(IsLocalRing.eq_maximalIdeal hI_max).symm
 have hfin_X:Xk C K∈P.1→ ∃(x:P.1),
   ((∃x₀:C,x.1=Xk C K-algebraMap C K x₀)∨x.1=(Xk C K)⁻¹) ∧
   maximalIdeal P.1=Ideal.span ({localEq S P C_i,x}:Set P.1):=fun hXP=>by
  let x₀:C:=P.ev ⟨Xk C K,hXP⟩
  let x:P.1:=⟨Xk C K-algebraMap C K x₀,P.1.sub_mem hXP (P.1.algebraMap_mem x₀)⟩
  have hxm:x∈maximalIdeal P.1:=by
   rw[←ProjModel.ClosedPt.ev_eq_zero_iff P]
   change P.ev (⟨Xk C K,hXP⟩-algebraMap C P.1 x₀)=0
   rw[map_sub,P.ev.commutes];exact sub_self _
  have hx0:x≠0:=fun h=>Xk_sub_const_ne_zero x₀ (congr_arg Subtype.val h)
  have hlin:zeroDiv S x.1=poleDivX S+S.principalDiv x.1:=by
   have h1:=principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
   have h2:poleDiv S x.1=poleDivX S:=by
    change poleDiv S (Xk C K-algebraMap C K x₀)=poleDivX S
    rw[poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀),poleDiv_X0_eq S]
   change zeroDiv S (Xk C K-algebraMap C K x₀)=poleDivX S+S.principalDiv (Xk C K-algebraMap C K x₀)
   rw[←h2,h1];abel
  have hinter1:inter S (zeroDiv S x.1) (Finsupp.single C_i 1)=1:=by
   rw[hlin,map_add,LinearMap.add_apply,hG.2,inter_principalDiv_left S x.1,add_zero]
  exact⟨x,Or.inl ⟨x₀,rfl⟩,hfinish x hxm hx0 (hC_horiz.2 x₀) hinter1⟩
 rcases hnoX P with hXP | hXinvP
 · exact hfin_X hXP
 · by_cases hXinv_m:(⟨(Xk C K)⁻¹,hXinvP⟩:P.1)∈maximalIdeal P.1
   · let x:P.1:=⟨(Xk C K)⁻¹,hXinvP⟩
     have hx0:x≠0:=fun h=>inv_ne_zero hX0_ne (congr_arg Subtype.val h)
     have hx_ord:S.ordVal C_i x.1=0:=by
      change S.ordVal C_i (Xk C K)⁻¹=0;rw[ordVal_inv S C_i hX0_ne,hC_horiz.1,neg_zero]
     have hzd_eq:zeroDiv S x.1=poleDivX S:=by
      ext D;rw[zeroDiv_apply,poleDivX_apply,ordVal_inv S D hX0_ne]
     have hinter1:inter S (zeroDiv S x.1) (Finsupp.single C_i 1)=1:=by rw[hzd_eq];exact hG.2
     exact⟨x,Or.inr rfl,hfinish x hXinv_m hx0 hx_ord hinter1⟩
   · have hXP:Xk C K∈P.1:=by
      have h:=inv_mem_of_notMem_maximalIdeal_pt (x:=(⟨(Xk C K)⁻¹,hXinvP⟩:P.1)) hXinv_m
      rwa[inv_inv] at h
     exact hfin_X hXP
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma ratLiftGraph_isSmoothCurve{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K)){z_i:C}{C_i:S.toProjModel.PrimeDiv}
  (hG:IsRatLiftGraph S z_i C_i):
  IsSmoothCurve S C_i:=fun P hPC=>by
 obtain⟨x,_,hmax⟩:=ratLiftGraph_local_x_param hnoX hG P hPC
 exact(param_left_multAt_one hmax).2
theorem ratLiftGraph_adjunction{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  {z_i:C}{C_i:S.toProjModel.PrimeDiv}(hG:IsRatLiftGraph S z_i C_i):
  inter S (canonicalDiv S+Finsupp.single C_i 1) (Finsupp.single C_i 1)= -2 ∧
   inter S (differentDiv S) (Finsupp.single C_i 1) =
    - inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1):=by
 have hsm:IsSmoothCurve S C_i:=ratLiftGraph_isSmoothCurve hnoX hG
 have hX0_ne:Xk C K≠0:=Xk_ne_zero
 have hX_nc:Xk C K∉Set.range (algebraMap C K):=Xk_notMem_range
 have hC_horiz:S.ordVal C_i (Xk C K)=0∧ ∀c:C,S.ordVal C_i (Xk C K-algebraMap C K c)=0:=by
  have hnv:¬ (S.ordVal C_i (Xk C K)<0∨ ∃c₀:C,0<S.ordVal C_i (Xk C K-algebraMap C K c₀)):=by
   rw[vertical_iff_inter_poleDiv_eq_zero S hX_nc hnoX C_i,poleDiv_X0_eq S,hG.2];omega
  push Not at hnv
  have h0:S.ordVal C_i (Xk C K)=0:=by have:=hnv.2 0;rw[map_zero,sub_zero] at this;omega
  refine⟨h0,fun c=> ?_⟩
  have hin:Xk C K∈C_i.1:=(dvrOrd_nonneg_iff C_i.1 hX0_ne).mp (by unfold SmoothProjSurface.ordVal at h0;omega)
  have hge:0≤S.ordVal C_i (Xk C K-algebraMap C K c):=
   (dvrOrd_nonneg_iff C_i.1 (Xk_sub_const_ne_zero c)).mpr (C_i.1.sub_mem hin (C_i.1.algebraMap_mem c))
  have:=hnv.2 c;omega
 obtain⟨hxbar_nc,hfin_x,hdeg_x⟩:=inter_poleDiv_single_horiz_eq_finrank S hX_nc hnoX hC_horiz.1 hC_horiz.2
 rw[poleDiv_X0_eq S,hG.2] at hdeg_x
 have hfinrank1:Module.finrank (RatFunc C) (LxOf hxbar_nc)=1:=by omega
 let L:=IsLocalRing.ResidueField C_i.1
 let e_rat:RatFunc C ≃ₐ[C] L:=by
  have hbij:Function.Bijective (ratFuncHomOfTrans hxbar_nc):=by
   refine⟨(ratFuncHomOfTrans hxbar_nc).injective, ?_⟩
   intro y
   let f:RatFunc C →ₗ[RatFunc C] LxOf hxbar_nc:=Algebra.linearMap (RatFunc C) (LxOf hxbar_nc)
   have htop:LinearMap.range f= ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw[LinearMap.finrank_range_of_inj (algebraMap (RatFunc C) (LxOf hxbar_nc)).injective,
     Module.finrank_self,hfinrank1])
   obtain⟨r,hr⟩:=(htop ▸ Submodule.mem_top:(show LxOf hxbar_nc from y)∈LinearMap.range f)
   exact⟨r,hr⟩
  exact AlgEquiv.ofBijective (ratFuncHomOfTrans hxbar_nc) hbij
 let:Algebra (RatFunc C) L:=e_rat.toAlgHom.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>(e_rat.commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c =
   algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
    (algebraMap C (CurveRR7000.InftyRing C) c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
   ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_x
 have:Algebra.IsSeparable (RatFunc C) L:=by
  refine⟨fun y=> ?_⟩
  obtain⟨r,rfl⟩:=e_rat.surjective y
  show(minpoly (RatFunc C) (algebraMap (RatFunc C) L r)).Separable
  rw[minpoly.eq_X_sub_C];exact Polynomial.separable_X_sub_C
 have hfin1_L:Module.finrank (RatFunc C) L=1:=hfinrank1
 have htame1:ringChar C=0∨Module.finrank (RatFunc C) L<ringChar C:=by
  rw[hfin1_L]
  rcases CharP.char_is_prime_or_zero C (ringChar C) with hp | h0
  · exact Or.inr hp.one_lt
  · exact Or.inl h0
 have hram1:∀v:CurveRR7000.Place C L,CurveRR7000.Place.ramificationIdx C L v=1:=fun v=>by
  have hpos:0<CurveRR7000.Place.ramificationIdx C L v:=CurveRR7000.Place.ramificationIdx_pos C L v
  have hle:CurveRR7000.Place.ramificationIdx C L v≤1:=by
   cases v with
   | inl w=>
    have hunder_ne:w.asIdeal.under C[X]≠ ⊥ := by
     intro hbot
     have:Algebra.IsIntegral C[X] (CurveRR7000.O_fin C L):=IsIntegralClosure.isIntegral_algebra C[X] L
     exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
    let p:HeightOneSpectrum C[X]:=⟨w.asIdeal.under C[X],inferInstance,hunder_ne⟩
    have:w.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
    let:Fintype (p.asIdeal.primesOver (CurveRR7000.O_fin C L)):=Fintype.ofFinite _
    have hsum:=Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (CurveRR7000.O_fin C L)
    rw[CurveRR7000.finrank_O_fin C L,hfin1_L] at hsum
    have h1:w.asIdeal.ramificationIdx C[X]*w.asIdeal.inertiaDeg C[X]≤1:=by
     rw[←hsum]
     exact Finset.single_le_sum (f:=fun Q:p.asIdeal.primesOver (CurveRR7000.O_fin C L)=>
       Q.1.ramificationIdx C[X]*Q.1.inertiaDeg C[X]) (fun _ _=>Nat.zero_le _)
      (Finset.mem_univ ⟨w.asIdeal,w.isPrime,inferInstance⟩)
    have hfp:0<w.asIdeal.inertiaDeg C[X]:=Ideal.inertiaDeg_pos w.asIdeal C[X]
    exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.le_mul_of_pos_right 1 hfp)) hfp
   | inr w=>
    have:=CurveRR7000.inftyPlace_liesOver C L w
    let:Fintype ((CurveRR7000.inftyMaxIdeal C).asIdeal.primesOver (CurveRR7000.O_inf C L)):=Fintype.ofFinite _
    have hsum:=Ideal.sum_ramification_inertia_eq_finrank (CurveRR7000.inftyMaxIdeal C).asIdeal (CurveRR7000.O_inf C L)
    rw[CurveRR7000.finrank_O_inf C L,hfin1_L] at hsum
    have h1:w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) *
      w.asIdeal.inertiaDeg (CurveRR7000.InftyRing C)≤1:=by
     rw[←hsum]
     exact Finset.single_le_sum (f:=fun Q:(CurveRR7000.inftyMaxIdeal C).asIdeal.primesOver (CurveRR7000.O_inf C L)=>
       Q.1.ramificationIdx (CurveRR7000.InftyRing C)*Q.1.inertiaDeg (CurveRR7000.InftyRing C))
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨w.asIdeal,w.isPrime,inferInstance⟩)
    have hfp:0<w.asIdeal.inertiaDeg (CurveRR7000.InftyRing C):=
     Ideal.inertiaDeg_pos w.asIdeal (CurveRR7000.InftyRing C)
    exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.le_mul_of_pos_right 1 hfp)) hfp
  omega
 have hg0:CurveRR7000.genus C L=0:=by
  have hrh:=CurveRR7000.tame_riemannHurwitz_isAlgClosed C L htame1
  rw[hfin1_L] at hrh
  have hsum0:(CurveRR7000.diffDiv C L).support.sum
    (fun P=>((CurveRR7000.Place.ramificationIdx C L P:ℤ)-1))=0:=
   Finset.sum_eq_zero fun P _=>by rw[hram1 P];norm_num
  rw[hsum0] at hrh
  omega
 have hadj:=smooth_adjunction_eq_two_genus_sub_two S C_i hsm
 rw[hg0] at hadj
 have hKC:inter S (canonicalDiv S+Finsupp.single C_i 1) (Finsupp.single C_i 1)= -2:=by
  simpa using hadj
 have hBC:inter S (poleDivZ S) (Finsupp.single C_i 1)=0:=ratLiftGraph_inter_B_eq_zero hnoZ hG
 have hRC:inter S (differentDiv S) (Finsupp.single C_i 1) =
   - inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1):=by
  unfold differentDiv
  simp only[map_add,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hG.2,hBC]
  simp only[map_add,LinearMap.add_apply] at hKC
  linarith
 exact⟨hKC,hRC⟩
theorem ratLiftGraph_ell_pos_of_G_pos{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (hAA:inter S (poleDivX S) (poleDivX S)=0)
  (hBB:inter S (poleDivZ S) (poleDivZ S)=0)
  (hAB:inter S (poleDivX S) (poleDivZ S)=(Module.finrank (K0Field C) K:ℤ))
  (hnef:∀D:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single D 1))
  (hGpos:0< inter S (differentDiv S) (poleDivZ S))
  {z_i:C}{C_i:S.toProjModel.PrimeDiv}(hG:IsRatLiftGraph S z_i C_i):
  1≤ inter S (differentDiv S) (Finsupp.single C_i 1):=by
 have hnn:0≤ inter S (differentDiv S) (Finsupp.single C_i 1):=hnef C_i
 by_contra hlt
 have hRC0:inter S (differentDiv S) (Finsupp.single C_i 1)=0:=by omega
 have hC2:inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1)=0:=by
  have h:=(ratLiftGraph_adjunction hnoX hnoZ hG).2;omega
 have hBC:inter S (poleDivZ S) (Finsupp.single C_i 1)=0:=ratLiftGraph_inter_B_eq_zero hnoZ hG
 let d:ℤ:=(Module.finrank (K0Field C) K:ℤ)
 have hd_pos:0<d:=Int.natCast_pos.mpr Module.finrank_pos
 have hAB_pos:0< inter S (poleDivX S) (poleDivZ S):=by rw[hAB];exact hd_pos
 have hBA:inter S (poleDivZ S) (poleDivX S)=d:=by rw[inter_comm,hAB]
 let v:S.Div:=d•Finsupp.single C_i 1-poleDivZ S
 let Rperp:S.Div:=d•differentDiv S-(inter S (differentDiv S) (poleDivZ S))•poleDivX S -
   (inter S (differentDiv S) (poleDivX S))•poleDivZ S
 have hvA:inter S v (poleDivX S)=0:=by
  dsimp only[v]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm S (Finsupp.single C_i 1) (poleDivX S),hG.2,hBA];ring
 have hvB:inter S v (poleDivZ S)=0:=by
  dsimp only[v]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm S (Finsupp.single C_i 1) (poleDivZ S),hBC,hBB];ring
 have hv2:inter S v v=0:=by
  dsimp only[v]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm S (Finsupp.single C_i 1) (poleDivZ S),hC2,hBC,hBB];ring
 have hRA:inter S Rperp (poleDivX S)=0:=by
  dsimp only[Rperp]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hAA,hBA];ring
 have hRB:inter S Rperp (poleDivZ S)=0:=by
  dsimp only[Rperp]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hAB,hBB];ring
 have hvR:inter S v Rperp= - d*inter S (differentDiv S) (poleDivZ S):=by
  dsimp only[v,Rperp]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm S (Finsupp.single C_i 1) (differentDiv S),hRC0,
   inter_comm S (Finsupp.single C_i 1) (poleDivX S),hG.2,
   inter_comm S (Finsupp.single C_i 1) (poleDivZ S),hBC,
   inter_comm S (poleDivZ S) (differentDiv S),hBA,hBB]
  ring
 have hvR_neg:inter S v Rperp<0:=by nlinarith
 let t:ℤ:= - (|inter S Rperp Rperp| + 1)
 let W:S.Div:=t•v+Rperp
 have hWA:inter S W (poleDivX S)=0:=by
  dsimp only[W];simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,hvA,hRA];ring
 have hWB:inter S W (poleDivZ S)=0:=by
  dsimp only[W];simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,hvB,hRB];ring
 have hW2_le:inter S W W≤0:=
  inter_self_nonpos_of_perp_AB S (poleDivX S) (poleDivZ S) W hAA hBB hAB_pos hWA hWB
 have hW2_eq:inter S W W=2*t*inter S v Rperp+inter S Rperp Rperp:=by
  dsimp only[W]
  simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   hv2,inter_comm S Rperp v];ring
 have hpos_W2:0< inter S W W:=by
  rw[hW2_eq]
  have h1: -|inter S Rperp Rperp| ≤ inter S Rperp Rperp:=neg_abs_le _
  dsimp only[t];nlinarith [abs_nonneg (inter S Rperp Rperp)]
 linarith
theorem ratLiftGraph_unramified_local_eq{S:SmoothProjSurface C K}
  (hnoZ:NoBasePt S (zk C K))
  {z_i:C}{C_i:S.toProjModel.PrimeDiv}
  (hG:IsRatLiftGraph S z_i C_i)(hRC0:differentDiv S C_i=0)
  (P:S.toProjModel.ClosedPt)(hPC:P.onDiv C_i)
  {x:P.1}(hx_form:(∃x₀:C,x.1=Xk C K-algebraMap C K x₀)∨x.1=(Xk C K)⁻¹)
  (hmax:maximalIdeal P.1=Ideal.span ({localEq S P C_i,x}:Set P.1)):
  let u:=localEq S P C_i
  S.ordVal C_i (zk C K-algebraMap C K z_i)=1 ∧
  derZ C K u.1≠0 ∧
  (derZ C K u.1)⁻¹∈P.1 ∧
  (∀W:S.toProjModel.PrimeDiv,P.onDiv W→ S.ordVal W (derZ C K u.1)⁻¹=differentDiv S W) ∧
  ∃g:P.1,
   zk C K-algebraMap C K z_i=u.1*g.1 ∧
   derZ C K g.1/derZ C K u.1∈P.1 ∧
   (derZ C K u.1)⁻¹=g.1+u.1*(derZ C K g.1/derZ C K u.1) ∧
   (LocalSurface2D7000.localInterLength P.1 g u:ℤ) ≤
    inter S (differentDiv S) (Finsupp.single C_i 1):=by
 dsimp only
 set u:P.1:=localEq S P C_i
 have hu0:u.1≠0:=fun h=>localEq_ne_zero S P C_i (Subtype.ext h)
 have hjac_spec:=jac_params_ne_zero_and_div_mem S P hmax
 have hjac_ne0:jac (C:=C) u.1 x.1≠0:=hjac_spec.1
 have hderZ_x:derZ C K x.1=0:=by
  rcases hx_form with ⟨x₀,hxEq⟩ | hxEq
  · rw[hxEq,map_sub,derZ_X0,Derivation.map_algebraMap,sub_self]
  · rw[hxEq,Derivation.leibniz_inv,derZ_X0,smul_zero]
 have hderX_x:(∃x₀:C,x.1=Xk C K-algebraMap C K x₀∧derX C K x.1=1) ∨
   (x.1=(Xk C K)⁻¹∧derX C K x.1= - x.1^2):=by
  rcases hx_form with ⟨x₀,hxEq⟩ | hxEq
  · left;refine⟨x₀,hxEq, ?_⟩
    rw[hxEq,map_sub,derX_X0,Derivation.map_algebraMap,sub_zero]
  · right;refine⟨hxEq, ?_⟩
    rw[hxEq,Derivation.leibniz_inv,derX_X0,smul_eq_mul,mul_one]
 have hjac_eq:jac (C:=C) u.1 x.1= - derZ C K u.1*derX C K x.1:=by
  unfold jac;rw[hderZ_x];ring
 have hderZ_u_ne0:derZ C K u.1≠0:=fun h0=>by rw[h0,neg_zero,zero_mul] at hjac_eq;exact hjac_ne0 hjac_eq
 have hderX_x_ne0:derX C K x.1≠0:=fun h0=>by rw[h0,mul_zero] at hjac_eq;exact hjac_ne0 hjac_eq
 have hDu_mem:∀h:P.1,derZ C K h.1/derZ C K u.1∈P.1:=fun h=>by
  have heq:derZ C K h.1/derZ C K u.1=jac (C:=C) h.1 x.1/jac (C:=C) u.1 x.1:=by
   have hjh:jac (C:=C) h.1 x.1= - derZ C K h.1*derX C K x.1:=by unfold jac;rw[hderZ_x];ring
   rw[hjh,hjac_eq];field_simp [hderZ_u_ne0,hderX_x_ne0]
  rw[heq];exact hjac_spec.2 h x
 have hzk_P:zk C K∈P.1:=by
  rcases hnoZ P with hzP | hzinvP
  · exact hzP
  · by_cases hzm:(⟨(zk C K)⁻¹,hzinvP⟩:P.1)∈maximalIdeal P.1
    · exfalso
      let w:P.1:=⟨1-algebraMap C K z_i*(zk C K)⁻¹,
       P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP)⟩
      have hw_not_m:w∉maximalIdeal P.1:=fun hwm=>by
       have hcf:(⟨algebraMap C K z_i*(zk C K)⁻¹,P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP⟩:P.1)∈maximalIdeal P.1:=
        (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 z_i) hzm
       have h1m:(1:P.1)∈maximalIdeal P.1:=by
        have heq:(1:P.1)=w+⟨algebraMap C K z_i*(zk C K)⁻¹,P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP⟩:=
         Subtype.ext (by change (1:K)=(1-algebraMap C K z_i*(zk C K)⁻¹)+algebraMap C K z_i*(zk C K)⁻¹;ring)
        rw[heq];exact(maximalIdeal P.1).add_mem hwm hcf
       exact(IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv:w.1⁻¹∈P.1:=inv_mem_of_notMem_maximalIdeal_pt hw_not_m
      have hsub_inv:(zk C K-algebraMap C K z_i)⁻¹∈P.1:=by
       have heq:(zk C K-algebraMap C K z_i)⁻¹=(zk C K)⁻¹*w.1⁻¹:=by
        change (zk C K-algebraMap C K z_i)⁻¹=(zk C K)⁻¹*(1-algebraMap C K z_i*(zk C K)⁻¹)⁻¹
        have h1:zk C K-algebraMap C K z_i=zk C K*(1-algebraMap C K z_i*(zk C K)⁻¹):=by
         rw[mul_sub,mul_one, ←mul_assoc,mul_comm (zk C K),mul_assoc,mul_inv_cancel₀ zk_ne_zero,mul_one]
        rw[h1,mul_inv,mul_comm]
       rw[heq];exact P.1.mul_mem hzinvP hwinv
      have hnn:0≤S.ordVal C_i (zk C K-algebraMap C K z_i)⁻¹:=
       (dvrOrd_nonneg_iff C_i.1 (inv_ne_zero (zk_sub_const_ne_zero z_i))).mpr (hPC hsub_inv)
      rw[ordVal_inv S C_i (zk_sub_const_ne_zero z_i)] at hnn;have:=hG.1;omega
    · have h:=inv_mem_of_notMem_maximalIdeal_pt (x:=(⟨(zk C K)⁻¹,hzinvP⟩:P.1)) hzm
      rwa[inv_inv] at h
 let zsub:P.1:=⟨zk C K-algebraMap C K z_i,P.1.sub_mem hzk_P (P.1.algebraMap_mem z_i)⟩
 have hderZ_zsub:derZ C K zsub.1=1:=by
  change derZ C K (zk C K-algebraMap C K z_i)=1
  rw[map_sub,derZ_z0,Derivation.map_algebraMap,sub_zero]
 have hinv_mem:(derZ C K u.1)⁻¹∈P.1:=by
  have h:=hDu_mem zsub
  rw[hderZ_zsub,one_div] at h;exact h
 have hord_R:∀W:S.toProjModel.PrimeDiv,P.onDiv W→ S.ordVal W (derZ C K u.1)⁻¹=differentDiv S W:=by
  intro W hPW
  rw[differentDiv_apply,canonicalDiv_eq_neg_ordVal_jac S hPW hmax,hjac_eq,
   ordVal_mul S W (neg_ne_zero.mpr hderZ_u_ne0) hderX_x_ne0,ordVal_neg,
   ordVal_inv S W hderZ_u_ne0]
  have hB0:poleDivZ S W=0:=by
   rw[poleDivZ_apply]
   have hnn:0≤S.ordVal W (algebraMap (K0Field C) K (K0Field.z0 C)):=
    (dvrOrd_nonneg_iff W.1 zk_ne_zero).mpr (hPW hzk_P)
   omega
  rcases hderX_x with ⟨x₀,hxEq,hd1⟩ | ⟨hxEq,hdx2⟩
  · have hXP:Xk C K∈P.1:=by
     have:Xk C K=x.1+algebraMap C K x₀:=by rw[hxEq];ring
     rw[this];exact P.1.add_mem x.2 (P.1.algebraMap_mem x₀)
    have hA0:poleDivX S W=0:=by
     rw[poleDivX_apply]
     have hnn:0≤S.ordVal W (algebraMap (K0Field C) K (K0Field.X0 C)):=
      (dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr (hPW hXP)
     omega
    rw[hd1,ordVal_one,hA0,hB0];ring
  · have hx_ne0:x.1≠0:=by rw[hxEq];exact inv_ne_zero Xk_ne_zero
    have hA_eq:poleDivX S W=S.ordVal W x.1:=by
     rw[poleDivX_apply,hxEq,ordVal_inv S W Xk_ne_zero]
     have hnn:0≤S.ordVal W (Xk C K)⁻¹:=(dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hPW (hxEq ▸ x.2))
     rw[ordVal_inv S W Xk_ne_zero] at hnn
     change max 0 (-S.ordVal W (Xk C K))= -S.ordVal W (Xk C K)
     omega
    rw[hdx2,ordVal_neg,ordVal_pow S W hx_ne0 2,hA_eq,hB0];ring
 have hzsub_div:zsub∈Ideal.span ({u}:Set P.1):=by
  rw[←localEq_span_of_onDiv S P C_i hPC]
  exact((dvrOrd_pos_iff C_i.1 (zk_sub_const_ne_zero z_i)).mp hG.1).2
 obtain⟨g,hg_eq⟩:=Ideal.mem_span_singleton.mp hzsub_div
 have hg_val:zk C K-algebraMap C K z_i=u.1*g.1:=congr_arg Subtype.val hg_eq
 have hDu_eq:(derZ C K u.1)⁻¹=g.1+u.1*(derZ C K g.1/derZ C K u.1):=by
  have h1:=congr_arg (derZ C K) hg_val
  rw[show derZ C K (zk C K-algebraMap C K z_i)=1 from hderZ_zsub,
   Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h1
  field_simp [hderZ_u_ne0]
  linear_combination h1
 have hg_ord0:S.ordVal C_i g.1=0:=by
  have hR_C:S.ordVal C_i (derZ C K u.1)⁻¹=0:=by rw[hord_R C_i hPC,hRC0]
  have hg0:g.1≠0:=fun h0=>zk_sub_const_ne_zero z_i (by rw[hg_val,h0,mul_zero])
  have hnn:0≤S.ordVal C_i g.1:=(dvrOrd_nonneg_iff C_i.1 hg0).mpr (hPC g.2)
  by_contra hne0
  have hpos:0<S.ordVal C_i g.1:=by omega
  have hg_m:(⟨g.1,hPC g.2⟩:C_i.1)∈maximalIdeal C_i.1:=((dvrOrd_pos_iff C_i.1 hg0).mp hpos).2
  have hu_m:(⟨u.1,hPC u.2⟩:C_i.1)∈maximalIdeal C_i.1:=
   ((dvrOrd_pos_iff C_i.1 hu0).mp (by change 0<S.ordVal C_i (localEq S P C_i).1;rw[ordVal_localEq_self S P C_i hPC];omega)).2
  have hinv_m:(⟨(derZ C K u.1)⁻¹,hPC hinv_mem⟩:C_i.1)∈maximalIdeal C_i.1:=by
   have heq:(⟨(derZ C K u.1)⁻¹,hPC hinv_mem⟩:C_i.1) =
     ⟨g.1,hPC g.2⟩+⟨u.1,hPC u.2⟩*⟨derZ C K g.1/derZ C K u.1,hPC (hDu_mem g)⟩:=
    Subtype.ext hDu_eq
   rw[heq]
   exact(maximalIdeal C_i.1).add_mem hg_m ((maximalIdeal C_i.1).mul_mem_right _ hu_m)
  have hpos_inv:0<S.ordVal C_i (derZ C K u.1)⁻¹:=
   (dvrOrd_pos_iff C_i.1 (inv_ne_zero hderZ_u_ne0)).mpr ⟨hPC hinv_mem,hinv_m⟩
  omega
 have hord_zsub:S.ordVal C_i (zk C K-algebraMap C K z_i)=1:=by
  have hg0:g.1≠0:=fun h0=>zk_sub_const_ne_zero z_i (by rw[hg_val,h0,mul_zero])
  rw[hg_val,ordVal_mul S C_i hu0 hg0,ordVal_localEq_self S P C_i hPC,hg_ord0,add_zero]
 have hlen_le:(LocalSurface2D7000.localInterLength P.1 g u:ℤ) ≤
   inter S (differentDiv S) (Finsupp.single C_i 1):=by
  let rP:P.1:=⟨(derZ C K u.1)⁻¹,hinv_mem⟩
  have hrP_span:Ideal.span ({g,u}:Set P.1)=Ideal.span ({rP,u}:Set P.1):=by
   let q:P.1:=⟨derZ C K g.1/derZ C K u.1,hDu_mem g⟩
   have hrP_eq:rP=g+u*q:=Subtype.ext hDu_eq
   apply le_antisymm
   · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
     refine⟨?_,Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
     have hg':g=rP-q*u:=by rw[hrP_eq];ring
     rw[SetLike.mem_coe,hg']
     exact(Ideal.span ({rP,u}:Set P.1)).sub_mem (Ideal.subset_span (Set.mem_insert _ _))
      ((Ideal.span ({rP,u}:Set P.1)).mul_mem_left q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
   · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
     refine⟨?_,Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
     rw[SetLike.mem_coe,hrP_eq]
     exact(Ideal.span ({g,u}:Set P.1)).add_mem (Ideal.subset_span (Set.mem_insert _ _))
      ((Ideal.span ({g,u}:Set P.1)).mul_mem_right q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hlen_eq:LocalSurface2D7000.localInterLength P.1 g u =
    LocalSurface2D7000.localInterLength P.1 rP u:=by
   unfold LocalSurface2D7000.localInterLength;rw[hrP_span]
  rw[hlen_eq]
  have hrP_ne0:rP≠0:=fun h=>inv_ne_zero hderZ_u_ne0 (congr_arg Subtype.val h)
  have hrP_ord0:S.ordVal C_i rP.1=0:=by rw[hord_R C_i hPC,hRC0]
  let T:Finset S.toProjModel.PrimeDiv:=(differentDiv S).support
  have hT:∀W:S.toProjModel.PrimeDiv,P.onDiv W→ S.ordVal W rP.1≠0→ W∈T:=fun W hPW hne=>
   Finsupp.mem_support_iff.mpr (by rwa[←hord_R W hPW])
  rw[localInterLength_eq_sum_ordVal S P C_i hPC hrP_ne0 hrP_ord0 T hT,inter_single_one_right,Finsupp.sum]
  refine Finset.sum_le_sum fun W hW=> ?_
  have hW_ne:W≠C_i:=fun hEq=>(Finsupp.mem_support_iff.mp hW) (hEq ▸ hRC0)
  have hRW_nn:0≤differentDiv S W:=differentDiv_nonneg S W
  by_cases hPW:P.onDiv W
  · rw[hord_R W hPW,primeInter_of_ne S hW_ne]
    refine mul_le_mul_of_nonneg_left ?_ hRW_nn
    exact_mod_cast (by
     unfold primeInterDistinct;rw[dite_eq_right hW_ne]
     exact Finset.single_le_sum (f:=fun Q=>localInter S Q W C_i) (fun _ _=>Nat.zero_le _)
      ((finite_common_closedPt S hW_ne).mem_toFinset.mpr ⟨hPW,hPC⟩):
      localInter S P W C_i≤primeInterDistinct S W C_i)
  · rw[localInter_eq_zero_of_not_onDiv_left S P hPW C_i,Nat.cast_zero,mul_zero]
    exact mul_nonneg hRW_nn (primeInter_nonneg_of_ne S hW_ne)
 exact⟨hord_zsub,hderZ_u_ne0,hinv_mem,hord_R,g,hg_val,hDu_mem g,hDu_eq,hlen_le⟩
end RatLiftGraphs
section VerticalContact
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
def horizDifferent(S:SmoothProjSurface C K):S.Div:=
 (differentDiv S).filter fun D=>0< inter S (poleDivZ S) (Finsupp.single D 1)
def vertDifferent(S:SmoothProjSurface C K):S.Div:=
 (differentDiv S).filter fun D=> ¬ (0< inter S (poleDivZ S) (Finsupp.single D 1))
def redHorizDifferent(S:SmoothProjSurface C K):S.Div:=
 ∑D_j∈(horizDifferent S).support,Finsupp.single D_j 1
lemma horizDifferent_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  horizDifferent S D=if 0< inter S (poleDivZ S) (Finsupp.single D 1) then differentDiv S D else 0:=
 Finsupp.filter_apply _ _ _
lemma vertDifferent_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  vertDifferent S D=if ¬ (0< inter S (poleDivZ S) (Finsupp.single D 1)) then differentDiv S D else 0:=
 Finsupp.filter_apply _ _ _
lemma redHorizDifferent_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  redHorizDifferent S D=if D∈(horizDifferent S).support then 1 else 0:=by
 unfold redHorizDifferent
 rw[div_finset_sum_apply]
 by_cases hD:D∈(horizDifferent S).support
 · rw[ite_eq_left hD,Finset.sum_eq_single D]
   · simp
   · intro D' _ hne;exact Finsupp.single_eq_of_ne hne.symm
   · intro hnot;exact absurd hD hnot
 · rw[ite_eq_right hD,Finset.sum_eq_zero]
   intro D' hD'
   have hne:D≠D':=fun hEq=>hD (hEq.symm ▸ hD')
   exact Finsupp.single_eq_of_ne hne
lemma differentDiv_eq_horiz_add_vert(S:SmoothProjSurface C K):
  differentDiv S=horizDifferent S+vertDifferent S:=by
 ext D;rw[Finsupp.add_apply,horizDifferent_apply,vertDifferent_apply]
 split_ifs<;>simp
lemma horizDifferent_nonneg(S:SmoothProjSurface C K):0≤horizDifferent S:=fun D=>by
 rw[Finsupp.zero_apply,horizDifferent_apply]
 by_cases h:0< inter S (poleDivZ S) (Finsupp.single D 1)
 · rw[ite_eq_left h];exact div_nonneg_apply (differentDiv_nonneg S) D
 · rw[ite_eq_right h]
lemma vertDifferent_nonneg(S:SmoothProjSurface C K):0≤vertDifferent S:=fun D=>by
 rw[Finsupp.zero_apply,vertDifferent_apply]
 by_cases h:¬ (0< inter S (poleDivZ S) (Finsupp.single D 1))
 · rw[ite_eq_left h];exact div_nonneg_apply (differentDiv_nonneg S) D
 · rw[ite_eq_right h]
lemma redHorizDifferent_nonneg(S:SmoothProjSurface C K):0≤redHorizDifferent S:=fun D=>by
 rw[Finsupp.zero_apply,redHorizDifferent_apply];split_ifs<;>omega
lemma redHorizDifferent_le_horizDifferent(S:SmoothProjSurface C K):
  redHorizDifferent S≤horizDifferent S:=fun D=>by
 rw[redHorizDifferent_apply]
 split_ifs with hD
 · have hne:horizDifferent S D≠0:=Finsupp.mem_support_iff.mp hD
   have hnn:0≤horizDifferent S D:=horizDifferent_nonneg S D
   omega
 · exact horizDifferent_nonneg S D
lemma redHorizDifferent_support(S:SmoothProjSurface C K):
  (redHorizDifferent S).support=(horizDifferent S).support:=by
 ext D;rw[Finsupp.mem_support_iff,redHorizDifferent_apply];split_ifs with hD<;>simp[hD]
theorem ramified_shifts_card_le_Hv{S:SmoothProjSurface C K}
  (_hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  {ι:Type*}(I:Finset ι)(z:ι→ C)(hz_inj:Set.InjOn z I):
  ((I.filter fun i=> ¬ IsUnramifiedShift S (z i)).card:ℤ) ≤
   inter S (vertDifferent S) (poleDivX S):=by
 let I_ram:=I.filter fun i=> ¬ IsUnramifiedShift S (z i)
 have hex_W:∀i∈I_ram, ∃W:S.toProjModel.PrimeDiv,
   0<S.ordVal W (zk C K-algebraMap C K (z i)) ∧
   0< inter S (poleDivX S) (Finsupp.single W 1) ∧
   differentDiv S W≠0:=fun i hi=>by
  have hnr:=(Finset.mem_filter.mp hi).2
  unfold IsUnramifiedShift at hnr;push Not at hnr;exact hnr
 let W_of:{i // i∈I_ram}→ S.toProjModel.PrimeDiv:=fun i=>(hex_W i.1 i.2).choose
 have hW_spec:∀i:{i // i∈I_ram},
   0<S.ordVal (W_of i) (zk C K-algebraMap C K (z i.1)) ∧
   0< inter S (poleDivX S) (Finsupp.single (W_of i) 1) ∧
   differentDiv S (W_of i)≠0:=fun i=>(hex_W i.1 i.2).choose_spec
 have hW_inj:Function.Injective W_of:=fun i j hEq=>by
  apply Subtype.ext
  by_contra hne
  have hz_ne:z i.1≠z j.1:=fun h=>hne (hz_inj (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1 h)
  have hdisj:=disjoint_of_distinct_fiber (zk_notMem_range (C:=C) (K:=K)) hnoZ hz_ne
   (hW_spec i).1 (hW_spec j).1
  exact hdisj.1 hEq
 have hW_vert:∀i:{i // i∈I_ram},W_of i∈(vertDifferent S).support:=fun i=>by
  rw[Finsupp.mem_support_iff,vertDifferent_apply]
  have hB0:inter S (poleDivZ S) (Finsupp.single (W_of i) 1)=0:=by
   rw[←poleDiv_z0_eq S]
   exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C:=C) (K:=K)) hnoZ
    (Or.inr ⟨z i.1,(hW_spec i).1⟩)
  rw[ite_eq_left (by omega)];exact(hW_spec i).2.2
 have hexp:inter S (vertDifferent S) (poleDivX S) =
   ∑W∈(vertDifferent S).support,vertDifferent S W*inter S (poleDivX S) (Finsupp.single W 1):=by
  rw[inter_comm]
  conv_lhs=>arg 2;rw[←Finsupp.sum_single (vertDifferent S)]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun W _=> ?_
  rw[show Finsupp.single W (vertDifferent S W)=vertDifferent S W•Finsupp.single W 1 from by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,smul_eq_mul]
 rw[hexp]
 have hsub:I_ram.attach.image W_of⊆(vertDifferent S).support:=by
  intro W hW;obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hW;exact hW_vert i
 have hterm_nn:∀W∈(vertDifferent S).support,
   0≤vertDifferent S W*inter S (poleDivX S) (Finsupp.single W 1):=fun W _=>by
  refine mul_nonneg (div_nonneg_apply (vertDifferent_nonneg S) W) ?_
  rw[←poleDiv_X0_eq S]
  exact inter_poleDiv_single_nonneg S (Xk_notMem_range (C:=C) (K:=K)) W
 calc (I_ram.card:ℤ)=(I_ram.attach.card:ℤ):=by rw[Finset.card_attach]
  _=((I_ram.attach.image W_of).card:ℤ):=by rw[Finset.card_image_of_injective _ hW_inj]
  _= ∑_W∈I_ram.attach.image W_of,(1:ℤ):=by simp
  _≤ ∑W∈I_ram.attach.image W_of,vertDifferent S W*inter S (poleDivX S) (Finsupp.single W 1):=by
     refine Finset.sum_le_sum fun W hW=> ?_
     obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hW
     have h1:1≤vertDifferent S (W_of i):=by
      have hne:=Finsupp.mem_support_iff.mp (hW_vert i)
      have hnn:=div_nonneg_apply (vertDifferent_nonneg S) (W_of i);omega
     have h2:1≤ inter S (poleDivX S) (Finsupp.single (W_of i) 1):=by have:=(hW_spec i).2.1;omega
     exact one_le_mul_of_one_le_of_one_le h1 h2
  _≤ ∑W∈(vertDifferent S).support,vertDifferent S W*inter S (poleDivX S) (Finsupp.single W 1):=
     Finset.sum_le_sum_of_subset_of_nonneg hsub fun W hW _=>hterm_nn W hW
omit [Algebra.IsSeparable (K0Field C) K] in
theorem inter_self_neg_of_perp_AB_of_effective_ne_zero{S:SmoothProjSurface C K}
  {A B Z:S.Div}(hAA:inter S A A=0)(hBB:inter S B B=0)(hAB:0< inter S A B)
  (hZ_eff:0≤Z)(hZ_ne:Z≠0)(hZA:inter S Z A=0)(hZB:inter S Z B=0):
  inter S Z Z<0:=by
 have hle:inter S Z Z≤0:=inter_self_nonpos_of_perp_AB S A B Z hAA hBB hAB hZA hZB
 by_contra hnot
 have hZ2:inter S Z Z=0:=by omega
 obtain⟨π,_⟩:=exists_p2Projection S ∅
 let H₀:S.Div:=π.hyperplaneDiv 0
 have hZH_ne:inter S Z H₀≠0:=fun h0=>
  hZ_ne (effective_eq_zero_of_inter_hyperplane_zero π (fun D=>hZ_eff D) h0)
 let d:ℤ:=inter S A B
 have hBA:inter S B A=d:=inter_comm S B A
 let W:S.Div:=d•H₀-(inter S H₀ B)•A-(inter S H₀ A)•B
 have hWA:inter S W A=0:=by
  dsimp only[W,d];simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hAA,hBA];ring
 have hWB:inter S W B=0:=by
  dsimp only[W,d];simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hBB]
  change d*inter S H₀ B-inter S H₀ B*d-inter S H₀ A*0=0;ring
 have hZW:inter S Z W=d*inter S Z H₀:=by
  dsimp only[W];simp only[map_sub,map_zsmul,smul_eq_mul,hZA,hZB];ring
 have hZW_ne:inter S Z W≠0:=by rw[hZW];exact mul_ne_zero (ne_of_gt hAB) hZH_ne
 let t:ℤ:=(inter S Z W)*(|inter S W W| + 1)
 let U:S.Div:=t•Z+W
 have hUA:inter S U A=0:=by
  dsimp only[U];simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,hZA,hWA];ring
 have hUB:inter S U B=0:=by
  dsimp only[U];simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,hZB,hWB];ring
 have hU2_le:inter S U U≤0:=inter_self_nonpos_of_perp_AB S A B U hAA hBB hAB hUA hUB
 have hU2_eq:inter S U U=2*(inter S Z W)^2*(|inter S W W| + 1)+inter S W W:=by
  dsimp only[U,t]
  simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   hZ2,inter_comm S W Z];ring
 have hZW2_pos:1≤(inter S Z W)^2:=by
  have:0<(inter S Z W)^2:=sq_pos_of_ne_zero hZW_ne;omega
 have hU2_pos:0< inter S U U:=by
  rw[hU2_eq]
  have h1: -|inter S W W| ≤ inter S W W:=neg_abs_le _
  nlinarith [abs_nonneg (inter S W W)]
 linarith
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma inter_nonneg_of_effective_disjoint{S:SmoothProjSurface C K}{E₁ E₂:S.Div}
  (h1:0≤E₁)(h2:0≤E₂)(hdisj:Disjoint E₁.support E₂.support):
  0≤ inter S E₁ E₂:=by
 have hexp:inter S E₁ E₂= ∑D₁∈E₁.support, ∑D₂∈E₂.support,E₁ D₁*E₂ D₂*primeInter S D₁ D₂:=by
  have hstep1:inter S E₁ E₂= ∑D₁∈E₁.support,inter S (Finsupp.single D₁ (E₁ D₁)) E₂:=by
   rw[inter_comm]
   conv_lhs=>arg 2;rw[←Finsupp.sum_single E₁]
   rw[Finsupp.sum,map_sum]
   refine Finset.sum_congr rfl fun D₁ _=>inter_comm S E₂ _
  rw[hstep1]
  refine Finset.sum_congr rfl fun D₁ _=> ?_
  conv_lhs=>arg 2;rw[←Finsupp.sum_single E₂]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun D₂ _=> ?_
  rw[inter_single_single S D₁ D₂]
 rw[hexp]
 refine Finset.sum_nonneg fun D₁ hD₁=>Finset.sum_nonneg fun D₂ hD₂=> ?_
 have hne:D₁≠D₂:=fun hEq=>Finset.disjoint_left.mp hdisj hD₁ (hEq ▸ hD₂)
 exact mul_nonneg (mul_nonneg (div_nonneg_apply h1 D₁) (div_nonneg_apply h2 D₂)) (primeInter_nonneg_of_ne S hne)
private lemma vert_block_inter_le_D_inter {S : SmoothProjSurface C K}
    (_hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (_hunr : IsUnramifiedShift S z_i)
    {F : S.Div} (hF_eff : 0 ≤ F)
    (hF_lin : ∀ D : S.toProjModel.PrimeDiv, inter S F (Finsupp.single D 1) = inter S (poleDivX S) (Finsupp.single D 1))
    (hF_vert : ∀ V ∈ F.support, inter S (poleDivX S) (Finsupp.single V 1) = 0)
    (S₀ : Finset S.toProjModel.PrimeDiv)
    (hS₀_sub : S₀ ⊆ F.support)
    (hS₀_z : ∀ V ∈ S₀, 0 < S.ordVal V (zk C K - algebraMap C K z_i))
    (hS₀_E_disj : ∀ V ∈ (vertDifferent S).support, V ∉ S₀ → ∀ W ∈ S₀,
      inter S (Finsupp.single V 1) (Finsupp.single W 1) = 0) :
    let E₀ : S.Div := (vertDifferent S).filter (· ∈ S₀)
    inter S E₀ (Finsupp.single C_i 1) ≤ inter S (redHorizDifferent S) E₀ := by
  dsimp only
  let E₀ : S.Div := (vertDifferent S).filter (· ∈ S₀)
  have hE₀_eff : 0 ≤ E₀ := fun V => by
    rw [Finsupp.zero_apply, Finsupp.filter_apply]; split_ifs
    · exact vertDifferent_nonneg S V
    · exact le_rfl
  have hE₀_sub : E₀.support ⊆ S₀ := fun V hV => by
    have hne := Finsupp.mem_support_iff.mp hV
    rw [Finsupp.filter_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
  have hS₀_B0 : ∀ V ∈ S₀, inter S (poleDivZ S) (Finsupp.single V 1) = 0 := fun V hV => by
    rw [← poleDiv_z0_eq S]
    exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
      (Or.inr ⟨z_i, hS₀_z V hV⟩)
  have hS₀_A0 : ∀ V ∈ S₀, inter S (poleDivX S) (Finsupp.single V 1) = 0 := fun V hV =>
    hF_vert V (hS₀_sub hV)
  have hC_not_F : C_i ∉ F.support := fun hmem => by
    have := hF_vert C_i hmem; rw [hG.2] at this; omega
  have hC_not_S₀ : C_i ∉ S₀ := fun hmem => hC_not_F (hS₀_sub hmem)
  have hD_disj_S₀ : Disjoint (redHorizDifferent S).support S₀ := by
    rw [Finset.disjoint_left]
    intro D hD hS
    rw [redHorizDifferent_support, Finsupp.mem_support_iff, horizDifferent_apply] at hD
    have hB0 := hS₀_B0 D hS
    rw [ite_eq_right (by omega)] at hD; exact hD rfl
  have hD_E₀_nn : 0 ≤ inter S (redHorizDifferent S) E₀ :=
    inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S) hE₀_eff
      (Finset.disjoint_of_subset_right hE₀_sub hD_disj_S₀)
  have hFC_eq : inter S F (Finsupp.single C_i 1) = 1 := by rw [hF_lin C_i, hG.2]
  have hsum_F : ∑ V ∈ F.support, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) = 1 := by
    calc ∑ V ∈ F.support, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1)
        = ∑ V ∈ F.support, F V * primeInter S V C_i := by
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [inter_single_single S V C_i, one_mul, one_mul]
      _ = inter S F (Finsupp.single C_i 1) := by rw [inter_single_one_right, Finsupp.sum]
      _ = 1 := hFC_eq
  have hF_term_nn : ∀ V ∈ F.support, 0 ≤ F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := fun V hV => by
    have hne : V ≠ C_i := fun hEq => hC_not_F (hEq ▸ hV)
    rw [inter_single_single S V C_i, one_mul, one_mul]
    exact mul_nonneg (div_nonneg_apply hF_eff V) (primeInter_nonneg_of_ne S hne)
  have hsum_S₀_le : ∑ V ∈ S₀, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub fun V hV _ => hF_term_nn V hV) (le_of_eq hsum_F)
  by_cases hexV : ∃ V₀ ∈ S₀, 0 < inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1)
  · obtain ⟨V₀, hV₀_S₀, hV₀_pos⟩ := hexV
    have hFV₀_ge1 : 1 ≤ F V₀ := by
      have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV₀_S₀)
      have hnn := div_nonneg_apply hF_eff V₀; omega
    have hterm_V₀_ge1 : 1 ≤ F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) :=
      one_le_mul_of_one_le_of_one_le hFV₀_ge1 hV₀_pos
    have hterm_V₀_le1 : F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) ≤ 1 :=
      le_trans (Finset.single_le_sum (fun V hV => hF_term_nn V (hS₀_sub hV)) hV₀_S₀) hsum_S₀_le
    have hFV₀_eq1 : F V₀ = 1 := by nlinarith
    have hV₀C_eq1 : inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) = 1 := by nlinarith
    have hother_zero : ∀ V ∈ S₀, V ≠ V₀ → inter S (Finsupp.single V 1) (Finsupp.single C_i 1) = 0 := by
      intro V hV hneV
      have hFV_pos : 1 ≤ F V := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV)
        have hnn := div_nonneg_apply hF_eff V; omega
      have hV_nn : 0 ≤ inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := by
        rw [inter_single_single S V C_i, one_mul, one_mul]
        exact primeInter_nonneg_of_ne S (fun hEq => hC_not_S₀ (hEq ▸ hV))
      have hpair_le : F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) +
          F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) ≤ 1 := by
        have hsub2 : ({V₀, V} : Finset S.toProjModel.PrimeDiv) ⊆ S₀ := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hV₀_S₀
          · exact (Finset.mem_singleton.mp hx') ▸ hV
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x hx _ => hF_term_nn x (hS₀_sub hx))
        rw [Finset.sum_pair hneV.symm] at hsum2
        exact le_trans hsum2 hsum_S₀_le
      nlinarith
    have hE₀C_eq : inter S E₀ (Finsupp.single C_i 1) = vertDifferent S V₀ := by
      have hexp : inter S E₀ (Finsupp.single C_i 1) =
          ∑ V ∈ S₀, E₀ V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := by
        rw [inter_single_one_right, Finsupp.sum, ← Finset.sum_subset hE₀_sub (fun V _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
        refine Finset.sum_congr rfl fun V _ => by rw [inter_single_single S V C_i, one_mul, one_mul]
      rw [hexp, Finset.sum_eq_single V₀]
      · rw [hV₀C_eq1, mul_one, Finsupp.filter_apply, ite_eq_left hV₀_S₀]
      · intro V hV hneV; rw [hother_zero V hV hneV, mul_zero]
      · intro hnot; exact absurd hV₀_S₀ hnot
    rw [hE₀C_eq]
    by_cases hEV₀_zero : vertDifferent S V₀ = 0
    · rw [hEV₀_zero]; exact hD_E₀_nn
    · have hEV₀_pos : 1 ≤ vertDifferent S V₀ := by have := div_nonneg_apply (vertDifferent_nonneg S) V₀; omega
      let r : S.toProjModel.PrimeDiv → ℚ := fun V => (vertDifferent S V : ℚ) / (F V : ℚ)
      obtain ⟨V_max, hVm_S₀, hVm_max⟩ := Finset.exists_max_image S₀ r ⟨V₀, hV₀_S₀⟩
      let p : ℤ := vertDifferent S V_max
      let q : ℤ := F V_max
      have hq_pos : 1 ≤ q := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hVm_S₀)
        have hnn := div_nonneg_apply hF_eff V_max; omega
      have hle_all : ∀ V ∈ S₀, q * vertDifferent S V ≤ p * F V := fun V hV => by
        have hFV_pos : (0 : ℚ) < (F V : ℚ) := by
          have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV)
          have hnn := div_nonneg_apply hF_eff V
          exact_mod_cast (show (0 : ℤ) < F V by omega)
        have hq_pos_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
        have hratio := hVm_max V hV
        dsimp only [r] at hratio
        rw [div_le_div_iff₀ hFV_pos hq_pos_q] at hratio
        have hqZ : (q : ℚ) * (vertDifferent S V : ℚ) ≤ (p : ℚ) * (F V : ℚ) := by
          dsimp only [p, q]; linarith
        exact_mod_cast hqZ
      have hp_pos : 1 ≤ p := by
        have h0 := hle_all V₀ hV₀_S₀; rw [hFV₀_eq1, mul_one] at h0; nlinarith
      let T : Finset S.toProjModel.PrimeDiv := S₀.filter fun V => q * vertDifferent S V = p * F V
      have hVm_T : V_max ∈ T := Finset.mem_filter.mpr ⟨hVm_S₀, by dsimp only [p, q]; ring⟩
      have hex_W : ∃ W ∈ T, 1 ≤ inter S (redHorizDifferent S) (Finsupp.single W 1) := by
        by_contra hnone; push Not at hnone
        have hDW0 : ∀ W ∈ T, inter S (redHorizDifferent S) (Finsupp.single W 1) = 0 := fun W hW => by
          have hle := hnone W hW
          have hnn : 0 ≤ inter S (redHorizDifferent S) (Finsupp.single W 1) :=
            inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
              (Finsupp.single_nonneg.mpr (by omega))
              (Finset.disjoint_of_subset_right Finsupp.support_single_subset
                (Finset.disjoint_singleton_right.mpr
                  (Finset.disjoint_right.mp hD_disj_S₀ (Finset.mem_filter.mp hW).1)))
          omega
        have hRhW0 : ∀ W ∈ T, inter S (horizDifferent S) (Finsupp.single W 1) = 0 := fun W hW => by
          have hD0 := hDW0 W hW
          rw [inter_single_one_right, Finsupp.sum] at hD0 ⊢
          have hterm_nn : ∀ D' ∈ (horizDifferent S).support, 0 ≤ primeInter S D' W := fun D' hD' =>
            primeInter_nonneg_of_ne S (fun hEq => by
              subst hEq
              exact Finset.disjoint_left.mp hD_disj_S₀ (redHorizDifferent_support S ▸ hD')
                (Finset.mem_filter.mp hW).1)
          rw [redHorizDifferent_support] at hD0
          refine Finset.sum_eq_zero fun D' hD' => ?_
          have h1 : redHorizDifferent S D' * primeInter S D' W = 0 := by
            have hle_sum : redHorizDifferent S D' * primeInter S D' W ≤
                ∑ x ∈ (horizDifferent S).support, redHorizDifferent S x * primeInter S x W :=
              Finset.single_le_sum (fun x hx => mul_nonneg (div_nonneg_apply (redHorizDifferent_nonneg S) x) (hterm_nn x hx)) hD'
            have hge0 := mul_nonneg (div_nonneg_apply (redHorizDifferent_nonneg S) D') (hterm_nn D' hD')
            omega
          rw [redHorizDifferent_apply, ite_eq_left hD', one_mul] at h1
          rw [h1, mul_zero]
        let Z : S.Div := ∑ W ∈ T, F W • Finsupp.single W 1
        let K₀ : S.Div := ∑ V ∈ S₀, F V • Finsupp.single V 1
        let K' : S.Div := ∑ V ∈ S₀.filter (fun V => V ∉ T), F V • Finsupp.single V 1
        let H₀ : S.Div := F - K₀
        have hZ_apply : ∀ V, Z V = if V ∈ T then F V else 0 := fun V => by
          dsimp only [Z]; rw [div_finset_sum_apply]
          by_cases hV : V ∈ T
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd hV hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (h.symm ▸ hW)
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK₀_apply : ∀ V, K₀ V = if V ∈ S₀ then F V else 0 := fun V => by
          dsimp only [K₀]; rw [div_finset_sum_apply]
          by_cases hV : V ∈ S₀
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd hV hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (h.symm ▸ hW)
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK'_apply : ∀ V, K' V = if V ∈ S₀ ∧ V ∉ T then F V else 0 := fun V => by
          dsimp only [K']; rw [div_finset_sum_apply]
          by_cases hV : V ∈ S₀ ∧ V ∉ T
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd (Finset.mem_filter.mpr hV) hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (Finset.mem_filter.mp (h.symm ▸ hW))
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK₀_eq : K₀ = Z + K' := by
          ext V; rw [Finsupp.add_apply, hK₀_apply, hZ_apply, hK'_apply]
          by_cases hVS : V ∈ S₀ <;> by_cases hVT : V ∈ T
          · simp [hVS, hVT]
          · simp [hVS, hVT]
          · exfalso; exact hVS (Finset.mem_filter.mp hVT).1
          · simp [hVS, hVT]
        have hZ_eff : 0 ≤ Z := fun V => by rw [Finsupp.zero_apply, hZ_apply]; split_ifs; exact div_nonneg_apply hF_eff V; exact le_rfl
        have hZ_ne : Z ≠ 0 := fun h0 => by
          have h1 : Z V_max = 0 := by rw [h0]; rfl
          rw [hZ_apply, ite_eq_left hVm_T] at h1; omega
        have hZA : inter S Z (poleDivX S) = 0 := by
          rw [inter_comm]; dsimp only [Z]; rw [map_sum]
          refine Finset.sum_eq_zero fun W hW => ?_
          rw [map_zsmul, hS₀_A0 W (Finset.mem_filter.mp hW).1, smul_zero]
        have hZB : inter S Z (poleDivZ S) = 0 := by
          rw [inter_comm]; dsimp only [Z]; rw [map_sum]
          refine Finset.sum_eq_zero fun W hW => ?_
          rw [map_zsmul, hS₀_B0 W (Finset.mem_filter.mp hW).1, smul_zero]
        have hZ2_neg : inter S Z Z < 0 :=
          inter_self_neg_of_perp_AB_of_effective_ne_zero hAA hBB hAB hZ_eff hZ_ne hZA hZB
        let Δ : S.Div := p • K₀ - q • E₀
        have hΔ_apply : ∀ V, Δ V = if V ∈ S₀ then p * F V - q * vertDifferent S V else 0 := fun V => by
          dsimp only [Δ, E₀]
          rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, hK₀_apply, Finsupp.filter_apply]
          split_ifs <;> simp
        have hΔ_eff : 0 ≤ Δ := fun V => by
          rw [Finsupp.zero_apply, hΔ_apply]; split_ifs with hV
          · have := hle_all V hV; omega
          · exact le_rfl
        have hΔ_disj_Z : Disjoint Δ.support Z.support := by
          rw [Finset.disjoint_left]; intro V hVΔ hVZ
          have hVT : V ∈ T := by
            have hne := Finsupp.mem_support_iff.mp hVZ
            rw [hZ_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
          have hne := Finsupp.mem_support_iff.mp hVΔ
          rw [hΔ_apply, ite_eq_left (Finset.mem_filter.mp hVT).1] at hne
          have heq := (Finset.mem_filter.mp hVT).2; omega
        have hΔZ_nn : 0 ≤ inter S Δ Z := inter_nonneg_of_effective_disjoint hΔ_eff hZ_eff hΔ_disj_Z
        have hH₀_eff : 0 ≤ H₀ := fun V => by
          dsimp only [H₀]; rw [Finsupp.zero_apply, Finsupp.sub_apply, hK₀_apply]
          split_ifs; exact le_of_eq (sub_self _).symm; rw [sub_zero]; exact div_nonneg_apply hF_eff V
        have hH₀_disj_Z : Disjoint H₀.support Z.support := by
          rw [Finset.disjoint_left]; intro V hVH hVZ
          have hVT : V ∈ T := by
            have hne := Finsupp.mem_support_iff.mp hVZ
            rw [hZ_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
          have hne := Finsupp.mem_support_iff.mp hVH
          dsimp only [H₀] at hne
          rw [Finsupp.sub_apply, hK₀_apply, ite_eq_left (Finset.mem_filter.mp hVT).1, sub_self] at hne
          exact hne rfl
        have hK₀Z_le : inter S K₀ Z ≤ 0 := by
          have hFZ : inter S F Z = 0 := by
            dsimp only [Z]; rw [map_sum]
            refine Finset.sum_eq_zero fun W hW => ?_
            rw [map_zsmul, hF_lin W, hS₀_A0 W (Finset.mem_filter.mp hW).1, smul_zero]
          have hH₀Z_nn : 0 ≤ inter S H₀ Z := inter_nonneg_of_effective_disjoint hH₀_eff hZ_eff hH₀_disj_Z
          have hsplit : F = H₀ + K₀ := by dsimp only [H₀]; abel
          rw [hsplit, map_add, LinearMap.add_apply] at hFZ
          linarith
        have hE₀W_nn : ∀ W ∈ T, 0 ≤ inter S E₀ (Finsupp.single W 1) := fun W hW => by
          have hEW_eq : inter S (vertDifferent S) (Finsupp.single W 1) = inter S E₀ (Finsupp.single W 1) := by
            have hdiff_eq : vertDifferent S = E₀ + (vertDifferent S).filter (fun V => V ∉ S₀) := by
              ext V; dsimp only [E₀]; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
              split_ifs <;> simp
            rw [hdiff_eq, map_add, LinearMap.add_apply]
            have hrest0 : inter S ((vertDifferent S).filter (fun V => V ∉ S₀)) (Finsupp.single W 1) = 0 := by
              rw [inter_single_one_right, Finsupp.sum]
              refine Finset.sum_eq_zero fun V hV => ?_
              have hV_ne0 := Finsupp.mem_support_iff.mp hV
              rw [Finsupp.filter_apply] at hV_ne0
              have hV_notS : V ∉ S₀ := by by_contra h; rw [ite_eq_right (not_not.mpr h)] at hV_ne0; exact hV_ne0 rfl
              have hV_supp : V ∈ (vertDifferent S).support := by
                rw [Finsupp.mem_support_iff]; rwa [ite_eq_left hV_notS] at hV_ne0
              have h0 := hS₀_E_disj V hV_supp hV_notS W (Finset.mem_filter.mp hW).1
              rw [inter_single_single S V W, one_mul, one_mul] at h0
              rw [h0, mul_zero]
            rw [hrest0, add_zero]
          rw [← hEW_eq]
          have hR_split := differentDiv_eq_horiz_add_vert S
          have hRW_nn : 0 ≤ inter S (differentDiv S) (Finsupp.single W 1) := hnef W
          rw [hR_split, map_add, LinearMap.add_apply, hRhW0 W hW, zero_add] at hRW_nn
          exact hRW_nn
        have hE₀Z_nn : 0 ≤ inter S E₀ Z := by
          dsimp only [Z]; rw [map_sum]
          refine Finset.sum_nonneg fun W hW => ?_
          rw [map_zsmul, smul_eq_mul]; exact mul_nonneg (div_nonneg_apply hF_eff W) (hE₀W_nn W hW)
        have hΔZ_eq : inter S Δ Z = p * inter S K₀ Z - q * inter S E₀ Z := by
          dsimp only [Δ]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
        have hK₀Z_zero : inter S K₀ Z = 0 := by nlinarith
        have hΔZ_zero : inter S Δ Z = 0 := by nlinarith
        have hK'Z_zero : inter S K' Z = 0 := by
          have hVZ_zero : ∀ V ∈ S₀.filter (fun V => V ∉ T), inter S (Finsupp.single V 1) Z = 0 := fun V hV => by
            obtain ⟨hVS, hVT⟩ := Finset.mem_filter.mp hV
            have hΔV_pos : 1 ≤ Δ V := by
              rw [hΔ_apply, ite_eq_left hVS]
              have hle := hle_all V hVS
              have hne : q * vertDifferent S V ≠ p * F V := fun heq => hVT (Finset.mem_filter.mpr ⟨hVS, heq⟩)
              omega
            have hVZ_nn : 0 ≤ inter S (Finsupp.single V 1) Z :=
              inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) hZ_eff
                (Finset.disjoint_of_subset_left Finsupp.support_single_subset
                  (Finset.disjoint_singleton_left.mpr fun hVZ => by
                    have hne := Finsupp.mem_support_iff.mp hVZ
                    rw [hZ_apply, ite_eq_right hVT] at hne; exact hne rfl))
            have hexpΔ : inter S Δ Z = ∑ U ∈ Δ.support, Δ U * inter S (Finsupp.single U 1) Z := by
              rw [inter_comm]
              conv_lhs => arg 2; rw [← Finsupp.sum_single Δ]
              rw [Finsupp.sum, map_sum]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [show Finsupp.single U (Δ U) = Δ U • Finsupp.single U 1 from by
                rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul, inter_comm]
            have hV_mem : V ∈ Δ.support := Finsupp.mem_support_iff.mpr (by omega)
            have hterm_le : Δ V * inter S (Finsupp.single V 1) Z ≤ inter S Δ Z := by
              rw [hexpΔ]
              refine Finset.single_le_sum (fun U hU => mul_nonneg (div_nonneg_apply hΔ_eff U) ?_) hV_mem
              exact inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) hZ_eff
                (Finset.disjoint_of_subset_left Finsupp.support_single_subset
                  (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hΔ_disj_Z hU)))
            nlinarith
          rw [inter_comm]; dsimp only [K']; rw [map_sum]
          refine Finset.sum_eq_zero fun V hV => ?_
          rw [map_zsmul, inter_comm, hVZ_zero V hV, smul_zero]
        have hZ2_zero : inter S Z Z = 0 := by
          have h1 : inter S K₀ Z = inter S Z Z + inter S K' Z := by
            rw [hK₀_eq, map_add, LinearMap.add_apply]
          linarith
        linarith
      obtain ⟨W, hWT, hDW_pos⟩ := hex_W
      have hWS₀ : W ∈ S₀ := (Finset.mem_filter.mp hWT).1
      have hW_eq : q * vertDifferent S W = p * F W := (Finset.mem_filter.mp hWT).2
      have hFW_pos : 1 ≤ F W := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hWS₀)
        have hnn := div_nonneg_apply hF_eff W; omega
      have hEV₀_le_EW : vertDifferent S V₀ ≤ vertDifferent S W := by
        have h0 := hle_all V₀ hV₀_S₀
        rw [hFV₀_eq1, mul_one] at h0
        nlinarith
      have hexpD : inter S (redHorizDifferent S) E₀ =
          ∑ V ∈ S₀, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) := by
        calc inter S (redHorizDifferent S) E₀
            = ∑ V ∈ E₀.support, inter S (redHorizDifferent S) (Finsupp.single V (E₀ V)) := by
                conv_lhs => arg 2; rw [← Finsupp.sum_single E₀]
                rw [Finsupp.sum, map_sum]
          _ = ∑ V ∈ E₀.support, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) := by
                refine Finset.sum_congr rfl fun V _ => ?_
                rw [show Finsupp.single V (E₀ V) = E₀ V • Finsupp.single V 1 from by
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
          _ = ∑ V ∈ S₀, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) :=
                Finset.sum_subset hE₀_sub fun V _ hnot => by
                  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      rw [hexpD]
      have hterm_le := Finset.single_le_sum (f := fun V => E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1))
        (fun V hV => mul_nonneg (div_nonneg_apply hE₀_eff V) (inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
          (Finsupp.single_nonneg.mpr (by omega))
          (Finset.disjoint_of_subset_right Finsupp.support_single_subset
            (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hD_disj_S₀ hV))))) hWS₀
      have hE₀W_eq : E₀ W = vertDifferent S W := by rw [Finsupp.filter_apply, ite_eq_left hWS₀]
      rw [hE₀W_eq] at hterm_le
      have hEW_nn : 0 ≤ vertDifferent S W := div_nonneg_apply (vertDifferent_nonneg S) W
      nlinarith
  · push Not at hexV
    have hE₀C0 : inter S E₀ (Finsupp.single C_i 1) = 0 := by
      rw [inter_single_one_right, Finsupp.sum]
      refine Finset.sum_eq_zero fun V hV => ?_
      have hVS := hE₀_sub hV
      have hle := hexV V hVS
      have hne : V ≠ C_i := fun hEq => hC_not_S₀ (hEq ▸ hVS)
      have hnn := primeInter_nonneg_of_ne S hne
      rw [inter_single_single S V C_i, one_mul, one_mul] at hle
      have h0 : primeInter S V C_i = 0 := by omega
      rw [h0, mul_zero]
    rw [hE₀C0]; exact hD_E₀_nn
theorem sum_vertDifferent_inter_ratLiftGraph_le{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (hAA:inter S (poleDivX S) (poleDivX S)=0)
  (hBB:inter S (poleDivZ S) (poleDivZ S)=0)
  (hAB:0< inter S (poleDivX S) (poleDivZ S))
  (hnef:∀D:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single D 1))
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (hunr:∀i∈I,IsUnramifiedShift S (z i)):
  ∑i∈I,inter S (vertDifferent S) (Finsupp.single (C_i i) 1) ≤
   inter S (redHorizDifferent S) (vertDifferent S):=by
 let inFibZ:ι→ S.toProjModel.PrimeDiv→ Prop:=fun i V=>0<S.ordVal V (zk C K-algebraMap C K (z i))
 let E_i:ι→ S.Div:=fun i=>(vertDifferent S).filter (inFibZ i)
 have hEC_eq:∀i∈I,inter S (vertDifferent S) (Finsupp.single (C_i i) 1) =
   inter S (E_i i) (Finsupp.single (C_i i) 1):=fun i hi=>by
  have hsplit:vertDifferent S=E_i i+(vertDifferent S).filter (fun V=> ¬ inFibZ i V):=by
   ext V;dsimp only[E_i];rw[Finsupp.add_apply,Finsupp.filter_apply,Finsupp.filter_apply]
   split_ifs<;>simp
  rw[hsplit,map_add,LinearMap.add_apply]
  suffices inter S ((vertDifferent S).filter (fun V=> ¬ inFibZ i V)) (Finsupp.single (C_i i) 1)=0 by
   rw[this,add_zero]
  rw[inter_single_one_right,Finsupp.sum]
  refine Finset.sum_eq_zero fun V hV=> ?_
  have hne0:=Finsupp.mem_support_iff.mp hV
  rw[Finsupp.filter_apply] at hne0
  have hnotZ:¬ inFibZ i V:=by by_contra h;rw[ite_eq_right (not_not.mpr h)] at hne0;exact hne0 rfl
  have hV_E:V∈(vertDifferent S).support:=by rw[Finsupp.mem_support_iff];rwa[ite_eq_left hnotZ] at hne0
  have hB0:inter S (poleDivZ S) (Finsupp.single V 1)=0:=by
   have hneE:=Finsupp.mem_support_iff.mp hV_E;rw[vertDifferent_apply] at hneE
   have hle:¬ (0< inter S (poleDivZ S) (Finsupp.single V 1)):=by
    by_contra h;rw[ite_eq_right (not_not.mpr h)] at hneE;exact hneE rfl
   have hnn:0≤ inter S (poleDivZ S) (Finsupp.single V 1):=by
    rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S (zk_notMem_range (C:=C) (K:=K)) V
   omega
  have hvert:=(vertical_iff_inter_poleDiv_eq_zero S (zk_notMem_range (C:=C) (K:=K)) hnoZ V).mpr
   (by rwa[poleDiv_z0_eq S])
  rcases hvert with hneg | ⟨c₀,hpos⟩
  · have h0:=(disjoint_of_fin_and_inf_fiber (zk_notMem_range (C:=C) (K:=K)) hnoZ (hG i hi).1 hneg).2.2
    rw[inter_comm,inter_single_single S V (C_i i),one_mul,one_mul] at h0
    rw[h0,mul_zero]
  · have hc_ne:c₀≠z i:=fun hEq=>hnotZ (show 0<S.ordVal V (zk C K-algebraMap C K (z i)) by rwa[←hEq])
    have h0:=(disjoint_of_distinct_fiber (zk_notMem_range (C:=C) (K:=K)) hnoZ hc_ne hpos (hG i hi).1).2.2
    rw[inter_single_single S V (C_i i),one_mul,one_mul] at h0
    rw[h0,mul_zero]
 have hEi_le:∀i∈I,inter S (E_i i) (Finsupp.single (C_i i) 1)≤ inter S (redHorizDifferent S) (E_i i):=by
  intro i hi
  have hV_A0:∀V∈(E_i i).support,inter S (poleDivX S) (Finsupp.single V 1)=0:=fun V hV=>by
   have hne:=Finsupp.mem_support_iff.mp hV
   dsimp only[E_i] at hne;rw[Finsupp.filter_apply] at hne
   have hZ:inFibZ i V:=by by_contra h;rw[ite_eq_right h] at hne;exact hne rfl
   rw[ite_eq_left hZ,vertDifferent_apply] at hne
   have hRne:differentDiv S V≠0:=by
    by_cases hB:¬ (0< inter S (poleDivZ S) (Finsupp.single V 1))
    · rwa[ite_eq_left hB] at hne
    · rw[ite_eq_right hB] at hne;exact(hne rfl).elim
   have hnn:0≤ inter S (poleDivX S) (Finsupp.single V 1):=by
    rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S (Xk_notMem_range (C:=C) (K:=K)) V
   by_contra hne0
   exact hRne (hunr i hi V hZ (by omega))
  have hV_xfib:∀V∈(E_i i).support,S.ordVal V (Xk C K)<0∨ ∃x₀:C,0<S.ordVal V (Xk C K-algebraMap C K x₀):=
   fun V hV=>(vertical_iff_inter_poleDiv_eq_zero S (Xk_notMem_range (C:=C) (K:=K)) hnoX V).mpr
    (by rw[poleDiv_X0_eq S];exact hV_A0 V hV)
  let xLabel:S.toProjModel.PrimeDiv→Option C:=fun V=>
   if h:∃x₀:C,0<S.ordVal V (Xk C K-algebraMap C K x₀) then some h.choose else none
  let L_x:Finset (Option C):=(E_i i).support.image xLabel
  have hEi_part:E_i i= ∑lbl∈L_x,(vertDifferent S).filter (fun V=>inFibZ i V∧xLabel V=lbl):=by
   ext V;rw[div_finset_sum_apply]
   by_cases hV:V∈(E_i i).support
   · have hlbl:xLabel V∈L_x:=Finset.mem_image_of_mem xLabel hV
     rw[Finset.sum_eq_single (xLabel V)]
     · have hZ:inFibZ i V:=by
        have hne:=Finsupp.mem_support_iff.mp hV
        dsimp only[E_i] at hne;rw[Finsupp.filter_apply] at hne
        by_contra h;rw[ite_eq_right h] at hne;exact hne rfl
       dsimp only[E_i];rw[Finsupp.filter_apply,Finsupp.filter_apply,ite_eq_left hZ,ite_eq_left ⟨hZ,rfl⟩]
     · intro lbl _ hne;rw[Finsupp.filter_apply,ite_eq_right (fun h=>hne h.2.symm)]
     · intro hnot;exact absurd hlbl hnot
   · have h0:E_i i V=0:=Finsupp.notMem_support_iff.mp hV
     rw[h0,Finset.sum_eq_zero]
     intro lbl _
     rw[Finsupp.filter_apply];split_ifs with hcond
     · dsimp only[E_i] at h0;rw[Finsupp.filter_apply,ite_eq_left hcond.1] at h0;exact h0
     · rfl
  rw[hEi_part,map_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_le_sum fun lbl hlbl=> ?_
  cases lbl with
  | none=>
   let F:=poleDivX S
   let S₀:=F.support.filter (inFibZ i)
   have hfilt_eq:(vertDifferent S).filter (fun V=>inFibZ i V∧xLabel V=none) =
     (vertDifferent S).filter (· ∈ S₀):=by
    ext V;rw[Finsupp.filter_apply,Finsupp.filter_apply]
    by_cases hE0:vertDifferent S V=0
    · split_ifs<;>simp[hE0]
    · have hiff:(inFibZ i V∧xLabel V=none)↔V∈S₀:=by
       constructor
       · rintro ⟨hZ,hnone⟩
         have hVEi:V∈(E_i i).support:=Finsupp.mem_support_iff.mpr (by
          dsimp only[E_i];rw[Finsupp.filter_apply,ite_eq_left hZ];exact hE0)
         have hneg:S.ordVal V (Xk C K)<0:=by
          rcases hV_xfib V hVEi with hneg | hex
          · exact hneg
          · exfalso;dsimp only[xLabel] at hnone;rw[dite_eq_left hex] at hnone;simp at hnone
         exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
          rw[poleDivX_apply];change max 0 (-S.ordVal V (Xk C K))≠0;omega),hZ⟩
       · intro hVS
         obtain⟨hVF,hZ⟩:=Finset.mem_filter.mp hVS
         have hneg:S.ordVal V (Xk C K)<0:=by
          have hne:=Finsupp.mem_support_iff.mp hVF
          rw[poleDivX_apply] at hne;change max 0 (-S.ordVal V (Xk C K))≠0 at hne;omega
         refine⟨hZ, ?_⟩
         dsimp only[xLabel];rw[dite_eq_right]
         rintro ⟨x₀,hpos⟩
         exact(disjoint_of_fin_and_inf_fiber (Xk_notMem_range (C:=C) (K:=K)) hnoX hpos hneg).1 rfl
      by_cases h:V∈S₀
      · rw[ite_eq_left (hiff.mpr h),ite_eq_left h]
      · rw[ite_eq_right (mt hiff.mp h),ite_eq_right h]
   rw[hfilt_eq]
   refine vert_block_inter_le_D_inter hnoX hnoZ hAA hBB hAB hnef (hG i hi) (hunr i hi)
    (poleDivX_nonneg S) (fun _=>rfl)
    (fun V hV=>by
     have hneg:S.ordVal V (Xk C K)<0:=by
      have hne:=Finsupp.mem_support_iff.mp hV
      rw[poleDivX_apply] at hne;change max 0 (-S.ordVal V (Xk C K))≠0 at hne;omega
     rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_vertical_eq_zero S Xk_notMem_range hnoX (Or.inl hneg))
    S₀ (Finset.filter_subset _ _) (fun V hV=>(Finset.mem_filter.mp hV).2) ?_
   intro V hVE hVnotS₀ W hWS₀
   have hWZ:0<S.ordVal W (zk C K-algebraMap C K (z i)):=(Finset.mem_filter.mp hWS₀).2
   have hWX:S.ordVal W (Xk C K)<0:=by
    have hne:=Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hWS₀).1
    rw[poleDivX_apply] at hne;change max 0 (-S.ordVal W (Xk C K))≠0 at hne;omega
   by_cases hVZ:inFibZ i V
   ·
    have hVA0:inter S (poleDivX S) (Finsupp.single V 1)=0:=by
     have hVEi:V∈(E_i i).support:=Finsupp.mem_support_iff.mpr (by
      dsimp only[E_i];rw[Finsupp.filter_apply,ite_eq_left hVZ];exact Finsupp.mem_support_iff.mp hVE)
     exact hV_A0 V hVEi
    rcases (vertical_iff_inter_poleDiv_eq_zero S Xk_notMem_range hnoX V).mpr
      (by rw[poleDiv_X0_eq S];exact hVA0) with hVneg | ⟨x₀,hVpos⟩
    · exfalso;exact hVnotS₀ (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
       rw[poleDivX_apply];change max 0 (-S.ordVal V (Xk C K))≠0;omega),hVZ⟩)
    · exact(disjoint_of_fin_and_inf_fiber Xk_notMem_range hnoX hVpos hWX).2.2
   · have hVB0:inter S (poleDivZ S) (Finsupp.single V 1)=0:=by
      have hneE:=Finsupp.mem_support_iff.mp hVE;rw[vertDifferent_apply] at hneE
      have hle:¬ (0< inter S (poleDivZ S) (Finsupp.single V 1)):=by
       by_contra h;rw[ite_eq_right (not_not.mpr h)] at hneE;exact hneE rfl
      have hnn:0≤ inter S (poleDivZ S) (Finsupp.single V 1):=by
       rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S zk_notMem_range V
      omega
     rcases (vertical_iff_inter_poleDiv_eq_zero S zk_notMem_range hnoZ V).mpr
       (by rw[poleDiv_z0_eq S];exact hVB0) with hVneg | ⟨c₀,hVpos⟩
     · rw[inter_comm];exact(disjoint_of_fin_and_inf_fiber zk_notMem_range hnoZ hWZ hVneg).2.2
     · have hc_ne:c₀≠z i:=fun hEq=>hVZ (show 0<S.ordVal V (zk C K-algebraMap C K (z i)) by rwa[←hEq])
       exact(disjoint_of_distinct_fiber zk_notMem_range hnoZ hc_ne hVpos hWZ).2.2
  | some x₀=>
   let F:=zeroDiv S (Xk C K-algebraMap C K x₀)
   let S₀:=F.support.filter (inFibZ i)
   have hfilt_eq:(vertDifferent S).filter (fun V=>inFibZ i V∧xLabel V=some x₀) =
     (vertDifferent S).filter (· ∈ S₀):=by
    ext V;rw[Finsupp.filter_apply,Finsupp.filter_apply]
    by_cases hE0:vertDifferent S V=0
    · split_ifs<;>simp[hE0]
    · have hiff:(inFibZ i V∧xLabel V=some x₀)↔V∈S₀:=by
       constructor
       · rintro ⟨hZ,hsome⟩
         dsimp only[xLabel] at hsome
         by_cases hex:∃x₁:C,0<S.ordVal V (Xk C K-algebraMap C K x₁)
         · rw[dite_eq_left hex] at hsome
           have hxEq:hex.choose=x₀:=Option.some.inj hsome
           have hpos:0<S.ordVal V (Xk C K-algebraMap C K x₀):=hxEq ▸ hex.choose_spec
           exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw[zeroDiv_apply];omega),hZ⟩
         · rw[dite_eq_right hex] at hsome;simp at hsome
       · intro hVS
         obtain⟨hVF,hZ⟩:=Finset.mem_filter.mp hVS
         have hpos:0<S.ordVal V (Xk C K-algebraMap C K x₀):=by
          have hne:=Finsupp.mem_support_iff.mp hVF;rw[zeroDiv_apply] at hne;omega
         refine⟨hZ, ?_⟩
         have hex:∃x₁:C,0<S.ordVal V (Xk C K-algebraMap C K x₁):=⟨x₀,hpos⟩
         dsimp only[xLabel];rw[dite_eq_left hex]
         congr 1
         by_contra hne_x
         exact(disjoint_of_distinct_fiber Xk_notMem_range hnoX hne_x hex.choose_spec hpos).1 rfl
      by_cases h:V∈S₀
      · rw[ite_eq_left (hiff.mpr h),ite_eq_left h]
      · rw[ite_eq_right (mt hiff.mp h),ite_eq_right h]
   rw[hfilt_eq]
   have hF_lin:∀D:S.toProjModel.PrimeDiv,inter S F (Finsupp.single D 1) =
     inter S (poleDivX S) (Finsupp.single D 1):=fun D=>by
    have h1:=principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
    have h2:poleDiv S (Xk C K-algebraMap C K x₀)=poleDivX S:=by
     rw[poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀),poleDiv_X0_eq S]
    have hFeq:F=poleDivX S+S.principalDiv (Xk C K-algebraMap C K x₀):=by
     dsimp only[F];rw[←h2,h1];abel
    rw[hFeq,map_add,LinearMap.add_apply,inter_principalDiv_left,add_zero]
   refine vert_block_inter_le_D_inter hnoX hnoZ hAA hBB hAB hnef (hG i hi) (hunr i hi)
    (zeroDiv_nonneg S _) hF_lin
    (fun V hV=>by
     have hpos:0<S.ordVal V (Xk C K-algebraMap C K x₀):=by
      have hne:=Finsupp.mem_support_iff.mp hV;rw[zeroDiv_apply] at hne;omega
     rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_vertical_eq_zero S Xk_notMem_range hnoX (Or.inr ⟨x₀,hpos⟩))
    S₀ (Finset.filter_subset _ _) (fun V hV=>(Finset.mem_filter.mp hV).2) ?_
   intro V hVE hVnotS₀ W hWS₀
   have hWZ:0<S.ordVal W (zk C K-algebraMap C K (z i)):=(Finset.mem_filter.mp hWS₀).2
   have hWX:0<S.ordVal W (Xk C K-algebraMap C K x₀):=by
    have hne:=Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hWS₀).1;rw[zeroDiv_apply] at hne;omega
   by_cases hVZ:inFibZ i V
   · have hVA0:inter S (poleDivX S) (Finsupp.single V 1)=0:=by
      have hVEi:V∈(E_i i).support:=Finsupp.mem_support_iff.mpr (by
       dsimp only[E_i];rw[Finsupp.filter_apply,ite_eq_left hVZ];exact Finsupp.mem_support_iff.mp hVE)
      exact hV_A0 V hVEi
     rcases (vertical_iff_inter_poleDiv_eq_zero S Xk_notMem_range hnoX V).mpr
       (by rw[poleDiv_X0_eq S];exact hVA0) with hVneg | ⟨x₁,hVpos⟩
     · rw[inter_comm];exact(disjoint_of_fin_and_inf_fiber Xk_notMem_range hnoX hWX hVneg).2.2
     · have hx_ne:x₁≠x₀:=fun hEq=>hVnotS₀ (Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (by rw[zeroDiv_apply];rw[←hEq];omega),hVZ⟩)
       exact(disjoint_of_distinct_fiber Xk_notMem_range hnoX hx_ne hVpos hWX).2.2
   · have hVB0:inter S (poleDivZ S) (Finsupp.single V 1)=0:=by
      have hneE:=Finsupp.mem_support_iff.mp hVE;rw[vertDifferent_apply] at hneE
      have hle:¬ (0< inter S (poleDivZ S) (Finsupp.single V 1)):=by
       by_contra h;rw[ite_eq_right (not_not.mpr h)] at hneE;exact hneE rfl
      have hnn:0≤ inter S (poleDivZ S) (Finsupp.single V 1):=by
       rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S zk_notMem_range V
      omega
     rcases (vertical_iff_inter_poleDiv_eq_zero S zk_notMem_range hnoZ V).mpr
       (by rw[poleDiv_z0_eq S];exact hVB0) with hVneg | ⟨c₀,hVpos⟩
     · rw[inter_comm];exact(disjoint_of_fin_and_inf_fiber zk_notMem_range hnoZ hWZ hVneg).2.2
     · have hc_ne:c₀≠z i:=fun hEq=>hVZ (show 0<S.ordVal V (zk C K-algebraMap C K (z i)) by rwa[←hEq])
       exact(disjoint_of_distinct_fiber zk_notMem_range hnoZ hc_ne hVpos hWZ).2.2
 calc ∑i∈I,inter S (vertDifferent S) (Finsupp.single (C_i i) 1)
   = ∑i∈I,inter S (E_i i) (Finsupp.single (C_i i) 1):=Finset.sum_congr rfl hEC_eq
  _≤ ∑i∈I,inter S (redHorizDifferent S) (E_i i):=Finset.sum_le_sum hEi_le
  _=inter S (redHorizDifferent S) (∑i∈I,E_i i):=(map_sum _ _ _).symm
  _≤ inter S (redHorizDifferent S) (vertDifferent S):=by
    have hle_div: ∑i∈I,E_i i≤vertDifferent S:=fun V=>by
     rw[div_finset_sum_apply]
     by_cases hex:∃i∈I,inFibZ i V
     · obtain⟨i₀,hi₀,hZ₀⟩:=hex
       rw[Finset.sum_eq_single i₀]
       · dsimp only[E_i];rw[Finsupp.filter_apply,ite_eq_left hZ₀]
       · intro j hj hne
         have hz_ne:z j≠z i₀:=fun h=>hne (hz_inj hj hi₀ h)
         dsimp only[E_i];rw[Finsupp.filter_apply,ite_eq_right]
         intro hZj
         exact(disjoint_of_distinct_fiber zk_notMem_range hnoZ hz_ne hZj hZ₀).1 rfl
       · intro hnot;exact absurd hi₀ hnot
     · push Not at hex
       rw[Finset.sum_eq_zero (fun j hj=>by dsimp only[E_i];rw[Finsupp.filter_apply,ite_eq_right (hex j hj)])]
       exact div_nonneg_apply (vertDifferent_nonneg S) V
    have hrem_nn:0≤vertDifferent S - ∑i∈I,E_i i:=fun V=>by
     rw[Finsupp.zero_apply,Finsupp.sub_apply];have:=hle_div V;omega
    have hdisj:Disjoint (redHorizDifferent S).support (vertDifferent S - ∑i∈I,E_i i).support:=by
     rw[Finset.disjoint_left];intro D hD hV
     rw[redHorizDifferent_support,Finsupp.mem_support_iff,horizDifferent_apply] at hD
     have hDpos:0< inter S (poleDivZ S) (Finsupp.single D 1):=by
      by_contra h;rw[ite_eq_right h] at hD;exact hD rfl
     have hED0:vertDifferent S D=0:=by rw[vertDifferent_apply,ite_eq_right (not_not.mpr hDpos)]
     have hsum0:(∑i∈I,E_i i) D=0:=by
      rw[div_finset_sum_apply];refine Finset.sum_eq_zero fun i _=> ?_
      dsimp only[E_i];rw[Finsupp.filter_apply,hED0];split_ifs<;>rfl
     have hne:=Finsupp.mem_support_iff.mp hV
     rw[Finsupp.sub_apply,hED0,hsum0,sub_zero] at hne;exact hne rfl
    have hpos:=inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S) hrem_nn hdisj
    rw[map_sub] at hpos;linarith
end VerticalContact
end
end BranchContactCore7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace BranchContactHoriz7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000 EmbeddedSNC7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
section CurveDiffAndAdjunction
private lemma ramificationIdx_sub_one_le_differentIdeal_count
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
  CurveRR7000.isSeparable_fractionRing (A:=A) (E:=E) (B:=B) (L:=L)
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
theorem ramificationIdx_sub_one_le_diffDiv{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (v:CurveRR7000.Place C L):
  (CurveRR7000.Place.ramificationIdx C L v:ℤ)-1≤CurveRR7000.diffDiv C L v:=by
 have he_pos:1≤CurveRR7000.Place.ramificationIdx C L v:=CurveRR7000.Place.ramificationIdx_pos C L v
 have hnat:CurveRR7000.Place.ramificationIdx C L v-1≤CurveRR7000.diffOrder C L v:=by
  cases v with
  | inl w=>
   have hunder_ne:w.asIdeal.under C[X]≠ ⊥ := by
    intro hbot
    have:Algebra.IsIntegral C[X] (CurveRR7000.O_fin C L):=IsIntegralClosure.isIntegral_algebra C[X] L
    exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
   let p:HeightOneSpectrum C[X]:=⟨w.asIdeal.under C[X],inferInstance,hunder_ne⟩
   have:w.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
   exact ramificationIdx_sub_one_le_differentIdeal_count
    (A:=C[X]) (E:=RatFunc C) (B:=CurveRR7000.O_fin C L) (L:=L) p w
  | inr w=>
   have:=CurveRR7000.inftyPlace_liesOver C L w
   exact ramificationIdx_sub_one_le_differentIdeal_count
    (A:=CurveRR7000.InftyRing C) (E:=RatFunc C) (B:=CurveRR7000.O_inf C L) (L:=L)
    (CurveRR7000.inftyMaxIdeal C) w
 rw[CurveRR7000.diffDiv_apply]
 have hz:((CurveRR7000.Place.ramificationIdx C L v-1:ℕ):ℤ)≤(CurveRR7000.diffOrder C L v:ℤ):=
  Int.ofNat_le.mpr hnat
 omega
omit [IsAlgClosed C] in
theorem diffDiv_ge_ord_sub_one{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (v:CurveRR7000.Place C L):
  (∀c:C,1≤CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c) →
   CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c)-1 ≤
    CurveRR7000.diffDiv C L v) ∧
  (1≤CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹) →
   CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹)-1 ≤
    CurveRR7000.diffDiv C L v):=by
 have hmain:=ramificationIdx_sub_one_le_diffDiv (C:=C) (L:=L) v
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
     have h:=CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) (hsub_eq.symm ▸ hsub_ne)
     change w.valuation L _=_ at h
     rw[hsub_eq] at h hpos;rw[h, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
    have hmem_p:Polynomial.X-Polynomial.C c∈w.asIdeal.under C[X]:=by
     rw[Ideal.mem_under, ←HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ←HeightOneSpectrum.valuation_of_algebraMap (K:=L)]
     change w.valuation L (algebraMap (CurveRR7000.O_fin C L) L
      (algebraMap C[X] (CurveRR7000.O_fin C L) (Polynomial.X-Polynomial.C c)))<1
     rw[←IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L]
     exact hval_lt
    have hp_max:(Ideal.span ({Polynomial.X-Polynomial.C c}:Set C[X])).IsMaximal:=
     PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
    have hunder_eq:w.asIdeal.under C[X]=Ideal.span ({Polynomial.X-Polynomial.C c}:Set C[X]):=
     (hp_max.eq_of_le (Ideal.IsPrime.comap _).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hmem_p)).symm
    have hmap_ne:(w.asIdeal.under C[X]).map (algebraMap C[X] (CurveRR7000.O_fin C L))≠ ⊥ := by
     rw[hunder_eq,Ideal.map_span,Set.image_singleton]
     intro hbot
     have h0:algebraMap C[X] (CurveRR7000.O_fin C L) (Polynomial.X-Polynomial.C c)=0:=
      Ideal.span_singleton_eq_bot.mp hbot
     exact hsub_ne (by rw[IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L,h0,map_zero])
    have hord_eq:CurveRR7000.Place.ord C L (Sum.inl w) (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c) =
      (CurveRR7000.Place.ramificationIdx C L (Sum.inl w):ℤ):=by
     have h1:=CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) (hsub_eq.symm ▸ hsub_ne)
     change w.valuation L _=_ at h1
     conv_lhs at h1=>
      rw[hsub_eq,IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L,
       HeightOneSpectrum.valuation_of_algebraMap,
       w.intValuation_if_neg (fun h0=>hsub_ne (by rw[IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L,h0,map_zero]))]
     have hspan_eq:Ideal.span ({algebraMap C[X] (CurveRR7000.O_fin C L) (Polynomial.X-Polynomial.C c)}:Set _) =
       (w.asIdeal.under C[X]).map (algebraMap C[X] (CurveRR7000.O_fin C L)):=by
      rw[hunder_eq,Ideal.map_span,Set.image_singleton]
     rw[hspan_eq,Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot,
      ←Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (w.asIdeal.under C[X]) w.asIdeal hmap_ne] at h1
     have hinj:=WithZero.exp_inj.mp h1
     change -(w.asIdeal.ramificationIdx C[X]:ℤ) =
      - CurveRR7000.Place.ord C L (Sum.inl w) (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c) at hinj
     have hram:CurveRR7000.Place.ramificationIdx C L (Sum.inl w)=w.asIdeal.ramificationIdx C[X]:=rfl
     omega
    rw[hord_eq];exact hmain
   | inr w=>
    exfalso
    have hX_inv_lt:w.valuation L (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹)<1:=by
     have h1:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹ =
       algebraMap (CurveRR7000.InftyRing C) L (CurveRR7000.tInv C):=
      (IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L (CurveRR7000.tInv C)).symm
     rw[h1,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,
      HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_lt_one_iff_mem]
     have:=CurveRR7000.inftyPlace_liesOver C L w
     have ht:CurveRR7000.tInv C∈(CurveRR7000.inftyMaxIdeal C).asIdeal:=by
      rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem, ←HeightOneSpectrum.valuation_of_algebraMap (K:=RatFunc C)]
      change (CurveRR7000.inftyMaxIdeal C).valuation (RatFunc C) (RatFunc.X:RatFunc C)⁻¹<1
      rw[CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal,CurveRR7000.inftyVal_X_inv]
      rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega
     rw[Ideal.LiesOver.over (P:=w.asIdeal) (p:=(CurveRR7000.inftyMaxIdeal C).asIdeal)] at ht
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
     · exact le_of_eq (CurveRR7000.Place.val_algebraMap_F C L (Sum.inr w) hc0)
    have hsub_gt1:1<w.valuation L (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c):=by
     have hne:w.valuation L (algebraMap (RatFunc C) L RatFunc.X)≠w.valuation L (-algebraMap C L c):=by
      rw[Valuation.map_neg];exact ne_of_gt (lt_of_le_of_lt hc_le1 hX_gt1)
     rw[sub_eq_add_neg,Valuation.map_add_of_distinct_val _ hne,Valuation.map_neg,
      max_eq_left (le_of_lt (lt_of_le_of_lt hc_le1 hX_gt1))]
     exact hX_gt1
    have hsub_ne:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c≠0:=fun h0=>by
     rw[h0,map_zero] at hsub_gt1;exact not_lt_of_ge zero_le hsub_gt1
    have hval:=CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w) hsub_ne
    change w.valuation L _=_ at hval
    rw[hval, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hsub_gt1
    omega
 · intro hpos
   cases v with
   | inl w=>
    exfalso
    have hX_le1:w.valuation L (algebraMap (RatFunc C) L RatFunc.X)≤1:=by
     have:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C) =
       algebraMap (CurveRR7000.O_fin C L) L (algebraMap C[X] (CurveRR7000.O_fin C L) Polynomial.X):=by
      rw[←IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L,
       IsScalarTower.algebraMap_apply C[X] (RatFunc C) L];rfl
     rw[this];exact w.valuation_le_one _
    have hX0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)≠0:=
     (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
    have hXinv0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹≠0:=by
     rw[map_inv₀];exact inv_ne_zero hX0
    have hval:=CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) hXinv0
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
      algebraMap (CurveRR7000.InftyRing C) L (CurveRR7000.tInv C):=
     (IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L (CurveRR7000.tInv C)).symm
    have hord_eq:CurveRR7000.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹) =
      (CurveRR7000.Place.ramificationIdx C L (Sum.inr w):ℤ):=by
     have ht_ne:algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C)≠0:=fun h0=>by
      have:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹=0:=by
       rw[h1,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,h0,map_zero]
      rw[map_inv₀] at this;exact inv_ne_zero hX0 this
     have hXinv0:algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹≠0:=by
      rw[map_inv₀];exact inv_ne_zero hX0
     have hval:=CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w) hXinv0
     change w.valuation L _=_ at hval
     conv_lhs at hval=>
      rw[h1,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,
       HeightOneSpectrum.valuation_of_algebraMap,w.intValuation_if_neg ht_ne]
     have hmax_span:(CurveRR7000.inftyMaxIdeal C).asIdeal=Ideal.span ({CurveRR7000.tInv C}:Set _):=by
      ext u;rw[Ideal.mem_span_singleton]
      have hiff:u∈(CurveRR7000.inftyMaxIdeal C).asIdeal↔CurveRR7000.inftyVal C u.1≤WithZero.exp (-1):=by
       rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem, ←HeightOneSpectrum.valuation_of_algebraMap (K:=RatFunc C)]
       change (CurveRR7000.inftyMaxIdeal C).valuation (RatFunc C) u.1<1↔_
       rw[CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
       constructor
       · intro hlt
         by_cases hu0:u.1=0
         · rw[hu0,map_zero];exact zero_le
         · obtain⟨m,hm⟩:=WithZero.ne_zero_iff_exists.mp (((CurveRR7000.inftyVal C).ne_zero_iff).mpr hu0)
           rw[←hm] at hlt ⊢
           have h2:Multiplicative.toAdd m<0:=WithZero.coe_lt_coe.mp hlt
           exact WithZero.coe_le_coe.mpr (show Multiplicative.toAdd m≤ -1 by omega)
       · intro hle;exact lt_of_le_of_lt hle (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
      rw[hiff];constructor
      · intro hle
        have hq:u.1*RatFunc.X∈CurveRR7000.InftyRing C:=by
         change CurveRR7000.inftyVal C (u.1*RatFunc.X)≤1
         rw[map_mul,CurveRR7000.inftyVal_X]
         have h2:=mul_le_mul_right hle (WithZero.exp (1:ℤ))
         rw[←WithZero.exp_add,add_neg_cancel,WithZero.exp_zero] at h2
         rwa[mul_comm]
        refine⟨⟨u.1*RatFunc.X,hq⟩,Subtype.ext ?_⟩
        change u.1=(RatFunc.X:RatFunc C)⁻¹*(u.1*RatFunc.X)
        have hX0':(RatFunc.X:RatFunc C)≠0:=RatFunc.X_ne_zero
        rw[←mul_assoc,mul_comm (RatFunc.X:RatFunc C)⁻¹,mul_assoc,inv_mul_cancel₀ hX0',mul_one]
      · rintro ⟨q,rfl⟩
        change CurveRR7000.inftyVal C ((RatFunc.X:RatFunc C)⁻¹*q.1)≤WithZero.exp (-1)
        rw[map_mul,CurveRR7000.inftyVal_X_inv];exact mul_le_of_le_one_right' q.2
     have hspan_eq:Ideal.span ({algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C)}:Set _) =
       (CurveRR7000.inftyMaxIdeal C).asIdeal.map (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L)):=by
      rw[hmax_span,Ideal.map_span,Set.image_singleton]
     have hmap_ne:(CurveRR7000.inftyMaxIdeal C).asIdeal.map (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L))≠ ⊥ := by
      rw[←hspan_eq];intro hbot;exact ht_ne (Ideal.span_singleton_eq_bot.mp hbot)
     have:=CurveRR7000.inftyPlace_liesOver C L w
     rw[hspan_eq,Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot,
      ←Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (CurveRR7000.inftyMaxIdeal C).asIdeal w.asIdeal hmap_ne] at hval
     have hinj:=WithZero.exp_inj.mp hval
     change -(w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C):ℤ) =
      - CurveRR7000.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹) at hinj
     have hram:CurveRR7000.Place.ramificationIdx C L (Sum.inr w)=w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C):=rfl
     omega
    rw[hord_eq];exact hmain
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma sum_localInter_strictTransform_over_pt(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){C₁ C₂:S.toProjModel.PrimeDiv}(hne:C₁≠C₂):
  let S':=blowupPoint S P
  let hdom:=blowupPoint_dominates S P
  let C_st₁:=strictTransform S' S hdom C₁
  let C_st₂:=strictTransform S' S hdom C₂
  let E:=excDiv S P
  let hne':C_st₁≠C_st₂:=fun h=>hne (strictTransform_injective S' S hdom h)
  ∑Q∈((finite_common_closedPt S' hne').toFinset).filter (fun Q=>Q.onDiv E),
   localInter S' Q C_st₁ C_st₂+multAt P.1 (localEq S P C₁)*multAt P.1 (localEq S P C₂) =
   localInter S P C₁ C₂:=by
 dsimp only
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let C_st₁:=strictTransform S' S hdom C₁
 let C_st₂:=strictTransform S' S hdom C₂
 let E:=excDiv S P
 have hne':C_st₁≠C_st₂:=fun h=>hne (strictTransform_injective S' S hdom h)
 have hglob:(primeInterDistinct S' C_st₁ C_st₂:ℤ) =
   (primeInterDistinct S C₁ C₂:ℤ) -
    (multAt P.1 (localEq S P C₁):ℤ)*(multAt P.1 (localEq S P C₂):ℤ):=by
  have h:=inter_strictTransform S P C₁ C₂
  dsimp only at h
  rw[inter_single_single S' C_st₁ C_st₂,one_mul,one_mul,primeInter_of_ne S' hne',
   inter_single_single S C₁ C₂,one_mul,one_mul,primeInter_of_ne S hne] at h
  exact h
 have hglob_nat:primeInterDistinct S' C_st₁ C_st₂ +
   multAt P.1 (localEq S P C₁)*multAt P.1 (localEq S P C₂)=primeInterDistinct S C₁ C₂:=by omega
 let T':=(finite_common_closedPt S' hne').toFinset
 let T:=(finite_common_closedPt S hne).toFinset
 have hsplit':primeInterDistinct S' C_st₁ C_st₂ =
   (∑Q∈T'.filter (fun Q=>Q.onDiv E),localInter S' Q C_st₁ C_st₂) +
   (∑Q∈T'.filter (fun Q=> ¬ Q.onDiv E),localInter S' Q C_st₁ C_st₂):=by
  unfold primeInterDistinct;rw[dite_eq_right hne']
  exact(Finset.sum_filter_add_sum_filter_not T' (fun Q:S'.toProjModel.ClosedPt=>Q.onDiv E) _).symm
 have hsplit:primeInterDistinct S C₁ C₂ =
   localInter S P C₁ C₂ + ∑R∈T.erase P,localInter S R C₁ C₂:=by
  by_cases hP_in:P∈T
  · unfold primeInterDistinct;rw[dite_eq_right hne]
    exact(Finset.add_sum_erase T (fun R=>localInter S R C₁ C₂) hP_in).symm
  · have hnot:¬ (P.onDiv C₁∧P.onDiv C₂):=fun h=>hP_in ((finite_common_closedPt S hne).mem_toFinset.mpr h)
    have hloc0:localInter S P C₁ C₂=0:=by
     by_contra h0;exact hnot ((localInter_pos_iff S P hne).mp (by omega))
    rw[hloc0,zero_add,Finset.erase_eq_of_notMem hP_in]
    unfold primeInterDistinct;rw[dite_eq_right hne]
 have hoff_eq: ∑Q∈T'.filter (fun Q=> ¬ Q.onDiv E),localInter S' Q C_st₁ C_st₂ =
   ∑R∈T.erase P,localInter S R C₁ C₂:=by
  refine Finset.sum_bij (fun Q _=>mapClosedPt hdom Q) ?_ ?_ ?_ ?_
  · intro Q hQ
    have hQT':Q∈T':=(Finset.mem_filter.mp hQ).1
    have hQ_notE:¬ Q.onDiv E:=(Finset.mem_filter.mp hQ).2
    have hne_P:mapClosedPt hdom Q≠P:=by
     intro hmap
     have hP_le:P.1≤Q.1:=by have h:=mapClosedPt_le hdom Q;rwa[congr_arg Subtype.val hmap] at h
     have hdomPQ:ProjModel.IsDominatedBy P.1 Q.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hP_le
     obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
     obtain⟨k,m',hm',hQ_eq⟩:=Q.2
     have hk_le:(blowupPointModel S P).affineChart k≤Q.1:=
      hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
     obtain⟨_,hQ_loc⟩:=Q.eq_locSubalgebra_of_le k hk_le
     rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q.1 hdomPQ k hk_le hQ_loc with
      ⟨_,hu_in,hEq⟩ | ⟨_,hv_in,hEq⟩
     · apply hQ_notE;change Q.1≤E.1;rw[excDiv_val_eq_excDVR S P hmax,hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
     · apply hQ_notE;have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
       change Q.1≤E.1;rw[excDiv_val_eq_excDVR S P hmax',hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
    have hQ1:Q.1=(mapClosedPt hdom Q).1:=
     (blowupPoint_iso_off_pt S P (mapClosedPt hdom Q) hne_P).1 Q (mapClosedPt_le hdom Q)
    obtain⟨hQ1on,hQ2on⟩:=(finite_common_closedPt S' hne').mem_toFinset.mp hQT'
    refine Finset.mem_erase.mpr ⟨hne_P,(finite_common_closedPt S hne).mem_toFinset.mpr ⟨?_, ?_⟩⟩
    · change (mapClosedPt hdom Q).1≤C₁.1;rw[←hQ1, ←strictTransform_val S' S hdom C₁];exact hQ1on
    · change (mapClosedPt hdom Q).1≤C₂.1;rw[←hQ1, ←strictTransform_val S' S hdom C₂];exact hQ2on
  · intro Q₁ hQ₁ Q₂ hQ₂ hEq
    have hQ₁_notE:¬ Q₁.onDiv E:=(Finset.mem_filter.mp hQ₁).2
    have hne_P:mapClosedPt hdom Q₁≠P:=by
     intro hmap
     have hP_le:P.1≤Q₁.1:=by have h:=mapClosedPt_le hdom Q₁;rwa[congr_arg Subtype.val hmap] at h
     have hdomPQ:ProjModel.IsDominatedBy P.1 Q₁.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q₁ hP_le
     obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
     obtain⟨k,m',hm',hQ_eq⟩:=Q₁.2
     have hk_le:(blowupPointModel S P).affineChart k≤Q₁.1:=
      hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
     obtain⟨_,hQ_loc⟩:=Q₁.eq_locSubalgebra_of_le k hk_le
     rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q₁.1 hdomPQ k hk_le hQ_loc with
      ⟨_,hu_in,hEq'⟩ | ⟨_,hv_in,hEq'⟩
     · apply hQ₁_notE;change Q₁.1≤E.1;rw[excDiv_val_eq_excDVR S P hmax,hEq']
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
     · apply hQ₁_notE;have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
       change Q₁.1≤E.1;rw[excDiv_val_eq_excDVR S P hmax',hEq']
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
    have h1:=(blowupPoint_iso_off_pt S P (mapClosedPt hdom Q₁) hne_P).1 Q₁ (mapClosedPt_le hdom Q₁)
    have h2:=(blowupPoint_iso_off_pt S P (mapClosedPt hdom Q₂) (hEq ▸ hne_P)).1 Q₂ (mapClosedPt_le hdom Q₂)
    exact Subtype.ext (h1.trans (by rw[hEq];exact h2.symm))
  · intro R hR
    obtain⟨hne_P,hRT⟩:=Finset.mem_erase.mp hR
    obtain⟨hR1,hR2⟩:=(finite_common_closedPt S hne).mem_toFinset.mp hRT
    obtain⟨Q,hQ1⟩:=(blowupPoint_iso_off_pt S P R hne_P).2
    have hQmap:mapClosedPt hdom Q=R:=mapClosedPt_eq_of_le hdom (hQ1 ▸ le_rfl)
    have hQ_notE:¬ Q.onDiv E:=fun hQE=>hne_P (hQmap.symm.trans (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE))
    have hQ_T':Q∈T':=(finite_common_closedPt S' hne').mem_toFinset.mpr
     ⟨by change Q.1≤C_st₁.1;rw[hQ1,strictTransform_val S' S hdom C₁];exact hR1,
     by change Q.1≤C_st₂.1;rw[hQ1,strictTransform_val S' S hdom C₂];exact hR2⟩
    exact⟨Q,Finset.mem_filter.mpr ⟨hQ_T',hQ_notE⟩,hQmap⟩
  · intro Q hQ
    have hQ_notE:¬ Q.onDiv E:=(Finset.mem_filter.mp hQ).2
    have hne_P:mapClosedPt hdom Q≠P:=by
     intro hmap
     have hP_le:P.1≤Q.1:=by have h:=mapClosedPt_le hdom Q;rwa[congr_arg Subtype.val hmap] at h
     have hdomPQ:ProjModel.IsDominatedBy P.1 Q.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hP_le
     obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
     obtain⟨k,m',hm',hQ_eq⟩:=Q.2
     have hk_le:(blowupPointModel S P).affineChart k≤Q.1:=
      hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
     obtain⟨_,hQ_loc⟩:=Q.eq_locSubalgebra_of_le k hk_le
     rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q.1 hdomPQ k hk_le hQ_loc with
      ⟨_,hu_in,hEq⟩ | ⟨_,hv_in,hEq⟩
     · apply hQ_notE;change Q.1≤E.1;rw[excDiv_val_eq_excDVR S P hmax,hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
     · apply hQ_notE;have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
       change Q.1≤E.1;rw[excDiv_val_eq_excDVR S P hmax',hEq]
       rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
    have hQ1:=(blowupPoint_iso_off_pt S P (mapClosedPt hdom Q) hne_P).1 Q (mapClosedPt_le hdom Q)
    exact localInter_congr_subalg hQ1 (strictTransform_val S' S hdom C₁) (strictTransform_val S' S hdom C₂)
 dsimp only[S',hdom,C_st₁,C_st₂,E,T',T] at hglob_nat hsplit' hsplit hoff_eq ⊢
 omega
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma sum_localInterLength_blowupPoint(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(D_j:S.toProjModel.PrimeDiv)(hPD:P.onDiv D_j)
  {a:P.1}(ha0:a≠0)(ha_ord:S.ordVal D_j a.1=0):
  let S':=blowupPoint S P
  let hdom:=blowupPoint_dominates S P
  let D_st:=strictTransform S' S hdom D_j
  let overP:=(finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).toFinset
  (∑Q∈overP.attach,
   (LocalSurface2D7000.localInterLength Q.1.1
    ⟨a.1,(mapClosedPt_eq_of_onDiv_excDiv S P Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp Q.2).2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
    (localEq S' Q.1 D_st):ℤ)) =
   (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j):ℤ):=by
 dsimp only
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let D_st:=strictTransform S' S hdom D_j
 let E:=excDiv S P
 let overP:=(finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).toFinset
 have ha1:a.1≠0:=fun h=>ha0 (Subtype.ext h)
 let T:Finset S.toProjModel.PrimeDiv:=((S.principalDiv_finite_support ha1).toFinset).filter fun W=>P.onDiv W
 have hD_not_T:D_j∉T:=fun h=>(S.principalDiv_finite_support ha1).mem_toFinset.mp (Finset.mem_filter.mp h).1 ha_ord
 have hT_ord_nn:∀W∈T,0≤S.ordVal W a.1:=fun W hW=>
  (dvrOrd_nonneg_iff W.1 ha1).mpr ((Finset.mem_filter.mp hW).2 a.2)
 let T':Finset S'.toProjModel.PrimeDiv:=insert E (T.image (strictTransform S' S hdom))
 have hQ_expand:∀Q:{Q // Q∈overP},
   (LocalSurface2D7000.localInterLength Q.1.1
    ⟨a.1,(mapClosedPt_eq_of_onDiv_excDiv S P Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp Q.2).2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
    (localEq S' Q.1 D_st):ℤ) =
    S'.ordVal E a.1*(localInter S' Q.1 E D_st:ℤ) +
    ∑W∈T,S.ordVal W a.1*(localInter S' Q.1 (strictTransform S' S hdom W) D_st:ℤ):=by
  intro Q
  obtain⟨hQ_Dst,hQ_E⟩:=(finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp Q.2
  have hP_le_Q:P.1≤Q.1.1:=mapClosedPt_eq_of_onDiv_excDiv S P Q.1 hQ_E ▸ mapClosedPt_le hdom Q.1
  let aQ:Q.1.1:=⟨a.1,hP_le_Q a.2⟩
  have haQ0:aQ≠0:=fun h=>ha1 (congr_arg Subtype.val h)
  have haQ_ord:S'.ordVal D_st aQ.1=0:=by
   rw[ordVal_congr_subalg (strictTransform_val S' S hdom D_j)];exact ha_ord
  have hT':∀W':S'.toProjModel.PrimeDiv,Q.1.onDiv W'→ S'.ordVal W' aQ.1≠0→ W'∈T':=by
   intro W' hQW' hord
   by_cases hWE:W'=E
   · subst hWE;exact Finset.mem_insert_self _ _
   · obtain⟨W,rfl⟩:=exists_strictTransform_preimage_of_ne_excDiv S P hWE
     apply Finset.mem_insert_of_mem
     refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
     · rw[(S.principalDiv_finite_support ha1).mem_toFinset]
       rwa[ordVal_congr_subalg (strictTransform_val S' S hdom W)] at hord
     · change P.1≤W.1;rw[←strictTransform_val S' S hdom W];exact hP_le_Q.trans hQW'
  rw[localInterLength_eq_sum_ordVal S' Q.1 D_st hQ_Dst haQ0 haQ_ord T' hT']
  have hE_not_im:E∉T.image (strictTransform S' S hdom):=by
   intro hmem;obtain⟨W,_,hEq⟩:=Finset.mem_image.mp hmem
   exact(strictTransform_ne_excDiv S P W) hEq
  rw[Finset.sum_insert hE_not_im,Finset.sum_image (fun W₁ _ W₂ _ h=>strictTransform_injective S' S hdom h)]
  congr 1
  refine Finset.sum_congr rfl fun W _=> ?_
  rw[ordVal_congr_subalg (strictTransform_val S' S hdom W)]
 have hordE_eq:S'.ordVal E a.1= ∑W∈T,S.ordVal W a.1*(multAt P.1 (localEq S P W):ℤ):=by
  rw[ordVal_excDiv_eq_multAt S P ha0]
  obtain⟨u,hu⟩:=eq_unit_mul_prod_localEq S P ha0
  have h1:S'.ordVal E a.1=S'.ordVal E (u:P.1).1 +
    ∑W∈T,(S.ordVal W a.1).toNat*S'.ordVal E (localEq S P W).1:=by
   have hprod_ne:∀s:Finset S.toProjModel.PrimeDiv,
     (∏W∈s,(localEq S P W).1^(S.ordVal W a.1).toNat)≠0:=fun s=>
    Finset.prod_ne_zero_iff.mpr fun W _=>pow_ne_zero _ (fun h=>localEq_ne_zero S P W (Subtype.ext h))
   have hu_ne:(u:P.1).1≠0:=fun h0=>by
    have h1':(u:P.1)*(u⁻¹:P.1ˣ).1=1:=Units.mul_inv u
    have h2:=congr_arg Subtype.val h1';rw[Subalgebra.coe_mul,h0,zero_mul] at h2;exact zero_ne_one h2
   have hcoe:a.1=(u:P.1).1 * ∏W∈T,(localEq S P W).1^(S.ordVal W a.1).toNat:=by
    have h:=congr_arg Subtype.val hu
    simpa[T,Subalgebra.coe_mul,Subalgebra.coe_prod,Subalgebra.coe_pow] using h
   conv_lhs=>rw[hcoe]
   rw[ordVal_mul S' E hu_ne (hprod_ne T)]
   congr 1
   have hsum_prod:∀s:Finset S.toProjModel.PrimeDiv,
     S'.ordVal E (∏W∈s,(localEq S P W).1^(S.ordVal W a.1).toNat) =
      ∑W∈s,(S.ordVal W a.1).toNat*S'.ordVal E (localEq S P W).1:=by
    intro s;induction s using Finset.induction_on with
    | empty=>simp[ordVal_one]
    | insert W s hWs ih=>
     rw[Finset.prod_insert hWs,Finset.sum_insert hWs,
      ordVal_mul S' E (pow_ne_zero _ (fun h=>localEq_ne_zero S P W (Subtype.ext h))) (hprod_ne s),
      ordVal_pow S' E (fun h=>localEq_ne_zero S P W (Subtype.ext h)),ih]
   exact hsum_prod T
  have hu_ord0:S'.ordVal E (u:P.1).1=0:=by
   rw[ordVal_excDiv_eq_multAt S P (by intro h0;have:=u.mul_inv;rw[h0,zero_mul] at this;exact zero_ne_one this),
    (multAt_eq_zero_iff_isUnit (by intro h0;have:=u.mul_inv;rw[h0,zero_mul] at this;exact zero_ne_one this)).mpr u.isUnit]
   rfl
  rw[ordVal_excDiv_eq_multAt S P ha0] at h1
  rw[h1,hu_ord0,zero_add]
  refine Finset.sum_congr rfl fun W hW=> ?_
  rw[ordVal_excDiv_eq_multAt S P (localEq_ne_zero S P W),Int.toNat_of_nonneg (hT_ord_nn W hW)]
 rw[Finset.sum_congr rfl (fun Q _=>hQ_expand Q),Finset.sum_add_distrib, ←Finset.mul_sum,Finset.sum_comm]
 have hsum_E: ∑Q∈overP.attach,(localInter S' Q.1 E D_st:ℤ)=(multAt P.1 (localEq S P D_j):ℤ):=by
  have h1:=inter_strictTransform_excDiv S P D_j
  rw[inter_single_single S' D_st E,one_mul,one_mul,primeInter_of_ne S' (strictTransform_ne_excDiv S P D_j)] at h1
  rw[←h1]
  unfold primeInterDistinct;rw[dite_eq_right (strictTransform_ne_excDiv S P D_j),Nat.cast_sum, ←Finset.sum_attach overP]
  refine Finset.sum_congr rfl fun Q _=>by rw[localInter_comm]
 rw[hsum_E,hordE_eq,Finset.sum_mul, ←Finset.sum_add_distrib]
 rw[localInterLength_eq_sum_ordVal S P D_j hPD ha0 ha_ord T (fun W hPW hne=>
  Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support ha1).mem_toFinset.mpr hne,hPW⟩)]
 refine Finset.sum_congr rfl fun W hW=> ?_
 have hWD:W≠D_j:=fun hEq=>hD_not_T (hEq ▸ hW)
 have hdrop:=sum_localInter_strictTransform_over_pt S P hWD
 have hsum_W: ∑Q∈overP.attach,(localInter S' Q.1 (strictTransform S' S hdom W) D_st:ℤ) =
   (localInter S P W D_j:ℤ)-(multAt P.1 (localEq S P W):ℤ)*(multAt P.1 (localEq S P D_j):ℤ):=by
  have hne':strictTransform S' S hdom W≠strictTransform S' S hdom D_j:=
   fun h=>hWD (strictTransform_injective S' S hdom h)
  have hsub:((finite_common_closedPt S' hne').toFinset).filter
    (fun Q=>Q.onDiv E)⊆overP:=fun Q hQ=>by
   obtain⟨hQ_WD,hQ_E⟩:=Finset.mem_filter.mp hQ
   have hQ_D:=((finite_common_closedPt S' hne').mem_toFinset.mp hQ_WD).2
   exact(finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mpr ⟨hQ_D,hQ_E⟩
  have hsum_nat: ∑Q∈overP,localInter S' Q (strictTransform S' S hdom W) D_st =
    ∑Q∈((finite_common_closedPt S' hne').toFinset).filter
     (fun Q=>Q.onDiv E),localInter S' Q (strictTransform S' S hdom W) D_st:=by
   symm;refine Finset.sum_subset hsub fun Q hQ hnot=> ?_
   obtain⟨hQ_D,hQ_E⟩:=(finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp hQ
   have hnotW:¬ Q.onDiv (strictTransform S' S hdom W):=fun hQW=>
    hnot (Finset.mem_filter.mpr ⟨(finite_common_closedPt S' hne').mem_toFinset.mpr ⟨hQW,hQ_D⟩,hQ_E⟩)
   exact localInter_eq_zero_of_not_onDiv_left S' Q hnotW D_st
  have hcast_eq:(∑x∈overP.attach,(localInter S' x.1 (strictTransform S' S hdom W) D_st:ℤ)) =
    ((∑Q∈overP,localInter S' Q (strictTransform S' S hdom W) D_st:ℕ):ℤ):=by
   rw[Nat.cast_sum];exact Finset.sum_attach overP (fun Q=>(localInter S' Q (strictTransform S' S hdom W) D_st:ℤ))
  rw[hcast_eq,hsum_nat,Nat.cast_sum]
  have hdropZ:(∑Q∈((finite_common_closedPt S' (fun h=>hWD (strictTransform_injective S' S hdom h))).toFinset).filter
    (fun Q=>Q.onDiv E),(localInter S' Q (strictTransform S' S hdom W) D_st:ℤ)) +
    (multAt P.1 (localEq S P W):ℤ)*(multAt P.1 (localEq S P D_j):ℤ)=(localInter S P W D_j:ℤ):=by
   exact_mod_cast hdrop
  linarith
 rw[←Finset.mul_sum,hsum_W];ring
def adjunctionDefect(S:SmoothProjSurface C K)(D_j:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]:ℤ:=
 inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) -
  (2*(CurveRR7000.genus C (IsLocalRing.ResidueField D_j.1):ℤ)-2)
theorem adjunctionDefect_nonneg(S:SmoothProjSurface C K)(D_j:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]:
  0≤adjunctionDefect S D_j:=by
 let L:=IsLocalRing.ResidueField D_j.1
 suffices ∀(n:ℕ) (S':SmoothProjSurface C K) (D':S'.toProjModel.PrimeDiv),
   D'.1=D_j.1→totalDelta S' D'≤n →
   2*(CurveRR7000.genus C L:ℤ)-2 ≤
    inter S' (canonicalDiv S'+Finsupp.single D' 1) (Finsupp.single D' 1) by
  have h:=this (totalDelta S D_j) S D_j rfl le_rfl
  dsimp only[L] at h
  unfold adjunctionDefect;omega
 intro n
 induction n with
 | zero=>
  intro S' D' hEq h0
  have hsm:IsSmoothCurve S' D':=fun P hP=>by
   apply multAt_eq_one_of_deltaLocal_eq_zero S' D' P hP
   by_contra hd_ne0
   have hmem:P∈(finite_singular_pts S' D').toFinset:=
    (finite_singular_pts S' D').mem_toFinset.mpr ⟨hP,hd_ne0⟩
   have hle:deltaLocal S' D' P hP≤totalDelta S' D':=by
    unfold totalDelta
    have hterm:=Finset.single_le_sum
     (f:=fun Q:S'.toProjModel.ClosedPt=>if hQ:Q.onDiv D' then deltaLocal S' D' Q hQ else 0)
     (fun _ _=>Nat.zero_le _) hmem
    rwa[dite_eq_left hP] at hterm
   omega
  cases D' with
  | mk R' hR'=>
   dsimp only at hEq;subst hEq
   exact le_of_eq (smooth_adjunction_eq_two_genus_sub_two S' ⟨D_j.1,hR'⟩ hsm).symm
 | succ k ih=>
  intro S' D' hEq hle
  by_cases hsm:IsSmoothCurve S' D'
  · cases D' with
    | mk R' hR'=>
     dsimp only at hEq;subst hEq
     exact le_of_eq (smooth_adjunction_eq_two_genus_sub_two S' ⟨D_j.1,hR'⟩ hsm).symm
  · unfold IsSmoothCurve at hsm;push Not at hsm
    obtain⟨P,hP,hne1⟩:=hsm
    have hpos:1≤ multAt P.1 (localEq S' P D'):=
     (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S' P D')).mpr
      (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' P D' hP ▸ (primeDiv_comap_height_one S' P D' hP).1).ne_top
       (Ideal.subset_span rfl))
    have hm2:2≤ multAt P.1 (localEq S' P D'):=by omega
    have hdrop_delta:totalDelta (blowupPoint S' P)
      (strictTransform (blowupPoint S' P) S' (blowupPoint_dominates S' P) D')≤k:=by
     have:=totalDelta_blowup_lt S' D' P hP hm2;omega
    have hih:=ih (blowupPoint S' P) _ ((strictTransform_val _ _ _ D').trans hEq) hdrop_delta
    have hdrop_adj:=blowup_adjunction_drop S' P D'
    have hm_nn:(0:ℤ)≤(multAt P.1 (localEq S' P D'):ℤ)*((multAt P.1 (localEq S' P D'):ℤ)-1):=by
     have:(1:ℤ)≤(multAt P.1 (localEq S' P D'):ℤ):=by exact_mod_cast hpos
     nlinarith
    linarith
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma noBasePt_blowupPoint(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt){f:K}
  (hno:NoBasePt S f):
  NoBasePt (blowupPoint S P) f:=fun Q=>by
 have hle:(mapClosedPt (blowupPoint_dominates S P) Q).1≤Q.1:=mapClosedPt_le _ Q
 rcases hno (mapClosedPt (blowupPoint_dominates S P) Q) with h1 | h2
 · exact Or.inl (hle h1)
 · exact Or.inr (hle h2)
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma poleDiv_blowupPoint_eq_pullbackDiv(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {f:K}(hf0:f≠0)(hno:NoBasePt S f):
  poleDiv (blowupPoint S P) f=pullbackDiv (blowupPoint S P) S (poleDiv S f):=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let E:=excDiv S P
 ext D'
 by_cases hDE:D'=E
 · subst hDE
   rcases hno P with hfP | hfinvP
   ·
    have hordE_nn:0≤S'.ordVal E f:=by
     have hP_le_E:P.1≤E.1:=by
      obtain⟨Q,hQE⟩:=ProjModel.PrimeDiv.exists_closedPt_onDiv S'.toProjModel E
      exact(mapClosedPt_eq_of_onDiv_excDiv S P Q hQE ▸ mapClosedPt_le hdom Q).trans hQE
     exact(dvrOrd_nonneg_iff E.1 hf0).mpr (hP_le_E hfP)
    have hLHS:poleDiv S' f E=0:=by rw[poleDiv_apply];omega
    have hRHS:pullbackDiv S' S (poleDiv S f) E=0:=by
     have hnot:∀W∈(poleDiv S f).support, ¬ P.onDiv W:=fun W hW hPW=>by
      have hne:=Finsupp.mem_support_iff.mp hW;rw[poleDiv_apply] at hne
      have hnn:0≤S.ordVal W f:=(dvrOrd_nonneg_iff W.1 hf0).mpr (hPW hfP)
      omega
     conv_lhs=>rw[←Finsupp.sum_single (poleDiv S f)]
     rw[Finsupp.sum,map_sum,div_finset_sum_apply]
     refine Finset.sum_eq_zero fun W hW=> ?_
     rw[show Finsupp.single W (poleDiv S f W)=poleDiv S f W•Finsupp.single W 1 from by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,Finsupp.smul_apply,
      pullbackDiv_single_of_not_onDiv S P (hnot W hW),
      Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P W).symm,smul_zero]
    rw[hLHS,hRHS]
   ·
    have hnot:∀W∈(zeroDiv S f).support, ¬ P.onDiv W:=fun W hW hPW=>by
     have hne:=Finsupp.mem_support_iff.mp hW;rw[zeroDiv_apply] at hne
     have hnn:0≤S.ordVal W f⁻¹:=(dvrOrd_nonneg_iff W.1 (inv_ne_zero hf0)).mpr (hPW hfinvP)
     rw[ordVal_inv S W hf0] at hnn;omega
    have hzd_pull:pullbackDiv S' S (zeroDiv S f) E=0:=by
     conv_lhs=>rw[←Finsupp.sum_single (zeroDiv S f)]
     rw[Finsupp.sum,map_sum,div_finset_sum_apply]
     refine Finset.sum_eq_zero fun W hW=> ?_
     rw[show Finsupp.single W (zeroDiv S f W)=zeroDiv S f W•Finsupp.single W 1 from by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,Finsupp.smul_apply,
      pullbackDiv_single_of_not_onDiv S P (hnot W hW),
      Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P W).symm,smul_zero]
    have hordE_le:S'.ordVal E f≤0:=by
     have hP_le_E:P.1≤E.1:=by
      obtain⟨Q,hQE⟩:=ProjModel.PrimeDiv.exists_closedPt_onDiv S'.toProjModel E
      exact(mapClosedPt_eq_of_onDiv_excDiv S P Q hQE ▸ mapClosedPt_le hdom Q).trans hQE
     have hnn:0≤S'.ordVal E f⁻¹:=(dvrOrd_nonneg_iff E.1 (inv_ne_zero hf0)).mpr (hP_le_E hfinvP)
     rw[ordVal_inv S' E hf0] at hnn;omega
    have hprin:=principalDiv_eq_zeroDiv_sub_poleDiv S hf0
    have hpull_prin:=pullbackDiv_principalDiv S' S f
    have h1:pullbackDiv S' S (poleDiv S f) E= - S'.ordVal E f:=by
     have hsub:poleDiv S f=zeroDiv S f-S.principalDiv f:=by rw[hprin];abel
     rw[hsub,map_sub,Finsupp.sub_apply,hzd_pull,hpull_prin,S'.principalDiv_apply hf0];ring
    rw[h1,poleDiv_apply];change max 0 (-S'.ordVal E f)= -S'.ordVal E f;omega
 · obtain⟨D,rfl⟩:=exists_strictTransform_preimage_of_ne_excDiv S P hDE
   rw[pullbackDiv_apply_strictTransform S P (poleDiv S f) D,poleDiv_apply,poleDiv_apply,
    ordVal_congr_subalg (strictTransform_val S' S hdom D)]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma inter_poleDiv_strictTransform_eq(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {f:K}(hf0:f≠0)(hno:NoBasePt S f)(D:S.toProjModel.PrimeDiv):
  inter (blowupPoint S P) (poleDiv (blowupPoint S P) f)
   (Finsupp.single (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) 1) =
  inter S (poleDiv S f) (Finsupp.single D 1):=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 rw[poleDiv_blowupPoint_eq_pullbackDiv S P hf0 hno]
 have hst:Finsupp.single (strictTransform S' S hdom D) 1 =
   pullbackDiv S' S (Finsupp.single D 1)-(multAt P.1 (localEq S P D):ℤ)•Finsupp.single (excDiv S P) 1:=by
  rw[blowupPoint_pullback_prime S P D];abel
 rw[hst,map_sub,map_zsmul,inter_pullback S P,inter_pullback_excDiv S P,smul_zero,sub_zero]
theorem exists_smooth_res_preserving_localInter(S:SmoothProjSurface C K)
  (D_j:S.toProjModel.PrimeDiv)(hnoZ:NoBasePt S (zk C K)):
  ∃(S':SmoothProjSurface C K) (hdom:Dominates S'.toProjModel S.toProjModel),
   let D_st:=strictTransform S' S hdom D_j
   IsSmoothCurve S' D_st ∧
   NoBasePt S' (zk C K) ∧
   inter S' (poleDivZ S') (Finsupp.single D_st 1)=inter S (poleDivZ S) (Finsupp.single D_j 1) ∧
   inter S' (canonicalDiv S'+Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
    inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
   (∀(P:S.toProjModel.ClosedPt)(_hPD:P.onDiv D_j),
    ∃(overP:Finset {Q:S'.toProjModel.ClosedPt // Q.onDiv D_st∧mapClosedPt hdom Q=P}),
     (∀(Q:S'.toProjModel.ClosedPt)(hQ:Q.onDiv D_st∧mapClosedPt hdom Q=P),⟨Q,hQ⟩∈overP) ∧
     (∀(a:P.1),a≠0→ S.ordVal D_j a.1=0 →
      ∑Q∈overP,
       (LocalSurface2D7000.localInterLength Q.1.1
        ⟨a.1,(Q.2.2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
        (localEq S' Q.1 D_st):ℤ) =
       (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j):ℤ))):=by
 suffices ∀(n:ℕ) (S:SmoothProjSurface C K) (D_j:S.toProjModel.PrimeDiv),
   totalDelta S D_j≤n→NoBasePt S (zk C K) →
   ∃(S':SmoothProjSurface C K) (hdom:Dominates S'.toProjModel S.toProjModel),
    let D_st:=strictTransform S' S hdom D_j
    IsSmoothCurve S' D_st ∧
    NoBasePt S' (zk C K) ∧
    inter S' (poleDivZ S') (Finsupp.single D_st 1)=inter S (poleDivZ S) (Finsupp.single D_j 1) ∧
    inter S' (canonicalDiv S'+Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
     inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
    (∀(P:S.toProjModel.ClosedPt)(_hPD:P.onDiv D_j),
     ∃(overP:Finset {Q:S'.toProjModel.ClosedPt // Q.onDiv D_st∧mapClosedPt hdom Q=P}),
      (∀(Q:S'.toProjModel.ClosedPt)(hQ:Q.onDiv D_st∧mapClosedPt hdom Q=P),⟨Q,hQ⟩∈overP) ∧
      (∀(a:P.1),a≠0→ S.ordVal D_j a.1=0 →
       ∑Q∈overP,
        (LocalSurface2D7000.localInterLength Q.1.1
         ⟨a.1,(Q.2.2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
         (localEq S' Q.1 D_st):ℤ) =
        (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j):ℤ))) by
  exact this (totalDelta S D_j) S D_j le_rfl hnoZ
 have hbase:∀(S:SmoothProjSurface C K) (D_j:S.toProjModel.PrimeDiv),
   IsSmoothCurve S D_j→NoBasePt S (zk C K) →
   ∃(S':SmoothProjSurface C K) (hdom:Dominates S'.toProjModel S.toProjModel),
    let D_st:=strictTransform S' S hdom D_j
    IsSmoothCurve S' D_st∧NoBasePt S' (zk C K) ∧
    inter S' (poleDivZ S') (Finsupp.single D_st 1)=inter S (poleDivZ S) (Finsupp.single D_j 1) ∧
    inter S' (canonicalDiv S'+Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
     inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
    (∀(P:S.toProjModel.ClosedPt)(_hPD:P.onDiv D_j),
     ∃(overP:Finset {Q:S'.toProjModel.ClosedPt // Q.onDiv D_st∧mapClosedPt hdom Q=P}),
      (∀(Q:S'.toProjModel.ClosedPt)(hQ:Q.onDiv D_st∧mapClosedPt hdom Q=P),⟨Q,hQ⟩∈overP) ∧
      (∀(a:P.1),a≠0→ S.ordVal D_j a.1=0 →
       ∑Q∈overP,
        (LocalSurface2D7000.localInterLength Q.1.1
         ⟨a.1,(Q.2.2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
         (localEq S' Q.1 D_st):ℤ) =
        (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j):ℤ))):=by
  intro S D_j hsm hnoZ
  have hst_eq:strictTransform S S (Dominates.refl S.toProjModel) D_j=D_j:=
   Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) D_j)
  refine⟨S,Dominates.refl S.toProjModel, ?_,hnoZ,by rw[hst_eq],by rw[hst_eq], ?_⟩
  · rwa[hst_eq]
  · intro P hPD
    have hmap_self:mapClosedPt (Dominates.refl S.toProjModel) P=P:=
     mapClosedPt_eq_of_le (Dominates.refl S.toProjModel) le_rfl
    refine⟨{⟨P,hst_eq.symm ▸ hPD,hmap_self⟩}, ?_, ?_⟩
    · intro Q ⟨hQD,hmapQ⟩
      have hQP:Q=P:=by
       have h1:mapClosedPt (Dominates.refl S.toProjModel) Q=Q:=
        mapClosedPt_eq_of_le (Dominates.refl S.toProjModel) le_rfl
       exact h1.symm.trans hmapQ
      subst hQP;exact Finset.mem_singleton_self _
    · intro a _ _
      rw[Finset.sum_singleton]
      exact congr_arg (fun D=>(LocalSurface2D7000.localInterLength P.1 a (localEq S P D):ℤ)) hst_eq
 intro n
 induction n with
 | zero=>
  intro S D_j h0 hnoZ
  have hsm:IsSmoothCurve S D_j:=fun P hP=>by
   apply multAt_eq_one_of_deltaLocal_eq_zero S D_j P hP
   by_contra hd_ne0
   have hmem:P∈(finite_singular_pts S D_j).toFinset:=
    (finite_singular_pts S D_j).mem_toFinset.mpr ⟨hP,hd_ne0⟩
   have hle:deltaLocal S D_j P hP≤totalDelta S D_j:=by
    unfold totalDelta
    have hterm:=Finset.single_le_sum
     (f:=fun Q:S.toProjModel.ClosedPt=>if hQ:Q.onDiv D_j then deltaLocal S D_j Q hQ else 0)
     (fun _ _=>Nat.zero_le _) hmem
    rwa[dite_eq_left hP] at hterm
   omega
  exact hbase S D_j hsm hnoZ
 | succ k ih=>
  intro S D_j hle hnoZ
  by_cases hsm:IsSmoothCurve S D_j
  · exact hbase S D_j hsm hnoZ
  · unfold IsSmoothCurve at hsm;push Not at hsm
    obtain⟨P₀,hP₀,hne1⟩:=hsm
    have hpos:1≤ multAt P₀.1 (localEq S P₀ D_j):=
     (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S P₀ D_j)).mpr
      (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P₀ D_j hP₀ ▸ (primeDiv_comap_height_one S P₀ D_j hP₀).1).ne_top
       (Ideal.subset_span rfl))
    have hm2:2≤ multAt P₀.1 (localEq S P₀ D_j):=by omega
    let S₁:=blowupPoint S P₀
    let hdom₁:=blowupPoint_dominates S P₀
    let D₁:=strictTransform S₁ S hdom₁ D_j
    have hdrop_delta:totalDelta S₁ D₁≤k:=by
     dsimp only[S₁,hdom₁,D₁];have:=totalDelta_blowup_lt S D_j P₀ hP₀ hm2;omega
    have hnoZ₁:NoBasePt S₁ (zk C K):=noBasePt_blowupPoint S P₀ hnoZ
    obtain⟨S',hdom₂,hsm',hnoZ',hB',hadj',hover₂⟩:=ih S₁ D₁ hdrop_delta hnoZ₁
    let hdom:Dominates S'.toProjModel S.toProjModel:=Dominates.trans hdom₂ hdom₁
    have hD_eq:strictTransform S' S hdom D_j=strictTransform S' S₁ hdom₂ D₁:=
     Subtype.ext ((strictTransform_val S' S hdom D_j).trans
      ((strictTransform_val S₁ S hdom₁ D_j).symm.trans (strictTransform_val S' S₁ hdom₂ D₁).symm))
    have hmap_comp:∀Q:S'.toProjModel.ClosedPt,
      mapClosedPt hdom Q=mapClosedPt hdom₁ (mapClosedPt hdom₂ Q):=fun Q=>
     mapClosedPt_eq_of_le hdom ((mapClosedPt_le hdom₁ _).trans (mapClosedPt_le hdom₂ Q))
    refine⟨S',hdom,hD_eq ▸ hsm',hnoZ', ?_, ?_, ?_⟩
    · rw[hD_eq,hB', ←poleDiv_z0_eq S₁, ←poleDiv_z0_eq S]
      exact inter_poleDiv_strictTransform_eq S P₀ zk_ne_zero hnoZ D_j
    · rw[hD_eq]
      have hdrop:=blowup_adjunction_drop S P₀ D_j
      have hm_nn:(0:ℤ)≤(multAt P₀.1 (localEq S P₀ D_j):ℤ)*((multAt P₀.1 (localEq S P₀ D_j):ℤ)-1):=by
       have:(1:ℤ)≤(multAt P₀.1 (localEq S P₀ D_j):ℤ):=by exact_mod_cast hpos
       nlinarith
      linarith
    · intro P hPD
      by_cases hPP₀:P=P₀
      · subst P
        let over₁:=(finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).toFinset
        have hstep2:∀R:{R // R∈over₁},
          ∃overR:Finset {Q:S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S₁ hdom₂ D₁)∧mapClosedPt hdom₂ Q=R.1},
           (∀(Q:S'.toProjModel.ClosedPt)(hQ:Q.onDiv (strictTransform S' S₁ hdom₂ D₁)∧mapClosedPt hdom₂ Q=R.1),⟨Q,hQ⟩∈overR) ∧
           (∀(a:R.1.1),a≠0→ S₁.ordVal D₁ a.1=0 →
            ∑Q∈overR,(LocalSurface2D7000.localInterLength Q.1.1
             ⟨a.1,(Q.2.2 ▸ mapClosedPt_le hdom₂ Q.1) a.2⟩
             (localEq S' Q.1 (strictTransform S' S₁ hdom₂ D₁)):ℤ) =
            (LocalSurface2D7000.localInterLength R.1.1 a (localEq S₁ R.1 D₁):ℤ)):=fun R=>
         hover₂ R.1 ((finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mp R.2).1
        let liftQ:∀R:{R // R∈over₁},
          {Q:S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S₁ hdom₂ D₁)∧mapClosedPt hdom₂ Q=R.1} →
          {Q:S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S hdom D_j)∧mapClosedPt hdom Q=P₀}:=
         fun R Q=>⟨Q.1,hD_eq.symm ▸ Q.2.1,by
          rw[hmap_comp,Q.2.2]
          exact mapClosedPt_eq_of_onDiv_excDiv S P₀ R.1
           ((finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mp R.2).2⟩
        let overP:Finset {Q:S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S hdom D_j)∧mapClosedPt hdom Q=P₀}:=
         over₁.attach.biUnion fun R=>((hstep2 R).choose).image (liftQ R)
        refine⟨overP, ?_, ?_⟩
        · intro Q ⟨hQD',hQmap⟩
          let R:=mapClosedPt hdom₂ Q
          have hR_map:mapClosedPt hdom₁ R=P₀:=(hmap_comp Q).symm.trans hQmap
          have hR_D₁:R.onDiv D₁:=by
           change R.1≤D₁.1;rw[←strictTransform_val S' S₁ hdom₂ D₁]
           exact(mapClosedPt_le hdom₂ Q).trans (hD_eq ▸ hQD')
          have hR_E:R.onDiv (excDiv S P₀):=by
           have hP_le:P₀.1≤R.1:=hR_map ▸ mapClosedPt_le hdom₁ R
           have hdomPR:ProjModel.IsDominatedBy P₀.1 R.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P₀ R hP_le
           obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P₀.1)
           obtain⟨j,m',hm',hR_eq⟩:=R.2
           have hj_le:(blowupPointModel S P₀).affineChart j≤R.1:=
            hR_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P₀).affineChart j) m' hm'.isPrime
           obtain⟨_,hR_loc⟩:=R.eq_locSubalgebra_of_le j hj_le
           rcases blowupPointModel_over_P_eq_chart_loc S P₀ hmax R.1 hdomPR j hj_le hR_loc with
            ⟨_,hu_in,hEq⟩ | ⟨_,hv_in,hEq⟩
           · change R.1≤(excDiv S P₀).1;rw[excDiv_val_eq_excDVR S P₀ hmax,hEq]
             rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h),rfl⟩
           · have hmax':maximalIdeal P₀.1=Ideal.span ({v,u}:Set P₀.1):=by rw[hmax,Set.pair_comm]
             change R.1≤(excDiv S P₀).1;rw[excDiv_val_eq_excDVR S P₀ hmax',hEq]
             rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h),rfl⟩
          have hR_mem:R∈over₁:=(finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mpr ⟨hR_D₁,hR_E⟩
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
           exact Q₁.2.2.symm.trans ((congr_arg (mapClosedPt hdom₂) hQ12).trans Q₂.2.2)
          rw[Finset.sum_biUnion hdisj]
          have hstep1:=sum_localInterLength_blowupPoint S P₀ D_j hPD ha0 ha_ord
          rw[←hstep1]
          refine Finset.sum_congr rfl fun R _=> ?_
          have hinj:Function.Injective (liftQ R):=fun Q₁ Q₂ h=>Subtype.ext (congr_arg (fun x=>x.1) h)
          rw[Finset.sum_image (fun _ _ _ _ h=>hinj h)]
          let aR:R.1.1:=⟨a.1,(mapClosedPt_eq_of_onDiv_excDiv S P₀ R.1
           ((finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mp R.2).2 ▸
            mapClosedPt_le hdom₁ R.1) a.2⟩
          have haR0:aR≠0:=fun h=>ha0 (Subtype.ext (congr_arg (fun x=>x.1) h))
          have haR_ord:S₁.ordVal D₁ aR.1=0:=by
           rw[ordVal_congr_subalg (strictTransform_val S₁ S hdom₁ D_j)];exact ha_ord
          have h2:=(hstep2 R).choose_spec.2 aR haR0 haR_ord
          rw[←h2]
          refine Finset.sum_congr rfl fun Q _=> ?_
          dsimp only[liftQ];congr 1
          exact congr_arg (LocalSurface2D7000.localInterLength Q.1.1 _) (by rw[hD_eq])
      ·
       obtain⟨R₀,hR₀_eq⟩:=(blowupPoint_iso_off_pt S P₀ P hPP₀).2
       have hR₀_map:mapClosedPt hdom₁ R₀=P:=mapClosedPt_eq_of_le hdom₁ (hR₀_eq ▸ le_rfl)
       have hR₀_D₁:R₀.onDiv D₁:=by
        change R₀.1≤D₁.1;rw[hR₀_eq,strictTransform_val S₁ S hdom₁ D_j];exact hPD
       obtain⟨overR,hoverR_all,hoverR_sum⟩:=hover₂ R₀ hR₀_D₁
       let liftQ:{Q:S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S₁ hdom₂ D₁)∧mapClosedPt hdom₂ Q=R₀} →
         {Q:S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S hdom D_j)∧mapClosedPt hdom Q=P}:=
        fun Q=>⟨Q.1,hD_eq.symm ▸ Q.2.1,by rw[hmap_comp,Q.2.2,hR₀_map]⟩
       refine⟨overR.image liftQ, ?_, ?_⟩
       · intro Q ⟨hQD',hQmap⟩
         have hR_eq:mapClosedPt hdom₂ Q=R₀:=by
          have hmap1:mapClosedPt hdom₁ (mapClosedPt hdom₂ Q)=P:=(hmap_comp Q).symm.trans hQmap
          have h1:=(blowupPoint_iso_off_pt S P₀ P hPP₀).1 (mapClosedPt hdom₂ Q) (hmap1 ▸ mapClosedPt_le hdom₁ _)
          exact Subtype.ext (h1.trans hR₀_eq.symm)
         exact Finset.mem_image.mpr ⟨⟨Q,hD_eq ▸ hQD',hR_eq⟩,hoverR_all Q ⟨hD_eq ▸ hQD',hR_eq⟩,Subtype.ext rfl⟩
       · intro a ha0 ha_ord
         have hinj:Function.Injective liftQ:=fun Q₁ Q₂ h=>Subtype.ext (congr_arg (fun x=>x.1) h)
         rw[Finset.sum_image (fun _ _ _ _ h=>hinj h)]
         let aR:R₀.1:=⟨a.1,hR₀_eq.symm ▸ a.2⟩
         have haR0:aR≠0:=fun h=>ha0 (Subtype.ext (show a.1=0 from congr_arg Subtype.val h))
         have haR_ord:S₁.ordVal D₁ aR.1=0:=by
          rw[ordVal_congr_subalg (strictTransform_val S₁ S hdom₁ D_j)];exact ha_ord
         have h2:=hoverR_sum aR haR0 haR_ord
         have hlen_eq:LocalSurface2D7000.localInterLength R₀.1 aR (localEq S₁ R₀ D₁) =
           LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j):=by
          have hlen_congr:∀(A B:Subalgebra C K) (hAB:A=B) (I₁:Ideal A) (I₂:Ideal B),
            (∀x:K,(∃h:x∈A,(⟨x,h⟩:A)∈I₁)↔(∃h:x∈B,(⟨x,h⟩:B)∈I₂)) →
            Module.length A (A ⧸ I₁)=Module.length B (B ⧸ I₂):=by
           intro A B hAB;subst hAB;intro I₁ I₂ hiff
           have hI:I₁=I₂:=by
            ext ⟨x,hx⟩;constructor
            · intro h1;obtain⟨_,h2⟩:=(hiff x).mp ⟨hx,h1⟩;exact h2
            · intro h2;obtain⟨_,h1⟩:=(hiff x).mpr ⟨hx,h2⟩;exact h1
           rw[hI]
          unfold LocalSurface2D7000.localInterLength
          apply congr_arg ENat.toNat
          apply hlen_congr R₀.1 P.1 hR₀_eq
          have hD1:D₁.1=D_j.1:=strictTransform_val S₁ S hdom₁ D_j
          have hmem_D_iff:∀x:K,(∃h:x∈R₀.1,(⟨x,h⟩:R₀.1)∈Ideal.span ({localEq S₁ R₀ D₁}:Set R₀.1))↔
            (∃h:x∈P.1,(⟨x,h⟩:P.1)∈Ideal.span ({localEq S P D_j}:Set P.1)):=by
           intro x
           rw[←localEq_span_of_onDiv S₁ R₀ D₁ hR₀_D₁, ←localEq_span_of_onDiv S P D_j hPD]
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
          rw[PointBlowup7000.span_pair_eq_sup,PointBlowup7000.span_pair_eq_sup]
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
         exact congr_arg (LocalSurface2D7000.localInterLength Q.1.1 _) (by rw[hD_eq])
theorem separable_horizontal_contact{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  {D_j:S.toProjModel.PrimeDiv}(hDj_supp:D_j∈(horizDifferent S).support)
  (hDj_z0:S.ordVal D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0)
  (hzbar_nc:IsLocalRing.residue D_j.1 ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_z:FiniteDimensional (RatFunc C) (LxOf hzbar_nc))
  (hsep_z:Algebra.IsSeparable (RatFunc C) (LxOf hzbar_nc))
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (hunr:∀i∈I,IsUnramifiedShift S (z i)):
  ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   inter S (Finsupp.single D_j 1) (differentDiv S+redHorizDifferent S):=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(ratFuncHomOfTrans hzbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((ratFuncHomOfTrans hzbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c =
   algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
    (algebraMap C (CurveRR7000.InftyRing C) c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
   ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_z
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_z
 obtain⟨S',hdom,hsm',hnoZ',hB',hadj',hover⟩:=exists_smooth_res_preserving_localInter S D_j hnoZ
 let D_st:=strictTransform S' S hdom D_j
 have hD_val:D_st.1=D_j.1:=strictTransform_val S' S hdom D_j
 have hplace_bij_aux:∀(D':S'.toProjModel.PrimeDiv) (hD:D'.1=D_j.1),IsSmoothCurve S' D' →
   ∃e:{Q:S'.toProjModel.ClosedPt // Q.onDiv D'} ≃ CurveRR7000.Place C L,
    ∀(Q:{Q:S'.toProjModel.ClosedPt // Q.onDiv D'}) (a:Q.1.1),
     a≠0→ S'.ordVal D' a.1=0 →
     (LocalSurface2D7000.localInterLength Q.1.1 a (localEq S' Q.1 D'):ℤ) =
      CurveRR7000.Place.ord C L (e Q) (IsLocalRing.residue D_j.1 ⟨a.1,hD ▸ Q.2 a.2⟩):=by
  intro D' hD hsmD
  cases D' with
  | mk R' hR'=>
   dsimp only at hD;subst hD
   obtain⟨e,_,hlen⟩:=SmoothAdjunction7000.smooth_place_bijection S' ⟨D_j.1,hR'⟩ hsmD
   exact⟨e,hlen⟩
 obtain⟨e,he_len⟩:=hplace_bij_aux D_st hD_val hsm'
 have hBD_eq:inter S (poleDivZ S) (Finsupp.single D_j 1)=(Module.finrank (RatFunc C) L:ℤ):=by
  obtain⟨hzbar_nc',_,hdeg_z⟩:=inter_poleDiv_single_horiz_eq_finrank S (BranchContactCore7000.zk_notMem_range (C:=C) (K:=K))
   hnoZ hDj_z0 hDj_zhoriz
  rw[poleDiv_z0_eq S] at hdeg_z
  exact hdeg_z
 have hdeg_diff:CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L) =
   2*(CurveRR7000.genus C L:ℤ)-2+2*inter S (poleDivZ S) (Finsupp.single D_j 1):=by
  rw[hBD_eq]
  exact CurveRR7000.riemannHurwitz_different C L
 have hDj_ne_C:∀i∈I,D_j≠C_i i:=fun i hi hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[horizDifferent_apply] at hne
  rw[ratLiftGraph_inter_B_eq_zero hnoZ (hG i hi),ite_eq_right (by omega)] at hne;exact hne rfl
 have hDj_R_pos:1≤differentDiv S D_j:=by
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[horizDifferent_apply] at hne
  have hnn:=div_nonneg_apply (differentDiv_nonneg S) D_j
  by_cases hB:0< inter S (poleDivZ S) (Finsupp.single D_j 1)
  · rw[ite_eq_left hB] at hne;omega
  · rw[ite_eq_right hB] at hne;exact(hne rfl).elim
 have hper_i:∀i∈I,
   ∃V_i:Finset (CurveRR7000.Place C L),
    (∀v∈V_i,1≤CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i))) ∧
    inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
     ∑v∈V_i,CurveRR7000.diffDiv C L v:=by
  intro i hi
  have hne:D_j≠C_i i:=hDj_ne_C i hi
  let pts:=(finite_common_closedPt S hne).toFinset
  have hper_P:∀P:{P // P∈pts},
    ∃V_P:Finset (CurveRR7000.Place C L),
     (∀v∈V_P,1≤CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i)) ∧
      mapClosedPt hdom (e.symm v).1=P.1) ∧
     (localInter S P.1 D_j (C_i i):ℤ)≤ ∑v∈V_P,CurveRR7000.diffDiv C L v:=by
   intro P
   obtain⟨hPD,hPC⟩:=(finite_common_closedPt S hne).mem_toFinset.mp P.2
   obtain⟨x,hx_form,hmax⟩:=ratLiftGraph_local_x_param hnoX (hG i hi) P.1 hPC
   have hRC0:differentDiv S (C_i i)=0:=isUnramifiedShift_differentDiv_zero (hG i hi) (hunr i hi)
   obtain⟨_,hderZ_u_ne0,hinv_mem,hord_R,g,hg_val,hDu_g,hDu_eq,_⟩:=
    ratLiftGraph_unramified_local_eq hnoZ (hG i hi) hRC0 P.1 hPC hx_form hmax
   set u:P.1.1:=localEq S P.1 (C_i i)
   have hg_mP:g∈maximalIdeal P.1.1:=by
    have hrP_ord:1≤S.ordVal D_j (derZ C K u.1)⁻¹:=by rw[hord_R D_j hPD];exact hDj_R_pos
    have hrP_m:(⟨(derZ C K u.1)⁻¹,hinv_mem⟩:P.1.1)∈maximalIdeal P.1.1:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
     have hpos:0<S.ordVal D_j (derZ C K u.1)⁻¹:=by omega
     have hne0:(derZ C K u.1)⁻¹≠0:=inv_ne_zero hderZ_u_ne0
     exact(IsLocalRing.mem_maximalIdeal _).mp ((dvrOrd_pos_iff D_j.1 hne0).mp hpos).2
      (hu.map (Subalgebra.inclusion hPD).toRingHom)
    have hu_m:u∈maximalIdeal P.1.1:=hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hgeq:g=⟨(derZ C K u.1)⁻¹,hinv_mem⟩-u*⟨derZ C K g.1/derZ C K u.1,hDu_g⟩:=
     Subtype.ext (by change g.1=(derZ C K u.1)⁻¹-u.1*(derZ C K g.1/derZ C K u.1);linear_combination -hDu_eq)
    rw[hgeq];exact(maximalIdeal P.1.1).sub_mem hrP_m ((maximalIdeal P.1.1).mul_mem_right _ hu_m)
   have hu_ne0:u≠0:=localEq_ne_zero S P.1 (C_i i)
   have hu_ordD:S.ordVal D_j u.1=0:=ordVal_localEq_ne S P.1 hPD hne.symm
   have hg_ne0:g≠0:=fun h0=>by
    have h0':g.1=0:=congr_arg Subtype.val h0
    exact zk_sub_const_ne_zero (z i) (by rw[hg_val,h0',mul_zero])
   have hg_ordD:S.ordVal D_j g.1=0:=by
    have h1:S.ordVal D_j (zk C K-algebraMap C K (z i))=S.ordVal D_j u.1+S.ordVal D_j g.1:=by
     rw[hg_val,ordVal_mul S D_j (fun h=>hu_ne0 (Subtype.ext h)) (fun h=>hg_ne0 (Subtype.ext h))]
    rw[hDj_zhoriz (z i),hu_ordD,zero_add] at h1;exact h1.symm
   obtain⟨overP,hoverP_all,hoverP_sum⟩:=hover P.1 hPD
   let toV:{Q:S'.toProjModel.ClosedPt // Q.onDiv D_st∧mapClosedPt hdom Q=P.1}→ CurveRR7000.Place C L:=
    fun Q=>e ⟨Q.1,Q.2.1⟩
   have htoV_inj:Function.Injective toV:=fun Q₁ Q₂ h=>
    Subtype.ext (congr_arg (fun x=>x.1) (e.injective h))
   refine⟨overP.image toV, ?_, ?_⟩
   · intro v hv
     obtain⟨Q,_,rfl⟩:=Finset.mem_image.mp hv
     have hP_le_Q:P.1.1≤Q.1.1:=
      (le_of_eq (congr_arg (fun x=>x.1) Q.2.2).symm).trans (mapClosedPt_le hdom Q.1)
     have hdomPQ:ProjModel.IsDominatedBy P.1.1 Q.1.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P.1 Q.1 hP_le_Q
     let uQ:Q.1.1:=⟨u.1,hP_le_Q u.2⟩
     let gQ:Q.1.1:=⟨g.1,hP_le_Q g.2⟩
     let zQ:Q.1.1:=⟨zk C K-algebraMap C K (z i),hP_le_Q (P.1.1.mul_mem u.2 g.2 |> fun h=>hg_val.symm ▸ h)⟩
     have hzQ_ne0:zQ≠0:=fun h=>zk_sub_const_ne_zero (z i) (congr_arg Subtype.val h)
     have hzQ_ord0:S'.ordVal D_st zQ.1=0:=by rw[ordVal_congr_subalg hD_val];exact hDj_zhoriz (z i)
     have hgQ_mQ:gQ∈maximalIdeal Q.1.1:=hdomPQ.2 g hg_mP
     have hzQ_mQ:zQ∈maximalIdeal Q.1.1:=by
      have heq:zQ=uQ*gQ:=Subtype.ext hg_val
      rw[heq];exact(maximalIdeal Q.1.1).mul_mem_left uQ hgQ_mQ
     have hlen_zQ:1≤LocalSurface2D7000.localInterLength Q.1.1 zQ (localEq S' Q.1 D_st):=by
      have hI_le:Ideal.span ({zQ,localEq S' Q.1 D_st}:Set Q.1.1)≤ maximalIdeal Q.1.1:=by
       rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       exact⟨hzQ_mQ,IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' Q.1 D_st Q.2.1 ▸ (primeDiv_comap_height_one S' Q.1 D_st Q.2.1).1).ne_top
        (Ideal.subset_span rfl)⟩
      have hcop:∀(p:Ideal Q.1.1) [p.IsPrime],p.height=1→ ¬ (zQ∈p∧localEq S' Q.1 D_st∈p):=
       coprime_localEq_of_ordVal_zero S' D_st Q.2.1 hzQ_ne0 hzQ_ord0
      have hne_top:Ideal.span ({zQ,localEq S' Q.1 D_st}:Set Q.1.1)≠ ⊤ := fun htop=>
       (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ,localEq S' Q.1 D_st}:Set Q.1.1))≠ ⊤ :=
       LocalSurface2D7000.length_quotient_span_pair_ne_top hzQ_ne0 hcop
      have hnt:Nontrivial (Q.1.1 ⧸ Ideal.span ({zQ,localEq S' Q.1 D_st}:Set Q.1.1)):=
       Ideal.Quotient.nontrivial_iff.mpr hne_top
      have hne0:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ,localEq S' Q.1 D_st}:Set Q.1.1))≠0:=
       ne_of_gt (Module.length_pos_iff.mpr hnt)
      have htoNat:(Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ,localEq S' Q.1 D_st}:Set Q.1.1))).toNat≠0:=
       fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      unfold LocalSurface2D7000.localInterLength;omega
     have hord_zQ:=he_len ⟨Q.1,Q.2.1⟩ zQ hzQ_ne0 hzQ_ord0
     dsimp only at hord_zQ
     have hzk_in:zk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)
     have hres_eq:IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩ =
       algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i):=by
      have h1:algebraMap (RatFunc C) L RatFunc.X =
        IsLocalRing.residue D_j.1 ⟨zk C K,hzk_in⟩:=by
       change ratFuncHomOfTrans hzbar_nc RatFunc.X=_
       exact ratFuncHomOfTrans_X hzbar_nc
      rw[h1]
      change IsLocalRing.residue D_j.1 (⟨zk C K,hzk_in⟩-algebraMap C D_j.1 (z i))=_
      rw[map_sub];rfl
     rw[hres_eq] at hord_zQ
     have hlen_zQ_Z:(1:ℤ)≤(LocalSurface2D7000.localInterLength Q.1.1 zQ (localEq S' Q.1 D_st):ℤ):=
      by exact_mod_cast hlen_zQ
     refine⟨by dsimp only[toV];omega, ?_⟩
     dsimp only[toV];rw[e.symm_apply_apply];exact Q.2.2
   · rw[Finset.sum_image (fun _ _ _ _ h=>htoV_inj h)]
     have hloc_comm:(localInter S P.1 D_j (C_i i):ℤ) =
       (LocalSurface2D7000.localInterLength P.1.1 u (localEq S P.1 D_j):ℤ):=by
      unfold localInter;rw[LocalSurface2D7000.localInterLength_comm]
     rw[hloc_comm, ←hoverP_sum u hu_ne0 hu_ordD]
     refine Finset.sum_le_sum fun Q _=> ?_
     have hP_le_Q:P.1.1≤Q.1.1:=
      (le_of_eq (congr_arg (fun x=>x.1) Q.2.2).symm).trans (mapClosedPt_le hdom Q.1)
     have hdomPQ:ProjModel.IsDominatedBy P.1.1 Q.1.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P.1 Q.1 hP_le_Q
     let uQ:Q.1.1:=⟨u.1,hP_le_Q u.2⟩
     let gQ:Q.1.1:=⟨g.1,hP_le_Q g.2⟩
     let zQ:Q.1.1:=⟨zk C K-algebraMap C K (z i),hP_le_Q (hg_val.symm ▸ P.1.1.mul_mem u.2 g.2)⟩
     have huQ0:uQ≠0:=fun h=>hu_ne0 (Subtype.ext (show u.1=0 from congr_arg Subtype.val h))
     have hgQ0:gQ≠0:=fun h=>hg_ne0 (Subtype.ext (show g.1=0 from congr_arg Subtype.val h))
     have hzQ0:zQ≠0:=fun h=>zk_sub_const_ne_zero (z i) (congr_arg Subtype.val h)
     have huQ_ord:S'.ordVal D_st uQ.1=0:=by rw[ordVal_congr_subalg hD_val];exact hu_ordD
     have hgQ_ord:S'.ordVal D_st gQ.1=0:=by rw[ordVal_congr_subalg hD_val];exact hg_ordD
     have hzQ_ord:S'.ordVal D_st zQ.1=0:=by rw[ordVal_congr_subalg hD_val];exact hDj_zhoriz (z i)
     have hord_u:=he_len ⟨Q.1,Q.2.1⟩ uQ huQ0 huQ_ord
     have hord_g:=he_len ⟨Q.1,Q.2.1⟩ gQ hgQ0 hgQ_ord
     have hord_z:=he_len ⟨Q.1,Q.2.1⟩ zQ hzQ0 hzQ_ord
     dsimp only at hord_u hord_g hord_z
     have hgQ_pos:1≤LocalSurface2D7000.localInterLength Q.1.1 gQ (localEq S' Q.1 D_st):=by
      have hgQ_mQ:gQ∈maximalIdeal Q.1.1:=hdomPQ.2 g hg_mP
      have hI_le:Ideal.span ({gQ,localEq S' Q.1 D_st}:Set Q.1.1)≤ maximalIdeal Q.1.1:=by
       rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       exact⟨hgQ_mQ,IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' Q.1 D_st Q.2.1 ▸ (primeDiv_comap_height_one S' Q.1 D_st Q.2.1).1).ne_top
        (Ideal.subset_span rfl)⟩
      have hcop:∀(p:Ideal Q.1.1) [p.IsPrime],p.height=1→ ¬ (gQ∈p∧localEq S' Q.1 D_st∈p):=
       coprime_localEq_of_ordVal_zero S' D_st Q.2.1 hgQ0 hgQ_ord
      have hne_top:Ideal.span ({gQ,localEq S' Q.1 D_st}:Set Q.1.1)≠ ⊤ := fun htop=>
       (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ,localEq S' Q.1 D_st}:Set Q.1.1))≠ ⊤ :=
       LocalSurface2D7000.length_quotient_span_pair_ne_top hgQ0 hcop
      have hnt:Nontrivial (Q.1.1 ⧸ Ideal.span ({gQ,localEq S' Q.1 D_st}:Set Q.1.1)):=
       Ideal.Quotient.nontrivial_iff.mpr hne_top
      have hne0:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ,localEq S' Q.1 D_st}:Set Q.1.1))≠0:=
       ne_of_gt (Module.length_pos_iff.mpr hnt)
      have htoNat:(Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ,localEq S' Q.1 D_st}:Set Q.1.1))).toNat≠0:=
       fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      unfold LocalSurface2D7000.localInterLength;omega
     have hres_u0:IsLocalRing.residue D_j.1 ⟨uQ.1,hD_val ▸ Q.2.1 uQ.2⟩≠0:=fun h0=>by
      have hpos:0<S.ordVal D_j u.1:=
       (dvrOrd_pos_iff D_j.1 (fun h=>hu_ne0 (Subtype.ext h))).mpr ⟨hD_val ▸ Q.2.1 uQ.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
     have hres_g0:IsLocalRing.residue D_j.1 ⟨gQ.1,hD_val ▸ Q.2.1 gQ.2⟩≠0:=fun h0=>by
      have hpos:0<S.ordVal D_j g.1:=
       (dvrOrd_pos_iff D_j.1 (fun h=>hg_ne0 (Subtype.ext h))).mpr ⟨hD_val ▸ Q.2.1 gQ.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
     have hres_mul:IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩ =
       IsLocalRing.residue D_j.1 ⟨uQ.1,hD_val ▸ Q.2.1 uQ.2⟩ *
        IsLocalRing.residue D_j.1 ⟨gQ.1,hD_val ▸ Q.2.1 gQ.2⟩:=by
      rw[←map_mul];congr 1;exact Subtype.ext hg_val
     have hord_add:CurveRR7000.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩) =
       CurveRR7000.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨uQ.1,hD_val ▸ Q.2.1 uQ.2⟩) +
       CurveRR7000.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨gQ.1,hD_val ▸ Q.2.1 gQ.2⟩):=by
      rw[hres_mul];exact CurveRR7000.Place.ord_mul C L (toV Q) hres_u0 hres_g0
     have hzk_in:zk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)
     have hres_z_eq:IsLocalRing.residue D_j.1 ⟨zQ.1,hD_val ▸ Q.2.1 zQ.2⟩ =
       algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i):=by
      have h1:algebraMap (RatFunc C) L RatFunc.X =
        IsLocalRing.residue D_j.1 ⟨zk C K,hzk_in⟩:=
       ratFuncHomOfTrans_X hzbar_nc
      rw[h1];change IsLocalRing.residue D_j.1 (⟨zk C K,hzk_in⟩-algebraMap C D_j.1 (z i))=_
      rw[map_sub];rfl
     have hgQ_pos_Z:(1:ℤ)≤(LocalSurface2D7000.localInterLength Q.1.1 gQ (localEq S' Q.1 D_st):ℤ):=
      by exact_mod_cast hgQ_pos
     have hdiff_ge:=(diffDiv_ge_ord_sub_one (C:=C) (L:=L) (toV Q)).1 (z i) (by
      dsimp only[toV] at hord_add ⊢;rw[←hres_z_eq];omega)
     rw[←hres_z_eq] at hdiff_ge
     change (LocalSurface2D7000.localInterLength Q.1.1 uQ (localEq S' Q.1 D_st):ℤ)≤_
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
    rw[Finset.sum_biUnion hdisjP,inter_single_single S D_j (C_i i),one_mul,one_mul,primeInter_of_ne S hne]
    unfold primeInterDistinct;rw[dite_eq_right hne,Nat.cast_sum, ←Finset.sum_attach pts]
    exact Finset.sum_le_sum fun P _=>(hper_P P).choose_spec.2
 let V_all:Finset (CurveRR7000.Place C L):=I.attach.biUnion fun i=>(hper_i i.1 i.2).choose
 have hdisjI:(I.attach:Set {i // i∈I}).PairwiseDisjoint (fun i=>(hper_i i.1 i.2).choose):=by
  intro i _ j _ hne
  change Disjoint ((hper_i i.1 i.2).choose) ((hper_i j.1 j.2).choose)
  rw[Finset.disjoint_left];intro v hvi hvj
  have hzi:1≤CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1)):=
   (hper_i i.1 i.2).choose_spec.1 v hvi
  have hzj:1≤CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1)):=
   (hper_i j.1 j.2).choose_spec.1 v hvj
  have hz_ne:z i.1≠z j.1:=fun h=>hne (Subtype.ext (hz_inj i.2 j.2 h))
  have hne_i:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1)≠0:=by
   intro h0
   have h1:algebraMap (RatFunc C) L RatFunc.X=algebraMap C L (z i.1):=sub_eq_zero.mp h0
   exact hzbar_nc ⟨z i.1,(ratFuncHomOfTrans_X hzbar_nc).symm.trans h1 |>.symm⟩
  have hne_j:algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1)≠0:=by
   intro h0
   have h1:algebraMap (RatFunc C) L RatFunc.X=algebraMap C L (z j.1):=sub_eq_zero.mp h0
   exact hzbar_nc ⟨z j.1,(ratFuncHomOfTrans_X hzbar_nc).symm.trans h1 |>.symm⟩
  have hvi_lt:CurveRR7000.Place.val C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1))<1:=by
   rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v hne_i, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
  have hvj_lt:CurveRR7000.Place.val C L v (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1))<1:=by
   rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v hne_j, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
  have hdiff_lt:CurveRR7000.Place.val C L v (algebraMap C L (z j.1-z i.1))<1:=by
   have hrew:algebraMap C L (z j.1-z i.1) =
     (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z i.1)) -
     (algebraMap (RatFunc C) L RatFunc.X-algebraMap C L (z j.1)):=by rw[map_sub];ring
   rw[hrew];exact(Valuation.map_sub _ _ _).trans_lt (max_lt hvi_lt hvj_lt)
  rw[CurveRR7000.Place.val_algebraMap_F C L v (sub_ne_zero.mpr hz_ne.symm)] at hdiff_lt
  exact lt_irrefl 1 hdiff_lt
 have hsum_le_diff: ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L):=by
  calc ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1)
    = ∑i∈I.attach,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i.1) 1):=(Finset.sum_attach I _).symm
   _≤ ∑i∈I.attach, ∑v∈(hper_i i.1 i.2).choose,CurveRR7000.diffDiv C L v:=
      Finset.sum_le_sum fun i _=>(hper_i i.1 i.2).choose_spec.2
   _= ∑v∈V_all,CurveRR7000.diffDiv C L v:=(Finset.sum_biUnion hdisjI).symm
   _≤ ∑v∈V_all ∪ (CurveRR7000.diffDiv C L).support,CurveRR7000.diffDiv C L v:=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _=>CurveRR7000.diffDiv_nonneg C L v)
   _=CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L):=by
      unfold CurveRR7000.Divisor.deg;rw[Finsupp.sum]
      rw[←Finset.sum_subset Finset.subset_union_right (fun v _ hnot=>by
       rw[Finsupp.notMem_support_iff.mp hnot])]
      refine Finset.sum_congr rfl fun v _=>by
       rw[CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v,Nat.cast_one,mul_one]
 have hdef_nn:0≤adjunctionDefect S D_j:=adjunctionDefect_nonneg S D_j
 unfold adjunctionDefect at hdef_nn
 have hAD_nn:0≤ inter S (poleDivX S) (Finsupp.single D_j 1):=by
  rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
 have hDsub_nn:0≤ inter S (Finsupp.single D_j 1) (redHorizDifferent S-Finsupp.single D_j 1):=by
  have heff:0≤redHorizDifferent S-Finsupp.single D_j 1:=fun W=>by
   rw[Finsupp.zero_apply,Finsupp.sub_apply,redHorizDifferent_apply]
   by_cases hW:W=D_j
   · subst hW;rw[ite_eq_left hDj_supp,Finsupp.single_eq_same];omega
   · rw[Finsupp.single_eq_of_ne hW];split_ifs<;>omega
  have hdisj:Disjoint (Finsupp.single D_j (1:ℤ)).support (redHorizDifferent S-Finsupp.single D_j 1).support:=
   Finset.disjoint_of_subset_left Finsupp.support_single_subset
    (Finset.disjoint_singleton_left.mpr fun hmem=>by
     have hne:=Finsupp.mem_support_iff.mp hmem
     rw[Finsupp.sub_apply,redHorizDifferent_apply,ite_eq_left hDj_supp,Finsupp.single_eq_same,sub_self] at hne
     exact hne rfl)
  exact inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) heff hdisj
 have hRHS_eq:inter S (Finsupp.single D_j 1) (differentDiv S+redHorizDifferent S) =
   inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) +
   2*inter S (poleDivZ S) (Finsupp.single D_j 1) +
   2*inter S (poleDivX S) (Finsupp.single D_j 1) +
   inter S (Finsupp.single D_j 1) (redHorizDifferent S-Finsupp.single D_j 1):=by
  unfold differentDiv
  simp only[map_add,map_sub,map_zsmul,LinearMap.add_apply,smul_eq_mul,
   inter_comm S (Finsupp.single D_j 1) (canonicalDiv S),
   inter_comm S (Finsupp.single D_j 1) (poleDivX S),
   inter_comm S (Finsupp.single D_j 1) (poleDivZ S)]
  ring
 linarith
end CurveDiffAndAdjunction
end
end BranchContactHoriz7000
end
