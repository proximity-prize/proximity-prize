import ProximityPrize.SubmissionLower.LegacyPart045
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import ProximityPrize.SubmissionLower.LegacyPart044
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
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
namespace JungResolve7000
open LocalSurface2D7000 HirzebruchJung7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCover7000 SurfaceSing7000
section GeneralAdicHelpers
lemma quotient_localization_atMaximal_bijective
  {B:Type*} [CommRing B](N:Ideal B)[N.IsMaximal](k:ℕ):
  Function.Bijective
   (Ideal.quotientMap (I:=N^k) ((maximalIdeal (Localization.AtPrime N))^k)
    (algebraMap B (Localization.AtPrime N)) (by
     rw[←Localization.AtPrime.map_eq_maximalIdeal, ←Ideal.map_pow]
     exact Ideal.le_comap_map)):=by
 let B_N:=Localization.AtPrime N
 have hmap_pow:(N^k).map (algebraMap B B_N)=(maximalIdeal B_N)^k:=by
  rw[Ideal.map_pow,Localization.AtPrime.map_eq_maximalIdeal]
 have hle_comap:N^k≤((maximalIdeal B_N)^k).comap (algebraMap B B_N):=by
  rw[←hmap_pow];exact Ideal.le_comap_map
 have hs_unit_mod:∀s:N.primeCompl,IsUnit (Ideal.Quotient.mk (N^k) s.1):=by
  intro s
  have hcop:Ideal.span ({s.1}:Set B)⊔N^k= ⊤ := by
   by_contra hne
   obtain⟨M,hM_max,hle⟩:=Ideal.exists_le_maximal _ hne
   have hN_le:N≤M:=fun x hx=>
    hM_max.isPrime.mem_of_pow_mem k (le_sup_right.trans hle (Ideal.pow_mem_pow hx k))
   have hNM:N=M:=(inferInstance:N.IsMaximal).eq_of_le hM_max.ne_top hN_le
   have hsM:s.1∈M:=le_sup_left.trans hle (Ideal.subset_span rfl)
   rw[←hNM] at hsM
   exact s.2 hsM
  obtain⟨a,ha,b,hb,hab⟩:=
   Submodule.mem_sup.mp (hcop.symm ▸ Submodule.mem_top:(1:B)∈_)
  obtain⟨c,hc⟩:=Ideal.mem_span_singleton.mp ha
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (N^k) c, ?_⟩
  rw[←map_mul, ←map_one (Ideal.Quotient.mk (N^k)),Ideal.Quotient.eq]
  have hdiff:s.1*c-1= -b:=by linear_combination -hc+hab
  rw[hdiff]
  exact(N^k).neg_mem hb
 let lift_q:B_N →+* (B ⧸ N^k):=
  IsLocalization.lift (M:=N.primeCompl) (g:=Ideal.Quotient.mk (N^k)) hs_unit_mod
 have hlift_eq:∀b:B,lift_q (algebraMap B B_N b)=Ideal.Quotient.mk (N^k) b:=
  fun b=>IsLocalization.lift_eq hs_unit_mod b
 have hker:(maximalIdeal B_N)^k≤RingHom.ker lift_q:=by
  rw[←hmap_pow,Ideal.map_le_iff_le_comap]
  intro b hb
  change lift_q (algebraMap B B_N b)=0
  rw[hlift_eq,Ideal.Quotient.eq_zero_iff_mem]
  exact hb
 let inv_q:(B_N ⧸ (maximalIdeal B_N)^k) →+* (B ⧸ N^k):=
  Ideal.Quotient.lift ((maximalIdeal B_N)^k) lift_q hker
 have hleft:Function.LeftInverse inv_q
   (Ideal.quotientMap (I:=N^k) ((maximalIdeal B_N)^k) (algebraMap B B_N) hle_comap):=by
  intro x
  obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective x
  change lift_q (algebraMap B B_N b)=Ideal.Quotient.mk (N^k) b
  exact hlift_eq b
 have hright:Function.RightInverse inv_q
   (Ideal.quotientMap (I:=N^k) ((maximalIdeal B_N)^k) (algebraMap B B_N) hle_comap):=by
  intro y
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain⟨⟨b,s⟩,hzs⟩:=IsLocalization.surj N.primeCompl z
  have hs_u:IsUnit (Ideal.Quotient.mk ((maximalIdeal B_N)^k) (algebraMap B B_N s.1)):=
   (IsLocalization.map_units B_N s).map (Ideal.Quotient.mk ((maximalIdeal B_N)^k))
  apply hs_u.mul_right_cancel
  have h1:Ideal.quotientMap (I:=N^k) ((maximalIdeal B_N)^k) (algebraMap B B_N) hle_comap
     (inv_q (Ideal.Quotient.mk _ z)) *
    Ideal.quotientMap (I:=N^k) ((maximalIdeal B_N)^k) (algebraMap B B_N) hle_comap
     (Ideal.Quotient.mk (N^k) s.1) =
    Ideal.quotientMap (I:=N^k) ((maximalIdeal B_N)^k) (algebraMap B B_N) hle_comap
     (inv_q (Ideal.Quotient.mk _ (z*algebraMap B B_N s.1))):=by
   rw[←map_mul]
   congr 1
   change lift_q z*Ideal.Quotient.mk (N^k) s.1=lift_q (z*algebraMap B B_N s.1)
   rw[map_mul,hlift_eq]
  change _*Ideal.quotientMap (I:=N^k) ((maximalIdeal B_N)^k) (algebraMap B B_N) hle_comap
   (Ideal.Quotient.mk (N^k) s.1)=_
  rw[h1,hzs]
  change Ideal.quotientMap (I:=N^k) _ _ _ (lift_q (algebraMap B B_N b)) =
   Ideal.Quotient.mk _ z*Ideal.Quotient.mk _ (algebraMap B B_N s.1)
  rw[hlift_eq, ←map_mul,hzs]
  rfl
 exact⟨hleft.injective,hright.surjective⟩
noncomputable def adicCompletion_localization_atMaximal_equiv
  {B:Type*} [CommRing B](N:Ideal B)[N.IsMaximal]:
  AdicCompletion N B ≃+*
   AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N):=
 adicCompletion_ringEquiv_of_quot N (maximalIdeal (Localization.AtPrime N))
  (algebraMap B (Localization.AtPrime N))
  (by rw[Localization.AtPrime.map_eq_maximalIdeal])
  (fun k=>quotient_localization_atMaximal_bijective N k)
lemma quotient_pow_bijective_of_tensor_equiv
  {R A B V:Type*} [CommRing R][CommRing A][CommRing B][CommRing V]
  [Algebra R A][Module.FaithfullyFlat R A][Algebra R B]
  (ι:B →+* V)(φA:A →+* V)
  (hcompat:∀r:R,φA (algebraMap R A r)=ι (algebraMap R B r))
  (μ:A ⊗[R] B ≃+* V)
  (hμ:∀(a:A)(b:B),μ (a ⊗ₜ[R] b)=φA a*ι b)
  (m:Ideal R)(N:Ideal B)(hmN:m.map (algebraMap R B)≤N)
  (hsurj_A:∀(k:ℕ)(a:A), ∃r:R,a-algebraMap R A r∈(m.map (algebraMap R A))^k)
  (k:ℕ):
  Function.Bijective
   (Ideal.quotientMap (I:=N^k) ((N.map ι)^k) ι (by
    rw[←Ideal.map_pow];exact Ideal.le_comap_map)):=by
 have hmap_pow:(N^k).map ι=(N.map ι)^k:=Ideal.map_pow ι N k
 have hle_comap:N^k≤((N.map ι)^k).comap ι:=by rw[←hmap_pow];exact Ideal.le_comap_map
 constructor
 · intro x₁ x₂ hxeq
   obtain⟨b₁,rfl⟩:=Ideal.Quotient.mk_surjective x₁
   obtain⟨b₂,rfl⟩:=Ideal.Quotient.mk_surjective x₂
   have hdiff_mem:ι (b₁-b₂)∈(N^k).map ι:=by
    rw[hmap_pow,map_sub, ←Ideal.Quotient.eq]
    exact hxeq
   suffices h0:Ideal.Quotient.mk (N^k) (b₁-b₂)=0 by
    rw[Ideal.Quotient.eq];exact Ideal.Quotient.eq_zero_iff_mem.mp h0
   rw[←Module.FaithfullyFlat.one_tmul_eq_zero_iff (R:=R) (M:=B ⧸ N^k) (A:=A)]
   let q_B:B →ₗ[R] (B ⧸ N^k):=
    { toFun:=Ideal.Quotient.mk (N^k)
      map_add':=map_add _
      map_smul':=fun r b=>by
       rw[RingHom.id_apply,Algebra.smul_def,map_mul,Algebra.smul_def];rfl }
   let lmap:A ⊗[R] B →ₗ[R] A ⊗[R] (B ⧸ N^k):=LinearMap.lTensor A q_B
   let β:V →+ A ⊗[R] (B ⧸ N^k):=lmap.toAddMonoidHom.comp μ.symm.toAddEquiv.toAddMonoidHom
   have hβ_apply:∀(a:A) (b:B),β (φA a*ι b)=a ⊗ₜ[R] Ideal.Quotient.mk (N^k) b:=fun a b=>by
    change lmap (μ.symm (φA a*ι b))=_
    rw[←hμ a b,RingEquiv.symm_apply_apply]
    rfl
   have hβ_ι:∀b:B,β (ι b)=(1:A) ⊗ₜ[R] Ideal.Quotient.mk (N^k) b:=fun b=>by
    have h1:=hβ_apply 1 b
    rw[map_one,one_mul] at h1
    exact h1
   have hβ_mul_ι:∀(v:V) (b:B),b∈N^k→β (v*ι b)=0:=by
    intro v b hb
    have hv:∃t:A ⊗[R] B,μ t=v:=⟨μ.symm v,μ.apply_symm_apply v⟩
    obtain⟨t,rfl⟩:=hv
    refine TensorProduct.inductionOn t ?_ ?_
    · intro a b'
      rw[hμ,mul_assoc, ←map_mul,hβ_apply,map_mul,
       Ideal.Quotient.eq_zero_iff_mem.mpr hb,mul_zero,TensorProduct.tmul_zero]
    · intro t₁ t₂ ih₁ ih₂
      rw[map_add,add_mul,map_add,ih₁,ih₂,add_zero]
   have hβ_zero_mul:∀w∈(N^k).map ι, ∀v:V,β (v*w)=0:=by
    intro w hw
    refine Submodule.span_induction ?_ (fun _=>by rw[mul_zero,map_zero])
     (fun x y _ _ hx hy v=>by rw[mul_add,map_add,hx v,hy v,add_zero])
     (fun c x _ hx v=>by
      change β (v*(c*x))=0
      rw[←mul_assoc];exact hx (v*c)) hw
    rintro _ ⟨b,hb,rfl⟩ v
    exact hβ_mul_ι v b hb
   rw[←hβ_ι (b₁-b₂), ←one_mul (ι (b₁-b₂))]
   exact hβ_zero_mul _ hdiff_mem 1
 · intro y
   obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective y
   have hφA_m:((m.map (algebraMap R A))^k).map φA≤(N.map ι)^k:=by
    rw[←Ideal.map_pow,Ideal.map_map]
    have hcomp:φA.comp (algebraMap R A)=ι.comp (algebraMap R B):=RingHom.ext hcompat
    rw[hcomp, ←Ideal.map_map,Ideal.map_pow,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_mono hmN) k
   have hmem_range:∀t:A ⊗[R] B, ∃x:B ⧸ N^k,
     Ideal.quotientMap (I:=N^k) ((N.map ι)^k) ι hle_comap x =
      Ideal.Quotient.mk ((N.map ι)^k) (μ t):=by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro a b
      obtain⟨r,hr⟩:=hsurj_A k a
      refine⟨Ideal.Quotient.mk (N^k) (algebraMap R B r*b), ?_⟩
      rw[hμ]
      change Ideal.Quotient.mk ((N.map ι)^k) (ι (algebraMap R B r*b)) =
       Ideal.Quotient.mk ((N.map ι)^k) (φA a*ι b)
      rw[Ideal.Quotient.eq,map_mul, ←hcompat r]
      have hdiff:φA (algebraMap R A r)*ι b-φA a*ι b =
        -(φA (a-algebraMap R A r)*ι b):=by rw[map_sub];ring
      rw[hdiff]
      exact((N.map ι)^k).neg_mem
       (Ideal.mul_mem_right (ι b) _ (hφA_m (Ideal.mem_map_of_mem φA hr)))
    · intro t₁ t₂ ih₁ ih₂
      obtain⟨x₁,hx₁⟩:=ih₁
      obtain⟨x₂,hx₂⟩:=ih₂
      exact⟨x₁+x₂,by rw[map_add,map_add,map_add,hx₁,hx₂]⟩
   obtain⟨x,hx⟩:=hmem_range (μ.symm v)
   rw[μ.apply_symm_apply] at hx
   exact⟨x,hx⟩
lemma tensor_equiv_blowup_chart
  {R A B V K F_ps:Type*}
  [CommRing R][IsDomain R][CommRing A][IsDomain A][Algebra R A][Module.Flat R A]
  [CommRing B][Algebra R B][CommRing V]
  [Field K][Algebra R K][IsFractionRing R K]
  [Field F_ps]
  (jA:A →+* F_ps)(hjA_inj:Function.Injective jA)
  (hRA_inj:Function.Injective (algebraMap R A))
  (iB:B →+* K)(hiB_inj:Function.Injective iB)
  (hiB_R:∀r:R,iB (algebraMap R B r)=algebraMap R K r)
  (r₀:R)(hr₀:r₀≠0)
  (hB_clear:∀b:B, ∃(k:ℕ)(r:R),iB b*(algebraMap R K r₀)^k=algebraMap R K r)
  (jV:V →+* F_ps)(_hjV_inj:Function.Injective jV)
  (φA:A →+* V)(ι:B →+* V)
  (hφA:∀a:A,jV (φA a)=jA a)
  (hcompat:∀r:R,φA (algebraMap R A r)=ι (algebraMap R B r))
  (hι_jV:∀(b:B)(k:ℕ)(r:R),iB b*(algebraMap R K r₀)^k=algebraMap R K r →
   jV (ι b)*(jA (algebraMap R A r₀))^k=jA (algebraMap R A r))
  (hgen:∀v:V,v∈Subring.closure (Set.range φA ∪ Set.range ι)):
  ∃μ:A ⊗[R] B ≃+* V, ∀(a:A) (b:B),μ (a ⊗ₜ[R] b)=φA a*ι b:=by
 classical
 let:Algebra R V:=(φA.comp (algebraMap R A)).toAlgebra
 let φA_alg:A →ₐ[R] V:={ toRingHom:=φA,commutes':=fun _=>rfl }
 let ι_alg:B →ₐ[R] V:={ toRingHom:=ι,commutes':=fun r=>(hcompat r).symm }
 let μ_alg:A ⊗[R] B →ₐ[R] V:=Algebra.TensorProduct.lift φA_alg ι_alg (fun _ _=>mul_comm _ _)
 have hμ_tmul:∀(a:A) (b:B),μ_alg (a ⊗ₜ[R] b)=φA a*ι b:=fun a b=>
  Algebra.TensorProduct.lift_tmul φA_alg ι_alg (fun _ _=>mul_comm _ _) a b
 have hsurj:Function.Surjective μ_alg:=fun v=>by
  refine Subring.closure_induction ?_ ⟨0,map_zero _⟩ ⟨1,map_one _⟩
   (fun _ _ _ _ ⟨t₁,h₁⟩ ⟨t₂,h₂⟩=>⟨t₁+t₂,by rw[map_add,h₁,h₂]⟩)
   (fun _ _ ⟨t,ht⟩=>⟨-t,by rw[map_neg,ht]⟩)
   (fun _ _ _ _ ⟨t₁,h₁⟩ ⟨t₂,h₂⟩=>⟨t₁*t₂,by rw[map_mul,h₁,h₂]⟩) (hgen v)
  rintro w (⟨a,rfl⟩ | ⟨b,rfl⟩)
  · exact⟨a ⊗ₜ[R] 1,by rw[hμ_tmul,map_one,mul_one]⟩
  · exact⟨1 ⊗ₜ[R] b,by rw[hμ_tmul,map_one,one_mul]⟩
 let R_r:=Localization.Away r₀
 have hRr_K_u:∀s:Submonoid.powers r₀,IsUnit (algebraMap R K s.1):=by
  rintro ⟨_,k,rfl⟩
  rw[map_pow]
  exact(IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀)).pow k
 let eRr_K:R_r →+* K:=IsLocalization.lift (M:=Submonoid.powers r₀) hRr_K_u
 have heRr_K_R:∀r:R,eRr_K (algebraMap R R_r r)=algebraMap R K r:=
  fun r=>IsLocalization.lift_eq hRr_K_u r
 have heRr_K_inj:Function.Injective eRr_K:=by
  rw[injective_iff_map_eq_zero]
  intro x hx
  obtain⟨⟨r,s⟩,hxr⟩:=IsLocalization.surj (Submonoid.powers r₀) x
  have h1:=congr_arg eRr_K hxr
  rw[map_mul,hx,zero_mul,heRr_K_R] at h1
  have hr0:r=0:=(IsFractionRing.injective R K) (h1.symm.trans (map_zero _).symm)
  rw[hr0,map_zero] at hxr
  exact(IsLocalization.map_units (M:=Submonoid.powers r₀) R_r s).mul_left_eq_zero.mp hxr
 choose bk br hbk_eq using hB_clear
 have hfB_well:∀(b:B) (k:ℕ) (r:R),iB b*(algebraMap R K r₀)^k=algebraMap R K r →
   IsLocalization.mk' (M:=Submonoid.powers r₀) R_r r ⟨r₀^k,k,rfl⟩ =
   IsLocalization.mk' (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩:=by
  intro b k r hkr
  apply heRr_K_inj
  have hspec1:eRr_K (IsLocalization.mk' (M:=Submonoid.powers r₀) R_r r ⟨r₀^k,k,rfl⟩)*(algebraMap R K r₀)^k =
    algebraMap R K r:=by
   have h:=congr_arg eRr_K (IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r r ⟨r₀^k,k,rfl⟩)
   rw[map_mul,heRr_K_R,heRr_K_R,map_pow] at h
   exact h
  have hspec2:eRr_K (IsLocalization.mk' (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩)*(algebraMap R K r₀)^bk b =
    algebraMap R K (br b):=by
   have h:=congr_arg eRr_K (IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩)
   rw[map_mul,heRr_K_R,heRr_K_R,map_pow] at h
   exact h
  have hr0K:algebraMap R K r₀≠0:=(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀
  have he1:eRr_K (IsLocalization.mk' (M:=Submonoid.powers r₀) R_r r ⟨r₀^k,k,rfl⟩)=iB b:=
   mul_right_cancel₀ (pow_ne_zero k hr0K) (hspec1.trans hkr.symm)
  have he2:eRr_K (IsLocalization.mk' (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩)=iB b:=
   mul_right_cancel₀ (pow_ne_zero (bk b) hr0K) (hspec2.trans (hbk_eq b).symm)
  exact he1.trans he2.symm
 let fB:B →ₗ[R] R_r:=
  { toFun:=fun b=>IsLocalization.mk' (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩
    map_add':=fun b₁ b₂=>by
     have hsum:iB (b₁+b₂)*(algebraMap R K r₀)^(bk b₁+bk b₂) =
       algebraMap R K (br b₁*r₀^bk b₂+br b₂*r₀^bk b₁):=by
      rw[map_add,map_add,map_mul,map_mul,map_pow,map_pow,pow_add,add_mul]
      rw[←hbk_eq b₁, ←hbk_eq b₂];ring
     rw[←hfB_well (b₁+b₂) (bk b₁+bk b₂) (br b₁*r₀^bk b₂+br b₂*r₀^bk b₁) hsum]
     rw[←IsLocalization.mk'_add]
     congr 1
     apply Subtype.ext;change r₀^(bk b₁+bk b₂)=r₀^bk b₁*r₀^bk b₂;rw[pow_add]
    map_smul':=fun r b=>by
     dsimp only[RingHom.id_apply]
     have hsm:iB (r•b)*(algebraMap R K r₀)^(bk b)=algebraMap R K (r*br b):=by
      rw[Algebra.smul_def,map_mul,hiB_R,mul_assoc,hbk_eq b,map_mul]
     rw[←hfB_well (r•b) (bk b) (r*br b) hsm,Algebra.smul_def,
      ←IsLocalization.mk'_one (M:=Submonoid.powers r₀) R_r r, ←IsLocalization.mk'_mul]
     congr 1
     apply Subtype.ext;simp }
 have hfB_spec:∀b:B,eRr_K (fB b)=iB b:=fun b=>by
  have h:=congr_arg eRr_K (IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩)
  rw[map_mul,heRr_K_R,heRr_K_R,map_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero (bk b) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀))
   (h.trans (hbk_eq b).symm)
 have hfB_inj:Function.Injective fB:=fun b₁ b₂ h=>
  hiB_inj (by rw[←hfB_spec b₁, ←hfB_spec b₂,h])
 have hlT_inj:Function.Injective (LinearMap.lTensor A fB):=
  Module.Flat.lTensor_preserves_injective_linearMap fB hfB_inj
 have hr0_F:jA (algebraMap R A r₀)≠0:=
  (map_ne_zero_iff jA hjA_inj).mpr ((map_ne_zero_iff _ hRA_inj).mpr hr₀)
 have hRr_F_u:∀s:Submonoid.powers r₀,IsUnit (jA (algebraMap R A s.1)):=by
  rintro ⟨_,k,rfl⟩
  rw[map_pow,map_pow]
  exact(IsUnit.mk0 _ hr0_F).pow k
 let eRr_F:R_r →+* F_ps:=IsLocalization.lift (M:=Submonoid.powers r₀) (g:=jA.comp (algebraMap R A)) hRr_F_u
 have heRr_F_R:∀r:R,eRr_F (algebraMap R R_r r)=jA (algebraMap R A r):=
  fun r=>IsLocalization.lift_eq hRr_F_u r
 let:Algebra R F_ps:=(jA.comp (algebraMap R A)).toAlgebra
 let jA_alg:A →ₐ[R] F_ps:={ toRingHom:=jA,commutes':=fun _=>rfl }
 let eRr_alg:R_r →ₐ[R] F_ps:={ toRingHom:=eRr_F,commutes':=heRr_F_R }
 let g_F:A ⊗[R] R_r →ₐ[R] F_ps:=Algebra.TensorProduct.lift jA_alg eRr_alg (fun _ _=>mul_comm _ _)
 have hg_F_tmul:∀(a:A) (x:R_r),g_F (a ⊗ₜ[R] x)=jA a*eRr_F x:=fun a x=>
  Algebra.TensorProduct.lift_tmul jA_alg eRr_alg (fun _ _=>mul_comm _ _) a x
 have hrep_Rr:∀t:A ⊗[R] R_r, ∃(a:A) (k:ℕ),
   t=a ⊗ₜ[R] IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k,k,rfl⟩:=by
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro a x
    obtain⟨⟨r,s⟩,hxr⟩:=IsLocalization.surj (Submonoid.powers r₀) x
    obtain⟨k,hk⟩:=s.2
    refine⟨a*algebraMap R A r,k, ?_⟩
    have hx_eq:x=r•IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k,k,rfl⟩:=by
     rw[Algebra.smul_def]
     apply(IsLocalization.map_units (M:=Submonoid.powers r₀) R_r ⟨r₀^k,k,rfl⟩).mul_right_cancel
     rw[mul_assoc,IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k,k,rfl⟩,map_one,mul_one]
     have hk':(⟨r₀^k,k,rfl⟩:Submonoid.powers r₀)=s:=Subtype.ext hk
     rw[hk',hxr]
    rw[hx_eq,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
    congr 1
    rw[Algebra.smul_def,mul_comm]
  · intro t₁ t₂ ih₁ ih₂
    obtain⟨a₁,k₁,rfl⟩:=ih₁
    obtain⟨a₂,k₂,rfl⟩:=ih₂
    refine⟨a₁*algebraMap R A (r₀^k₂)+a₂*algebraMap R A (r₀^k₁),k₁+k₂, ?_⟩
    have hmk1:IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k₁,k₁,rfl⟩ =
      (r₀^k₂)•IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^(k₁+k₂),k₁+k₂,rfl⟩:=by
     rw[Algebra.smul_def]
     apply(IsLocalization.map_units (M:=Submonoid.powers r₀) R_r ⟨r₀^(k₁+k₂),k₁+k₂,rfl⟩).mul_right_cancel
     rw[mul_assoc,IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^(k₁+k₂),k₁+k₂,rfl⟩,map_one,mul_one]
     have hpow:algebraMap R R_r (r₀^(k₁+k₂)) =
       algebraMap R R_r (r₀^k₁)*algebraMap R R_r (r₀^k₂):=by rw[pow_add,map_mul]
     rw[hpow, ←mul_assoc,IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k₁,k₁,rfl⟩,map_one,one_mul]
    have hmk2:IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k₂,k₂,rfl⟩ =
      (r₀^k₁)•IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^(k₁+k₂),k₁+k₂,rfl⟩:=by
     rw[Algebra.smul_def]
     apply(IsLocalization.map_units (M:=Submonoid.powers r₀) R_r ⟨r₀^(k₁+k₂),k₁+k₂,rfl⟩).mul_right_cancel
     rw[mul_assoc,IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^(k₁+k₂),k₁+k₂,rfl⟩,map_one,mul_one]
     have hpow:algebraMap R R_r (r₀^(k₁+k₂)) =
       algebraMap R R_r (r₀^k₂)*algebraMap R R_r (r₀^k₁):=by rw[pow_add,map_mul,mul_comm]
     rw[hpow, ←mul_assoc,IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k₂,k₂,rfl⟩,map_one,one_mul]
    rw[hmk1,hmk2,TensorProduct.tmul_smul,TensorProduct.tmul_smul,
     TensorProduct.smul_tmul',TensorProduct.smul_tmul', ←TensorProduct.add_tmul]
    congr 1
    rw[Algebra.smul_def,Algebra.smul_def,mul_comm (algebraMap R A _),mul_comm (algebraMap R A _)]
 have hg_F_inj:Function.Injective g_F:=by
  rw[injective_iff_map_eq_zero]
  intro t ht
  obtain⟨a,k,rfl⟩:=hrep_Rr t
  rw[hg_F_tmul] at ht
  have hmk_ne0:eRr_F (IsLocalization.mk' (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k,k,rfl⟩)≠0:=by
   intro h0
   have h:=congr_arg eRr_F (IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r 1 ⟨r₀^k,k,rfl⟩)
   rw[map_mul,h0,zero_mul,heRr_F_R,map_one,map_one] at h
   exact zero_ne_one h
  have ha0:jA a=0:=(mul_eq_zero.mp ht).resolve_right hmk_ne0
  have ha:a=0:=hjA_inj (ha0.trans (map_zero jA).symm)
  rw[ha,TensorProduct.zero_tmul]
 have hcomp_eq:∀t:A ⊗[R] B,jV (μ_alg t)=g_F (LinearMap.lTensor A fB t):=by
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro a b
    rw[hμ_tmul,map_mul,hφA]
    change jA a*jV (ι b)=g_F (a ⊗ₜ[R] fB b)
    rw[hg_F_tmul]
    congr 1
    apply mul_right_cancel₀ (pow_ne_zero (bk b) hr0_F)
    have h1:=hι_jV b (bk b) (br b) (hbk_eq b)
    have h2:=congr_arg eRr_F (IsLocalization.mk'_spec (M:=Submonoid.powers r₀) R_r (br b) ⟨r₀^bk b,bk b,rfl⟩)
    rw[map_mul,heRr_F_R,heRr_F_R,map_pow,map_pow] at h2
    exact h1.trans h2.symm
  · intro t₁ t₂ ih₁ ih₂
    rw[map_add,map_add,map_add,map_add,ih₁,ih₂]
 have hμ_inj:Function.Injective μ_alg:=fun t₁ t₂ h=>
  hlT_inj (hg_F_inj (by rw[←hcomp_eq t₁, ←hcomp_eq t₂,h]))
 exact⟨RingEquiv.ofBijective μ_alg.toRingHom ⟨hμ_inj,hsurj⟩,hμ_tmul⟩
end GeneralAdicHelpers
section CompletedChartSmoothness
noncomputable def hjGen(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (i:Fin (F.r+1)×Fin 3):CyclicQuotientRing C n q:=
 ⟨mono2 C (hjBlowupExps F i).1.toNat (hjBlowupExps F i).2.toNat,by
  apply mono2_mem_cyclicQuotientRing
  obtain⟨h1,h2⟩:=hjBlowupExps_nonneg F hn i
  obtain⟨t,ht⟩:=hjBlowupExps_mem F i
  have hz:(n:ℤ)∣((hjBlowupExps F i).1.toNat:ℤ)+(q:ℤ)*((hjBlowupExps F i).2.toNat:ℤ):=by
   rw[Int.toNat_of_nonneg h1,Int.toNat_of_nonneg h2];exact⟨t,ht⟩
  exact Int.ofNat_dvd.mp (by exact_mod_cast hz)⟩
noncomputable def hjPerturbedChart(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)
  (f_hat:Fin (F.r+1)×Fin 3→ CyclicQuotientRing C n q)
  (idx:Fin (F.r+1)×Fin 3):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
 Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) ''
    (CyclicQuotientRing C n q:Set _)) ∪
   Set.range (fun i:Fin (F.r+1)×Fin 3=>
    algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) (f_hat i).1 *
     (algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) (f_hat idx).1)⁻¹))
private lemma clear_away_subalgebra{C F_ps:Type*} [Field C][Field F_ps][Algebra C F_ps]
  (R:Subalgebra C F_ps)(s:F_ps)(hs:s∈R)(hs0:s≠0)
  {z:F_ps}(hz:z∈Algebra.adjoin C ((R:Set F_ps) ∪ {s⁻¹})):
  ∃(r:R) (k:ℕ),z*s^k=r.1:=by
 refine Algebra.adjoin_induction ?_ (fun c=>⟨algebraMap C R c,0,by simp⟩)
  (fun x y _ _ ⟨r₁,k₁,h₁⟩ ⟨r₂,k₂,h₂⟩=>
   ⟨r₁*⟨s,hs⟩^k₂+r₂*⟨s,hs⟩^k₁,k₁+k₂,by
    change (x+y)*s^(k₁+k₂)=r₁.1*s^k₂+r₂.1*s^k₁
    rw[pow_add,add_mul, ←mul_assoc,h₁,mul_comm (s^k₁), ←mul_assoc,h₂]⟩)
  (fun x y _ _ ⟨r₁,k₁,h₁⟩ ⟨r₂,k₂,h₂⟩=>
   ⟨r₁*r₂,k₁+k₂,by
    change x*y*s^(k₁+k₂)=r₁.1*r₂.1
    rw[pow_add, ←h₁, ←h₂];ring⟩) hz
 rintro w (hw | rfl)
 · exact⟨⟨w,hw⟩,0,by simp⟩
 · exact⟨1,1,by simp[inv_mul_cancel₀ hs0]⟩
private lemma hjPerturbedChart_common_away
  {C:Type*} [Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3)
  (f_hat:Fin (F.r+1)×Fin 3→ CyclicQuotientRing C n q)
  (hf_ne0:∀i,f_hat i≠0)
  (hf_cong:∀i,f_hat i-hjGen C F hn i ∈
   (maximalIdeal (CyclicQuotientRing C n q))^(2*n^2*F.r+1)):
  let U_idx:=hjBlowupChart C F idx
  let V_idx:=hjPerturbedChart C F f_hat idx
  let F_ps:=FractionRing (PowerSeries (PowerSeries C))
  let jA:CyclicQuotientRing C n q →+* F_ps:=
   (algebraMap (PowerSeries (PowerSeries C)) F_ps).comp (CyclicQuotientRing C n q).val.toRingHom
  let φA_V:CyclicQuotientRing C n q →+* V_idx:=
   jA.codRestrict V_idx.toSubring fun a=>Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)
  ∃(W:Subalgebra C F_ps) (hU:U_idx≤W) (hV:V_idx≤W) (u:U_idx) (v:V_idx),
   IsUnit ((Subalgebra.inclusion hU) u) ∧
   IsUnit ((Subalgebra.inclusion hV) v) ∧
   (∀z:W, ∃(r:U_idx)(k:ℕ),z*((Subalgebra.inclusion hU) u)^k=(Subalgebra.inclusion hU) r) ∧
   (∀z:W, ∃(r:V_idx)(k:ℕ),z*((Subalgebra.inclusion hV) v)^k=(Subalgebra.inclusion hV) r) ∧
   v-1∈(maximalIdeal (CyclicQuotientRing C n q)).map φA_V:=by
 classical
 let A:=CyclicQuotientRing C n q
 let F_ps:=FractionRing (PowerSeries (PowerSeries C))
 let jA:A →+* F_ps:=(algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
 have hjA_inj:Function.Injective jA:=fun a₁ a₂ h=>
  Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) F_ps h)
 have:IsNoetherianRing A:=CyclicQuotientRing.isNoetherianRing C n q hn
 let g_hat:Fin (F.r+1)×Fin 3→ A:=hjGen C F hn
 have hg_zmono:∀i,zmono2 C (hjBlowupExps F i)=jA (g_hat i):=fun i=>by
  obtain⟨h1,h2⟩:=hjBlowupExps_nonneg F hn i
  have hpair:hjBlowupExps F i=(((hjBlowupExps F i).1.toNat:ℤ),((hjBlowupExps F i).2.toNat:ℤ)):=
   Prod.ext (Int.toNat_of_nonneg h1).symm (Int.toNat_of_nonneg h2).symm
  rw[hpair,zmono2_natCast];rfl
 have hg_ne0:∀i,jA (g_hat i)≠0:=fun i=>
  (map_ne_zero_iff jA hjA_inj).mpr fun h0=>mono2_ne_zero C _ _ (congr_arg Subtype.val h0)
 have hf_F_ne0:∀i,jA (f_hat i)≠0:=fun i=>(map_ne_zero_iff jA hjA_inj).mpr (hf_ne0 i)
 let J:Ideal A:=hjIdeal C F hn
 let I_hat:Ideal A:=Ideal.span (Set.range f_hat)
 have hN_le:(maximalIdeal A)^(2*n^2*F.r)≤J:=pow_maximalIdeal_le_hjIdeal C F hn
 have hN1_le:(maximalIdeal A)^(2*n^2*F.r+1)≤ maximalIdeal A*J:=by
  rw[pow_succ'];exact Ideal.mul_mono le_rfl hN_le
 have hI_eq_J:I_hat=J:=by
  apply le_antisymm
  · rw[Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have h1:f_hat i=g_hat i+(f_hat i-g_hat i):=by ring
    rw[h1]
    exact J.add_mem (Ideal.subset_span ⟨i,rfl⟩) (Ideal.mul_le_right (hN1_le (hf_cong i)))
  · refine Submodule.le_of_le_smul_of_le_jacobson (I:=maximalIdeal A)
     (IsNoetherian.noetherian J) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
    dsimp only[J,hjIdeal];rw[Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have h1:g_hat i=f_hat i+(-(f_hat i-g_hat i)):=by ring
    change g_hat i∈I_hat⊔maximalIdeal A•J
    rw[h1]
    exact Submodule.add_mem_sup (Ideal.subset_span ⟨i,rfl⟩)
     (Submodule.neg_mem _ (hN1_le (hf_cong i)))
 let U_idx:Subalgebra C F_ps:=hjBlowupChart C F idx
 let V_idx:Subalgebra C F_ps:=hjPerturbedChart C F f_hat idx
 let φA_V:A →+* V_idx:=
  jA.codRestrict V_idx.toSubring fun a=>Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)
 have hJ_div_U:∀a∈J,jA a*(jA (g_hat idx))⁻¹∈U_idx:=by
  intro a ha
  refine Submodule.span_induction ?_ (by rw[map_zero,zero_mul];exact U_idx.zero_mem)
   (fun x y _ _ hx hy=>by rw[map_add,add_mul];exact U_idx.add_mem hx hy)
   (fun c x _ hx=>by
    change jA (c*x)*(jA (g_hat idx))⁻¹∈U_idx
    rw[map_mul,mul_assoc]
    exact U_idx.mul_mem (Algebra.subset_adjoin (Or.inl ⟨c.1,c.2,rfl⟩)) hx) ha
  rintro _ ⟨i,rfl⟩
  change jA (g_hat i)*(jA (g_hat idx))⁻¹∈U_idx
  rw[←hg_zmono i, ←hg_zmono idx]
  exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
 have hI_div_V:∀a∈I_hat,jA a*(jA (f_hat idx))⁻¹∈V_idx:=by
  intro a ha
  refine Submodule.span_induction ?_ (by rw[map_zero,zero_mul];exact V_idx.zero_mem)
   (fun x y _ _ hx hy=>by rw[map_add,add_mul];exact V_idx.add_mem hx hy)
   (fun c x _ hx=>by
    change jA (c*x)*(jA (f_hat idx))⁻¹∈V_idx
    rw[map_mul,mul_assoc]
    exact V_idx.mul_mem (Algebra.subset_adjoin (Or.inl ⟨c.1,c.2,rfl⟩)) hx) ha
  rintro _ ⟨i,rfl⟩
  exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
 let u_val:F_ps:=jA (f_hat idx)*(jA (g_hat idx))⁻¹
 let v_val:F_ps:=jA (g_hat idx)*(jA (f_hat idx))⁻¹
 have hu_mem:u_val∈U_idx:=hJ_div_U (f_hat idx) (hI_eq_J ▸ Ideal.subset_span ⟨idx,rfl⟩)
 have hv_mem:v_val∈V_idx:=hI_div_V (g_hat idx) (hI_eq_J.symm ▸ Ideal.subset_span ⟨idx,rfl⟩)
 have huv_one:u_val*v_val=1:=by
  dsimp only[u_val,v_val];field_simp [hg_ne0 idx,hf_F_ne0 idx]
 have hu_inv:u_val⁻¹=v_val:=inv_eq_of_mul_eq_one_right huv_one
 have hv_inv:v_val⁻¹=u_val:=inv_eq_of_mul_eq_one_left huv_one
 have hv_sub_one:(⟨v_val,hv_mem⟩:V_idx)-1∈(maximalIdeal A).map φA_V:=by
  have hdiff:g_hat idx-f_hat idx∈maximalIdeal A*I_hat:=by
   rw[hI_eq_J]
   have h1:g_hat idx-f_hat idx= -(f_hat idx-g_hat idx):=by ring
   rw[h1]
   exact Submodule.neg_mem _ (hN1_le (hf_cong idx))
  have hval_eq:v_val-1=jA (g_hat idx-f_hat idx)*(jA (f_hat idx))⁻¹:=by
   dsimp only[v_val];rw[map_sub];field_simp [hf_F_ne0 idx]
  suffices hgen:∀z∈maximalIdeal A*I_hat,
    ∃hz:jA z*(jA (f_hat idx))⁻¹∈V_idx,(⟨jA z*(jA (f_hat idx))⁻¹,hz⟩:V_idx)∈(maximalIdeal A).map φA_V by
   obtain⟨hz,hmem⟩:=hgen (g_hat idx-f_hat idx) hdiff
   have hsub_eq:(⟨v_val,hv_mem⟩:V_idx)-1=⟨jA (g_hat idx-f_hat idx)*(jA (f_hat idx))⁻¹,hz⟩:=
    Subtype.ext hval_eq
   rw[hsub_eq];exact hmem
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro c hc a ha
    have hdiv:jA a*(jA (f_hat idx))⁻¹∈V_idx:=hI_div_V a ha
    refine⟨by rw[map_mul,mul_assoc];exact V_idx.mul_mem (φA_V c).2 hdiv, ?_⟩
    have heq:(⟨jA (c*a)*(jA (f_hat idx))⁻¹,by rw[map_mul,mul_assoc];exact V_idx.mul_mem (φA_V c).2 hdiv⟩:V_idx) =
      φA_V c*⟨jA a*(jA (f_hat idx))⁻¹,hdiv⟩:=Subtype.ext (by change jA (c*a)*_=jA c*_;rw[map_mul,mul_assoc])
    rw[heq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φA_V hc)
  · intro x y ⟨hx,hxm⟩ ⟨hy,hym⟩
    refine⟨by rw[map_add,add_mul];exact V_idx.add_mem hx hy, ?_⟩
    have heq:(⟨jA (x+y)*(jA (f_hat idx))⁻¹,by rw[map_add,add_mul];exact V_idx.add_mem hx hy⟩:V_idx) =
      ⟨jA x*(jA (f_hat idx))⁻¹,hx⟩+⟨jA y*(jA (f_hat idx))⁻¹,hy⟩:=
     Subtype.ext (by change jA (x+y)*_=jA x*_+jA y*_;rw[map_add,add_mul])
    rw[heq];exact Ideal.add_mem _ hxm hym
 let W:Subalgebra C F_ps:=Algebra.adjoin C ((U_idx:Set F_ps) ∪ {u_val⁻¹})
 have hW_eq_V:W=Algebra.adjoin C ((V_idx:Set F_ps) ∪ {v_val⁻¹}):=by
  apply le_antisymm
  · rw[Algebra.adjoin_le_iff]
    rintro x (hxU | rfl)
    · have hU_le:U_idx≤Algebra.adjoin C ((V_idx:Set F_ps) ∪ {v_val⁻¹}):=by
       dsimp only[U_idx,hjBlowupChart]
       rw[Algebra.adjoin_le_iff]
       rintro y (⟨a,ha,rfl⟩ | ⟨i,rfl⟩)
       · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a,ha,rfl⟩)))
       · dsimp only
         rw[hg_zmono i,hg_zmono idx]
         have heq:jA (g_hat i)*(jA (g_hat idx))⁻¹ =
           (jA (g_hat i)*(jA (f_hat idx))⁻¹)*v_val⁻¹:=by
          rw[hv_inv];dsimp only[u_val];field_simp [hg_ne0 idx,hf_F_ne0 idx]
         rw[heq]
         exact Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Or.inl (hI_div_V (g_hat i) (hI_eq_J.symm ▸ Ideal.subset_span ⟨i,rfl⟩))))
          (Algebra.subset_adjoin (Or.inr rfl))
      exact hU_le hxU
    · rw[hu_inv]
      exact Algebra.subset_adjoin (Or.inl hv_mem)
  · rw[Algebra.adjoin_le_iff]
    rintro x (hxV | rfl)
    · have hV_le:V_idx≤W:=by
       dsimp only[V_idx,hjPerturbedChart]
       rw[Algebra.adjoin_le_iff]
       rintro y (⟨a,ha,rfl⟩ | ⟨i,rfl⟩)
       · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a,ha,rfl⟩)))
       · dsimp only
         change jA (f_hat i)*(jA (f_hat idx))⁻¹∈W
         have heq:jA (f_hat i)*(jA (f_hat idx))⁻¹ =
           (jA (f_hat i)*(jA (g_hat idx))⁻¹)*u_val⁻¹:=by
          rw[hu_inv];dsimp only[v_val];field_simp [hg_ne0 idx,hf_F_ne0 idx]
         rw[heq]
         exact Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Or.inl (hJ_div_U (f_hat i) (hI_eq_J ▸ Ideal.subset_span ⟨i,rfl⟩))))
          (Algebra.subset_adjoin (Or.inr rfl))
      exact hV_le hxV
    · rw[hv_inv]
      exact Algebra.subset_adjoin (Or.inl hu_mem)
 have hU_le_W:U_idx≤W:=fun _ hx=>Algebra.subset_adjoin (Or.inl hx)
 have hV_le_W:V_idx≤W:=fun _ hx=>hW_eq_V ▸ Algebra.subset_adjoin (Or.inl hx)
 have hu0:u_val≠0:=mul_ne_zero (hf_F_ne0 idx) (inv_ne_zero (hg_ne0 idx))
 have hv0:v_val≠0:=mul_ne_zero (hg_ne0 idx) (inv_ne_zero (hf_F_ne0 idx))
 refine⟨W,hU_le_W,hV_le_W,⟨u_val,hu_mem⟩,⟨v_val,hv_mem⟩, ?_, ?_, ?_, ?_,hv_sub_one⟩
 · exact isUnit_iff_exists_inv.mpr ⟨⟨u_val⁻¹,Algebra.subset_adjoin (Or.inr rfl)⟩,
    Subtype.ext (mul_inv_cancel₀ hu0)⟩
 · have hv_inv_W:v_val⁻¹∈W:=by rw[hW_eq_V];exact Algebra.subset_adjoin (Or.inr rfl)
   exact isUnit_iff_exists_inv.mpr ⟨⟨v_val⁻¹,hv_inv_W⟩,Subtype.ext (mul_inv_cancel₀ hv0)⟩
 · intro z
   obtain⟨r,k,hrk⟩:=clear_away_subalgebra U_idx u_val hu_mem hu0 z.2
   exact⟨r,k,Subtype.ext hrk⟩
 · intro z
   have hzV:z.1∈Algebra.adjoin C ((V_idx:Set F_ps) ∪ {v_val⁻¹}):=by
    rw[←hW_eq_V];exact z.2
   obtain⟨r,k,hrk⟩:=clear_away_subalgebra V_idx v_val hv_mem hv0 hzV
   exact⟨r,k,Subtype.ext hrk⟩
private lemma isMaximal_comap_of_away_pair
  {C U V W:Type*} [Field C][CommRing U][CommRing V][CommRing W]
  [Algebra C U][Algebra C V][Algebra C W]
  (ιU:U →ₐ[C] W)(ιV:V →ₐ[C] W)
  (hιV_inj:Function.Injective ιV)
  (v_el:V)(hv_unit:IsUnit (ιV v_el))
  (hsurj_V:∀z:W, ∃(r:V)(k:ℕ),z*(ιV v_el)^k=ιV r)
  (M':Ideal V)[M'.IsMaximal](hv_not:v_el∉M')
  (hsurj_C:Function.Surjective (algebraMap C (V ⧸ M'))):
  (M'.map ιV.toRingHom).IsPrime ∧
  (M'.map ιV.toRingHom).comap ιV.toRingHom=M' ∧
  ((M'.map ιV.toRingHom).comap ιU.toRingHom).IsMaximal:=by
 let:Algebra V W:=ιV.toRingHom.toAlgebra
 have hloc_V_W:IsLocalization (Submonoid.powers v_el) W:=by
  refine⟨?_, ?_, ?_⟩
  · rintro ⟨_,k,rfl⟩
    change IsUnit (ιV (v_el^k))
    rw[map_pow];exact hv_unit.pow k
  · intro z
    obtain⟨r,k,hrk⟩:=hsurj_V z
    exact⟨⟨r,⟨_,k,rfl⟩⟩,by change z*ιV (v_el^k)=ιV r;rw[map_pow];exact hrk⟩
  · intro x y h;exact⟨1,by simp[hιV_inj h]⟩
 have hdisj:Disjoint (Submonoid.powers v_el:Set V) (M':Set V):=by
  rw[Set.disjoint_left]
  rintro _ ⟨k,rfl⟩ hkM'
  exact hv_not ((inferInstance:M'.IsMaximal).isPrime.mem_of_pow_mem k hkM')
 let M'_W:Ideal W:=M'.map ιV.toRingHom
 have hM'W_pr:M'_W.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint
  (Submonoid.powers v_el) W M' (inferInstance:M'.IsMaximal).isPrime hdisj
 have hM'W_comap:M'_W.comap ιV.toRingHom=M':=
  ((inferInstance:M'.IsMaximal).eq_of_le (hM'W_pr.comap ιV.toRingHom).ne_top Ideal.le_comap_map).symm
 let M:Ideal U:=M'_W.comap ιU.toRingHom
 let φVW:(V ⧸ M') →+* (W ⧸ M'_W):=Ideal.quotientMap (I:=M') M'_W ιV.toRingHom hM'W_comap.ge
 have hVW_surj:Function.Surjective φVW:=by
  intro y
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain⟨r,k,hrk⟩:=hsurj_V z
  have hvk_not:v_el^k∉M':=fun h=>
   hv_not ((inferInstance:M'.IsMaximal).isPrime.mem_of_pow_mem k h)
  let:Field (V ⧸ M'):=Ideal.Quotient.field M'
  have hq_ne0:Ideal.Quotient.mk M' (v_el^k)≠0:=
   mt Ideal.Quotient.eq_zero_iff_mem.mp hvk_not
  obtain⟨q_inv,hq_inv⟩:=Ideal.Quotient.mk_surjective (Ideal.Quotient.mk M' (v_el^k))⁻¹
  refine⟨Ideal.Quotient.mk M' (r*q_inv), ?_⟩
  have hvk_uW:IsUnit (Ideal.Quotient.mk M'_W (ιV v_el^k)):=
   (hv_unit.pow k).map (Ideal.Quotient.mk M'_W)
  apply hvk_uW.mul_right_cancel
  change Ideal.Quotient.mk M'_W (ιV (r*q_inv))*Ideal.Quotient.mk M'_W (ιV v_el^k) =
   Ideal.Quotient.mk M'_W z*Ideal.Quotient.mk M'_W (ιV v_el^k)
  rw[←(Ideal.Quotient.mk M'_W).map_mul, ←(Ideal.Quotient.mk M'_W).map_mul,hrk,
   map_mul ιV,mul_assoc, ←map_pow ιV, ←map_mul ιV]
  have hq1:q_inv*v_el^k-1∈M':=by
   rw[←Ideal.Quotient.eq,(Ideal.Quotient.mk M').map_mul,hq_inv,inv_mul_cancel₀ hq_ne0];rfl
  have hq1W:Ideal.Quotient.mk M'_W (ιV (q_inv*v_el^k))=1:=by
   rw[←(Ideal.Quotient.mk M'_W).map_one,Ideal.Quotient.eq, ←map_one ιV, ←map_sub]
   exact Ideal.mem_map_of_mem ιV.toRingHom hq1
  rw[(Ideal.Quotient.mk M'_W).map_mul,hq1W,mul_one]
 have hVW_inj:Function.Injective φVW:=fun x₁ x₂ h=>by
  obtain⟨v₁,rfl⟩:=Ideal.Quotient.mk_surjective x₁
  obtain⟨v₂,rfl⟩:=Ideal.Quotient.mk_surjective x₂
  rw[Ideal.Quotient.eq, ←hM'W_comap]
  have h1:Ideal.Quotient.mk M'_W (ιV v₁)=Ideal.Quotient.mk M'_W (ιV v₂):=h
  rw[Ideal.Quotient.eq, ←map_sub] at h1
  exact h1
 let φUW:(U ⧸ M) →+* (W ⧸ M'_W):=Ideal.quotientMap (I:=M) M'_W ιU.toRingHom le_rfl
 have hφUW_inj:Function.Injective φUW:=fun x₁ x₂ h=>by
  obtain⟨u₁,rfl⟩:=Ideal.Quotient.mk_surjective x₁
  obtain⟨u₂,rfl⟩:=Ideal.Quotient.mk_surjective x₂
  rw[Ideal.Quotient.eq]
  have h1:Ideal.Quotient.mk M'_W (ιU u₁)=Ideal.Quotient.mk M'_W (ιU u₂):=h
  rw[Ideal.Quotient.eq, ←map_sub] at h1
  exact h1
 have hφUW_surj:Function.Surjective φUW:=fun y=>by
  obtain⟨x,rfl⟩:=hVW_surj y
  obtain⟨c,rfl⟩:=hsurj_C x
  refine⟨algebraMap C (U ⧸ M) c, ?_⟩
  change Ideal.Quotient.mk M'_W (ιU (algebraMap C U c))=Ideal.Quotient.mk M'_W (ιV (algebraMap C V c))
  rw[ιU.commutes,ιV.commutes]
 let:Field (V ⧸ M'):=Ideal.Quotient.field M'
 let eVW:(V ⧸ M') ≃+* (W ⧸ M'_W):=RingEquiv.ofBijective φVW ⟨hVW_inj,hVW_surj⟩
 let eUW:(U ⧸ M) ≃+* (W ⧸ M'_W):=RingEquiv.ofBijective φUW ⟨hφUW_inj,hφUW_surj⟩
 have hM_max:M.IsMaximal:=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mpr
   ((eUW.trans eVW.symm).toMulEquiv.isField (Field.toIsField (V ⧸ M')))
 exact⟨hM'W_pr,hM'W_comap,hM_max⟩
theorem hjBlowupChart_smooth_of_perturbed_gens
  {C:Type*} [Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3)
  (f_hat:Fin (F.r+1)×Fin 3→ CyclicQuotientRing C n q)
  (hf_ne0:∀i,f_hat i≠0)
  (hf_cong:∀i,f_hat i-hjGen C F hn i ∈
   (maximalIdeal (CyclicQuotientRing C n q))^(2*n^2*F.r+1))
  (M':Ideal (hjPerturbedChart C F f_hat idx))[M'.IsMaximal]
  (hover_V:∀a:CyclicQuotientRing C n q,a∈maximalIdeal (CyclicQuotientRing C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) a.1,
    Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)⟩:hjPerturbedChart C F f_hat idx)∈M')
  (hsurj_C:Function.Surjective (algebraMap C (hjPerturbedChart C F f_hat idx ⧸ M'))):
  IsSmoothLocal2D (Localization.AtPrime M'):=by
 classical
 let A:=CyclicQuotientRing C n q
 let F_ps:=FractionRing (PowerSeries (PowerSeries C))
 let U_idx:=hjBlowupChart C F idx
 let V_idx:=hjPerturbedChart C F f_hat idx
 let jA:A →+* F_ps:=(algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
 let φA_V:A →+* V_idx:=jA.codRestrict V_idx.toSubring fun a=>Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)
 obtain⟨W,hU_le_W,hV_le_W,u_el,v_el,hu_unit_W,hv_unit_W,hsurj_U,hsurj_V,hv_sub_one⟩:=
  hjPerturbedChart_common_away F hn idx f_hat hf_ne0 hf_cong
 let ιU_alg:U_idx →ₐ[C] W:=Subalgebra.inclusion hU_le_W
 let ιV_alg:V_idx →ₐ[C] W:=Subalgebra.inclusion hV_le_W
 let ιU:U_idx →+* W:=ιU_alg.toRingHom
 let ιV:V_idx →+* W:=ιV_alg.toRingHom
 have hιU_inj:Function.Injective ιU:=fun _ _ h=>Subtype.ext (congr_arg (fun w:W=>w.1) h)
 have hιV_inj:Function.Injective ιV:=fun _ _ h=>Subtype.ext (congr_arg (fun w:W=>w.1) h)
 have hv_not_M':v_el∉M':=by
  intro hvM'
  have hsub_M':v_el-1∈M':=
   (Ideal.map_le_iff_le_comap.mpr hover_V) hv_sub_one
  have h1_M':(1:V_idx)∈M':=by
   have h:=M'.sub_mem hvM' hsub_M'
   rwa[sub_sub_cancel] at h
  exact(inferInstance:M'.IsMaximal).ne_top (Ideal.eq_top_of_isUnit_mem M' h1_M' isUnit_one)
 obtain⟨hM'W_pr,hM'W_comap,hM_max⟩:=
  isMaximal_comap_of_away_pair ιU_alg ιV_alg hιV_inj v_el hv_unit_W hsurj_V M' hv_not_M' hsurj_C
 let M'_W:Ideal W:=M'.map ιV
 let M:Ideal U_idx:=M'_W.comap ιU
 have:M'_W.IsPrime:=hM'W_pr
 have:M.IsMaximal:=hM_max
 have hover_U:∀f:A,f∈maximalIdeal A →
   (⟨algebraMap (PowerSeries (PowerSeries C)) F_ps f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:U_idx)∈M:=fun f hf=>by
  change ιU ⟨jA f,Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩∈M'_W
  have heq:ιU ⟨jA f,Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩=ιV (φA_V f):=Subtype.ext rfl
  rw[heq]
  exact Ideal.mem_map_of_mem ιV (hover_V f hf)
 have:IsSmoothLocal2D (Localization.AtPrime M):=
  blowupChart_isSmoothLocal2D_over_maximalIdeal C F hn idx M hover_U
 let e_comap:Localization.AtPrime (M'_W.comap ιV) ≃+* Localization.AtPrime M':=by
  have hcongr:∀{P Q:Ideal V_idx} [P.IsPrime] [Q.IsPrime],P=Q →
    Localization.AtPrime P ≃+* Localization.AtPrime Q:=by
   intro P Q _ _ h;subst h;exact RingEquiv.refl _
  exact hcongr hM'W_comap
 let e1:Localization.AtPrime M' ≃+* Localization.AtPrime M'_W:=
  e_comap.symm.trans (ringEquiv_localization_of_away ιV hιV_inj v_el hv_unit_W hsurj_V M'_W)
 let e2:Localization.AtPrime M ≃+* Localization.AtPrime M'_W:=
  ringEquiv_localization_of_away ιU hιU_inj u_el hu_unit_W hsurj_U M'_W
 let e:Localization.AtPrime M ≃+* Localization.AtPrime M':=e2.trans e1.symm
 exact IsSmoothLocal2D.of_ringEquiv (R:=Localization.AtPrime M)
  { toFun:=e
    invFun:=e.symm
    left_inv:=e.left_inv
    right_inv:=e.right_inv
    map_mul':=map_mul e
    map_add':=map_add e }
end CompletedChartSmoothness
section SingleCyclicQuotientResolution
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
private lemma inv_mem_of_isUnit_subalg{O:Subalgebra C K}{x:O}(hx:IsUnit x):
  x.1⁻¹∈O:=by
 obtain⟨u,hu⟩:=hx
 have h1:x.1*(u⁻¹:Oˣ).1.1=1:=
  congr_arg Subtype.val (show x*(u⁻¹:Oˣ).1=1 by rw[←hu];exact Units.mul_inv u)
 have hx0:x.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
 have heq:x.1⁻¹=(u⁻¹:Oˣ).1.1:=by
  apply mul_left_cancel₀ hx0
  rw[mul_inv_cancel₀ hx0,h1]
 exact heq ▸ (u⁻¹:Oˣ).1.2
private lemma faithfullyFlat_of_ringEquiv
  {R Rhat A:Type*} [CommRing R][CommRing Rhat][CommRing A]
  [Algebra R Rhat][Module.FaithfullyFlat R Rhat]
  (e:Rhat ≃+* A):
  letI:Algebra R A:=(e.toRingHom.comp (algebraMap R Rhat)).toAlgebra
  Module.FaithfullyFlat R A:=by
 let:Algebra R A:=(e.toRingHom.comp (algebraMap R Rhat)).toAlgebra
 let eLin:Rhat ≃ₗ[R] A:=
  { toFun:=e
    invFun:=e.symm
    left_inv:=e.symm_apply_apply
    right_inv:=e.apply_symm_apply
    map_add':=e.map_add
    map_smul':=fun r x=>by
     rw[RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,e.map_mul];rfl }
 exact Module.FaithfullyFlat.of_linearEquiv (R:=R) (M:=Rhat) eLin.symm
private lemma completion_ringEquiv_props
  {R A:Type*} [CommRing R][IsLocalRing R][IsNoetherianRing R]
  [CommRing A][IsLocalRing A]
  (e:AdicCompletion (maximalIdeal R) R ≃+* A):
  let φ:R →+* A:=e.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  (maximalIdeal R).map φ=maximalIdeal A ∧
  ∀(k:ℕ) (a:A), ∃r:R,a-φ r∈(maximalIdeal A)^k:=by
 let Rhat:=AdicCompletion (maximalIdeal R) R
 let φ:R →+* A:=e.toRingHom.comp (algebraMap R Rhat)
 have he_max:(maximalIdeal Rhat).map e.toRingHom=maximalIdeal A:=by
  apply le_antisymm
  · rw[Ideal.map_le_iff_le_comap]
    intro x hx
    rw[Ideal.mem_comap,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    exact((IsLocalRing.mem_maximalIdeal _).mp hx) (by
     have h1:=hu.map e.symm.toRingHom
     change IsUnit (e.symm (e x)) at h1
     rwa[e.symm_apply_apply] at h1)
  · intro y hy
    have hx:e.symm y∈maximalIdeal Rhat:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     exact((IsLocalRing.mem_maximalIdeal _).mp hy) (by
      have h1:=hu.map e.toRingHom
      change IsUnit (e (e.symm y)) at h1
      rwa[e.apply_symm_apply] at h1)
    have hmem:e (e.symm y)∈(maximalIdeal Rhat).map e.toRingHom:=
     Ideal.mem_map_of_mem e.toRingHom hx
    rwa[e.apply_symm_apply] at hmem
 have hmap_max:(maximalIdeal R).map φ=maximalIdeal A:=by
  dsimp only[φ]
  rw[←Ideal.map_map, ←AdicCompletion.maximalIdeal_eq_map (R:=R),he_max]
 refine⟨hmap_max,fun k a=> ?_⟩
 let x:Rhat:=e.symm a
 obtain⟨r,hr⟩:=Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) k x)
 refine⟨r, ?_⟩
 have heval_eq:AdicCompletion.eval (maximalIdeal R) R k (x-algebraMap R Rhat r)=0:=by
  have h1:AdicCompletion.evalₐ (maximalIdeal R) k (x-algebraMap R Rhat r)=0:=by
   rw[map_sub,AdicCompletion.algebraMap_apply,AdicCompletion.evalₐ_of,Algebra.algebraMap_self,
    RingHom.id_apply,hr,sub_self]
  have h2:=AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal R) (n:=k) (x-algebraMap R Rhat r) (by simp)
  rw[h1,map_zero] at h2
  exact h2.symm
 have hker:x-algebraMap R Rhat r∈((maximalIdeal R)^k).map (algebraMap R Rhat):=by
  have hsmul:x-algebraMap R Rhat r∈((maximalIdeal R)^k•(⊤ : Submodule R Rhat)):=by
   rw[AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal R).fg_of_isNoetherianRing]
   exact heval_eq
  rw[Ideal.smul_top_eq_map] at hsmul
  exact hsmul
 have hmemA:e (x-algebraMap R Rhat r)∈(maximalIdeal A)^k:=by
  rw[←hmap_max, ←Ideal.map_pow]
  dsimp only[φ]
  rw[←Ideal.map_map]
  exact Ideal.mem_map_of_mem e.toRingHom hker
 rwa[e.map_sub,e.apply_symm_apply] at hmemA
omit [IsAlgClosed C] in
private lemma finiteType_adjoin_finset{ι:Type*} [Fintype ι](R:Subalgebra C K)(g:ι→K):
  let B:Subalgebra C K:=Algebra.adjoin C ((R:Set K) ∪ Set.range g)
  letI:Algebra R B:=(Subalgebra.inclusion (fun _ hx=>Algebra.subset_adjoin (Or.inl hx))).toRingHom.toAlgebra
  Algebra.FiniteType R B:=by
 classical
 let B:Subalgebra C K:=Algebra.adjoin C ((R:Set K) ∪ Set.range g)
 have hR_le_B:R≤B:=fun _ hx=>Algebra.subset_adjoin (Or.inl hx)
 let:Algebra R B:=(Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
 refine⟨Finset.univ.image (fun i:ι=>(⟨g i,Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)⟩:B)), ?_⟩
 rw[eq_top_iff]
 intro b _
 have hmem:b.1∈(Algebra.adjoin R (Finset.univ.image g:Set K)):=by
  refine Algebra.adjoin_induction ?_ (fun c=>Subalgebra.algebraMap_mem _ (algebraMap C R c))
   (fun _ _ _ _ hx hy=>Subalgebra.add_mem _ hx hy)
   (fun _ _ _ _ hx hy=>Subalgebra.mul_mem _ hx hy) b.2
  rintro w (hw | ⟨i,rfl⟩)
  · exact Subalgebra.algebraMap_mem _ (⟨w,hw⟩:R)
  · exact Algebra.subset_adjoin (by simp)
 have hsub_in:∀x∈Algebra.adjoin R (Finset.univ.image g:Set K),x∈B:=fun x hx=>by
  refine Algebra.adjoin_induction ?_ (fun r=>hR_le_B r.2)
   (fun _ _ _ _ h1 h2=>B.add_mem h1 h2) (fun _ _ _ _ h1 h2=>B.mul_mem h1 h2) hx
  rintro _ hw;simp only[Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.mem_range] at hw
  obtain⟨i,rfl⟩:=hw;exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
 have hlift:∀x (hx:x∈Algebra.adjoin R (Finset.univ.image g:Set K)),
   (⟨x,hsub_in x hx⟩:B)∈Algebra.adjoin R
    ((Finset.univ.image (fun i:ι=>(⟨g i,Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)⟩:B)):Set B)):=by
  intro x hx
  refine Algebra.adjoin_induction ?_ (fun r=>Subalgebra.algebraMap_mem _ r)
   (fun _ _ _ _ ihu ihv=>Subalgebra.add_mem _ ihu ihv)
   (fun _ _ _ _ ihu ihv=>Subalgebra.mul_mem _ ihu ihv) hx
  rintro w hw
  simp only[Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.mem_range] at hw
  obtain⟨i,rfl⟩:=hw
  exact Algebra.subset_adjoin (by simp)
 exact hlift b.1 hmem
private lemma isSmoothLocal2D_of_adicQuot_bijective
  {C B V:Type*} [Field C][CommRing B][CommRing V][Algebra C B][Algebra C V]
  [IsNoetherianRing B][IsDomain B]
  (N:Ideal B)[N.IsMaximal](M':Ideal V)[M'.IsMaximal]
  (ι:B →+* V)(hNM':N.map ι=M')
  (hbij_k:∀k:ℕ,Function.Bijective
   (Ideal.quotientMap (I:=N^k) (M'^k) ι (by
    rw[←Ideal.map_le_iff_le_comap,Ideal.map_pow,hNM'])))
  (hC_V_surj:Function.Surjective (algebraMap C (V ⧸ M')))
  (hVM'_sm:IsSmoothLocal2D (Localization.AtPrime M')):
  IsSmoothLocal2D (Localization.AtPrime N):=by
 classical
 have:IsSmoothLocal2D (Localization.AtPrime M'):=hVM'_sm
 have hC_res_surj:Function.Surjective (algebraMap C (ResidueField (Localization.AtPrime M'))):=by
  have hbij1:=quotient_localization_atMaximal_bijective M' 1
  let e1:(V ⧸ M'^1) ≃+*
    (Localization.AtPrime M' ⧸ maximalIdeal (Localization.AtPrime M')^1):=
   RingEquiv.ofBijective _ hbij1
  let eRes:(V ⧸ M') ≃+* ResidueField (Localization.AtPrime M'):=
   (Ideal.quotEquivOfEq (pow_one M').symm).trans
    (e1.trans (Ideal.quotEquivOfEq (pow_one (maximalIdeal (Localization.AtPrime M')))))
  intro z
  obtain⟨y,rfl⟩:=eRes.surjective z
  obtain⟨c,rfl⟩:=hC_V_surj y
  refine⟨c, ?_⟩
  change Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime M'))
    (algebraMap C (Localization.AtPrime M') c) =
   Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime M'))
    (algebraMap V (Localization.AtPrime M') (algebraMap C V c))
  rw[IsScalarTower.algebraMap_apply C V (Localization.AtPrime M') c]
 have:IsSmoothLocal2D
   (AdicCompletion (maximalIdeal (Localization.AtPrime M')) (Localization.AtPrime M')):=
  isSmoothLocal2D_adicCompletion hC_res_surj
 let e_BN_B:AdicCompletion N B ≃+*
   AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N):=
  adicCompletion_localization_atMaximal_equiv N
 let e_B_V:AdicCompletion N B ≃+* AdicCompletion M' V:=
  adicCompletion_ringEquiv_of_quot N M' ι hNM'.le hbij_k
 let e_V_VM:AdicCompletion M' V ≃+*
   AdicCompletion (maximalIdeal (Localization.AtPrime M')) (Localization.AtPrime M'):=
  adicCompletion_localization_atMaximal_equiv M'
 let e_BN_VM:AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N) ≃+*
   AdicCompletion (maximalIdeal (Localization.AtPrime M')) (Localization.AtPrime M'):=
  e_BN_B.symm.trans (e_B_V.trans e_V_VM)
 have hBN_hat_sm:IsSmoothLocal2D
   (AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N)):=
  IsSmoothLocal2D.of_ringEquiv e_BN_VM.symm
 have:IsNoetherianRing (Localization.AtPrime N):=
  IsLocalization.isNoetherianRing N.primeCompl _ inferInstance
 have:IsDomain (Localization.AtPrime N):=
  IsLocalization.isDomain_localization N.primeCompl_le_nonZeroDivisors
 exact isSmoothLocal2D_of_adicCompletion hBN_hat_sm
omit [IsAlgClosed C] in
private lemma blowup_chart_tensor_equiv
  {X:ProjModel C K}(Q₀:X.ClosedPt)
  {n q:ℕ}(F:HJFan n q)
  (eQ₀:AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q)
  (f:Fin (F.r+1)×Fin 3→Q₀.1)
  (hf_ne0:∀i,f i≠0)
  (idx:Fin (F.r+1)×Fin 3):
  let B_idx:Subalgebra C K:=
   Algebra.adjoin C ((Q₀.1:Set K) ∪ Set.range (fun i=>(f i).1*(f idx).1⁻¹))
  let φ:Q₀.1 →+* CyclicQuotientRing C n q:=
   eQ₀.toRingHom.comp (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1))
  let f_hat:Fin (F.r+1)×Fin 3→ CyclicQuotientRing C n q:=fun i=>φ (f i)
  let V_idx:Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
   hjPerturbedChart C F f_hat idx
  letI:Algebra Q₀.1 (CyclicQuotientRing C n q):=φ.toAlgebra
  letI:Algebra Q₀.1 B_idx:=
   (Subalgebra.inclusion (fun _ hx=>Algebra.subset_adjoin (Or.inl hx))).toRingHom.toAlgebra
  (∀i,f_hat i≠0) ∧
  ∃(ι:B_idx →+* V_idx) (μ:CyclicQuotientRing C n q ⊗[Q₀.1] B_idx ≃+* V_idx),
   (∀r:Q₀.1,
    (⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) (φ r).1,
     Algebra.subset_adjoin (Or.inl ⟨(φ r).1,(φ r).2,rfl⟩)⟩:V_idx) =
     ι (algebraMap Q₀.1 B_idx r)) ∧
   (∀(a:CyclicQuotientRing C n q)(b:B_idx),
    μ (a ⊗ₜ[Q₀.1] b) =
     ⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) a.1,
      Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)⟩*ι b):=by
 classical
 let A:=CyclicQuotientRing C n q
 let F_ps:=FractionRing (PowerSeries (PowerSeries C))
 let R:=Q₀.1
 have:IsLocalRing R:=inferInstance
 have:IsNoetherianRing R:=inferInstance
 have:IsFractionRing R K:=inferInstance
 let φ:R →+* A:=eQ₀.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
 have:Module.Flat R (AdicCompletion (maximalIdeal R) R):=AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
 have:Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R):=
  Module.FaithfullyFlat.of_flat_of_isLocalHom
 let:Algebra R A:=φ.toAlgebra
 have:Module.FaithfullyFlat R A:=faithfullyFlat_of_ringEquiv eQ₀
 have hφ_inj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro r hr
  have hmem:r∈((⊥ : Ideal R).map (algebraMap R A)).comap (algebraMap R A):=by
   rw[Ideal.mem_comap]
   change φ r∈_
   rw[hr];exact zero_mem _
  rwa[Ideal.comap_map_eq_self_of_faithfullyFlat (⊥ : Ideal R),Ideal.mem_bot] at hmem
 let jA:A →+* F_ps:=(algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
 have hjA_inj:Function.Injective jA:=fun a₁ a₂ h=>
  Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) F_ps h)
 let B_idx:Subalgebra C K:=
  Algebra.adjoin C ((Q₀.1:Set K) ∪ Set.range (fun i=>(f i).1*(f idx).1⁻¹))
 let f_hat:Fin (F.r+1)×Fin 3→ A:=fun i=>φ (f i)
 have hf_hat_ne0:∀i,f_hat i≠0:=fun i=>(map_ne_zero_iff φ hφ_inj).mpr (hf_ne0 i)
 let V_idx:Subalgebra C F_ps:=hjPerturbedChart C F f_hat idx
 have hR_le_B:R≤B_idx:=fun _ hx=>Algebra.subset_adjoin (Or.inl hx)
 let:Algebra R B_idx:=(Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
 have hB_clear:∀b:B_idx, ∃(k:ℕ) (r:R),b.1*(f idx).1^k=r.1:=fun b=>by
  refine Algebra.adjoin_induction ?_ (fun c=>⟨0,algebraMap C R c,by simp⟩)
   (fun x y _ _ ⟨k₁,r₁,h₁⟩ ⟨k₂,r₂,h₂⟩=>
    ⟨k₁+k₂,r₁*f idx^k₂+r₂*f idx^k₁,by
     change (x+y)*(f idx).1^(k₁+k₂)=r₁.1*(f idx).1^k₂+r₂.1*(f idx).1^k₁
     rw[pow_add,add_mul, ←mul_assoc,h₁,mul_comm ((f idx).1^k₁), ←mul_assoc,h₂]⟩)
   (fun x y _ _ ⟨k₁,r₁,h₁⟩ ⟨k₂,r₂,h₂⟩=>
    ⟨k₁+k₂,r₁*r₂,by
     change x*y*(f idx).1^(k₁+k₂)=r₁.1*r₂.1
     rw[pow_add, ←h₁, ←h₂];ring⟩) b.2
  rintro w (hw | ⟨i,rfl⟩)
  · exact⟨0,⟨w,hw⟩,by simp⟩
  · exact⟨1,f i,by
     have hne:(f idx).1≠0:=fun h0=>hf_ne0 idx (Subtype.ext h0)
     rw[pow_one,mul_assoc,inv_mul_cancel₀ hne,mul_one]⟩
 have hK_units:∀s:nonZeroDivisors R,IsUnit (jA (φ s.1)):=fun s=>
  IsUnit.mk0 _ ((map_ne_zero_iff jA hjA_inj).mpr ((map_ne_zero_iff φ hφ_inj).mpr (nonZeroDivisors.ne_zero s.2)))
 let ψ:K →+* F_ps:=IsLocalization.lift (M:=nonZeroDivisors R) (g:=jA.comp φ) hK_units
 have hψ_R:∀r:R,ψ r.1=jA (φ r):=fun r=>IsLocalization.lift_eq hK_units r
 have hψ_B_mem:∀b:B_idx,ψ b.1∈V_idx:=fun b=>by
  refine Algebra.adjoin_induction ?_ ?_ (fun x y _ _ hx hy=>by rw[map_add];exact V_idx.add_mem hx hy)
   (fun x y _ _ hx hy=>by rw[map_mul];exact V_idx.mul_mem hx hy) b.2
  · rintro w (hw | ⟨i,rfl⟩)
    · rw[show ψ w=jA (φ ⟨w,hw⟩) from hψ_R ⟨w,hw⟩]
      exact Algebra.subset_adjoin (Or.inl ⟨(φ ⟨w,hw⟩).1,(φ ⟨w,hw⟩).2,rfl⟩)
    · rw[map_mul,map_inv₀,hψ_R (f i),hψ_R (f idx)]
      exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
  · intro c
    have hcR:(algebraMap C K c)=(algebraMap C R c).1:=rfl
    rw[hcR,hψ_R]
    exact Algebra.subset_adjoin (Or.inl ⟨(φ (algebraMap C R c)).1,(φ (algebraMap C R c)).2,rfl⟩)
 let ι:B_idx →+* V_idx:=(ψ.comp B_idx.val.toRingHom).codRestrict V_idx.toSubring (fun b=>hψ_B_mem b)
 let φA_V:A →+* V_idx:=jA.codRestrict V_idx.toSubring fun a=>Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)
 have hcompat:∀r:R,φA_V (φ r)=ι (algebraMap R B_idx r):=fun r=>Subtype.ext (hψ_R r).symm
 have hgen_V:∀v:V_idx,v∈Subring.closure (Set.range φA_V ∪ Set.range ι):=fun v=>by
  suffices ∀z∈V_idx, ∀hz:z∈V_idx,(⟨z,hz⟩:V_idx)∈Subring.closure (Set.range φA_V ∪ Set.range ι) from
   this v.1 v.2 v.2
  intro z hz
  refine Algebra.adjoin_induction ?_ ?_
   (fun x y hx hy ihx ihy _=>Subring.add_mem _ (ihx hx) (ihy hy))
   (fun x y hx hy ihx ihy _=>Subring.mul_mem _ (ihx hx) (ihy hy)) hz
  · rintro w (⟨a,ha,rfl⟩ | ⟨i,rfl⟩) _
    · exact Subring.subset_closure (Or.inl ⟨⟨a,ha⟩,Subtype.ext rfl⟩)
    · let bi:B_idx:=⟨(f i).1*(f idx).1⁻¹,Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)⟩
      refine Subring.subset_closure (Or.inr ⟨bi,Subtype.ext ?_⟩)
      change ψ ((f i).1*(f idx).1⁻¹)=_
      rw[map_mul,map_inv₀,hψ_R (f i),hψ_R (f idx)];rfl
  · intro c _
    exact Subring.subset_closure (Or.inl ⟨algebraMap C A c,Subtype.ext rfl⟩)
 obtain⟨μ,hμ⟩:=tensor_equiv_blowup_chart (R:=R) (A:=A) (B:=B_idx) (V:=V_idx)
  jA hjA_inj hφ_inj B_idx.val.toRingHom (fun _ _ h=>Subtype.ext h) (fun _=>rfl)
  (f idx) (hf_ne0 idx) hB_clear V_idx.val.toRingHom (fun _ _ h=>Subtype.ext h)
  φA_V ι (fun _=>rfl) hcompat
  (fun b k r hkr=>by
   change ψ b.1*(jA (φ (f idx)))^k=jA (φ r)
   rw[←hψ_R (f idx), ←hψ_R r, ←map_pow, ←map_mul]
   exact congr_arg ψ hkr)
  hgen_V
 exact⟨hf_hat_ne0,ι,μ,hcompat,hμ⟩
private lemma quot_surj_of_tensor_equiv
  {C R A B V:Type*} [Field C][CommRing R][CommRing A][CommRing B][CommRing V]
  [Algebra C R][Algebra C A][Algebra C B][Algebra C V]
  [Algebra R A][Algebra R B][Module.FaithfullyFlat R A][IsScalarTower C R B]
  (φA_V:A →+* V)(ι:B →+* V)
  (hcompat:∀r:R,φA_V (algebraMap R A r)=ι (algebraMap R B r))
  (μ:A ⊗[R] B ≃+* V)(hμ:∀a b,μ (a ⊗ₜ[R] b)=φA_V a*ι b)
  (mR:Ideal R)(mA:Ideal A)(N:Ideal B)[N.IsMaximal]
  (hmN:mR.map (algebraMap R B)≤N)
  (hmap_max:mR.map (algebraMap R A)=mA)
  (hsurj_A:∀(k:ℕ)(a:A), ∃r:R,a-algebraMap R A r∈mA^k)
  (hC_A_res:∀a:A, ∃c:C,a-algebraMap C A c∈mA)
  (hφA_C:∀c:C,φA_V (algebraMap C A c)=algebraMap C V c)
  (hC_B_res:∀b:B, ∃c:C,b-algebraMap C B c∈N):
  (N.map ι).IsMaximal ∧
  (∀k:ℕ,Function.Bijective
   (Ideal.quotientMap (I:=N^k) ((N.map ι)^k) ι (by
    rw[←Ideal.map_le_iff_le_comap,Ideal.map_pow]))) ∧
  (∀a:A,a∈mA→φA_V a∈N.map ι) ∧
  Function.Surjective (algebraMap C (V ⧸ N.map ι)):=by
 classical
 have hbij_k:∀k:ℕ,Function.Bijective
   (Ideal.quotientMap (I:=N^k) ((N.map ι)^k) ι (by
    rw[←Ideal.map_le_iff_le_comap,Ideal.map_pow])):=
  fun k=>quotient_pow_bijective_of_tensor_equiv ι φA_V hcompat μ hμ mR N hmN
   (fun m a=>by rw[hmap_max];exact hsurj_A m a) k
 let M':Ideal V:=N.map ι
 let e1:(B ⧸ N) ≃+* (V ⧸ M'):=
  (Ideal.quotEquivOfEq (pow_one N).symm).trans
   ((RingEquiv.ofBijective _ (hbij_k 1)).trans (Ideal.quotEquivOfEq (pow_one M')))
 let:Field (B ⧸ N):=Ideal.Quotient.field N
 have hM'_max:M'.IsMaximal:=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient M').mpr
   (e1.symm.toMulEquiv.isField (Field.toIsField (B ⧸ N)))
 have hover_V:∀a:A,a∈mA→φA_V a∈M':=fun a ha=>by
  have h1:mA.map φA_V≤M':=by
   rw[←hmap_max,Ideal.map_map]
   have hcomp:φA_V.comp (algebraMap R A)=ι.comp (algebraMap R B):=RingHom.ext hcompat
   rw[hcomp, ←Ideal.map_map]
   exact Ideal.map_mono hmN
  exact h1 (Ideal.mem_map_of_mem φA_V ha)
 have hC_V_surj:Function.Surjective (algebraMap C (V ⧸ M')):=by
  intro y
  obtain⟨x,rfl⟩:=e1.surjective y
  obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective x
  obtain⟨c₀,hb_mod⟩:=hC_B_res b
  have hEq_b:Ideal.Quotient.mk N b=Ideal.Quotient.mk N (algebraMap R B (algebraMap C R c₀)):=by
   rw[←IsScalarTower.algebraMap_apply C R B c₀]
   exact Ideal.Quotient.eq.mpr hb_mod
  obtain⟨c₁,ha⟩:=hC_A_res (algebraMap R A (algebraMap C R c₀))
  refine⟨c₁, ?_⟩
  rw[hEq_b]
  have he1_mk:e1 (Ideal.Quotient.mk N (algebraMap R B (algebraMap C R c₀))) =
    Ideal.Quotient.mk M' (ι (algebraMap R B (algebraMap C R c₀))):=rfl
  rw[he1_mk,IsScalarTower.algebraMap_apply C V (V ⧸ M'),Ideal.Quotient.algebraMap_eq,
   ←hφA_C c₁, ←hcompat,Ideal.Quotient.eq, ←φA_V.map_sub]
  exact M'.neg_mem_iff.mp (by rw[←φA_V.map_neg,neg_sub];exact hover_V _ ha)
 exact⟨hM'_max,hbij_k,hover_V,hC_V_surj⟩
private lemma blowup_chart_perturbed_bridge
  {X:ProjModel C K}(Q₀:X.ClosedPt)
  {n q:ℕ}(F:HJFan n q)
  (eQ₀:AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q)
  (f:Fin (F.r+1)×Fin 3→Q₀.1)
  (hf_ne0:∀i,f i≠0)
  (idx:Fin (F.r+1)×Fin 3)
  {X':ProjModel C K}(Q':X'.ClosedPt)
  (hle:Q₀.1≤Q'.1)
  (hB_le:Algebra.adjoin C ((Q₀.1:Set K) ∪
   Set.range (fun i=>(f i).1*(f idx).1⁻¹))≤Q'.1):
  let B_idx:Subalgebra C K:=
   Algebra.adjoin C ((Q₀.1:Set K) ∪ Set.range (fun i=>(f i).1*(f idx).1⁻¹))
  let f_hat:Fin (F.r+1)×Fin 3→ CyclicQuotientRing C n q:=
   fun i=>eQ₀ (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1) (f i))
  let V_idx:Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
   hjPerturbedChart C F f_hat idx
  let N:Ideal B_idx:=(maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom
  (∀i,f_hat i≠0) ∧
  ∃(ι:B_idx →+* V_idx),
   N.IsMaximal∧(N.map ι).IsMaximal ∧
   (∀k:ℕ,Function.Bijective
    (Ideal.quotientMap (I:=N^k) ((N.map ι)^k) ι (by
     rw[←Ideal.map_le_iff_le_comap,Ideal.map_pow]))) ∧
   (∀a:CyclicQuotientRing C n q,a∈maximalIdeal (CyclicQuotientRing C n q) →
    (⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) a.1,
     Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)⟩:V_idx)∈N.map ι) ∧
   Function.Surjective (algebraMap C (V_idx ⧸ N.map ι)):=by
 classical
 let A:=CyclicQuotientRing C n q
 let F_ps:=FractionRing (PowerSeries (PowerSeries C))
 let R:=Q₀.1
 have:IsLocalRing R:=inferInstance
 have:IsNoetherianRing R:=inferInstance
 let φ:R →+* A:=eQ₀.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
 have hcomp_props:=completion_ringEquiv_props eQ₀
 have hmap_max:(maximalIdeal R).map φ=maximalIdeal A:=hcomp_props.1
 have hsurj_A:∀(k:ℕ) (a:A), ∃r:R,a-φ r∈(maximalIdeal A)^k:=hcomp_props.2
 have:Module.Flat R (AdicCompletion (maximalIdeal R) R):=AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
 have:Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R):=
  Module.FaithfullyFlat.of_flat_of_isLocalHom
 let:Algebra R A:=φ.toAlgebra
 have:Module.FaithfullyFlat R A:=faithfullyFlat_of_ringEquiv eQ₀
 let B_idx:Subalgebra C K:=
  Algebra.adjoin C ((Q₀.1:Set K) ∪ Set.range (fun i=>(f i).1*(f idx).1⁻¹))
 let f_hat:Fin (F.r+1)×Fin 3→ A:=fun i=>φ (f i)
 let V_idx:Subalgebra C F_ps:=hjPerturbedChart C F f_hat idx
 have hR_le_B:R≤B_idx:=fun _ hx=>Algebra.subset_adjoin (Or.inl hx)
 let:Algebra R B_idx:=(Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
 have:IsScalarTower C R B_idx:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 obtain⟨hf_hat_ne0,ι,μ,hcompat,hμ⟩:=blowup_chart_tensor_equiv Q₀ F eQ₀ f hf_ne0 idx
 let jA:A →+* F_ps:=(algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
 let φA_V:A →+* V_idx:=jA.codRestrict V_idx.toSubring fun a=>Algebra.subset_adjoin (Or.inl ⟨a.1,a.2,rfl⟩)
 let N:Ideal B_idx:=(maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom
 have hN_max:N.IsMaximal:=by
  let evB:B_idx →ₐ[C] C:=Q'.ev.comp (Subalgebra.inclusion hB_le)
  have hker:RingHom.ker evB.toRingHom=N:=by
   ext b;exact ProjModel.ClosedPt.ev_eq_zero_iff Q' ⟨b.1,hB_le b.2⟩
  have hsurj:Function.Surjective evB:=fun c=>⟨algebraMap C B_idx c,evB.commutes c⟩
  let eQ:(B_idx ⧸ N) ≃+* C:=
   (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient N).mpr
   (eQ.toMulEquiv.isField (Field.toIsField C))
 have:N.IsMaximal:=hN_max
 have hmN:(maximalIdeal R).map (algebraMap R B_idx)≤N:=by
  rw[Ideal.map_le_iff_le_comap]
  intro r hr
  exact(ProjModel.ClosedPt.isDominatedBy_of_closedPt Q₀ Q' hle).2 r hr
 have hC_A_res:∀a:A, ∃c:C,a-algebraMap C A c∈maximalIdeal A:=fun a=>by
  refine⟨PowerSeries.coeff 0 (PowerSeries.coeff 0 a.1), ?_⟩
  rw[CyclicQuotientRing.mem_maximalIdeal_iff]
  have hc_val:(algebraMap C A (PowerSeries.coeff 0 (PowerSeries.coeff 0 a.1))).1 =
    PowerSeries.C (PowerSeries.C (PowerSeries.coeff 0 (PowerSeries.coeff 0 a.1))):=by
   simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
  rw[Subalgebra.coe_sub,hc_val];simp
 have hφA_C:∀c:C,φA_V (algebraMap C A c)=algebraMap C V_idx c:=fun c=>by
  apply Subtype.ext
  change algebraMap (PowerSeries (PowerSeries C)) F_ps (algebraMap C (PowerSeries (PowerSeries C)) c) =
   algebraMap C F_ps c
  exact(IsScalarTower.algebraMap_apply C (PowerSeries (PowerSeries C)) F_ps c).symm
 have hC_B_res:∀b:B_idx, ∃c:C,b-algebraMap C B_idx c∈N:=fun b=>
  ⟨Q'.ev ⟨b.1,hB_le b.2⟩,ProjModel.ClosedPt.sub_ev_mem_maximalIdeal Q' ⟨b.1,hB_le b.2⟩⟩
 obtain⟨hM'_max,hbij_k,hover_V,hC_V_surj⟩:=
  quot_surj_of_tensor_equiv φA_V ι hcompat μ hμ (maximalIdeal R) (maximalIdeal A) N
   hmN hmap_max hsurj_A hC_A_res hφA_C hC_B_res
 exact⟨hf_hat_ne0,ι,hN_max,hM'_max,hbij_k,hover_V,hC_V_surj⟩
private lemma isSmoothLocal2D_of_blowup_chart_over_cyclic
    {X : ProjModel C K} (Q₀ : X.ClosedPt)
    {n q : ℕ} (F : HJFan n q) (hn : 0 < n)
    (eQ₀ : AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q)
    (f : Fin (F.r + 1) × Fin 3 → Q₀.1)
    (hf_ne0 : ∀ i, f i ≠ 0)
    (hf_cong : ∀ i,
      eQ₀ (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1) (f i)) - hjGen C F hn i ∈
        (maximalIdeal (CyclicQuotientRing C n q)) ^ (2 * n ^ 2 * F.r + 1))
    (idx : Fin (F.r + 1) × Fin 3)
    {X' : ProjModel C K} (Q' : X'.ClosedPt)
    (hle : Q₀.1 ≤ Q'.1)
    (hB_le : Algebra.adjoin C ((Q₀.1 : Set K) ∪
      Set.range (fun i => (f i).1 * (f idx).1⁻¹)) ≤ Q'.1)
    (hQ'_eq : Q'.1 = @locSubalgebra C K _ _ _
      (Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹)))
      ((maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom)
      ((Ideal.IsPrime.comap _))) :
    IsSmoothLocal2D Q'.1 := by
  classical
  let R := Q₀.1
  let B_idx : Subalgebra C K :=
    Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
  let f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q :=
    fun i => eQ₀ (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1) (f i))
  let V_idx : Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) :=
    hjPerturbedChart C F f_hat idx
  let N : Ideal B_idx := (maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom
  obtain ⟨hf_hat_ne0, ι, hN_max, hM'_max, hbij_k, hover_V, hC_V_surj⟩ :=
    blowup_chart_perturbed_bridge Q₀ F eQ₀ f hf_ne0 idx Q' hle hB_le
  let M' : Ideal V_idx := N.map ι
  have : N.IsMaximal := hN_max
  have : M'.IsMaximal := hM'_max
  have hVM'_sm : IsSmoothLocal2D (Localization.AtPrime M') :=
    hjBlowupChart_smooth_of_perturbed_gens F hn idx f_hat hf_hat_ne0 hf_cong M' hover_V hC_V_surj
  have hR_le_B : R ≤ B_idx := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let : Algebra R B_idx := (Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
  have : Algebra.FiniteType R B_idx :=
    finiteType_adjoin_finset R (fun i => (f i).1 * (f idx).1⁻¹)
  have : IsNoetherianRing B_idx := Algebra.FiniteType.isNoetherianRing R B_idx
  have : IsSmoothLocal2D (Localization.AtPrime N) :=
    isSmoothLocal2D_of_adicQuot_bijective N M' ι rfl hbij_k hC_V_surj hVM'_sm
  let eLoc : Localization.AtPrime N ≃+* locSubalgebra B_idx N := locSubalgebraEquiv B_idx N
  have : IsSmoothLocal2D (locSubalgebra B_idx N) :=
    IsSmoothLocal2D.of_ringEquiv (R := Localization.AtPrime N)
      { toFun := eLoc
        invFun := eLoc.symm
        left_inv := eLoc.left_inv
        right_inv := eLoc.right_inv
        map_mul' := map_mul eLoc
        map_add' := map_add eLoc }
  let eEq_ring : locSubalgebra B_idx N ≃+* Q'.1 :=
    RingEquiv.ofBijective
      ({ toFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hQ'_eq x.1).mpr x.2⟩
         map_one' := rfl
         map_mul' := fun _ _ => rfl
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : locSubalgebra B_idx N →+* Q'.1)
      ⟨fun _ _ h => Subtype.ext (congr_arg (fun w : Q'.1 => w.1) h),
       fun y => ⟨⟨y.1, (SetLike.ext_iff.mp hQ'_eq y.1).mp y.2⟩, Subtype.ext rfl⟩⟩
  exact IsSmoothLocal2D.of_ringEquiv eEq_ring
theorem resolve_single_cyclic_quotient
  (X:ProjModel C K)(Q₀:X.ClosedPt)
  {n q:ℕ}(hn:2≤n)(hq1:1≤q)(hqn:q<n)(hcop:Nat.Coprime n q)
  (eQ₀:AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q):
  ∃(X':ProjModel C K) (hdom:Dominates X' X),
   (∀Q':X'.ClosedPt,mapClosedPt hdom Q'=Q₀→IsSmoothLocal2D Q'.1) ∧
   (∀Q':X'.ClosedPt,mapClosedPt hdom Q'≠Q₀→Q'.1=(mapClosedPt hdom Q').1):=by
 classical
 have hn0:0<n:=by omega
 let F:=HJFan.ofCoprime n q hn hq1 hqn hcop
 let A:=CyclicQuotientRing C n q
 let R:=Q₀.1
 have:IsLocalRing R:=inferInstance
 have:IsNoetherianRing R:=inferInstance
 have:IsNoetherianRing A:=CyclicQuotientRing.isNoetherianRing C n q hn0
 let φ:R →+* A:=eQ₀.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
 have hcomp_props:=completion_ringEquiv_props eQ₀
 have hmap_max:(maximalIdeal R).map φ=maximalIdeal A:=hcomp_props.1
 have hsurj_A:∀(k:ℕ) (a:A), ∃r:R,a-φ r∈(maximalIdeal A)^k:=hcomp_props.2
 have:Module.Flat R (AdicCompletion (maximalIdeal R) R):=AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
 have:Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R):=
  Module.FaithfullyFlat.of_flat_of_isLocalHom
 let:Algebra R A:=φ.toAlgebra
 have:Module.FaithfullyFlat R A:=faithfullyFlat_of_ringEquiv eQ₀
 let N₀:ℕ:=2*n^2*F.r
 let g_hat:Fin (F.r+1)×Fin 3→ A:=hjGen C F hn0
 have hkrull:∀i, ∃k:ℕ,g_hat i∉(maximalIdeal A)^k:=fun i=>by
  by_contra hall
  push Not at hall
  have hbot:=Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top'
  have hmem:g_hat i∈(⊥ : Ideal A):=hbot ▸ Ideal.mem_iInf.mpr hall
  exact mono2_ne_zero C _ _ (congr_arg Subtype.val (Ideal.mem_bot.mp hmem))
 choose k_nonmem hk_nonmem using hkrull
 let N₁:ℕ:=max (N₀+1) (Finset.univ.sup k_nonmem)
 have hN₁_ge:N₀+1≤N₁:=le_max_left _ _
 have hf_ex:∀i, ∃r:R,g_hat i-φ r∈(maximalIdeal A)^N₁:=fun i=>hsurj_A N₁ (g_hat i)
 choose f hf_sub using hf_ex
 have hf_cong:∀i,φ (f i)-g_hat i∈(maximalIdeal A)^(N₀+1):=fun i=>by
  have h1:φ (f i)-g_hat i= -(g_hat i-φ (f i)):=by ring
  rw[h1]
  exact Submodule.neg_mem _ (Ideal.pow_le_pow_right hN₁_ge (hf_sub i))
 have hf_ne0:∀i,f i≠0:=fun i h0=>by
  have h1:=hf_sub i
  rw[h0,map_zero,sub_zero] at h1
  exact hk_nonmem i (Ideal.pow_le_pow_right ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) h1)
 let I₀:Ideal R:=Ideal.span (Set.range f)
 have hI₀_map:I₀.map φ=hjIdeal C F hn0:=by
  have hN_le:(maximalIdeal A)^N₀≤hjIdeal C F hn0:=pow_maximalIdeal_le_hjIdeal C F hn0
  have hN1_le:(maximalIdeal A)^(N₀+1)≤ maximalIdeal A*hjIdeal C F hn0:=by
   rw[pow_succ'];exact Ideal.mul_mono le_rfl hN_le
  apply le_antisymm
  · rw[Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have h1:φ (f i)=g_hat i+(φ (f i)-g_hat i):=by ring
    rw[h1]
    exact(hjIdeal C F hn0).add_mem (Ideal.subset_span ⟨i,rfl⟩) (Ideal.mul_le_right (hN1_le (hf_cong i)))
  · refine Submodule.le_of_le_smul_of_le_jacobson (I:=maximalIdeal A)
     (IsNoetherian.noetherian _) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
    dsimp only[hjIdeal];rw[Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have h1:g_hat i=φ (f i)+(-(φ (f i)-g_hat i)):=by ring
    change g_hat i∈I₀.map φ⊔maximalIdeal A•hjIdeal C F hn0
    rw[h1]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨i,rfl⟩))
     (Submodule.neg_mem _ (hN1_le (hf_cong i)))
 have hmN₀_le_I₀:(maximalIdeal R)^N₀≤I₀:=by
  have hmap_le:((maximalIdeal R)^N₀).map φ≤I₀.map φ:=by
   rw[Ideal.map_pow,hmap_max,hI₀_map]
   exact pow_maximalIdeal_le_hjIdeal C F hn0
  intro r hr
  have hmem:r∈(I₀.map (algebraMap R A)).comap (algebraMap R A):=hmap_le (Ideal.mem_map_of_mem φ hr)
  rwa[Ideal.comap_map_eq_self_of_faithfullyFlat I₀] at hmem
 obtain⟨a₀,m₀,hm₀,hQ₀_eq⟩:=Q₀.2
 have:m₀.IsPrime:=hm₀.isPrime
 let A₀:=X.affineChart a₀
 have:IsLocalRing (locSubalgebra A₀ m₀):=locSubalgebra_isLocalRing A₀ m₀
 have hA₀_le:A₀≤Q₀.1:=hQ₀_eq.symm ▸ le_locSubalgebra A₀ m₀
 have hf_frac:∀i, ∃(a s:A₀),s∉m₀∧(f i).1=a.1/s.1:=fun i=>by
  have hmem:(f i).1∈locSubalgebra A₀ m₀:=hQ₀_eq ▸ (f i).2
  exact hmem
 choose fa fs hfs_not hfs_eq using hf_frac
 let s₀:A₀:= ∏i:Fin (F.r+1)×Fin 3,fs i
 have hs₀_not:s₀∉m₀:=by
  have hprod:∀t:Finset (Fin (F.r+1)×Fin 3),(∏i∈t,fs i)∉m₀:=fun t=>by
   induction t using Finset.induction_on with
   | empty=>rw[Finset.prod_empty];exact hm₀.isPrime.one_notMem
   | insert i t hit ih=>rw[Finset.prod_insert hit];exact hm₀.isPrime.mul_notMem (hfs_not i) ih
  exact hprod Finset.univ
 have hs₀_ne0:s₀.1≠0:=fun h0=>hs₀_not (by have:s₀=0:=Subtype.ext h0;rw[this];exact m₀.zero_mem)
 have hs₀_unit_Q₀:IsUnit (⟨s₀.1,hA₀_le s₀.2⟩:Q₀.1):=by
  have hnot:(⟨s₀.1,hA₀_le s₀.2⟩:Q₀.1)∉maximalIdeal Q₀.1:=by
   intro hmem
   have h1:(⟨s₀.1,le_locSubalgebra A₀ m₀ s₀.2⟩:locSubalgebra A₀ m₀)∈maximalIdeal (locSubalgebra A₀ m₀):=by
    have hEq:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hR:R₁=R₂) (w:K)
      (hw:w∈R₁),(⟨w,hw⟩:R₁)∈maximalIdeal R₁→(⟨w,hR ▸ hw⟩:R₂)∈maximalIdeal R₂:=by
     intro R₁ R₂ _ _ hR w hw h;subst hR;exact h
    exact hEq Q₀.1 (locSubalgebra A₀ m₀) hQ₀_eq s₀.1 (hA₀_le s₀.2) hmem
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at h1
   exact hs₀_not ((mem_prime_iff_not_isUnit_locSubalgebra A₀ m₀ s₀).mpr h1)
  exact notMem_maximalIdeal.mp hnot
 let p_sec:Fin (F.r+1)×Fin 3→ A₀:=fun i=>
  fa i * ∏j∈Finset.univ.erase i,fs j
 have hp_eq:∀i,(p_sec i).1=s₀.1*(f i).1:=fun i=>by
  have hsi0:(fs i).1≠0:=fun h0=>hfs_not i (by have:fs i=0:=Subtype.ext h0;rw[this];exact m₀.zero_mem)
  have hprod:s₀.1=(fs i).1*(∏j∈Finset.univ.erase i,fs j).1:=
   congr_arg Subtype.val (Finset.mul_prod_erase Finset.univ fs (Finset.mem_univ i)).symm
  change (fa i).1*(∏j∈Finset.univ.erase i,fs j).1=s₀.1*(f i).1
  rw[hprod,hfs_eq i];field_simp [hsi0]
 have hp_ne0:∀i,(p_sec i).1≠0:=fun i=>by
  rw[hp_eq i]
  exact mul_ne_zero hs₀_ne0 (fun h0=>hf_ne0 i (Subtype.ext h0))
 let c_coord:Fin (X.numCoords+1)→ C:=fun k=>
  Q₀.ev ⟨X.coords k/X.coords a₀,hA₀_le (X.ratio_mem_affineChart k a₀)⟩
 let u_coord:Fin (X.numCoords+1)→ A₀:=fun k=>
  ⟨X.coords k/X.coords a₀,X.ratio_mem_affineChart k a₀⟩-algebraMap C A₀ (c_coord k)
 have hu_mem_max:∀k,(⟨(u_coord k).1,hA₀_le (u_coord k).2⟩:Q₀.1)∈maximalIdeal Q₀.1:=fun k=>
  ProjModel.ClosedPt.sub_ev_mem_maximalIdeal Q₀ ⟨X.coords k/X.coords a₀,hA₀_le (X.ratio_mem_affineChart k a₀)⟩
 have hclear_charts:∀(i:Fin (F.r+1)×Fin 3) (a₁:Fin (X.numCoords+1)),
   ∃d:ℕ,(X.coords a₀/X.coords a₁)^d*(p_sec i).1∈X.affineChart a₁:=fun i a₁=>
  X.exists_pow_ratio_mul_mem_affineChart a₀ a₁ (p_sec i).2
 choose d_chart hd_chart using hclear_charts
 let d_max:ℕ:=Finset.univ.sup fun (p:(Fin (F.r+1)×Fin 3)×Fin (X.numCoords+1))=>d_chart p.1 p.2
 let L:ℕ:=max (N₀+1) d_max
 have hL_ge_N1:N₀+1≤L:=le_max_left _ _
 have hL_clear:∀(i:Fin (F.r+1)×Fin 3) (a₁:Fin (X.numCoords+1)),
   (X.coords a₀/X.coords a₁)^L*(p_sec i).1∈X.affineChart a₁:=fun i a₁=>by
  have hd_le:d_chart i a₁≤L:=
   (Finset.le_sup (f:=fun p:(Fin (F.r+1)×Fin 3)×Fin (X.numCoords+1)=>d_chart p.1 p.2)
    (Finset.mem_univ (i,a₁))).trans (le_max_right _ _)
  have hsplit:(X.coords a₀/X.coords a₁)^L*(p_sec i).1 =
    (X.coords a₀/X.coords a₁)^(L-d_chart i a₁)*((X.coords a₀/X.coords a₁)^d_chart i a₁*(p_sec i).1):=by
   rw[←mul_assoc, ←pow_add,Nat.sub_add_cancel hd_le]
  rw[hsplit]
  exact(X.affineChart a₁).mul_mem ((X.affineChart a₁).pow_mem (X.ratio_mem_affineChart a₀ a₁) _) (hd_chart i a₁)
 let ιHJ:=Fin (F.r+1)×Fin 3
 let ιU:={ k:Fin (X.numCoords+1) // (u_coord k).1≠0 }
 let ιSum:=ιHJ ⊕ ιU
 have hcard_pos:0<Fintype.card ιSum:=Fintype.card_pos_iff.mpr ⟨Sum.inl (⟨0,Nat.succ_pos _⟩,0)⟩
 let M:ℕ:=Fintype.card ιSum-1
 let eIdx:ιSum ≃ Fin (M+1):=
  (Fintype.equivFin ιSum).trans (finCongr (Nat.sub_add_cancel hcard_pos).symm)
 let h_raw:ιSum→K
  | Sum.inl i=>(p_sec i).1
  | Sum.inr k=>(u_coord k.1).1^L
 have hh_raw:∀x:ιSum,h_raw x≠0:=by
  rintro (i | ⟨k,hk⟩)
  · exact hp_ne0 i
  · exact pow_ne_zero L hk
 let h:Fin (M+1)→K:=fun b=>h_raw (eIdx.symm b)
 have hh:∀b,h b≠0:=fun b=>hh_raw (eIdx.symm b)
 let X':ProjModel C K:=blowupSections X h hh
 have hdom:Dominates X' X:=blowupSections_dominates X h hh
 have huL_mem_mI:∀k:Fin (X.numCoords+1),
   (⟨(u_coord k).1^L,Q₀.1.pow_mem (hA₀_le (u_coord k).2) L⟩:Q₀.1)∈maximalIdeal Q₀.1*I₀:=fun k=>by
  have h1:(⟨(u_coord k).1^L,Q₀.1.pow_mem (hA₀_le (u_coord k).2) L⟩:Q₀.1) =
    (⟨(u_coord k).1,hA₀_le (u_coord k).2⟩:Q₀.1)^L:=Subtype.ext rfl
  rw[h1]
  have hpow:(maximalIdeal Q₀.1)^L≤ maximalIdeal Q₀.1*I₀:=
   (Ideal.pow_le_pow_right hL_ge_N1).trans (by rw[pow_succ'];exact Ideal.mul_mono le_rfl hmN₀_le_I₀)
  exact hpow (Ideal.pow_mem_pow (hu_mem_max k) L)
 refine⟨X',hdom, ?_, ?_⟩
 ·
  intro Q' hQ'Q₀
  have hQ₀_le_Q':Q₀.1≤Q'.1:=hQ'Q₀ ▸ mapClosedPt_le hdom Q'
  obtain⟨k_chart,m',hm',hQ'_chart⟩:=Q'.2
  let ab:=(blowupSectionsEquiv X h hh).symm k_chart
  have hk_eq:k_chart=blowupSectionsEquiv X h hh ab:=(Equiv.apply_symm_apply _ k_chart).symm
  have hchart_le_Q':X'.affineChart (blowupSectionsEquiv X h hh ab)≤Q'.1:=
   hk_eq ▸ (hQ'_chart.symm ▸ le_locSubalgebra _ m')
  have hXa_le_Q₀:X.affineChart ab.1≤Q₀.1:=by
   have hXa_le_Q':X.affineChart ab.1≤Q'.1:=
    (blowupSections_affineChart_le X h hh ab.1 ab.2).trans hchart_le_Q'
   let m_a:Ideal (X.affineChart ab.1):=(maximalIdeal Q'.1).comap (Subalgebra.inclusion hXa_le_Q').toRingHom
   have hm_a_max:m_a.IsMaximal:=by
    let evA:X.affineChart ab.1 →ₐ[C] C:=Q'.ev.comp (Subalgebra.inclusion hXa_le_Q')
    have hker:RingHom.ker evA.toRingHom=m_a:=by
     ext a;exact ProjModel.ClosedPt.ev_eq_zero_iff Q' ⟨a.1,hXa_le_Q' a.2⟩
    have hsurj:Function.Surjective evA:=fun c=>⟨algebraMap C _ c,evA.commutes c⟩
    let eQ:(X.affineChart ab.1 ⧸ m_a) ≃+* C:=
     (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient m_a).mpr
     (eQ.toMulEquiv.isField (Field.toIsField C))
   let Q_a:X.ClosedPt:=⟨@locSubalgebra C K _ _ _ (X.affineChart ab.1) m_a hm_a_max.isPrime,ab.1,m_a,hm_a_max,rfl⟩
   have hQa_le_Q':Q_a.1≤Q'.1:=by
    rintro x ⟨a,s,hs,rfl⟩
    have hs_u:IsUnit (⟨s.1,hXa_le_Q' s.2⟩:Q'.1):=notMem_maximalIdeal.mp hs
    obtain⟨u,hu⟩:=hs_u
    have hsinv:s.1⁻¹∈Q'.1:=by
     have h1:s.1*(u⁻¹:Q'.1ˣ).1.1=1:=
      congr_arg Subtype.val (show(⟨s.1,hXa_le_Q' s.2⟩:Q'.1)*(u⁻¹:Q'.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have heq:s.1⁻¹=(u⁻¹:Q'.1ˣ).1.1:=mul_left_cancel₀ hs0 (by rw[mul_inv_cancel₀ hs0,h1])
     exact heq ▸ (u⁻¹:Q'.1ˣ).1.2
    rw[div_eq_mul_inv];exact Q'.1.mul_mem (hXa_le_Q' a.2) hsinv
   have hQa_eq:Q_a=Q₀:=mapClosedPt_unique (h₁:=hQa_le_Q') (h₂:=hQ₀_le_Q')
   rw[←hQa_eq]
   exact le_locSubalgebra (X.affineChart ab.1) m_a
  cases hsec:eIdx.symm ab.2 with
  | inr k=>
   exfalso
   have hratio_Q':∀i:ιHJ,(f i).1/(u_coord k.1).1^L∈Q'.1:=fun i=>by
    have h1:h (eIdx (Sum.inl i))/h ab.2∈Q'.1:=
     hchart_le_Q' (blowupSections_ratio_mem_affineChart X h hh ab.1 (eIdx (Sum.inl i)) ab.2)
    have h2:h (eIdx (Sum.inl i))/h ab.2=s₀.1*((f i).1/(u_coord k.1).1^L):=by
     dsimp only[h]
     rw[Equiv.symm_apply_apply,hsec]
     dsimp only[h_raw]
     rw[hp_eq i,mul_div_assoc]
    rw[h2] at h1
    have hs₀_inv:s₀.1⁻¹∈Q₀.1:=inv_mem_of_isUnit_subalg hs₀_unit_Q₀
    have hmul:s₀.1⁻¹*(s₀.1*((f i).1/(u_coord k.1).1^L))=(f i).1/(u_coord k.1).1^L:=by
     field_simp [hs₀_ne0]
    rw[←hmul]
    exact Q'.1.mul_mem (hQ₀_le_Q' hs₀_inv) h1
   have hI_div_Q':∀z∈I₀,z.1/(u_coord k.1).1^L∈Q'.1:=fun z hz=>by
    refine Submodule.span_induction ?_ (by simp[Q'.1.zero_mem])
     (fun x y _ _ hx hy=>by change (x.1+y.1)/_∈Q'.1;rw[add_div];exact Q'.1.add_mem hx hy)
     (fun c x _ hx=>by change (c.1*x.1)/_∈Q'.1;rw[mul_div_assoc];exact Q'.1.mul_mem (hQ₀_le_Q' c.2) hx) hz
    rintro _ ⟨i,rfl⟩;exact hratio_Q' i
   have hmI_div_max:∀z∈maximalIdeal Q₀.1*I₀,
     ∃hz:z.1/(u_coord k.1).1^L∈Q'.1,(⟨z.1/(u_coord k.1).1^L,hz⟩:Q'.1)∈maximalIdeal Q'.1:=by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro c hc a ha
      have ha_mem:=hI_div_Q' a ha
      have hc_max:(⟨c.1,hQ₀_le_Q' c.2⟩:Q'.1)∈maximalIdeal Q'.1:=
       (ProjModel.ClosedPt.isDominatedBy_of_closedPt Q₀ Q' hQ₀_le_Q').2 c hc
      refine⟨by change (c.1*a.1)/_∈Q'.1;rw[mul_div_assoc];exact Q'.1.mul_mem (hQ₀_le_Q' c.2) ha_mem, ?_⟩
      have heq:(⟨(c*a).1/(u_coord k.1).1^L,by change (c.1*a.1)/_∈Q'.1;rw[mul_div_assoc];exact Q'.1.mul_mem (hQ₀_le_Q' c.2) ha_mem⟩:Q'.1) =
        ⟨c.1,hQ₀_le_Q' c.2⟩*⟨a.1/(u_coord k.1).1^L,ha_mem⟩:=
       Subtype.ext (by change (c.1*a.1)/_=c.1*_;rw[mul_div_assoc])
      rw[heq];exact Ideal.mul_mem_right _ _ hc_max
    · intro x y ⟨hx,hxm⟩ ⟨hy,hym⟩
      refine⟨by change (x.1+y.1)/_∈Q'.1;rw[add_div];exact Q'.1.add_mem hx hy, ?_⟩
      have heq:(⟨(x+y).1/(u_coord k.1).1^L,by change (x.1+y.1)/_∈Q'.1;rw[add_div];exact Q'.1.add_mem hx hy⟩:Q'.1) =
        ⟨x.1/(u_coord k.1).1^L,hx⟩+⟨y.1/(u_coord k.1).1^L,hy⟩:=
       Subtype.ext (by change (x.1+y.1)/_=x.1/_+y.1/_;rw[add_div])
      rw[heq];exact Ideal.add_mem _ hxm hym
   obtain⟨h1_mem,h1_max⟩:=hmI_div_max _ (huL_mem_mI k.1)
   have h1_eq:(⟨((u_coord k.1).1^L)/((u_coord k.1).1^L),h1_mem⟩:Q'.1)=1:=
    Subtype.ext (div_self (pow_ne_zero L k.2))
   rw[h1_eq] at h1_max
   exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
  | inl idx=>
   let B_idx:Subalgebra C K:=
    Algebra.adjoin C ((Q₀.1:Set K) ∪ Set.range (fun i=>(f i).1*(f idx).1⁻¹))
   have hB_le_Q':B_idx≤Q'.1:=by
    rw[Algebra.adjoin_le_iff]
    rintro w (hw | ⟨i,rfl⟩)
    · exact hQ₀_le_Q' hw
    · have h1:h (eIdx (Sum.inl i))/h ab.2∈Q'.1:=
       hchart_le_Q' (blowupSections_ratio_mem_affineChart X h hh ab.1 (eIdx (Sum.inl i)) ab.2)
      have h2:h (eIdx (Sum.inl i))/h ab.2=(f i).1*(f idx).1⁻¹:=by
       dsimp only[h]
       rw[Equiv.symm_apply_apply,hsec]
       dsimp only[h_raw]
       rw[hp_eq i,hp_eq idx]
       have hne:(f idx).1≠0:=fun h0=>hf_ne0 idx (Subtype.ext h0)
       field_simp [hs₀_ne0,hne]
      dsimp only;rw[←h2];exact h1
   have hchart_le_B:X'.affineChart k_chart≤B_idx:=by
    rw[hk_eq]
    dsimp only[X',ProjModel.affineChart]
    rw[Algebra.adjoin_le_iff]
    rintro _ ⟨k',rfl⟩
    let ab':=(blowupSectionsEquiv X h hh).symm k'
    have hk':k'=blowupSectionsEquiv X h hh ab':=(Equiv.apply_symm_apply _ k').symm
    dsimp only
    rw[hk',blowupSections_coords,blowupSections_coords]
    have heq:(X.coords ab'.1*h ab'.2)/(X.coords ab.1*h ab.2) =
      (X.coords ab'.1/X.coords ab.1)*(h ab'.2/h ab.2):=by
     field_simp [X.coords_ne_zero ab.1,hh ab.2]
    rw[heq]
    apply B_idx.mul_mem
    · exact Algebra.subset_adjoin (Or.inl (hXa_le_Q₀ (X.ratio_mem_affineChart ab'.1 ab.1)))
    · cases hsec':eIdx.symm ab'.2 with
      | inl i'=>
       have hr:h ab'.2/h ab.2=(f i').1*(f idx).1⁻¹:=by
        dsimp only[h];rw[hsec',hsec];dsimp only[h_raw]
        rw[hp_eq i',hp_eq idx]
        have hne:(f idx).1≠0:=fun h0=>hf_ne0 idx (Subtype.ext h0)
        field_simp [hs₀_ne0,hne]
       rw[hr];exact Algebra.subset_adjoin (Or.inr ⟨i',rfl⟩)
      | inr k_u=>
       have hr:h ab'.2/h ab.2=s₀.1⁻¹*((u_coord k_u.1).1^L*(f idx).1⁻¹):=by
        dsimp only[h];rw[hsec',hsec];dsimp only[h_raw]
        rw[hp_eq idx]
        have hne:(f idx).1≠0:=fun h0=>hf_ne0 idx (Subtype.ext h0)
        field_simp [hs₀_ne0,hne]
       rw[hr]
       have hs₀_inv:s₀.1⁻¹∈Q₀.1:=inv_mem_of_isUnit_subalg hs₀_unit_Q₀
       apply B_idx.mul_mem (Algebra.subset_adjoin (Or.inl hs₀_inv))
       have hI_mem:(⟨(u_coord k_u.1).1^L,Q₀.1.pow_mem (hA₀_le (u_coord k_u.1).2) L⟩:Q₀.1)∈I₀:=
        Ideal.mul_le_right (huL_mem_mI k_u.1)
       suffices hI_div:∀z∈I₀,z.1*(f idx).1⁻¹∈B_idx from hI_div _ hI_mem
       intro z hz
       refine Submodule.span_induction ?_ (by rw[ZeroMemClass.coe_zero,zero_mul];exact B_idx.zero_mem)
        (fun x y _ _ hx hy=>by change (x.1+y.1)*_∈B_idx;rw[add_mul];exact B_idx.add_mem hx hy)
        (fun c x _ hx=>by change (c.1*x.1)*_∈B_idx;rw[mul_assoc];exact B_idx.mul_mem (Algebra.subset_adjoin (Or.inl c.2)) hx)
        hz
       rintro _ ⟨i,rfl⟩;exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
   have hQ'_eq_B:Q'.1= @locSubalgebra C K _ _ _ B_idx
     ((maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le_Q').toRingHom)
     (Ideal.IsPrime.comap _):=by
    apply le_antisymm
    · intro x hx
      have hx':x∈locSubalgebra (X'.affineChart k_chart) m':=hQ'_chart ▸ hx
      obtain⟨a,s,hs,rfl⟩:=hx'
      refine⟨⟨a.1,hchart_le_B a.2⟩,⟨s.1,hchart_le_B s.2⟩, ?_,rfl⟩
      intro hs_max
      apply hs
      rw[mem_prime_iff_not_isUnit_locSubalgebra (X'.affineChart k_chart) m' s]
      intro hu
      obtain⟨u,hu'⟩:=hu
      have hs_uQ':IsUnit (⟨s.1,hB_le_Q' (hchart_le_B s.2)⟩:Q'.1):=
       isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hQ'_chart.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext (by
        change s.1*(u⁻¹:_).1.1=1
        exact congr_arg Subtype.val (show(⟨s.1,le_locSubalgebra _ m' s.2⟩:locSubalgebra (X'.affineChart k_chart) m')*(u⁻¹:_).1=1 by
         rw[←hu'];exact Units.mul_inv u))⟩
      exact(IsLocalRing.mem_maximalIdeal _).mp hs_max hs_uQ'
    · rintro x ⟨a,s,hs,rfl⟩
      have hs_u:IsUnit (⟨s.1,hB_le_Q' s.2⟩:Q'.1):=notMem_maximalIdeal.mp hs
      have hsinv:s.1⁻¹∈Q'.1:=inv_mem_of_isUnit_subalg hs_u
      rw[div_eq_mul_inv];exact Q'.1.mul_mem (hB_le_Q' a.2) hsinv
   exact isSmoothLocal2D_of_blowup_chart_over_cyclic Q₀ F hn0 eQ₀ f hf_ne0 hf_cong idx
    Q' hQ₀_le_Q' hB_le_Q' hQ'_eq_B
 ·
  intro Q' hne
  let Q₁:=mapClosedPt hdom Q'
  have hQ₁_le_Q':Q₁.1≤Q'.1:=mapClosedPt_le hdom Q'
  suffices ∃b₀:Fin (M+1), ∀b:Fin (M+1),h b/h b₀∈Q₁.1 by
   obtain⟨b₀,hb₀⟩:=this
   exact(blowupSections_iso_at X h hh Q₁ b₀ hb₀).1 Q' hQ₁_le_Q'
  by_cases hA₀_Q₁:A₀≤Q₁.1
  ·
   have hex_k:∃k:Fin (X.numCoords+1),(⟨(u_coord k).1,hA₀_Q₁ (u_coord k).2⟩:Q₁.1)∉maximalIdeal Q₁.1:=by
    by_contra hall
    push Not at hall
    have hm₁_eq:(maximalIdeal Q₁.1).comap (Subalgebra.inclusion hA₀_Q₁).toRingHom=m₀:=by
     let m₁:Ideal A₀:=(maximalIdeal Q₁.1).comap (Subalgebra.inclusion hA₀_Q₁).toRingHom
     have hm₁_max:m₁.IsMaximal:=by
      let ev₁:A₀ →ₐ[C] C:=Q₁.ev.comp (Subalgebra.inclusion hA₀_Q₁)
      have hker:RingHom.ker ev₁.toRingHom=m₁:=by
       ext a;exact ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ⟨a.1,hA₀_Q₁ a.2⟩
      have hsurj:Function.Surjective ev₁:=fun c=>⟨algebraMap C A₀ c,ev₁.commutes c⟩
      let eQ:(A₀ ⧸ m₁) ≃+* C:=
       (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
      exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient m₁).mpr
       (eQ.toMulEquiv.isField (Field.toIsField C))
     have hev_eq:∀a:A₀,Q₁.ev ⟨a.1,hA₀_Q₁ a.2⟩=Q₀.ev ⟨a.1,hA₀_le a.2⟩:=fun a=>by
      refine Algebra.adjoin_induction ?_ (fun c=>by
        change Q₁.ev (algebraMap C Q₁.1 c)=Q₀.ev (algebraMap C Q₀.1 c)
        rw[Q₁.ev.commutes,Q₀.ev.commutes])
       (fun x y hx hy ihx ihy=>by
        change Q₁.ev (⟨x,hA₀_Q₁ hx⟩+⟨y,hA₀_Q₁ hy⟩)=Q₀.ev (⟨x,hA₀_le hx⟩+⟨y,hA₀_le hy⟩)
        rw[map_add,map_add,ihx,ihy])
       (fun x y hx hy ihx ihy=>by
        change Q₁.ev (⟨x,hA₀_Q₁ hx⟩*⟨y,hA₀_Q₁ hy⟩)=Q₀.ev (⟨x,hA₀_le hx⟩*⟨y,hA₀_le hy⟩)
        rw[map_mul,map_mul,ihx,ihy]) a.2
      rintro _ ⟨k,rfl⟩
      have h0:=(ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ⟨(u_coord k).1,hA₀_Q₁ (u_coord k).2⟩).mpr (hall k)
      have hsub:(⟨(u_coord k).1,hA₀_Q₁ (u_coord k).2⟩:Q₁.1) =
        ⟨X.coords k/X.coords a₀,hA₀_Q₁ (X.ratio_mem_affineChart k a₀)⟩-algebraMap C Q₁.1 (c_coord k):=
       Subtype.ext rfl
      rw[hsub,map_sub,Q₁.ev.commutes,sub_eq_zero] at h0
      exact h0
     have hm₀_le_m₁:m₀≤ m₁:=fun a ha=>by
      have ha0:Q₀.ev ⟨a.1,hA₀_le a.2⟩=0:=by
       rw[ProjModel.ClosedPt.ev_eq_zero_iff Q₀]
       have h1:(⟨a.1,le_locSubalgebra A₀ m₀ a.2⟩:locSubalgebra A₀ m₀)∈maximalIdeal (locSubalgebra A₀ m₀):=by
        rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
        exact(mem_prime_iff_not_isUnit_locSubalgebra A₀ m₀ a).mp ha
       have hEq:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hR:R₁=R₂) (w:K)
         (hw:w∈R₁),(⟨w,hw⟩:R₁)∈maximalIdeal R₁→(⟨w,hR ▸ hw⟩:R₂)∈maximalIdeal R₂:=by
        intro R₁ R₂ _ _ hR w hw h;subst hR;exact h
       exact hEq (locSubalgebra A₀ m₀) Q₀.1 hQ₀_eq.symm a.1 (le_locSubalgebra A₀ m₀ a.2) h1
      exact(ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ⟨a.1,hA₀_Q₁ a.2⟩).mp ((hev_eq a).trans ha0)
     exact(hm₀.eq_of_le hm₁_max.ne_top hm₀_le_m₁).symm
    have hQ₁_eq_Q₀:Q₁=Q₀:=by
     have h1:=(ProjModel.ClosedPt.eq_locSubalgebra_of_le Q₁ a₀ hA₀_Q₁).2
     apply Subtype.ext
     rw[h1,hQ₀_eq]
     exact locSubalgebra_congr hm₁_eq
    exact hne hQ₁_eq_Q₀
   obtain⟨k,hk_not⟩:=hex_k
   have hk_ne0:(u_coord k).1≠0:=fun h0=>hk_not (by
    have:(⟨(u_coord k).1,hA₀_Q₁ (u_coord k).2⟩:Q₁.1)=0:=Subtype.ext h0
    rw[this];exact(maximalIdeal Q₁.1).zero_mem)
   have hu_unit:IsUnit (⟨(u_coord k).1,hA₀_Q₁ (u_coord k).2⟩:Q₁.1):=notMem_maximalIdeal.mp hk_not
   have huL_inv:((u_coord k).1^L)⁻¹∈Q₁.1:=
    inv_mem_of_isUnit_subalg (x:=(⟨(u_coord k).1,hA₀_Q₁ (u_coord k).2⟩:Q₁.1)^L) (hu_unit.pow L)
   refine⟨eIdx (Sum.inr ⟨k,hk_ne0⟩),fun b=> ?_⟩
   have hb_Q₁:h b∈Q₁.1:=by
    dsimp only[h]
    cases eIdx.symm b with
    | inl i=>exact hA₀_Q₁ (p_sec i).2
    | inr j=>exact Q₁.1.pow_mem (hA₀_Q₁ (u_coord j.1).2) L
   have hb₀_eq:h (eIdx (Sum.inr ⟨k,hk_ne0⟩))=(u_coord k).1^L:=by
    dsimp only[h];rw[Equiv.symm_apply_apply]
   rw[hb₀_eq,div_eq_mul_inv]
   exact Q₁.1.mul_mem hb_Q₁ huL_inv
  ·
   obtain⟨a₁,m₁,hm₁,hQ₁_eq⟩:=Q₁.2
   have hA₁_Q₁:X.affineChart a₁≤Q₁.1:=hQ₁_eq.symm ▸ le_locSubalgebra _ m₁
   have hratio_max:(⟨X.coords a₀/X.coords a₁,hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩:Q₁.1) ∈
     maximalIdeal Q₁.1:=by
    by_contra hnot
    have hu:=notMem_maximalIdeal.mp hnot
    have hinv:X.coords a₁/X.coords a₀∈Q₁.1:=by
     have h1:(X.coords a₀/X.coords a₁)⁻¹∈Q₁.1:=inv_mem_of_isUnit_subalg hu
     rwa[inv_div] at h1
    apply hA₀_Q₁
    dsimp only[A₀,ProjModel.affineChart]
    rw[Algebra.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    have heq:X.coords i/X.coords a₀=(X.coords i/X.coords a₁)*(X.coords a₁/X.coords a₀):=by
     field_simp [X.coords_ne_zero a₀,X.coords_ne_zero a₁]
    dsimp only;rw[heq];exact Q₁.1.mul_mem (hA₁_Q₁ (X.ratio_mem_affineChart i a₁)) hinv
   have hua₁_ne0:(u_coord a₁).1≠0:=by
    intro h0
    have heq:X.coords a₁/X.coords a₀=algebraMap C K (c_coord a₁):=sub_eq_zero.mp h0
    have hc0:algebraMap C K (c_coord a₁)≠0:=heq ▸ div_ne_zero (X.coords_ne_zero a₁) (X.coords_ne_zero a₀)
    have hinv:X.coords a₀/X.coords a₁=(algebraMap C K (c_coord a₁))⁻¹:=by
     have h1:(X.coords a₀/X.coords a₁)*(X.coords a₁/X.coords a₀)=1:=by
      field_simp [X.coords_ne_zero a₀,X.coords_ne_zero a₁]
     rw[heq] at h1
     exact mul_right_cancel₀ hc0 (h1.trans (inv_mul_cancel₀ hc0).symm)
    have hunit:IsUnit (⟨X.coords a₀/X.coords a₁,hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩:Q₁.1):=by
     refine isUnit_iff_exists_inv.mpr ⟨algebraMap C Q₁.1 (c_coord a₁),Subtype.ext ?_⟩
     change (X.coords a₀/X.coords a₁)*algebraMap C K (c_coord a₁)=1
     rw[hinv,inv_mul_cancel₀ hc0]
    exact(IsLocalRing.mem_maximalIdeal _).mp hratio_max hunit
   let w_den:Q₁.1:=1-algebraMap C Q₁.1 (c_coord a₁) *
    ⟨X.coords a₀/X.coords a₁,hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩
   have hw_unit:IsUnit w_den:=by
    apply notMem_maximalIdeal.mp
    intro hw_max
    have hprod_max:algebraMap C Q₁.1 (c_coord a₁) *
      ⟨X.coords a₀/X.coords a₁,hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩∈maximalIdeal Q₁.1:=
     Ideal.mul_mem_left _ _ hratio_max
    have h1_max:(1:Q₁.1)∈maximalIdeal Q₁.1:=by
     have h:=(maximalIdeal Q₁.1).add_mem hw_max hprod_max
     simp[w_den] at h
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
   have hw_eq:(X.coords a₀/X.coords a₁)*(u_coord a₁).1=w_den.1:=by
    change (X.coords a₀/X.coords a₁)*(X.coords a₁/X.coords a₀-algebraMap C K (c_coord a₁)) =
     1-algebraMap C K (c_coord a₁)*(X.coords a₀/X.coords a₁)
    field_simp [X.coords_ne_zero a₀,X.coords_ne_zero a₁]
   have hwL_inv:(w_den.1^L)⁻¹∈Q₁.1:=
    inv_mem_of_isUnit_subalg (x:=w_den^L) (hw_unit.pow L)
   refine⟨eIdx (Sum.inr ⟨a₁,hua₁_ne0⟩),fun b=> ?_⟩
   have hb₀_eq:h (eIdx (Sum.inr ⟨a₁,hua₁_ne0⟩))=(u_coord a₁).1^L:=by
    dsimp only[h];rw[Equiv.symm_apply_apply]
   rw[hb₀_eq]
   have hscale:h b/(u_coord a₁).1^L=((X.coords a₀/X.coords a₁)^L*h b)*(w_den.1^L)⁻¹:=by
    rw[←hw_eq,mul_pow]
    have hr0:X.coords a₀/X.coords a₁≠0:=div_ne_zero (X.coords_ne_zero a₀) (X.coords_ne_zero a₁)
    field_simp [pow_ne_zero L hr0,pow_ne_zero L hua₁_ne0]
   rw[hscale]
   refine Q₁.1.mul_mem ?_ hwL_inv
   dsimp only[h]
   cases eIdx.symm b with
   | inl i=>exact hA₁_Q₁ (hL_clear i a₁)
   | inr j=>
    dsimp only[h_raw]
    rw[←mul_pow]
    have hmul_j:(X.coords a₀/X.coords a₁)*(u_coord j.1).1 =
      X.coords j.1/X.coords a₁-algebraMap C K (c_coord j.1)*(X.coords a₀/X.coords a₁):=by
     change (X.coords a₀/X.coords a₁)*(X.coords j.1/X.coords a₀-algebraMap C K (c_coord j.1))=_
     field_simp [X.coords_ne_zero a₀,X.coords_ne_zero a₁]
    rw[hmul_j]
    exact Q₁.1.pow_mem (Q₁.1.sub_mem (hA₁_Q₁ (X.ratio_mem_affineChart j.1 a₁))
     (Q₁.1.mul_mem (Q₁.1.algebraMap_mem _) (hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)))) L
end SingleCyclicQuotientResolution
section FullTameResolution
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
theorem resolve_finite_cyclic_quotients
    (X : ProjModel C K)
    (hclass : ∀ Q : X.ClosedPt, IsSmoothLocal2D Q.1 ∨
      ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
        Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q))
    (hfin : Set.Finite { Q : X.ClosedPt | ¬ IsSmoothLocal2D Q.1 }) :
    ∃ (S : SmoothProjSurface C K), Dominates S.toProjModel X := by
  classical
  suffices hstrong : ∀ (m : ℕ) (X : ProjModel C K)
      (hclass : ∀ Q : X.ClosedPt, IsSmoothLocal2D Q.1 ∨
        ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
          Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q))
      (hfin : Set.Finite { Q : X.ClosedPt | ¬ IsSmoothLocal2D Q.1 }),
      hfin.toFinset.card ≤ m → ∃ (S : SmoothProjSurface C K), Dominates S.toProjModel X from
    hstrong hfin.toFinset.card X hclass hfin le_rfl
  intro m
  induction m with
  | zero =>
    intro X _ hfin hcard
    have hempty : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hsm : ∀ Q : X.ClosedPt, IsSmoothLocal2D Q.1 := fun Q => by
      by_contra hnsm
      have hmem : Q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnsm
      rw [hempty] at hmem
      exact Finset.notMem_empty Q hmem
    exact ⟨⟨X, hsm⟩, Dominates.refl X⟩
  | succ m ih =>
    intro X hclass hfin hcard
    by_cases h0 : hfin.toFinset.card = 0
    · exact ih X hclass hfin (by omega)
    · obtain ⟨Q₀, hQ₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hQ₀_nsm : ¬ IsSmoothLocal2D Q₀.1 := hfin.mem_toFinset.mp hQ₀_mem
      obtain ⟨n, q, hn, hq1, hqn, hcop, ⟨eQ₀⟩⟩ := (hclass Q₀).resolve_left hQ₀_nsm
      obtain ⟨X', hdom, hsm_over, hiso_away⟩ :=
        resolve_single_cyclic_quotient X Q₀ hn hq1 hqn hcop eQ₀
      have hclass' : ∀ Q' : X'.ClosedPt, IsSmoothLocal2D Q'.1 ∨
          ∃ n' q' : ℕ, 2 ≤ n' ∧ 1 ≤ q' ∧ q' < n' ∧ Nat.Coprime n' q' ∧
            Nonempty (AdicCompletion (maximalIdeal Q'.1) Q'.1 ≃+* CyclicQuotientRing C n' q') := by
        intro Q'
        by_cases hQ : mapClosedPt hdom Q' = Q₀
        · exact Or.inl (hsm_over Q' hQ)
        · have heq : Q'.1 = (mapClosedPt hdom Q').1 := hiso_away Q' hQ
          let eRing : Q'.1 ≃+* (mapClosedPt hdom Q').1 :=
            RingEquiv.ofBijective
              ({ toFun := fun x => ⟨x.1, heq ▸ x.2⟩
                 map_one' := rfl, map_mul' := fun _ _ => rfl,
                 map_zero' := rfl, map_add' := fun _ _ => rfl } : Q'.1 →+* (mapClosedPt hdom Q').1)
              ⟨fun _ _ h => Subtype.ext (congr_arg (fun w : (mapClosedPt hdom Q').1 => w.1) h),
               fun y => ⟨⟨y.1, heq.symm ▸ y.2⟩, Subtype.ext rfl⟩⟩
          rcases hclass (mapClosedPt hdom Q') with hsm | ⟨n', q', hn', hq1', hqn', hcop', ⟨e'⟩⟩
          · exact Or.inl (IsSmoothLocal2D.of_ringEquiv eRing.symm)
          · refine Or.inr ⟨n', q', hn', hq1', hqn', hcop', ⟨?_⟩⟩
            have hmax : (maximalIdeal Q'.1).map eRing.toRingHom = maximalIdeal (mapClosedPt hdom Q').1 := by
              apply le_antisymm
              · rw [Ideal.map_le_iff_le_comap]; intro x hx
                rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
                intro hu; exact ((IsLocalRing.mem_maximalIdeal _).mp hx) (by
                  have h1 := hu.map eRing.symm.toRingHom; simpa using h1)
              · intro y hy
                have hx : eRing.symm y ∈ maximalIdeal Q'.1 := by
                  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
                  intro hu; exact ((IsLocalRing.mem_maximalIdeal _).mp hy) (by
                    have h1 := hu.map eRing.toRingHom; simpa using h1)
                simpa using Ideal.mem_map_of_mem eRing.toRingHom hx
            have hbij_e : ∀ k : ℕ, Function.Bijective
                (Ideal.quotientMap (I := (maximalIdeal Q'.1) ^ k) ((maximalIdeal (mapClosedPt hdom Q').1) ^ k) eRing.toRingHom (by
                  rw [← hmax, ← Ideal.map_pow]; exact Ideal.le_comap_map)) := fun k => by
              constructor
              · intro x₁ x₂ hxeq
                obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
                obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
                rw [Ideal.Quotient.eq]
                have h1 : eRing (a₁ - a₂) ∈ ((maximalIdeal Q'.1) ^ k).map eRing.toRingHom := by
                  rw [Ideal.map_pow, hmax, eRing.map_sub, ← Ideal.Quotient.eq]; exact hxeq
                have h2 : a₁ - a₂ ∈ (((maximalIdeal Q'.1) ^ k).map eRing.toRingHom).comap eRing.toRingHom := h1
                have hker_e : Ideal.comap eRing.toRingHom ⊥ = ⊥ :=
                  Ideal.ext fun x => ⟨fun hx => eRing.injective (hx.trans eRing.map_zero.symm),
                    fun hx => by rw [Ideal.mem_bot.mp hx]; exact eRing.map_zero⟩
                rwa [Ideal.comap_map_of_surjective eRing.toRingHom eRing.surjective,
                  hker_e, sup_bot_eq] at h2
              · intro y
                obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
                exact ⟨Ideal.Quotient.mk _ (eRing.symm b), by
                  change Ideal.Quotient.mk _ (eRing (eRing.symm b)) = _; rw [eRing.apply_symm_apply]⟩
            exact (adicCompletion_ringEquiv_of_quot (maximalIdeal Q'.1) (maximalIdeal (mapClosedPt hdom Q').1)
              eRing.toRingHom hmax.le hbij_e).trans e'
      let S'_bad : Set X'.ClosedPt := { Q' : X'.ClosedPt | ¬ IsSmoothLocal2D Q'.1 }
      have hmap_in : Set.MapsTo (mapClosedPt hdom) S'_bad (hfin.toFinset.erase Q₀ : Set X.ClosedPt) := by
        intro Q' hQ'_nsm
        have hne_Q₀ : mapClosedPt hdom Q' ≠ Q₀ := fun h => hQ'_nsm (hsm_over Q' h)
        have heq : Q'.1 = (mapClosedPt hdom Q').1 := hiso_away Q' hne_Q₀
        have hQ₁_nsm : ¬ IsSmoothLocal2D (mapClosedPt hdom Q').1 := fun hsm => hQ'_nsm (by
          have : IsSmoothLocal2D (mapClosedPt hdom Q').1 := hsm
          let eRing : (mapClosedPt hdom Q').1 ≃+* Q'.1 :=
            RingEquiv.ofBijective
              ({ toFun := fun x => ⟨x.1, heq.symm ▸ x.2⟩
                 map_one' := rfl, map_mul' := fun _ _ => rfl,
                 map_zero' := rfl, map_add' := fun _ _ => rfl } : (mapClosedPt hdom Q').1 →+* Q'.1)
              ⟨fun _ _ h => Subtype.ext (congr_arg (fun w : Q'.1 => w.1) h),
               fun y => ⟨⟨y.1, heq ▸ y.2⟩, Subtype.ext rfl⟩⟩
          exact IsSmoothLocal2D.of_ringEquiv eRing)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_Q₀, hfin.mem_toFinset.mpr hQ₁_nsm⟩)
      have hmap_inj : Set.InjOn (mapClosedPt hdom) S'_bad := by
        intro Q'₁ h₁ Q'₂ h₂ heq_img
        have hne₁ : mapClosedPt hdom Q'₁ ≠ Q₀ := fun h => h₁ (hsm_over Q'₁ h)
        have hne₂ : mapClosedPt hdom Q'₂ ≠ Q₀ := fun h => h₂ (hsm_over Q'₂ h)
        apply Subtype.ext
        rw [hiso_away Q'₁ hne₁, hiso_away Q'₂ hne₂, heq_img]
      have hfin' : S'_bad.Finite :=
        Set.Finite.of_finite_image ((hfin.toFinset.erase Q₀).finite_toSet.subset (Set.image_subset_iff.mpr hmap_in)) hmap_inj
      have hcard' : hfin'.toFinset.card ≤ m := by
        have hle : hfin'.toFinset.card ≤ (hfin.toFinset.erase Q₀).card := by
          refine Finset.card_le_card_of_injOn (mapClosedPt hdom)
            (fun Q' hQ' => hmap_in (hfin'.mem_toFinset.mp hQ'))
            (fun Q'₁ h₁ Q'₂ h₂ h => hmap_inj (hfin'.mem_toFinset.mp h₁) (hfin'.mem_toFinset.mp h₂) h)
        have herase : (hfin.toFinset.erase Q₀).card = hfin.toFinset.card - 1 :=
          Finset.card_erase_of_mem hQ₀_mem
        omega
      obtain ⟨S, hdomS⟩ := ih X' hclass' hfin' hcard'
      exact ⟨S, hdomS.trans hdom⟩
theorem exists_smooth_resolution_of_tame_cover
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C):
  ∃(Y:SmoothProjSurface C (K0Field C))
   (_hdomY:Dominates Y.toProjModel (P1xP1 C).toProjModel)
   (S:SmoothProjSurface C K),
   Dominates S.toProjModel (normCover (K:=K) Y):=by
 obtain⟨Y,hdomY,hclass,hfin⟩:=exists_snc_base_with_cyclic_quotient_cover (C:=C) (K:=K) htame
 obtain⟨S,hdomS⟩:=resolve_finite_cyclic_quotients (normCover (K:=K) Y) hclass hfin
 exact⟨Y,hdomY,S,hdomS⟩
end FullTameResolution
end JungResolve7000
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace TameJung7000
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped Polynomial nonZeroDivisors
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000 SurfaceCanonical7000 SurfaceCover7000 JungResolve7000 CurveFiberDeg7000
section HorizontalPlaces
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
def toFX(C K:Type*)[Field C][Field K][Algebra (K0Field C) K]:K ≃+* FiberX C K where
 toFun:=id
 invFun:=id
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
noncomputable def baseHomX(C K:Type*)[Field C][Field K][Algebra (K0Field C) K]:
  RatFunc C →+* K:=
 (toFX C K).symm.toRingHom.comp (algebraMap (RatFunc C) (FiberX C K))
noncomputable def polyHomX(C K:Type*)[Field C][Field K][Algebra (K0Field C) K]:
  Polynomial (RatFunc C) →+* K:=
 (toFX C K).symm.toRingHom.comp (algebraMap (Polynomial (RatFunc C)) (FiberX C K))
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_polyHomX(q:Polynomial (RatFunc C)):
  toFX C K (polyHomX C K q)=algebraMap (Polynomial (RatFunc C)) (FiberX C K) q:=rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma polyHomX_C(r:RatFunc C):
  polyHomX C K (Polynomial.C r)=baseHomX C K r:=by
 change (toFX C K).symm (algebraMap (Polynomial (RatFunc C)) (FiberX C K)
  (algebraMap (RatFunc C) (Polynomial (RatFunc C)) r))=_
 rw[←IsScalarTower.algebraMap_apply (RatFunc C) (Polynomial (RatFunc C)) (FiberX C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma polyHomX_X:
  polyHomX C K Polynomial.X=algebraMap (K0Field C) K (K0Field.z0 C):=
 FiberX.algebraMap_curve_X C K
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma polyHomX_injective:Function.Injective (polyHomX C K):=by
 have hcomp:algebraMap (Polynomial (RatFunc C)) (FiberX C K) =
   (algebraMap (RatFunc (RatFunc C)) (FiberX C K)).comp
    (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C))):=rfl
 exact(toFX C K).symm.injective.comp (by
  rw[hcomp]
  exact(algebraMap (RatFunc (RatFunc C)) (FiberX C K)).injective.comp
   (IsFractionRing.injective (Polynomial (RatFunc C)) (RatFunc (RatFunc C))))
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_symm_O_fin_poly(q:Polynomial (RatFunc C)):
  (toFX C K).symm (algebraMap (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)
   (algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) q)) =
   polyHomX C K q:=by
 rw[←IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
  (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_symm_O_fin_base(r:RatFunc C):
  (toFX C K).symm (algebraMap (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)
   (algebraMap (RatFunc C) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) r)) =
   baseHomX C K r:=by
 rw[←IsScalarTower.algebraMap_apply (RatFunc C)
  (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_symm_O_inf_base(r:RatFunc C):
  (toFX C K).symm (algebraMap (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) (FiberX C K)
   (algebraMap (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) r)) =
   baseHomX C K r:=by
 rw[←IsScalarTower.algebraMap_apply (RatFunc C)
  (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) (FiberX C K)];rfl
def toFiberXValSubring(V:ValuationSubring K):ValuationSubring (FiberX C K):=
 { toSubring:=V.toSubring
   mem_or_inv_mem':=V.mem_or_inv_mem' }
def ofFiberXValSubring(V:ValuationSubring (FiberX C K)):ValuationSubring K:=
 { toSubring:=V.toSubring
   mem_or_inv_mem':=V.mem_or_inv_mem' }
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma Xk_notMem_range:
  algebraMap (K0Field C) K (K0Field.X0 C)∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:algebraMap (K0Field C) K (algebraMap C (K0Field C) c) =
   algebraMap (K0Field C) K (K0Field.X0 C):=by
  rw[←IsScalarTower.algebraMap_apply C (K0Field C) K,hc]
 have h2:algebraMap C (K0Field C) c=K0Field.X0 C:=(algebraMap (K0Field C) K).injective h1
 have h3:(RatFunc.X:RatFunc C)=algebraMap C (RatFunc C) c:=by
  apply(algebraMap (RatFunc C) (K0Field C)).injective
  rw[←IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C)]
  exact h2.symm
 exact ratFunc_X_pow_notMem_range (C:=C) (p:=1) one_pos ⟨c,by simpa using h3.symm⟩
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma zk_notMem_range:
  algebraMap (K0Field C) K (K0Field.z0 C)∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:algebraMap (K0Field C) K (algebraMap C (K0Field C) c) =
   algebraMap (K0Field C) K (K0Field.z0 C):=by
  rw[←IsScalarTower.algebraMap_apply C (K0Field C) K,hc]
 have h2:algebraMap C (K0Field C) c=K0Field.z0 C:=(algebraMap (K0Field C) K).injective h1
 have h3:algebraMap C (K0Field C) c=K0Field.X0 C:=by
  have:=congr_arg (swapK0 C) h2
  rw[(swapK0 C).commutes,nb1t] at this;exact this
 exact Xk_notMem_range (C:=C) (K:=K)
  ⟨c,by rw[IsScalarTower.algebraMap_apply C (K0Field C) K,h3]⟩
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma ordVal_of_irreducible(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {π:D.1}(hπ:Irreducible π):S.ordVal D π.1=1:=by
 change dvrOrd D.1 π.1=1
 rw[dvrOrd_of_mem D.1 hπ.ne_zero]
 obtain⟨u,hu⟩:=dvrOrdNat_spec hπ.ne_zero
 set ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose
 have hϖ₀:Irreducible ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
 have hnat:dvrOrdNat π=1:=by
  rcases hd:dvrOrdNat π with _ | n
  · rw[hd,pow_zero,mul_one] at hu
    exact absurd (hu ▸ u.isUnit:IsUnit π) hπ.not_isUnit
  · rcases n with _ | m
    · rfl
    · rw[hd] at hu
      have hfac:π=((u:D.1)*ϖ₀)*ϖ₀^(m+1):=by rw[hu,pow_succ'];ring
      rcases hπ.isUnit_or_isUnit hfac with h1 | h2
      · exact absurd (isUnit_of_mul_isUnit_right h1) hϖ₀.not_isUnit
      · exact absurd ((isUnit_pow_iff (by omega:m+1≠0)).mp h2) hϖ₀.not_isUnit
 exact_mod_cast hnat
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma ordVal_zpow(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {x:K}(hx:x≠0)(m:ℤ):S.ordVal D (x^m)=m*S.ordVal D x:=by
 cases m with
 | ofNat n=>
  change S.ordVal D (x^(n:ℤ))=(n:ℤ)*S.ordVal D x
  rw[zpow_natCast,ordVal_pow S D hx n]
 | negSucc n=>
  rw[zpow_negSucc,ordVal_inv S D (pow_ne_zero (n+1) hx),ordVal_pow S D hx (n+1)]
  change -(((n+1:ℕ):ℤ)*S.ordVal D x)= -(↑(n+1):ℤ)*S.ordVal D x
  ring
private lemma maximalIdeal_eq_span_irreducible{R:Type*} [CommRing R][IsDomain R]
  [IsDiscreteValuationRing R]{π:R}(hπ:Irreducible π):
  maximalIdeal R=Ideal.span ({π}:Set R):=by
 apply le_antisymm
 · intro x hx
   rcases eq_or_ne x 0 with rfl | hx0
   · exact Ideal.zero_mem _
   · obtain⟨n,u,rfl⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
     cases n with
     | zero=>
      exact absurd (by simp) ((IsLocalRing.mem_maximalIdeal _).mp hx)
     | succ k=>
      exact Ideal.mem_span_singleton.mpr ⟨(u:R)*π^k,by rw[pow_succ];ring⟩
 · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit))
private lemma intValuation_prime_gen{A:Type*} [CommRing A][IsDedekindDomain A]
  (p_spec:IsDedekindDomain.HeightOneSpectrum A){p:A}(hp0:p≠0)
  (hp_gen:p_spec.asIdeal=Ideal.span ({p}:Set A)):
  p_spec.intValuation p=WithZero.exp (-1:ℤ):=by
 have hsp_ne:Ideal.span ({p}:Set A)≠ ⊥ := by rw[←hp_gen];exact p_spec.ne_bot
 rw[IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg p_spec hp0,
  Ideal.count_associates_factors_eq hsp_ne p_spec.isPrime p_spec.ne_bot,
  ←hp_gen,UniqueFactorizationMonoid.normalizedFactors_irreducible p_spec.prime.irreducible,
  normalize_eq,Multiset.count_singleton_self]
 simp
omit [IsAlgClosed C] [IsScalarTower C (K0Field C) K] in
lemma ordVal_eq_place_ord_of_subring_eq(S:SmoothProjSurface C K)
  (D:S.toProjModel.PrimeDiv)(v:CurveRR7000.Place (RatFunc C) (FiberX C K))
  (hsub:dvrValuationSubring D.1 =
   ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring)
  (x:K):
  S.ordVal D x=CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (toFX C K x):=by
 let eFX:=toFX C K
 have hmem_iff:∀z:K,z∈D.1↔
   CurveRR7000.Place.val (RatFunc C) (FiberX C K) v (eFX z)≤1:=fun z=>
  show z∈dvrValuationSubring D.1↔_ by rw[hsub];rfl
 have hnn_iff:∀{z:K},z≠0 →
   (0≤S.ordVal D z↔0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX z)):=by
  intro z hz0
  have hzF:eFX z≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hz0
  rw[show S.ordVal D z=dvrOrd D.1 z from rfl,dvrOrd_nonneg_iff D.1 hz0,hmem_iff z]
  have h1:=CurveRR7000.Place.val_le_exp_iff (RatFunc C) (FiberX C K) v hzF 0
  simp only[neg_zero,WithZero.exp_zero] at h1
  exact h1
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 have hϖK:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
 have hϖF:eFX ϖ.1≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hϖK
 have hϖ_ord:S.ordVal D ϖ.1=1:=ordVal_of_irreducible S D hϖ
 obtain⟨π,hπ0,hπ_val⟩:=CurveRR7000.Place.exists_uniformizer (RatFunc C) (FiberX C K) v
 let πK:K:=eFX.symm π
 have hπK_eq:eFX πK=π:=eFX.apply_symm_apply π
 have hπK:πK≠0:=(map_ne_zero_iff eFX.symm eFX.symm.injective).mpr hπ0
 have hπ_ord:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX πK)=1:=by
  rw[hπK_eq];unfold CurveRR7000.Place.ord;rw[ite_eq_right hπ0,hπ_val,WithZero.log_exp];ring
 have hϖ_pos:1≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1):=by
  have hge0:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1):=
   (hnn_iff hϖK).mp (by omega)
  have hne0:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1)≠0:=by
   intro h0
   have hinv:0≤S.ordVal D ϖ.1⁻¹:=(hnn_iff (inv_ne_zero hϖK)).mpr (by
    rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v hϖF,h0,neg_zero])
   rw[ordVal_inv S D hϖK,hϖ_ord] at hinv;omega
  omega
 have hπ_pos:1≤S.ordVal D πK:=by
  have hge0:0≤S.ordVal D πK:=(hnn_iff hπK).mpr (by omega)
  have hne0:S.ordVal D πK≠0:=by
   intro h0
   have hinv:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX πK⁻¹):=
    (hnn_iff (inv_ne_zero hπK)).mp (by rw[ordVal_inv S D hπK,h0,neg_zero])
   rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v (hπK_eq ▸ hπ0),hπ_ord] at hinv
   omega
  omega
 have hϖ_v1:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1)=1:=by
  by_contra hne
  have hge2:2≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1):=by omega
  have hdiv_pos:0<CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1/πK)):=by
   rw[map_div₀,CurveRR7000.Place.ord_div (RatFunc C) (FiberX C K) v hϖF (hπK_eq ▸ hπ0),hπ_ord]
   omega
  have hdiv_ne0:ϖ.1/πK≠0:=div_ne_zero hϖK hπK
  have hdiv_ge0:0≤S.ordVal D (ϖ.1/πK):=(hnn_iff hdiv_ne0).mpr hdiv_pos.le
  rw[ordVal_div S D hϖK hπK,hϖ_ord] at hdiv_ge0
  have hne_zero_d:S.ordVal D (ϖ.1/πK)≠0:=by
   intro h0
   have hinv:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1/πK)⁻¹):=
    (hnn_iff (inv_ne_zero hdiv_ne0)).mp (by rw[ordVal_inv S D hdiv_ne0,h0,neg_zero])
   rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v
    ((map_ne_zero_iff eFX eFX.injective).mpr hdiv_ne0)] at hinv
   omega
  rw[ordVal_div S D hϖK hπK,hϖ_ord] at hne_zero_d
  omega
 have hϖ_zpow_v:∀m:ℤ,
   CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1^m))=m:=fun m=>by
  have hnat:∀n:ℕ,
    CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1^n))=(n:ℤ):=fun n=>by
   induction n with
   | zero=>rw[pow_zero,map_one];exact CurveRR7000.Place.ord_one (RatFunc C) (FiberX C K) v
   | succ k ih=>
    rw[pow_succ,map_mul,
     CurveRR7000.Place.ord_mul (RatFunc C) (FiberX C K) v
      ((map_ne_zero_iff eFX eFX.injective).mpr (pow_ne_zero k hϖK)) hϖF,ih,hϖ_v1]
    push_cast;ring
  cases m with
  | ofNat n=>
   change CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1^(n:ℤ)))=(n:ℤ)
   rw[zpow_natCast];exact hnat n
  | negSucc n=>
   rw[zpow_negSucc,map_inv₀,
    CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v
     ((map_ne_zero_iff eFX eFX.injective).mpr (pow_ne_zero (n+1) hϖK)),hnat (n+1)]
   rfl
 rcases eq_or_ne x 0 with rfl | hx0
 · rw[map_zero]
   unfold SmoothProjSurface.ordVal CurveRR7000.Place.ord
   rw[dvrOrd_zero,ite_eq_left rfl]
 · set m:=S.ordVal D x
   let u:K:=x*ϖ.1^(-m)
   have hu0:u≠0:=mul_ne_zero hx0 (zpow_ne_zero (-m) hϖK)
   have huF:eFX u≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hu0
   have hu_d0:S.ordVal D u=0:=by
    dsimp only[u]
    rw[ordVal_mul S D hx0 (zpow_ne_zero (-m) hϖK),ordVal_zpow S D hϖK (-m),hϖ_ord,mul_one]
    omega
   have hu_v0:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX u)=0:=by
    have h1:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX u):=
     (hnn_iff hu0).mp hu_d0.ge
    have h2:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX u⁻¹):=
     (hnn_iff (inv_ne_zero hu0)).mp (by rw[ordVal_inv S D hu0,hu_d0,neg_zero])
    rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v huF] at h2
    omega
   have hx_eq:x=u*ϖ.1^m:=by
    dsimp only[u];rw[mul_assoc, ←zpow_add₀ hϖK,neg_add_cancel,zpow_zero,mul_one]
   conv_rhs=>rw[hx_eq]
   rw[map_mul,CurveRR7000.Place.ord_mul (RatFunc C) (FiberX C K) v huF
     ((map_ne_zero_iff eFX eFX.injective).mpr (zpow_ne_zero m hϖK)),
    hu_v0,zero_add,hϖ_zpow_v m]
lemma dedekind_local_quotient_surj {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (v₀ : IsDedekindDomain.HeightOneSpectrum A) {z : L} (hz : v₀.valuation L z ≤ 1) :
    ∃ a b : A, b ∉ v₀.asIdeal ∧ z = algebraMap A L a / algebraMap A L b := by
  obtain ⟨a₀, b₀, hb₀, hab⟩ := IsFractionRing.div_surjective (A := A) z
  have hb₀_ne : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  have hba : v₀.intValuation a₀ ≤ v₀.intValuation b₀ := by
    have h1 : v₀.valuation L (algebraMap A L a₀ / algebraMap A L b₀) ≤ 1 := by rwa [hab]
    rw [map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at h1
    exact (div_le_one₀ (WithZero.pos_iff_ne_zero.mpr (v₀.intValuation_ne_zero' ⟨b₀, hb₀⟩))).mp h1
  let Lw := Localization.AtPrime v₀.asIdeal
  let φLw : Lw →+* L := IsLocalization.lift (M := v₀.asIdeal.primeCompl) (g := algebraMap A L)
    (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
      (nonZeroDivisors.ne_zero (v₀.asIdeal.primeCompl_le_nonZeroDivisors s.2))))
  have hφLw : ∀ r : A, φLw (algebraMap A Lw r) = algebraMap A L r := fun r => IsLocalization.lift_eq _ r
  have : IsDiscreteValuationRing Lw :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v₀.ne_bot Lw
  have ha_dvd : algebraMap A Lw b₀ ∣ algebraMap A Lw a₀ := by
    rw [← Ideal.span_singleton_le_span_singleton]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Lw
    have hbL0 : algebraMap A Lw b₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective Lw v₀.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hb₀_ne
    rcases eq_or_ne a₀ 0 with rfl | ha₀_ne
    · simp
    have haL0 : algebraMap A Lw a₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective Lw v₀.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha₀_ne
    obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haL0 hϖ
    obtain ⟨nb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbL0 hϖ
    have hle_n : nb ≤ na := by
      by_contra hlt; push Not at hlt
      have hmul_b : algebraMap A Lw b₀ =
          (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * algebraMap A Lw a₀ := by
        rw [hua, hub]
        have hpow : ϖ ^ (nb - na) * ϖ ^ na = ϖ ^ nb := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc (ub : Lw) * ϖ ^ nb = (ub : Lw) * (1 * (ϖ ^ (nb - na) * ϖ ^ na)) := by rw [one_mul, hpow]
          _ = (ub : Lw) * ((ua⁻¹ : Lwˣ) * (ua : Lw) * (ϖ ^ (nb - na) * ϖ ^ na)) := by simp
          _ = (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * ((ua : Lw) * ϖ ^ na) := by rw [Units.val_mul]; ring
      have hϖ_m : ϖ ∈ maximalIdeal Lw := (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
      have hmem_m : (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) ∈ maximalIdeal Lw :=
        (maximalIdeal Lw).mul_mem_left _ (Ideal.pow_mem_of_mem (maximalIdeal Lw) hϖ_m (nb - na) (by omega))
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hmem_m
      obtain ⟨⟨⟨r, hr⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff v₀.asIdeal.primeCompl Lw).mp hmem_m
      have hEqL : algebraMap A L b₀ * algebraMap A L s.1 = algebraMap A L r * algebraMap A L a₀ := by
        have hLw : algebraMap A Lw b₀ * algebraMap A Lw s.1 = algebraMap A Lw r * algebraMap A Lw a₀ := by
          calc _ = ((ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * algebraMap A Lw s.1) * algebraMap A Lw a₀ := by
                rw [hmul_b]; ring
            _ = algebraMap A Lw r * algebraMap A Lw a₀ := by rw [hs]
        have := congr_arg φLw hLw
        simpa only [map_mul, hφLw] using this
      have hv := congr_arg (v₀.valuation L) hEqL
      simp only [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hv
      have hs1 : v₀.intValuation s.1 = 1 := v₀.intValuation_eq_one_iff.mpr s.2
      have hr_lt : v₀.intValuation r < 1 := (v₀.intValuation_lt_one_iff_mem r).mpr hr
      rw [hs1, mul_one] at hv
      have hlt2 : v₀.intValuation r * v₀.intValuation a₀ < v₀.intValuation b₀ := by
        rcases eq_or_ne (v₀.intValuation r) 0 with hr0 | hr0
        · rw [hr0, zero_mul]; exact WithZero.pos_iff_ne_zero.mpr (v₀.intValuation_ne_zero' ⟨b₀, hb₀⟩)
        · have ha0_v : v₀.intValuation a₀ ≠ 0 := v₀.intValuation_ne_zero' ⟨a₀, mem_nonZeroDivisors_of_ne_zero ha₀_ne⟩
          have hb0_v : v₀.intValuation b₀ ≠ 0 := v₀.intValuation_ne_zero' ⟨b₀, hb₀⟩
          obtain ⟨kr, hkr⟩ := WithZero.ne_zero_iff_exists.mp hr0
          obtain ⟨ka, hka⟩ := WithZero.ne_zero_iff_exists.mp ha0_v
          obtain ⟨kb, hkb⟩ := WithZero.ne_zero_iff_exists.mp hb0_v
          have hkr_e : v₀.intValuation r = WithZero.exp (Multiplicative.toAdd kr) := hkr.symm
          have hka_e : v₀.intValuation a₀ = WithZero.exp (Multiplicative.toAdd ka) := hka.symm
          have hkb_e : v₀.intValuation b₀ = WithZero.exp (Multiplicative.toAdd kb) := hkb.symm
          rw [hkr_e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hr_lt
          rw [hka_e, hkb_e, WithZero.exp_le_exp] at hba
          rw [hkr_e, hka_e, hkb_e, ← WithZero.exp_add, WithZero.exp_lt_exp]
          omega
      rw [← hv] at hlt2
      exact lt_irrefl _ hlt2
    refine Ideal.span_singleton_le_span_singleton.mpr ⟨(ua * ub⁻¹ : Lwˣ).1 * ϖ ^ (na - nb), ?_⟩
    rw [hua, hub]
    have hpow : ϖ ^ nb * ϖ ^ (na - nb) = ϖ ^ na := by rw [← pow_add, Nat.add_sub_cancel' hle_n]
    calc (ua : Lw) * ϖ ^ na = (ua : Lw) * (1 * (ϖ ^ nb * ϖ ^ (na - nb))) := by rw [one_mul, hpow]
      _ = (ua : Lw) * ((ub⁻¹ : Lwˣ) * (ub : Lw) * (ϖ ^ nb * ϖ ^ (na - nb))) := by simp
      _ = (ub : Lw) * ϖ ^ nb * ((ua * ub⁻¹ : Lwˣ).1 * ϖ ^ (na - nb)) := by rw [Units.val_mul]; ring
  obtain ⟨q, hq⟩ := ha_dvd
  obtain ⟨⟨a, s⟩, hqs⟩ := IsLocalization.surj v₀.asIdeal.primeCompl q
  refine ⟨a, s.1, s.2, ?_⟩
  have hLw_eq : algebraMap A Lw a₀ * algebraMap A Lw s.1 = algebraMap A Lw b₀ * algebraMap A Lw a := by
    rw [hq, mul_assoc, hqs]
  have hL_eq : algebraMap A L a₀ * algebraMap A L s.1 = algebraMap A L b₀ * algebraMap A L a := by
    have := congr_arg φLw hLw_eq
    simpa only [map_mul, hφLw] using this
  have hb0L : algebraMap A L b₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₀_ne
  have hs0L : algebraMap A L s.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (fun h0 => s.2 (by rw [h0]; exact v₀.asIdeal.zero_mem))
  rw [← hab, div_eq_div_iff hb0L hs0L]; rw [hL_eq]; ring
noncomputable def dedekindQuotientEquivDvrResidue{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1):
  (A ⧸ v₀.asIdeal) ≃+* IsLocalRing.ResidueField R:=by
 have hmem:∀a:A,e.symm (algebraMap A L a)∈R:=fun a=>
  (hsub _).mpr (by rw[e.apply_symm_apply];exact v₀.valuation_le_one a)
 let φA:A →+* R:=(e.symm.toRingHom.comp (algebraMap A L)).codRestrict R.toSubring hmem
 have hker:∀a:A,a∈v₀.asIdeal→IsLocalRing.residue R (φA a)=0:=fun a ha=>by
  change Ideal.Quotient.mk (maximalIdeal R) (φA a)=0
  rw[Ideal.Quotient.eq_zero_iff_mem,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  rcases eq_or_ne a 0 with rfl | ha0
  · exact hu.ne_zero (map_zero φA)
  · have haK0:e.symm (algebraMap A L a)≠0:=
     (map_ne_zero_iff e.symm e.symm.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr ha0)
    obtain⟨u,hu'⟩:=hu
    have hinv:(e.symm (algebraMap A L a))⁻¹∈R:=by
     have h1:e.symm (algebraMap A L a)*(u⁻¹:Rˣ).1.1=1:=
      congr_arg Subtype.val (show φA a*(u⁻¹:Rˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
     have heq:(e.symm (algebraMap A L a))⁻¹=(u⁻¹:Rˣ).1.1:=
      mul_left_cancel₀ haK0 (by rw[mul_inv_cancel₀ haK0,h1])
     exact heq ▸ (u⁻¹:Rˣ).1.2
    have hle:v₀.valuation L (algebraMap A L a)⁻¹≤1:=by
     have h1:=(hsub _).mp hinv
     rw[map_inv₀,e.apply_symm_apply] at h1;exact h1
    rw[map_inv₀,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hlt:v₀.intValuation a<1:=(v₀.intValuation_lt_one_iff_mem a).mpr ha
    have hpos:0<(v₀.intValuation a)⁻¹:=
     WithZero.pos_iff_ne_zero.mpr (inv_ne_zero (v₀.intValuation_ne_zero' ⟨a,mem_nonZeroDivisors_of_ne_zero ha0⟩))
    have hge1:=inv_anti₀ hpos hle
    rw[inv_inv,inv_one] at hge1
    exact not_le_of_gt hlt hge1
 let f:(A ⧸ v₀.asIdeal) →+* IsLocalRing.ResidueField R:=
  Ideal.Quotient.lift v₀.asIdeal ((IsLocalRing.residue R).comp φA) hker
 have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
 let:Field (A ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
 have hf_inj:Function.Injective f:=f.injective
 have hf_surj:Function.Surjective f:=by
  intro y
  obtain⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y
  have hr_le:v₀.valuation L (e r.1)≤1:=(hsub r.1).mp r.2
  obtain⟨a,b,hb_not,hr_eq⟩:=dedekind_local_quotient_surj v₀ hr_le
  have hb_q0:Ideal.Quotient.mk v₀.asIdeal b≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hb_not
  refine⟨Ideal.Quotient.mk v₀.asIdeal a/Ideal.Quotient.mk v₀.asIdeal b, ?_⟩
  rw[map_div₀]
  change IsLocalRing.residue R (φA a)/IsLocalRing.residue R (φA b)=IsLocalRing.residue R r
  have hfb_ne0:IsLocalRing.residue R (φA b)≠0:=by
   change f (Ideal.Quotient.mk v₀.asIdeal b)≠0
   exact(map_ne_zero_iff f hf_inj).mpr hb_q0
  rw[div_eq_iff hfb_ne0, ←map_mul]
  congr 1;apply Subtype.ext
  have hbL0:algebraMap A L b≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (fun h0=>hb_not (by rw[h0];exact v₀.asIdeal.zero_mem))
  change e.symm (algebraMap A L a)=r.1*e.symm (algebraMap A L b)
  apply e.injective
  rw[e.apply_symm_apply,map_mul,e.apply_symm_apply,hr_eq,div_mul_cancel₀ _ hbL0]
 exact RingEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
lemma dedekindQuotientEquivDvrResidue_mk{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1)(a:A):
  dedekindQuotientEquivDvrResidue v₀ e R hsub (Ideal.Quotient.mk v₀.asIdeal a) =
   IsLocalRing.residue R ⟨e.symm (algebraMap A L a),
    (hsub _).mpr (by rw[e.apply_symm_apply];exact v₀.valuation_le_one a)⟩:=
 rfl
lemma dedekindQuotientEquivDvrResidue_mk_eq{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1)
  (a:A){x:K'}(hx:x∈R)(heq:e.symm (algebraMap A L a)=x):
  dedekindQuotientEquivDvrResidue v₀ e R hsub (Ideal.Quotient.mk v₀.asIdeal a) =
   IsLocalRing.residue R ⟨x,hx⟩:=by
 rw[dedekindQuotientEquivDvrResidue_mk]
 congr 1;exact Subtype.ext heq
private lemma finrank_eq_of_semilinear_ringEquiv{F₁ F₂ M₁ M₂:Type*}
  [Field F₁][Field F₂][Field M₁][Field M₂][Algebra F₁ M₁][Algebra F₂ M₂]
  [FiniteDimensional F₁ M₁]
  (eF:F₁ ≃+* F₂)(eM:M₁ ≃+* M₂)
  (hsmul:∀(r:F₁)(m:M₁),eM (r•m)=eF r•eM m):
  ∃_:FiniteDimensional F₂ M₂,Module.finrank F₂ M₂=Module.finrank F₁ M₁:=by
 let b:=Module.finBasis F₁ M₁
 let b₂:Fin (Module.finrank F₁ M₁)→M₂:=fun i=>eM (b i)
 have hli:LinearIndependent F₂ b₂:=by
  rw[Fintype.linearIndependent_iff]
  intro g hg i
  have h0:eM (∑j,eF.symm (g j)•b j)=0:=by
   rw[map_sum eM]
   refine(Finset.sum_congr rfl fun j _=> ?_).trans hg
   rw[hsmul,eF.apply_symm_apply]
  have hsum0: ∑j,eF.symm (g j)•b j=0:=eM.injective (h0.trans eM.map_zero.symm)
  have hgi:=Fintype.linearIndependent_iff.mp b.linearIndependent (fun j=>eF.symm (g j)) hsum0 i
  exact eF.symm.injective (hgi.trans eF.symm.map_zero.symm)
 have hsp: ⊤ ≤ Submodule.span F₂ (Set.range b₂):=by
  intro y _
  have h1: ∑i,eM (b.repr (eM.symm y) i•b i)=y:=by
   rw[←map_sum eM,b.sum_repr,eM.apply_symm_apply]
  have hyR: ∑i,eF (b.repr (eM.symm y) i)•b₂ i=y:=
   (Finset.sum_congr rfl fun i _=>(hsmul _ _).symm).trans h1
  rw[←hyR]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 let B₂:=Module.Basis.mk hli hsp
 have hfin:FiniteDimensional F₂ M₂:=Module.Finite.of_basis B₂
 exact⟨hfin,by rw[Module.finrank_eq_card_basis B₂,Fintype.card_fin]⟩
def IsHorizX(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):Prop:=
 ∀r:RatFunc C,baseHomX C K r∈D.1
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma baseHomX_X:
  baseHomX C K (RatFunc.X:RatFunc C)=algebraMap (K0Field C) K (K0Field.X0 C):=
 FiberX.algebraMap_base_X C K
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma baseHomX_C(c:C):
  baseHomX C K (algebraMap C (RatFunc C) c)=algebraMap C K c:=by
 change algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C (RatFunc C) c))=_
 rw[←IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C),
  ←IsScalarTower.algebraMap_apply C (K0Field C) K]
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma baseHomX_poly(p:C[X]):
  baseHomX C K (algebraMap C[X] (RatFunc C) p) =
   Polynomial.aeval (R:=C) (algebraMap (K0Field C) K (K0Field.X0 C)) p:=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   Polynomial.aeval_C,Polynomial.aeval_X,
   show baseHomX C K (algebraMap C[X] (RatFunc C) (Polynomial.C c))=algebraMap C K c from baseHomX_C c,
   show baseHomX C K (algebraMap C[X] (RatFunc C) Polynomial.X) =
    algebraMap (K0Field C) K (K0Field.X0 C) from baseHomX_X]
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma isHorizX_iff (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    IsHorizX S D ↔
      S.ordVal D (algebraMap (K0Field C) K (K0Field.X0 C)) = 0 ∧
      ∀ c : C, S.ordVal D (algebraMap (K0Field C) K (K0Field.X0 C) - algebraMap C K c) = 0 := by
  set Xk := algebraMap (K0Field C) K (K0Field.X0 C)
  have hXk_nc : Xk ∉ Set.range (algebraMap C K) := Xk_notMem_range
  have hXk0 : Xk ≠ 0 := fun h0 => hXk_nc ⟨0, by rw [map_zero, h0]⟩
  constructor
  · intro hD
    have hunit : ∀ r : RatFunc C, r ≠ 0 → S.ordVal D (baseHomX C K r) = 0 := by
      intro r hr0
      have hrK : baseHomX C K r ≠ 0 :=
        (map_ne_zero_iff (baseHomX C K) (baseHomX C K).injective).mpr hr0
      have h1 : 0 ≤ S.ordVal D (baseHomX C K r) :=
        (dvrOrd_nonneg_iff D.1 hrK).mpr (hD r)
      have h2 : 0 ≤ S.ordVal D (baseHomX C K r⁻¹) :=
        (dvrOrd_nonneg_iff D.1 (by rw [map_inv₀]; exact inv_ne_zero hrK)).mpr (hD r⁻¹)
      rw [map_inv₀, ordVal_inv S D hrK] at h2
      omega
    refine ⟨?_, fun c => ?_⟩
    · have hX_eq : Xk = baseHomX C K RatFunc.X := baseHomX_X.symm
      rw [hX_eq]
      exact hunit RatFunc.X (fun h0 => hXk0 (by rw [hX_eq, h0, map_zero]))
    · have hrc : (RatFunc.X - algebraMap C (RatFunc C) c : RatFunc C) ≠ 0 := fun h0 =>
        hXk_nc ⟨c, by
          have := congr_arg (baseHomX C K) h0
          rw [map_sub, map_zero, baseHomX_X, baseHomX_C] at this
          exact (sub_eq_zero.mp this).symm⟩
      have heq : baseHomX C K (RatFunc.X - algebraMap C (RatFunc C) c) =
          Xk - algebraMap C K c := by
        rw [map_sub, baseHomX_X, baseHomX_C]
      rw [← heq]; exact hunit _ hrc
  · rintro ⟨hX0, hXc⟩ r
    have hXk_in : Xk ∈ D.1 := (dvrOrd_nonneg_iff D.1 hXk0).mp hX0.ge
    have hpoly_in : ∀ p : C[X], Polynomial.aeval (R := C) Xk p ∈ D.1 := fun p => by
      induction p using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact D.1.add_mem hf hg
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in n)
    have hpoly_ord0 : ∀ n : ℕ, ∀ q : C[X], q.natDegree ≤ n → q ≠ 0 →
        S.ordVal D (Polynomial.aeval (R := C) Xk q) = 0 := by
      intro n
      induction n with
      | zero =>
        intro q hdeg hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 ⊢
        rw [Polynomial.aeval_C]
        have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
        have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
        exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
          isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
            Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                            rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
      | succ m ih =>
        intro q hdeg hq0
        by_cases h0 : q.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 ⊢
          rw [Polynomial.aeval_C]
          have hc0 : q.coeff 0 ≠ 0 := fun h0' => hq0 (by rw [h0', map_zero])
          have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
            (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
          exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
            isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
              Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                              rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
        · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (fun hd0 =>
            h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le))
          obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hc
          have hq₁0 : q₁ ≠ 0 := fun h => hq0 (by simp [hq₁, h])
          have hdeg₁ : q₁.natDegree ≤ m := by
            have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq₁0
            rw [← hq₁, Polynomial.natDegree_X_sub_C] at hmul; omega
          have hxc0 : Xk - algebraMap C K c ≠ 0 := fun h => hXk_nc ⟨c, (sub_eq_zero.mp h).symm⟩
          have hq₁K : Polynomial.aeval (R := C) Xk q₁ ≠ 0 := fun h =>
            hq₁0 (aeval_injective_of_notMem_range hXk_nc (h.trans (map_zero _).symm))
          rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            ordVal_mul S D hxc0 hq₁K, hXc c, ih q₁ hdeg₁ hq₁0, zero_add]
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : Polynomial.aeval (R := C) Xk b ≠ 0 := fun h =>
      hb0 (aeval_injective_of_notMem_range hXk_nc (h.trans (map_zero _).symm))
    have hbinv_in : (Polynomial.aeval (R := C) Xk b)⁻¹ ∈ D.1 := by
      have hord := hpoly_ord0 b.natDegree b le_rfl hb0
      refine (dvrOrd_nonneg_iff D.1 (inv_ne_zero hbK)).mp ?_
      change 0 ≤ S.ordVal D (Polynomial.aeval (R := C) Xk b)⁻¹
      rw [ordVal_inv S D hbK, hord, neg_zero]
    rw [map_div₀, baseHomX_poly a, baseHomX_poly b, div_eq_mul_inv]
    exact D.1.mul_mem (hpoly_in a) hbinv_in
omit [IsAlgClosed C] [IsScalarTower C (K0Field C) K] in
private lemma exists_unique_place_of_horiz(S:SmoothProjSurface C K)
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D }):
  ∃! v:CurveRR7000.Place (RatFunc C) (FiberX C K),
   (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring =
    toFiberXValSubring (dvrValuationSubring D.1.1):=by
 refine exists_unique_place_of_valuationSubring (C:=RatFunc C) (L:=FiberX C K)
  (toFiberXValSubring (dvrValuationSubring D.1.1)) (fun r=>D.2 r) ?_
 intro htop
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1.1
 have hmem:(toFX C K ϖ.1)⁻¹∈toFiberXValSubring (dvrValuationSubring D.1.1):=
  htop.symm ▸ ValuationSubring.mem_top (toFX C K ϖ.1)⁻¹
 have hinv:ϖ.1⁻¹∈D.1.1:=hmem
 have hu:IsUnit ϖ:=isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hinv⟩,Subtype.ext (by
  change ϖ.1*ϖ.1⁻¹=1;exact mul_inv_cancel₀ fun h0=>hϖ.ne_zero (Subtype.ext h0))⟩
 exact hϖ.not_isUnit hu
private def valSubringAlg(V:ValuationSubring K)(hC:∀c:C,algebraMap C K c∈V):
  Subalgebra C K:=
 { V.toSubring with algebraMap_mem':=hC }
private instance valSubringAlg_isLocalRing (V:ValuationSubring K)
  (hC:∀c:C,algebraMap C K c∈V):IsLocalRing (valSubringAlg V hC):=
 show IsLocalRing V from inferInstance
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma closedPt_not_dom_of_noBasePt_X(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (V:ValuationSubring K)(hRF_V:∀r:RatFunc C,baseHomX C K r∈V)
  (hC_V:∀c:C,algebraMap C K c∈V)
  (P:S.toProjModel.ClosedPt)
  (hdomP:ProjModel.IsDominatedBy P.1 (valSubringAlg V hC_V)):False:=by
 set Xk:=algebraMap (K0Field C) K (K0Field.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=Xk_notMem_range
 let Vv_alg:Subalgebra C K:=valSubringAlg V hC_V
 have hRF_unit:∀r:RatFunc C,r≠0 →
   (⟨baseHomX C K r,hRF_V r⟩:Vv_alg)∉maximalIdeal Vv_alg:=by
  intro r hr0 hm
  have hu:IsUnit (⟨baseHomX C K r,hRF_V r⟩:Vv_alg):=
   isUnit_iff_exists_inv.mpr ⟨⟨baseHomX C K r⁻¹,hRF_V r⁻¹⟩,
    Subtype.ext (by
     change baseHomX C K r*baseHomX C K r⁻¹=1
     rw[←map_mul,mul_inv_cancel₀ hr0,map_one])⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp hm hu
 rcases hnoX P with hXin | hXinv
 · let c:=P.ev ⟨Xk,hXin⟩
   have hsub_m:(⟨Xk-algebraMap C K c,P.1.sub_mem hXin (P.1.algebraMap_mem c)⟩:P.1) ∈
     maximalIdeal P.1:=P.sub_ev_mem_maximalIdeal ⟨Xk,hXin⟩
   have hsub_V:(⟨Xk-algebraMap C K c,hdomP.1 (P.1.sub_mem hXin (P.1.algebraMap_mem c))⟩:Vv_alg) ∈
     maximalIdeal Vv_alg:=hdomP.2 _ hsub_m
   have hr0:(RatFunc.X-algebraMap C (RatFunc C) c:RatFunc C)≠0:=fun h0=>
    hXk_nc ⟨c,by
     have:=congr_arg (baseHomX C K) h0
     rw[map_sub,map_zero,baseHomX_X,baseHomX_C] at this
     exact(sub_eq_zero.mp this).symm⟩
   have heq:(⟨baseHomX C K (RatFunc.X-algebraMap C (RatFunc C) c),hRF_V _⟩:Vv_alg) =
     ⟨Xk-algebraMap C K c,hdomP.1 (P.1.sub_mem hXin (P.1.algebraMap_mem c))⟩:=
    Subtype.ext (show baseHomX C K (RatFunc.X-algebraMap C (RatFunc C) c)=Xk-algebraMap C K c by
     rw[map_sub,baseHomX_X,baseHomX_C])
   exact hRF_unit _ hr0 (heq ▸ hsub_V)
 · let c:=P.ev ⟨Xk⁻¹,hXinv⟩
   have hsub_m:(⟨Xk⁻¹-algebraMap C K c,P.1.sub_mem hXinv (P.1.algebraMap_mem c)⟩:P.1) ∈
     maximalIdeal P.1:=P.sub_ev_mem_maximalIdeal ⟨Xk⁻¹,hXinv⟩
   have hsub_V:(⟨Xk⁻¹-algebraMap C K c,hdomP.1 (P.1.sub_mem hXinv (P.1.algebraMap_mem c))⟩:Vv_alg) ∈
     maximalIdeal Vv_alg:=hdomP.2 _ hsub_m
   have hr0:((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c:RatFunc C)≠0:=by
    intro h0
    have h1:=congr_arg (baseHomX C K) h0
    rw[map_sub,map_inv₀,map_zero,baseHomX_X,baseHomX_C] at h1
    have hXk0:Xk≠0:=fun h=>hXk_nc ⟨0,by rw[map_zero,h]⟩
    have h2:Xk⁻¹=algebraMap C K c:=sub_eq_zero.mp h1
    have hc0:c≠0:=fun h=>inv_ne_zero hXk0 (by rw[h2,h,map_zero])
    exact hXk_nc ⟨c⁻¹,by
     have h3:=congr_arg Inv.inv h2
     rw[inv_inv, ←map_inv₀] at h3;exact h3.symm⟩
   have heq:(⟨baseHomX C K ((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c),hRF_V _⟩:Vv_alg) =
     ⟨Xk⁻¹-algebraMap C K c,hdomP.1 (P.1.sub_mem hXinv (P.1.algebraMap_mem c))⟩:=
    Subtype.ext (show baseHomX C K ((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c)=Xk⁻¹-algebraMap C K c by
     rw[map_sub,map_inv₀,baseHomX_X,baseHomX_C])
   exact hRF_unit _ hr0 (heq ▸ hsub_V)
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma dvr_maximal_for_domination(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  (V:ValuationSubring K)(hC_V:∀c:C,algebraMap C K c∈V)
  (hdomD:ProjModel.IsDominatedBy D.1 (valSubringAlg V hC_V)):
  dvrValuationSubring D.1=V:=by
 let Vv_alg:Subalgebra C K:=valSubringAlg V hC_V
 refine SetLike.ext fun x=>⟨fun hx=>hdomD.1 hx,fun hxV=> ?_⟩
 by_contra hxD
 have hx0:x≠0:=fun h0=>hxD (h0 ▸ D.1.zero_mem)
 have hx_neg:S.ordVal D x<0:=by
  by_contra hnn;push Not at hnn
  exact hxD ((dvrOrd_nonneg_iff D.1 hx0).mp hnn)
 have hinv_pos:0<S.ordVal D x⁻¹:=by rw[ordVal_inv S D hx0];omega
 obtain⟨hinv_D,hinv_mD⟩:=(dvrOrd_pos_iff D.1 (inv_ne_zero hx0)).mp hinv_pos
 have hinv_mV:(⟨x⁻¹,hdomD.1 hinv_D⟩:Vv_alg)∈maximalIdeal Vv_alg:=hdomD.2 _ hinv_mD
 have h1m:(1:Vv_alg)∈maximalIdeal Vv_alg:=by
  have heq1:(1:Vv_alg)=⟨x,hxV⟩*⟨x⁻¹,hdomD.1 hinv_D⟩:=
   Subtype.ext (mul_inv_cancel₀ hx0).symm
  rw[heq1];exact(maximalIdeal Vv_alg).mul_mem_left _ hinv_mV
 exact(IsLocalRing.maximalIdeal.isMaximal Vv_alg).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
private lemma exists_horiz_of_place(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (v:CurveRR7000.Place (RatFunc C) (FiberX C K)):
  ∃D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D },
   dvrValuationSubring D.1.1 =
    ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring:=by
 let Vv:ValuationSubring K:=
  ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring
 have hRF_V:∀r:RatFunc C,baseHomX C K r∈Vv:=fun r=>by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw[map_zero];exact Vv.zero_mem
  · change CurveRR7000.Place.val (RatFunc C) (FiberX C K) v
      (algebraMap (RatFunc C) (FiberX C K) r)≤1
    rw[CurveRR7000.Place.val_algebraMap_F (RatFunc C) (FiberX C K) v hr0]
 have hC_V:∀c:C,algebraMap C K c∈Vv:=fun c=>by
  rw[←baseHomX_C c];exact hRF_V _
 have hVv_ne_top:Vv≠ ⊤ := by
  intro htop
  obtain⟨π,_,hπ⟩:=CurveRR7000.Place.exists_uniformizer (RatFunc C) (FiberX C K) v
  have hmem:(toFX C K).symm π⁻¹∈Vv:=htop.symm ▸ ValuationSubring.mem_top ((toFX C K).symm π⁻¹)
  have hle:CurveRR7000.Place.val (RatFunc C) (FiberX C K) v π⁻¹≤1:=hmem
  rw[map_inv₀,hπ, ←WithZero.exp_zero, ←WithZero.exp_neg,neg_neg,WithZero.exp_le_exp] at hle
  omega
 obtain⟨j,p,hp,hdom,hne_bot,_⟩:=S.toProjModel.exists_unique_center_of_valuationSubring Vv hC_V
 have:p.IsPrime:=hp
 have:IsLocalRing (locSubalgebra (S.affineChart j) p):=locSubalgebra_isLocalRing (S.affineChart j) p
 have hp_bot:p≠ ⊥ := hne_bot hVv_ne_top
 have hp_nmax:¬ p.IsMaximal:=by
  intro hmax
  let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) p,j,p,hmax,rfl⟩
  exact closedPt_not_dom_of_noBasePt_X S hnoX Vv hRF_V hC_V P hdom
 let D:S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart j) p,j,p,hp,hp_bot,hp_nmax,rfl⟩
 have:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
 have:IsFractionRing D.1 K:=locSubalgebra_isFractionRing (S.affineChart j) p
 have:IsDiscreteValuationRing D.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D
 have hEq_sub:dvrValuationSubring D.1=Vv:=dvr_maximal_for_domination S D Vv hC_V hdom
 have hD_horiz:IsHorizX S D:=fun r=>by
  change baseHomX C K r∈dvrValuationSubring D.1
  rw[hEq_sub];exact hRF_V r
 exact⟨⟨D,hD_horiz⟩,hEq_sub⟩
noncomputable def horizPrimeDivEquivPlace(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C))):
  { D:S.toProjModel.PrimeDiv // IsHorizX S D } ≃
    CurveRR7000.Place (RatFunc C) (FiberX C K) where
 toFun D:=(exists_unique_place_of_horiz S D).choose
 invFun v:=(exists_horiz_of_place S hnoX v).choose
 left_inv D:=by
  let v:=(exists_unique_place_of_horiz S D).choose
  let D':=(exists_horiz_of_place S hnoX v).choose
  have h1:(CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring =
    toFiberXValSubring (dvrValuationSubring D.1.1):=
   (exists_unique_place_of_horiz S D).choose_spec.1
  have h2:dvrValuationSubring D'.1.1 =
    ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring:=
   (exists_horiz_of_place S hnoX v).choose_spec
  apply Subtype.ext;apply Subtype.ext
  refine SetLike.ext fun z=> ?_
  change z∈dvrValuationSubring D'.1.1↔z∈dvrValuationSubring D.1.1
  rw[h2]
  change toFX C K z∈(CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring↔_
  rw[h1];rfl
 right_inv v:=by
  let D:=(exists_horiz_of_place S hnoX v).choose
  have h1:dvrValuationSubring D.1.1 =
    ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring:=
   (exists_horiz_of_place S hnoX v).choose_spec
  have h2:(CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring =
    toFiberXValSubring (dvrValuationSubring D.1.1):=SetLike.ext fun z=>by
   change _↔(toFX C K).symm z∈dvrValuationSubring D.1.1
   rw[h1];rfl
  exact(exists_unique_place_of_horiz S D).unique
   (exists_unique_place_of_horiz S D).choose_spec.1 h2
lemma horizPrimeDivEquivPlace_subring(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D }):
  dvrValuationSubring D.1.1 =
   ofFiberXValSubring
    (CurveRR7000.Place.val (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D)).valuationSubring:=by
 have h:(CurveRR7000.Place.val (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D)).valuationSubring =
   toFiberXValSubring (dvrValuationSubring D.1.1):=
  (exists_unique_place_of_horiz S D).choose_spec.1
 refine SetLike.ext fun z=> ?_
 change z∈dvrValuationSubring D.1.1↔
  toFX C K z∈(CurveRR7000.Place.val (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D)).valuationSubring
 rw[h];rfl
lemma horizPrimeDivEquivPlace_ord(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D })(x:K):
  S.ordVal D.1 x =
   CurveRR7000.Place.ord (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D) (toFX C K x):=
 ordVal_eq_place_ord_of_subring_eq S D.1 _ (horizPrimeDivEquivPlace_subring S hnoX D) x
lemma inter_poleDivX_single_horiz_eq_place_deg(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D):
  inter S (poleDivX S) (Finsupp.single D 1) =
   (CurveRR7000.Place.deg (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩):ℤ):=by
 set Xk:=algebraMap (K0Field C) K (K0Field.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=Xk_notMem_range
 obtain⟨hX0,hXc⟩:=(isHorizX_iff S D).mp hD
 obtain⟨hXbar_nc,_,hinter⟩:=inter_poleDiv_single_horiz_eq_finrank S hXk_nc hnoX hX0 hXc
 rw[←poleDiv_X0_eq S,hinter]
 congr 1
 set v:=horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 set L:=IsLocalRing.ResidueField D.1
 have hXk_in:Xk∈D.1:=by dsimp only[Xk];rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
 set Xbar:L:=IsLocalRing.residue D.1 ⟨Xk,hXk_in⟩
 have hRF_agree:∀r:RatFunc C,
   ratFuncHomOfTrans hXbar_nc r=IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩:=by
  intro r
  obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  have hpoly:∀p:C[X],
    ratFuncHomOfTrans hXbar_nc (algebraMap C[X] (RatFunc C) p) =
     IsLocalRing.residue D.1 ⟨baseHomX C K (algebraMap C[X] (RatFunc C) p),hD _⟩:=fun p=>by
   rw[ratFuncHomOfTrans_algebraMap_poly hXbar_nc]
   induction p using Polynomial.induction_on' with
   | add f g hf hg=>
    rw[map_add,hf,hg, ←map_add]
    congr 1;apply Subtype.ext
    change baseHomX C K (algebraMap C[X] (RatFunc C) f)+baseHomX C K (algebraMap C[X] (RatFunc C) g) =
     baseHomX C K (algebraMap C[X] (RatFunc C) (f+g))
    rw[map_add,map_add]
   | monomial n c=>
    rw[Polynomial.aeval_monomial]
    have h1:baseHomX C K (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)) =
      algebraMap C K c*Xk^n:=by
     rw[baseHomX_poly,Polynomial.aeval_monomial]
    have hsub_eq:(⟨baseHomX C K (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)),hD _⟩:D.1) =
      algebraMap C D.1 c*⟨Xk,hXk_in⟩^n:=Subtype.ext h1
    rw[hsub_eq,map_mul,map_pow];rfl
  have hb_ne0:(algebraMap C[X] (RatFunc C) b:RatFunc C)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (nonZeroDivisors.ne_zero hb)
  have hfb_ne0:IsLocalRing.residue D.1 ⟨baseHomX C K (algebraMap C[X] (RatFunc C) b),hD _⟩≠0:=by
   rw[←hpoly b]
   exact(map_ne_zero_iff (ratFuncHomOfTrans hXbar_nc) (ratFuncHomOfTrans hXbar_nc).injective).mpr hb_ne0
  rw[map_div₀,hpoly a,hpoly b,div_eq_iff hfb_ne0, ←map_mul]
  congr 1;apply Subtype.ext
  have hbK:baseHomX C K (algebraMap C[X] (RatFunc C) b)≠0:=
   (map_ne_zero_iff (baseHomX C K) (baseHomX C K).injective).mpr hb_ne0
  change baseHomX C K (algebraMap C[X] (RatFunc C) a) =
   baseHomX C K (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b) *
    baseHomX C K (algebraMap C[X] (RatFunc C) b)
  rw[map_div₀,div_mul_cancel₀ _ hbK]
 have hsub_iff:∀x:K,x∈D.1↔
   CurveRR7000.Place.val (RatFunc C) (FiberX C K) v (toFX C K x)≤1:=fun x=>by
  change x∈dvrValuationSubring D.1↔_
  rw[hsub];rfl
 cases hv:v with
 | inl v₀=>
  rw[hv] at hsub_iff
  let eR:=dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff
  let eLin:(CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal) ≃ₗ[RatFunc C] LxOf hXbar_nc:=
   { toFun:=fun q=>(eR q:LxOf hXbar_nc)
     invFun:=fun y=>eR.symm y
     left_inv:=eR.symm_apply_apply
     right_inv:=eR.apply_symm_apply
     map_add':=fun x y=>eR.map_add x y
     map_smul':=fun r q=>by
      obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
      rw[RingHom.id_apply,Algebra.smul_def]
      have h1:algebraMap (RatFunc C) (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal) r =
        Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) r):=rfl
      rw[h1,eR.map_mul]
      have hmk:eR (Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) _ r)) =
        IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩:=
       dedekindQuotientEquivDvrResidue_mk_eq v₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_fin_base r)
      change eR (Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) _ r)) *
        (eR (Ideal.Quotient.mk v₀.asIdeal a):L) =
       ratFuncHomOfTrans hXbar_nc r*(eR (Ideal.Quotient.mk v₀.asIdeal a):L)
      rw[hmk,hRF_agree r] }
  exact eLin.finrank_eq.symm
 | inr w₀=>
  rw[hv] at hsub_iff
  let eR:=dedekindQuotientEquivDvrResidue w₀ (toFX C K) D.1 hsub_iff
  let eLin:(CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal) ≃ₗ[RatFunc C] LxOf hXbar_nc:=
   { toFun:=fun q=>(eR q:LxOf hXbar_nc)
     invFun:=fun y=>eR.symm y
     left_inv:=eR.symm_apply_apply
     right_inv:=eR.apply_symm_apply
     map_add':=fun x y=>eR.map_add x y
     map_smul':=fun r q=>by
      obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
      rw[RingHom.id_apply,Algebra.smul_def]
      have h1:algebraMap (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal) r =
        Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) r):=rfl
      rw[h1,eR.map_mul]
      have hmk:eR (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)) =
        IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩:=
       dedekindQuotientEquivDvrResidue_mk_eq w₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_inf_base r)
      change eR (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)) *
        (eR (Ideal.Quotient.mk w₀.asIdeal a):L) =
       ratFuncHomOfTrans hXbar_nc r*(eR (Ideal.Quotient.mk w₀.asIdeal a):L)
      rw[hmk,hRF_agree r] }
  exact eLin.finrank_eq.symm
theorem inter_div_poleDivX_eq_curve_deg(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (E:S.Div)(E_curve:CurveRR7000.Divisor (RatFunc C) (FiberX C K))
  (hmatch:∀(D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D),
   E D=E_curve (horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩)):
  inter S E (poleDivX S)=CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K) E_curve:=by
 classical
 set Xk:=algebraMap (K0Field C) K (K0Field.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=Xk_notMem_range
 let e:=horizPrimeDivEquivPlace S hnoX
 have hvert_zero:∀D:S.toProjModel.PrimeDiv, ¬ IsHorizX S D →
   inter S (poleDivX S) (Finsupp.single D 1)=0:=by
  intro D hnot
  rw[isHorizX_iff] at hnot
  rw[←poleDiv_X0_eq S]
  refine inter_poleDiv_single_vertical_eq_zero S hXk_nc hnoX ?_
  by_cases hX0:S.ordVal D Xk=0
  · have hEx:∃c:C,S.ordVal D (Xk-algebraMap C K c)≠0:=by
     by_contra hall;push Not at hall;exact hnot ⟨hX0,hall⟩
    obtain⟨c,hc⟩:=hEx
    right;refine⟨c, ?_⟩
    have hXk0:Xk≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
    have hsub0:Xk-algebraMap C K c≠0:=fun h0=>hXk_nc ⟨c,(sub_eq_zero.mp h0).symm⟩
    have hnn:0≤S.ordVal D (Xk-algebraMap C K c):=
     (dvrOrd_nonneg_iff D.1 hsub0).mpr (D.1.sub_mem ((dvrOrd_nonneg_iff D.1 hXk0).mp hX0.ge) (D.1.algebraMap_mem c))
    omega
  · by_cases hlt:S.ordVal D Xk<0
    · exact Or.inl hlt
    · right;refine⟨0, ?_⟩;simp only[map_zero,sub_zero];omega
 have hLHS:inter S E (poleDivX S) =
   ∑D∈E.support,E D*inter S (poleDivX S) (Finsupp.single D 1):=by
  conv_lhs=>rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D _=> ?_
  rw[show Finsupp.single D (E D)=(E D)•Finsupp.single D 1 by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm]
 rw[hLHS]
 let S_horiz:Finset S.toProjModel.PrimeDiv:=E.support.filter (fun D=>IsHorizX S D)
 have hfilt: ∑D∈E.support,E D*inter S (poleDivX S) (Finsupp.single D 1) =
   ∑D∈S_horiz,E D*inter S (poleDivX S) (Finsupp.single D 1):=by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun D hD hnot=> ?_
  have hnH:¬ IsHorizX S D:=fun hH=>hnot (Finset.mem_filter.mpr ⟨hD,hH⟩)
  rw[hvert_zero D hnH,mul_zero]
 rw[hfilt]
 obtain⟨w_dummy⟩:=CurveRR7000.exists_inftyPlace (RatFunc C) (FiberX C K)
 have hbij: ∑D∈S_horiz,E D*inter S (poleDivX S) (Finsupp.single D 1) =
   ∑v∈E_curve.support,E_curve v*(CurveRR7000.Place.deg (RatFunc C) (FiberX C K) v:ℤ):=by
  refine Finset.sum_nbij'
   (fun D=>if hD:IsHorizX S D then e ⟨D,hD⟩ else Sum.inr w_dummy)
   (fun v=>(e.symm v).1) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    have hH:IsHorizX S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,Finsupp.mem_support_iff, ←hmatch D hH]
    exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hD).1
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,(e.symm v).2⟩
    rw[hmatch (e.symm v).1 (e.symm v).2,Equiv.apply_symm_apply]
    exact Finsupp.mem_support_iff.mp hv
  · intro D hD
    have hH:IsHorizX S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,Equiv.symm_apply_apply]
  · intro v _
    rw[dite_eq_left (e.symm v).2,Equiv.apply_symm_apply]
  · intro D hD
    have hH:IsHorizX S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,hmatch D hH,inter_poleDivX_single_horiz_eq_place_deg S hnoX D hH]
 rw[hbij];rfl
theorem inter_poleDivX_poleDivZ(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C))):
  inter S (poleDivX S) (poleDivZ S)=(Module.finrank (K0Field C) K:ℤ):=by
 rw[inter_comm,inter_div_poleDivX_eq_curve_deg S hnoX (poleDivZ S)
   (CurveRR7000.poleDivX (RatFunc C) (FiberX C K))]
 · rw[CurveRR7000.deg_poleDivX (RatFunc C) (FiberX C K),FiberX.finrank_eq C K]
 · intro D hD
   have hord:=horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ (algebraMap (K0Field C) K (K0Field.z0 C))
   rw[poleDivZ_apply,hord]
   have hzk_eq:toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)) =
     algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X:RatFunc (RatFunc C)):=
    (FiberX.algebraMap_curve_X C K).symm
   have hzk0:toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))≠0:=by
    rw[hzk_eq]
    exact(map_ne_zero_iff (algebraMap (RatFunc (RatFunc C)) (FiberX C K))
     (algebraMap (RatFunc (RatFunc C)) (FiberX C K)).injective).mpr RatFunc.X_ne_zero
   cases hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩ with
   | inl v₀=>
    rw[CurveRR7000.poleDivX_inl (RatFunc C) (FiberX C K) v₀]
    have hle1:v₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))≤1:=by
     rw[hzk_eq]
     change v₀.valuation (FiberX C K)
      (algebraMap (Polynomial (RatFunc C)) (FiberX C K) Polynomial.X)≤1
     rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
      (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
     exact v₀.valuation_le_one _
    have hge0:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) (Sum.inl v₀)
      (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))):=by
     have h1:=(CurveRR7000.Place.val_le_exp_iff (RatFunc C) (FiberX C K) (Sum.inl v₀) hzk0 0).mp
      (by simpa[CurveRR7000.Place.val] using hle1)
     omega
    exact max_eq_left (by omega)
   | inr w₀=>
    rw[CurveRR7000.poleDivX_inr (RatFunc C) (FiberX C K) w₀]
    have:=CurveRR7000.inftyPlace_liesOver (RatFunc C) (FiberX C K) w₀
    have hval_inv:w₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))⁻¹ =
      WithZero.exp (-(w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ)):=by
     have hxinv:(toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))⁻¹ =
       algebraMap (CurveRR7000.InftyRing (RatFunc C)) (FiberX C K) (CurveRR7000.tInv (RatFunc C)):=by
      rw[hzk_eq,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
       (RatFunc (RatFunc C)) (FiberX C K)]
      change (algebraMap (RatFunc (RatFunc C)) (FiberX C K) RatFunc.X)⁻¹ =
       algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X:RatFunc (RatFunc C))⁻¹
      rw[map_inv₀]
     rw[hxinv,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
       (RatFunc (RatFunc C)) (FiberX C K),
      ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
       (A:=CurveRR7000.InftyRing (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=FiberX C K)
       (CurveRR7000.inftyMaxIdeal (RatFunc C)) w₀,
      CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
     change CurveRR7000.inftyVal (RatFunc C) (RatFunc.X:RatFunc (RatFunc C))⁻¹ ^
      w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C))=_
     rw[CurveRR7000.inftyVal_X_inv, ←WithZero.exp_nsmul];simp
    have hval_z:w₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))) =
      WithZero.exp (w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ):=by
     have h1:(w₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))))⁻¹ =
       WithZero.exp (-(w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ)):=by
      rw[←map_inv₀,hval_inv]
     have h2:=congr_arg Inv.inv h1
     rw[inv_inv, ←WithZero.exp_neg,neg_neg] at h2;exact h2
    have hord_z:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) (Sum.inr w₀)
      (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))) =
      -(w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ):=by
     unfold CurveRR7000.Place.ord;rw[ite_eq_right hzk0]
     change -WithZero.log (w₀.valuation (FiberX C K) _)=_
     rw[hval_z,WithZero.log_exp]
    rw[hord_z,neg_neg];exact max_eq_right (Nat.cast_nonneg _)
end HorizontalPlaces
section HorizontalDifferent
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma exists_ordVal_der_lower_bound(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  (D_op:Derivation C K K):
  ∃M:ℤ, ∀y:D.1,D_op y.1≠0→M≤S.ordVal D (D_op y.1):=by
 obtain⟨j,p,hp,_,_,hD_eq⟩:=D.2
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 have:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
 obtain⟨c,hc0,hc_pres,_⟩:=exists_chart_der_denom (S.affineChart j) D_op D_op
 have hcK:c.1≠0:=fun h0=>hc0 (Subtype.ext h0)
 refine⟨-S.ordVal D c.1,fun y hDy0=> ?_⟩
 have hy_loc:y.1∈locSubalgebra (S.affineChart j) p:=(SetLike.ext_iff.mp hD_eq y.1).mp y.2
 have hmem_loc:c.1*D_op y.1∈locSubalgebra (S.affineChart j) p:=
  mul_der_mem_locSubalgebra (p:=p) hc_pres hy_loc
 have hmem_D:c.1*D_op y.1∈D.1:=(SetLike.ext_iff.mp hD_eq _).mpr hmem_loc
 have hnn:0≤S.ordVal D (c.1*D_op y.1):=
  (dvrOrd_nonneg_iff D.1 (mul_ne_zero hcK hDy0)).mpr hmem_D
 rw[ordVal_mul S D hcK hDy0] at hnn
 omega
lemma isSeparable_of_finrank_lt_char{E L:Type*} [Field E][Field L][Algebra E L]
  [FiniteDimensional E L]
  (htame:ringChar E=0∨Module.finrank E L<ringChar E):
  Algebra.IsSeparable E L:=by
 refine⟨fun x=> ?_⟩
 have hint:IsIntegral E x:=Algebra.IsIntegral.isIntegral x
 let P:=minpoly E x
 have hP_irred:Irreducible P:=minpoly.irreducible hint
 have hP_mon:P.Monic:=minpoly.monic hint
 have hP_pos:0<P.natDegree:=minpoly.natDegree_pos hint
 have hP_deriv_ne0:P.derivative≠0:=by
  intro h0
  rcases htame with hchar0 | hlt
  · have:CharP E 0:=hchar0 ▸ ringChar.charP E
    have:CharZero E:=CharP.charP_to_charZero E
    have hdeg0:=Polynomial.derivative_eq_zero.mp h0
    omega
  · have hdeg_le:P.natDegree≤Module.finrank E L:=by
     have h1:Module.finrank E (IntermediateField.adjoin E ({x}:Set L))=P.natDegree:=by
      rw[IntermediateField.adjoin.finrank hint]
     rw[←h1]
     exact Submodule.finrank_le (IntermediateField.adjoin E ({x}:Set L)).toSubmodule
    have hlead_der:P.derivative.coeff (P.natDegree-1)=0:=by rw[h0,Polynomial.coeff_zero]
    rw[Polynomial.coeff_derivative] at hlead_der
    have hsub1:P.natDegree-1+1=P.natDegree:=Nat.sub_add_cancel hP_pos
    rw[hsub1] at hlead_der
    have hlead1:P.coeff P.natDegree=1:=hP_mon.leadingCoeff
    rw[hlead1,one_mul, ←Nat.cast_add_one,hsub1] at hlead_der
    have hdvd:ringChar E∣P.natDegree:=(CharP.cast_eq_zero_iff E (ringChar E) P.natDegree).mp hlead_der
    have hle_d:=Nat.le_of_dvd hP_pos hdvd
    omega
 have hnot_dvd:¬ (P∣P.derivative):=fun hdvd=>by
  have hle:=Polynomial.natDegree_le_of_dvd hdvd hP_deriv_ne0
  have hlt:=Polynomial.natDegree_derivative_lt (by omega:P.natDegree≠0)
  omega
 exact hP_irred.coprime_iff_not_dvd.mpr hnot_dvd
lemma polyCoeffDer_ne_zero_of_irreducible_of_derivative_eq_zero
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)(hp_deriv:p.derivative=0):
  polyCoeffDer (derRatFuncX C) p≠0:=by
 intro hpc0
 have hp_pos:0<p.natDegree:=by
  by_contra h0;push Not at h0
  have hdeg0:p.natDegree=0:=Nat.eq_zero_of_le_zero h0
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0:p.coeff 0≠0:=fun hc=>hp_irred.ne_zero (by rw[hC,hc,map_zero])
  exact hp_irred.not_isUnit (by rw[hC];exact isUnit_iff_ne_zero.mpr hc0 |>.map Polynomial.C)
 have hchar_pos:ringChar C≠0:=by
  intro h0
  have:CharP C 0:=h0 ▸ ringChar.charP C
  have:CharZero C:=CharP.charP_to_charZero C
  have:CharZero (RatFunc C):=charZero_of_injective_algebraMap (algebraMap C (RatFunc C)).injective
  have hdeg0:=Polynomial.derivative_eq_zero.mp hp_deriv
  omega
 let q:=ringChar C
 have hq_pr:q.Prime:=(CharP.char_is_prime_or_zero C q).resolve_right hchar_pos
 have:Fact q.Prime:=⟨hq_pr⟩
 have:CharP C q:=ringChar.charP C
 have:CharP (RatFunc C) q:=
  (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) q).mp (ringChar.charP C)
 have hcoeff_root:∀k:ℕ, ∃s:RatFunc C,s^q=p.coeff k:=fun k=>by
  have hdk:derRatFuncX C (p.coeff k)=0:=by
   rw[←coeff_polyCoeffDer,hpc0,Polynomial.coeff_zero]
  exact(derRatFuncX_eq_zero_dichotomy hdk).2 q
 choose sr hsr using hcoeff_root
 have hdiv_k:∀k:ℕ, ¬ (q∣k)→p.coeff k=0:=fun k hk=>by
  cases k with
  | zero=>exact absurd (dvd_zero q) hk
  | succ m=>
   have h0:p.derivative.coeff m=0:=by rw[hp_deriv,Polynomial.coeff_zero]
   rw[Polynomial.coeff_derivative] at h0
   have hne:((m+1:ℕ):RatFunc C)≠0:=fun h=>
    hk ((CharP.cast_eq_zero_iff (RatFunc C) q (m+1)).mp h)
   exact(mul_eq_zero.mp (by simpa[Nat.cast_add,Nat.cast_one] using h0)).resolve_right hne
 let G:Polynomial (RatFunc C):=
  ∑j∈Finset.range (p.natDegree+1),Polynomial.monomial j (sr (q*j))
 have hGq:G^q=p:=by
  have hpow:G^q= ∑j∈Finset.range (p.natDegree+1),(Polynomial.monomial j (sr (q*j)))^q:=by
   change frobenius (Polynomial (RatFunc C)) q G=_
   dsimp only[G];rw[map_sum];rfl
  rw[hpow]
  ext k
  rw[show(∑j∈Finset.range (p.natDegree+1),(Polynomial.monomial j (sr (q*j)))^q).coeff k =
    ∑j∈Finset.range (p.natDegree+1),((Polynomial.monomial j (sr (q*j)))^q).coeff k from
   map_sum (Polynomial.lcoeff (RatFunc C) k) _ _]
  by_cases hqk:q∣k
  · obtain⟨j,rfl⟩:=hqk
    by_cases hj:j<p.natDegree+1
    · rw[Finset.sum_eq_single j]
      · rw[Polynomial.monomial_pow,hsr,mul_comm j q,Polynomial.coeff_monomial_same]
      · intro i _ hij
        rw[Polynomial.monomial_pow,Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne fun h=>hij (mul_left_cancel₀ hq_pr.ne_zero (by rw[mul_comm q i];exact h.symm))
      · intro h;exact absurd (Finset.mem_range.mpr hj) h
    · rw[Finset.sum_eq_zero]
      · have hgt:p.natDegree<q*j:=by have:=hq_pr.one_le;nlinarith
        exact(Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
      · intro i hi
        rw[Polynomial.monomial_pow,Polynomial.coeff_monomial]
        have hi_lt:i<p.natDegree+1:=Finset.mem_range.mp hi
        exact Finsupp.single_eq_of_ne fun h=>by
         have:i=j:=mul_left_cancel₀ hq_pr.ne_zero (by rw[mul_comm q i];exact h.symm)
         omega
  · rw[hdiv_k k hqk,Finset.sum_eq_zero]
    intro i _
    rw[Polynomial.monomial_pow,Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne fun (h:k=i*q)=>hqk ⟨i,by rw[mul_comm q i];exact h⟩
 have hG_not_unit:¬ IsUnit G:=fun hu=>hp_irred.not_isUnit (hGq ▸ hu.pow q)
 have hq2:2≤q:=hq_pr.two_le
 have hfac:p=G*G^(q-1):=by rw[←pow_succ',Nat.sub_add_cancel hq_pr.one_le,hGq]
 rcases hp_irred.isUnit_or_isUnit hfac with hu | hu
 · exact hG_not_unit hu
 · exact hG_not_unit ((isUnit_pow_iff (by omega:q-1≠0)).mp hu)
theorem ordVal_jac_of_tame_dvr (S : SmoothProjSurface C K)
    {P : S.toProjModel.ClosedPt} {D : S.toProjModel.PrimeDiv} (hPD : P.onDiv D)
    {u₀ v₀ : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u₀, v₀} : Set P.1))
    (D₁ D₂ : Derivation C K K) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (hjac_eq : ∀ a b : K, D₁ a * D₂ b - D₂ a * D₁ b = ε * jac (C := C) a b)
    (E : Subfield K) (hC_E : ∀ c : C, algebraMap C K c ∈ E)
    (hE_D : ∀ a ∈ E, a ∈ D.1)
    (hD₂_E : ∀ a ∈ E, D₂ a = 0)
    (hD₁_E : ∀ a ∈ E, D₁ a ∈ E)
    (hx_E : ∃ x ∈ E, D₁ x = 1)
    (hsep_res :
      let _ : Algebra E (IsLocalRing.ResidueField D.1) :=
        ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2))).toAlgebra
      Algebra.IsSeparable E (IsLocalRing.ResidueField D.1))
    {π : D.1} (hπ : Irreducible π)
    {t₀ : D.1} {u : D.1ˣ} {e : ℕ} (he_pos : 1 ≤ e) (he_tame : ((e : ℕ) : K) ≠ 0)
    (ht₀_eq : t₀ = (u : D.1) * π ^ e)
    {k : ℤ} (hD₂_t₀_ne0 : D₂ t₀.1 ≠ 0) (hD₂_t₀_ord : S.ordVal D (D₂ t₀.1) = k) :
    S.ordVal D (jac (C := C) u₀.1 v₀.1) = k - ((e : ℤ) - 1) := by
  classical
  let ιED : E →+* D.1 := E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2)
  let : Algebra E D.1 := ιED.toAlgebra
  let : Algebra E (IsLocalRing.ResidueField D.1) := ((IsLocalRing.residue D.1).comp ιED).toAlgebra
  have : Algebra.IsSeparable E (IsLocalRing.ResidueField D.1) := hsep_res
  let : Algebra C E := ((algebraMap C K).codRestrict E.toSubring hC_E).toAlgebra
  have : IsScalarTower C E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK : π.1 ≠ 0 := fun h0 => hπ0 (Subtype.ext h0)
  have hπ_ord : S.ordVal D π.1 = 1 := ordVal_of_irreducible S D hπ
  have hmax_π : maximalIdeal D.1 = Ideal.span ({π} : Set D.1) := maximalIdeal_eq_span_irreducible hπ
  have hlift_minpoly : ∀ y : D.1, ∃ (q : Polynomial E) (w : D.1),
      Polynomial.aeval (R := E) y q = w * π ∧
      IsUnit (Polynomial.aeval (R := E) y q.derivative) := by
    intro y
    let ybar : IsLocalRing.ResidueField D.1 := IsLocalRing.residue D.1 y
    let q : Polynomial E := minpoly E ybar
    have hq_sep : q.Separable := Algebra.IsSeparable.isSeparable E ybar
    have hq_irred : Irreducible q := minpoly.irreducible (Algebra.IsIntegral.isIntegral ybar)
    have hq_ev_bar : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q) = 0 := by
      have hcomm : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q) =
          Polynomial.aeval (R := E) ybar q := by
        induction q using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]; rfl
      rw [hcomm]; exact minpoly.aeval E ybar
    have hmem_m : Polynomial.aeval (R := E) y q ∈ Ideal.span ({π} : Set D.1) := by
      rw [← hmax_π]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_ev_bar
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem_m
    have hderiv_bar : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q.derivative) ≠ 0 := by
      have hcomm : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q.derivative) =
          Polynomial.aeval (R := E) ybar q.derivative := by
        induction q.derivative using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]; rfl
      rw [hcomm]
      intro h0
      have hdvd : q ∣ q.derivative := minpoly.dvd E ybar h0
      obtain ⟨a, b, hab⟩ := hq_sep
      have hq1 : q ∣ 1 := by
        rw [← hab]; exact dvd_add (dvd_mul_left q a) (dvd_mul_of_dvd_right hdvd b)
      exact hq_irred.not_isUnit (isUnit_of_dvd_one hq1)
    have hderiv_unit : IsUnit (Polynomial.aeval (R := E) y q.derivative) := by
      by_contra hnu
      exact hderiv_bar (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    exact ⟨q, w, by rw [hw, mul_comm], hderiv_unit⟩
  have hadd_lt : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → S.ordVal D a < S.ordVal D b →
      a + b ≠ 0 ∧ S.ordVal D (a + b) = S.ordVal D a := by
    intro a b ha hb hlt
    have hab : a + b ≠ 0 := fun h0 => by
      have heq : a = -b := eq_neg_of_add_eq_zero_left h0
      rw [heq, ordVal_neg] at hlt; omega
    have hge : S.ordVal D a ≤ S.ordVal D (a + b) := by
      have := dvrOrd_add_ge_min D.1 ha hb hab
      change min (S.ordVal D a) (S.ordVal D b) ≤ S.ordVal D (a + b) at this
      rw [min_eq_left hlt.le] at this; exact this
    have hle : S.ordVal D (a + b) ≤ S.ordVal D a := by
      by_contra hgt; push Not at hgt
      have h1 := dvrOrd_add_ge_min D.1 hab (neg_ne_zero.mpr hb) (by simp [ha])
      change min (S.ordVal D (a + b)) (S.ordVal D (-b)) ≤ S.ordVal D (a + b + -b) at h1
      rw [ordVal_neg, add_neg_cancel_right] at h1
      have hmin : S.ordVal D a < min (S.ordVal D (a + b)) (S.ordVal D b) := lt_min hgt hlt
      omega
    exact ⟨hab, le_antisymm hle hge⟩
  have hex_min : ∀ (D_op : Derivation C K K),
      (∃ M : ℤ, ∀ y : D.1, D_op y.1 ≠ 0 → M ≤ S.ordVal D (D_op y.1)) →
      (∃ y : D.1, D_op y.1 ≠ 0) →
      ∃ y₀ : D.1, D_op y₀.1 ≠ 0 ∧ ∀ y : D.1, D_op y.1 ≠ 0 → S.ordVal D (D_op y₀.1) ≤ S.ordVal D (D_op y.1) := by
    intro D_op ⟨M, hM⟩ ⟨y₁, hy₁⟩
    let S_nat : Set ℕ := { n : ℕ | ∃ y : D.1, D_op y.1 ≠ 0 ∧ (S.ordVal D (D_op y.1) - M).toNat = n }
    have hne : S_nat.Nonempty := ⟨(S.ordVal D (D_op y₁.1) - M).toNat, y₁, hy₁, rfl⟩
    obtain ⟨y₀, hy₀, hmin_eq⟩ := Nat.sInf_mem hne
    refine ⟨y₀, hy₀, fun y hy => ?_⟩
    have hle_nat : sInf S_nat ≤ (S.ordVal D (D_op y.1) - M).toNat :=
      Nat.sInf_le ⟨y, hy, rfl⟩
    have h1 := hM y₀ hy₀
    have h2 := hM y hy
    omega
  have hder_aeval_E : ∀ (D_op : Derivation C K K) (D_E : Derivation C E E),
      (∀ a : E, D_op a.1 = (D_E a).1) →
      ∀ (q : Polynomial E) (y : D.1),
        D_op (Polynomial.aeval (R := E) y q).1 =
          (Polynomial.aeval (R := E) y (polyCoeffDer D_E q)).1 +
          (Polynomial.aeval (R := E) y q.derivative).1 * D_op y.1 := by
    intro D_op D_E hDE q y
    have h1 := derivation_aeval_eq (C := C) (A := E) (B := K) D_E D_op hDE q y.1
    have hcomm : ∀ (f : Polynomial E), (Polynomial.aeval (R := E) y f).1 = Polynomial.aeval (R := E) y.1 f := fun f => by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      | monomial n a => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]; rfl
    rw [hcomm q, hcomm (polyCoeffDer D_E q), hcomm q.derivative]
    exact h1
  obtain ⟨M₁, hM₁⟩ := exists_ordVal_der_lower_bound S D D₁
  obtain ⟨M₂, hM₂⟩ := exists_ordVal_der_lower_bound S D D₂
  obtain ⟨y₂, hy₂_ne0, hy₂_min⟩ := hex_min D₂ ⟨M₂, hM₂⟩ ⟨t₀, hD₂_t₀_ne0⟩
  set m : ℤ := S.ordVal D (D₂ y₂.1)
  have hD₂_π : D₂ π.1 ≠ 0 ∧ S.ordVal D (D₂ π.1) = m := by
    obtain ⟨q, w, hqw, hdu⟩ := hlift_minpoly y₂
    have hDE0 : ∀ a : E, D₂ a.1 = ((0 : Derivation C E E) a).1 := fun a => hD₂_E a.1 a.2
    have hrel := hder_aeval_E D₂ 0 hDE0 q y₂
    have hpc0 : polyCoeffDer (0 : Derivation C E E) q = 0 := by ext i; rw [coeff_polyCoeffDer]; rfl
    rw [hpc0, map_zero, Subalgebra.coe_zero, zero_add, hqw, Subalgebra.coe_mul,
      D₂.leibniz, smul_eq_mul, smul_eq_mul] at hrel
    set d_unit : D.1 := Polynomial.aeval (R := E) y₂ q.derivative
    have hd0 : d_unit.1 ≠ 0 := fun h0 => hdu.ne_zero (Subtype.ext h0)
    have hd_ord : S.ordVal D d_unit.1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 hd0).mpr ⟨d_unit.2, hdu⟩
    have hRHS_ne0 : d_unit.1 * D₂ y₂.1 ≠ 0 := mul_ne_zero hd0 hy₂_ne0
    have hRHS_ord : S.ordVal D (d_unit.1 * D₂ y₂.1) = m := by
      rw [ordVal_mul S D hd0 hy₂_ne0, hd_ord, zero_add]
    have hterm2_big : D₂ w.1 = 0 ∨ m + 1 ≤ S.ordVal D (π.1 * D₂ w.1) := by
      by_cases hw0 : D₂ w.1 = 0
      · exact Or.inl hw0
      · right; rw [ordVal_mul S D hπK hw0, hπ_ord]; have := hy₂_min w hw0; omega
    have hwDπ_ne0 : w.1 * D₂ π.1 ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hrel
      rcases hterm2_big with hw0 | hbig
      · rw [hw0, mul_zero] at hrel; exact hRHS_ne0 hrel.symm
      · rw [hrel, hRHS_ord] at hbig; omega
    have hDπ_ne0 : D₂ π.1 ≠ 0 := right_ne_zero_of_mul hwDπ_ne0
    have hw_ne0 : w.1 ≠ 0 := left_ne_zero_of_mul hwDπ_ne0
    have hwDπ_le : S.ordVal D (w.1 * D₂ π.1) ≤ m := by
      by_contra hgt; push Not at hgt
      rcases hterm2_big with hw0 | hbig
      · rw [hw0, mul_zero, add_zero] at hrel; rw [hrel, hRHS_ord] at hgt; omega
      · have hπw0 : π.1 * D₂ w.1 ≠ 0 := mul_ne_zero hπK (fun h0 => by
          rw [h0, mul_zero, add_zero] at hrel; rw [hrel, hRHS_ord] at hgt; omega)
        have hge := dvrOrd_add_ge_min D.1 hwDπ_ne0 hπw0 (hrel.symm ▸ hRHS_ne0)
        change min (S.ordVal D (w.1 * D₂ π.1)) (S.ordVal D (π.1 * D₂ w.1)) ≤
          S.ordVal D (w.1 * D₂ π.1 + π.1 * D₂ w.1) at hge
        rw [hrel, hRHS_ord] at hge
        have hmin_gt : m < min (S.ordVal D (w.1 * D₂ π.1)) (S.ordVal D (π.1 * D₂ w.1)) :=
          lt_min hgt (by omega)
        omega
    have hw_nn : 0 ≤ S.ordVal D w.1 := (dvrOrd_nonneg_iff D.1 hw_ne0).mpr w.2
    rw [ordVal_mul S D hw_ne0 hDπ_ne0] at hwDπ_le
    exact ⟨hDπ_ne0, le_antisymm (by omega) (hy₂_min π hDπ_ne0)⟩
  have hm_eq : m = k - ((e : ℤ) - 1) := by
    have hDt₀ : D₂ t₀.1 = (u : D.1).1 * ((e : K) * (π.1 ^ (e - 1) * D₂ π.1)) +
        π.1 ^ e * D₂ (u : D.1).1 := by
      have ht_val : t₀.1 = (u : D.1).1 * π.1 ^ e := by rw [ht₀_eq]; rfl
      rw [ht_val, D₂.leibniz, D₂.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    have huK : (u : D.1).1 ≠ 0 := fun h0 => u.isUnit.ne_zero (Subtype.ext h0)
    have hu_ord : S.ordVal D (u : D.1).1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 huK).mpr ⟨(u : D.1).2, u.isUnit⟩
    have he_ord : S.ordVal D ((e : ℕ) : K) = 0 := by
      have heC : ((e : ℕ) : C) ≠ 0 := fun h0 => he_tame (by
        have : algebraMap C K ((e : ℕ) : C) = ((e : ℕ) : K) := map_natCast _ _
        rw [← this, h0, map_zero])
      have h1 : ((e : ℕ) : K) = algebraMap C K ((e : ℕ) : C) := (map_natCast _ _).symm
      rw [h1]
      exact (dvrOrd_eq_zero_iff_unit D.1 (h1 ▸ he_tame)).mpr ⟨D.1.algebraMap_mem _,
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K ((e : ℕ) : C)⁻¹, D.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K ((e : ℕ) : C) * algebraMap C K ((e : ℕ) : C)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ heC, map_one])⟩⟩
    set T1 : K := (u : D.1).1 * ((e : K) * (π.1 ^ (e - 1) * D₂ π.1))
    have hT1_ne0 : T1 ≠ 0 := mul_ne_zero huK (mul_ne_zero he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1))
    have hT1_ord : S.ordVal D T1 = (e : ℤ) - 1 + m := by
      dsimp only [T1]
      rw [ordVal_mul S D huK (mul_ne_zero he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1)),
        ordVal_mul S D he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1),
        ordVal_mul S D (pow_ne_zero _ hπK) hD₂_π.1, ordVal_pow S D hπK (e - 1),
        hu_ord, he_ord, hπ_ord, hD₂_π.2, mul_one, zero_add, zero_add]
      have : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := Nat.cast_sub he_pos
      omega
    have hord_eq : S.ordVal D (D₂ t₀.1) = S.ordVal D T1 := by
      rw [hDt₀]
      by_cases hDu : D₂ (u : D.1).1 = 0
      · rw [hDu, mul_zero, add_zero]
      · have hT2_ne0 : π.1 ^ e * D₂ (u : D.1).1 ≠ 0 := mul_ne_zero (pow_ne_zero e hπK) hDu
        have hT2_ord : (e : ℤ) + m ≤ S.ordVal D (π.1 ^ e * D₂ (u : D.1).1) := by
          rw [ordVal_mul S D (pow_ne_zero e hπK) hDu, ordVal_pow S D hπK e, hπ_ord, mul_one]
          have := hy₂_min (u : D.1) hDu; omega
        exact (hadd_lt hT1_ne0 hT2_ne0 (by omega)).2
    rw [hD₂_t₀_ord, hT1_ord] at hord_eq; omega
  let c₀ : K := D₁ π.1 / D₂ π.1
  let D₀ : Derivation C K K := D₁ - c₀ • D₂
  have hD₀_apply : ∀ z : K, D₀ z = D₁ z - c₀ * D₂ z := fun z => rfl
  have hD₀_π : D₀ π.1 = 0 := by
    rw [hD₀_apply]; dsimp only [c₀]; rw [div_mul_cancel₀ _ hD₂_π.1, sub_self]
  have hD₀_E : ∀ a ∈ E, D₀ a = D₁ a := fun a ha => by
    rw [hD₀_apply, hD₂_E a ha, mul_zero, sub_zero]
  let D₁_E : Derivation C E E :=
    { toFun := fun a => ⟨D₁ a.1, hD₁_E a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (D₁.map_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (by
        change D₁ (algebraMap C K c * a.1) = algebraMap C K c * D₁ a.1
        rw [← Algebra.smul_def, D₁.map_smul, Algebra.smul_def])
      map_one_eq_zero' := Subtype.ext D₁.map_one_eq_zero
      leibniz' := fun a b => Subtype.ext (by
        change D₁ (a.1 * b.1) = a.1 * D₁ b.1 + b.1 * D₁ a.1
        simp [D₁.leibniz a.1 b.1, smul_eq_mul]) }
  have hD₀_bdd : ∃ M₀ : ℤ, ∀ y : D.1, D₀ y.1 ≠ 0 → M₀ ≤ S.ordVal D (D₀ y.1) := by
    refine ⟨min M₁ (S.ordVal D c₀ + M₂), fun y hy0 => ?_⟩
    rw [hD₀_apply] at hy0 ⊢
    by_cases h1 : D₁ y.1 = 0
    · rw [h1, zero_sub] at hy0 ⊢
      have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hy0)
      have h2 : D₂ y.1 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hy0)
      rw [ordVal_neg, ordVal_mul S D hc0 h2]
      have := hM₂ y h2; omega
    · by_cases h2 : c₀ * D₂ y.1 = 0
      · rw [h2, sub_zero]; exact le_trans (min_le_left _ _) (hM₁ y h1)
      · have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul h2
        have h2' : D₂ y.1 ≠ 0 := right_ne_zero_of_mul h2
        have hge := dvrOrd_add_ge_min D.1 h1 (neg_ne_zero.mpr h2) (by rwa [← sub_eq_add_neg])
        change min (S.ordVal D (D₁ y.1)) (S.ordVal D (-(c₀ * D₂ y.1))) ≤ S.ordVal D (D₁ y.1 + -(c₀ * D₂ y.1)) at hge
        rw [← sub_eq_add_neg, ordVal_neg, ordVal_mul S D hc0 h2'] at hge
        have hm1 := hM₁ y h1
        have hm2 := hM₂ y h2'
        omega
  have hD₀_mem : ∀ y : D.1, D₀ y.1 ∈ D.1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨y_bad, hy_bad⟩ := hnot
    have hy_bad_ne0 : D₀ y_bad.1 ≠ 0 := fun h0 => hy_bad (h0 ▸ D.1.zero_mem)
    obtain ⟨y₀, hy₀_ne0, hy₀_min⟩ := hex_min D₀ hD₀_bdd ⟨y_bad, hy_bad_ne0⟩
    have hm₀_neg : S.ordVal D (D₀ y₀.1) < 0 := by
      have hbad_neg : S.ordVal D (D₀ y_bad.1) < 0 := by
        by_contra hnn; push Not at hnn
        exact hy_bad ((dvrOrd_nonneg_iff D.1 hy_bad_ne0).mp hnn)
      have := hy₀_min y_bad hy_bad_ne0; omega
    obtain ⟨q, w, hqw, hdu⟩ := hlift_minpoly y₀
    have hrel := hder_aeval_E D₀ D₁_E (fun a => hD₀_E a.1 a.2) q y₀
    rw [hqw, Subalgebra.coe_mul, D₀.leibniz, smul_eq_mul, smul_eq_mul, hD₀_π, mul_zero, zero_add] at hrel
    set d_unit : D.1 := Polynomial.aeval (R := E) y₀ q.derivative
    set coeff_term : D.1 := Polynomial.aeval (R := E) y₀ (polyCoeffDer D₁_E q)
    have hd0 : d_unit.1 ≠ 0 := fun h0 => hdu.ne_zero (Subtype.ext h0)
    have hd_ord : S.ordVal D d_unit.1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 hd0).mpr ⟨d_unit.2, hdu⟩
    have hT2_ne0 : d_unit.1 * D₀ y₀.1 ≠ 0 := mul_ne_zero hd0 hy₀_ne0
    have hT2_ord : S.ordVal D (d_unit.1 * D₀ y₀.1) = S.ordVal D (D₀ y₀.1) := by
      rw [ordVal_mul S D hd0 hy₀_ne0, hd_ord, zero_add]
    have hLHS_ne0_ord : coeff_term.1 + d_unit.1 * D₀ y₀.1 ≠ 0 ∧
        S.ordVal D (coeff_term.1 + d_unit.1 * D₀ y₀.1) = S.ordVal D (D₀ y₀.1) := by
      by_cases hc0 : coeff_term.1 = 0
      · rw [hc0, zero_add]; exact ⟨hT2_ne0, hT2_ord⟩
      · have hc_nn : 0 ≤ S.ordVal D coeff_term.1 := (dvrOrd_nonneg_iff D.1 hc0).mpr coeff_term.2
        have := hadd_lt hT2_ne0 hc0 (by omega)
        rw [add_comm] at this; exact ⟨this.1, this.2.trans hT2_ord⟩
    by_cases hDw : D₀ w.1 = 0
    · rw [hDw, mul_zero] at hrel; exact hLHS_ne0_ord.1 hrel.symm
    · have hRHS_ord : S.ordVal D (π.1 * D₀ w.1) = 1 + S.ordVal D (D₀ w.1) := by
        rw [ordVal_mul S D hπK hDw, hπ_ord]
      rw [hrel] at hRHS_ord
      have := hy₀_min w hDw
      omega
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ord : S.ordVal D ε = 0 := by
    rcases hε with rfl | rfl
    · exact ordVal_one S D
    · rw [ordVal_neg, ordVal_one]
  have hjac_D₀ : ∀ a b : K, ε * jac (C := C) a b = D₀ a * D₂ b - D₂ a * D₀ b := fun a b => by
    rw [← hjac_eq a b, hD₀_apply a, hD₀_apply b]; ring
  have hjac_ne0 : jac (C := C) u₀.1 v₀.1 ≠ 0 := (jac_params_ne_zero_and_div_mem S P hmax).1
  have hπ_z : S.ordVal D (π.1 ^ (-m)) = -m := by
    rw [ordVal_zpow S D hπK (-m), hπ_ord, mul_one]
  have hlower : m ≤ S.ordVal D (jac (C := C) u₀.1 v₀.1) := by
    have hu₀_D : u₀.1 ∈ D.1 := hPD u₀.2
    have hv₀_D : v₀.1 ∈ D.1 := hPD v₀.2
    have hscale : ∀ y : D.1, π.1 ^ (-m) * D₂ y.1 ∈ D.1 := fun y => by
      by_cases h0 : D₂ y.1 = 0
      · rw [h0, mul_zero]; exact D.1.zero_mem
      · refine (dvrOrd_nonneg_iff D.1 (mul_ne_zero (zpow_ne_zero (-m) hπK) h0)).mp ?_
        change 0 ≤ S.ordVal D (π.1 ^ (-m) * D₂ y.1)
        rw [ordVal_mul S D (zpow_ne_zero (-m) hπK) h0, hπ_z]
        have := hy₂_min y h0; omega
    have hprod_in : π.1 ^ (-m) * (ε * jac (C := C) u₀.1 v₀.1) ∈ D.1 := by
      rw [hjac_D₀]
      have heq : π.1 ^ (-m) * (D₀ u₀.1 * D₂ v₀.1 - D₂ u₀.1 * D₀ v₀.1) =
          D₀ u₀.1 * (π.1 ^ (-m) * D₂ v₀.1) - (π.1 ^ (-m) * D₂ u₀.1) * D₀ v₀.1 := by ring
      rw [heq]
      exact D.1.sub_mem
        (D.1.mul_mem (hD₀_mem ⟨u₀.1, hu₀_D⟩) (hscale ⟨v₀.1, hv₀_D⟩))
        (D.1.mul_mem (hscale ⟨u₀.1, hu₀_D⟩) (hD₀_mem ⟨v₀.1, hv₀_D⟩))
    have hnn := (dvrOrd_nonneg_iff D.1 (mul_ne_zero (zpow_ne_zero (-m) hπK) (mul_ne_zero hε0 hjac_ne0))).mpr hprod_in
    change 0 ≤ S.ordVal D (π.1 ^ (-m) * (ε * jac (C := C) u₀.1 v₀.1)) at hnn
    rw [ordVal_mul S D (zpow_ne_zero (-m) hπK) (mul_ne_zero hε0 hjac_ne0),
      ordVal_mul S D hε0 hjac_ne0, hπ_z, hε_ord, zero_add] at hnn
    omega
  have hupper : S.ordVal D (jac (C := C) u₀.1 v₀.1) ≤ m := by
    obtain ⟨x, hxE, hD₁x⟩ := hx_E
    have hD₂x : D₂ x = 0 := hD₂_E x hxE
    have hjac_xπ : ε * jac (C := C) x π.1 = D₂ π.1 := by
      rw [← hjac_eq x π.1, hD₁x, hD₂x, one_mul, zero_mul, sub_zero]
    have hne_xπ : jac (C := C) x π.1 ≠ 0 := fun h0 => hD₂_π.1 (by rw [← hjac_xπ, h0, mul_zero])
    have hle := ordVal_jac_params_le S hPD hmax (x := ⟨x, hE_D x hxE⟩) (y := π) hne_xπ
    dsimp only at hle
    have hord_xπ : S.ordVal D (jac (C := C) x π.1) = m := by
      have h1 := congr_arg (S.ordVal D) hjac_xπ
      rw [ordVal_mul S D hε0 hne_xπ, hε_ord, zero_add, hD₂_π.2] at h1
      exact h1
    omega
  rw [le_antisymm hupper hlower, hm_eq]
omit [IsAlgClosed C] in
lemma derX_and_derZ_baseHomX(r:RatFunc C):
  derX C K (baseHomX C K r)=baseHomX C K (derRatFuncX C r) ∧
  derZ C K (baseHomX C K r)=0:=by
 have hpoly:∀p:C[X],
   derX C K (baseHomX C K (algebraMap C[X] (RatFunc C) p)) =
    baseHomX C K (derRatFuncX C (algebraMap C[X] (RatFunc C) p)) ∧
   derZ C K (baseHomX C K (algebraMap C[X] (RatFunc C) p))=0:=fun p=>by
  rw[baseHomX_poly p,derRatFuncX_algebraMap_poly,baseHomX_poly]
  induction p using Polynomial.induction_on' with
  | add f g hf hg=>
   refine⟨?_, ?_⟩
   · rw[map_add,map_add,map_add,map_add,hf.1,hg.1]
   · rw[map_add,map_add,hf.2,hg.2,add_zero]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   refine⟨?_, ?_⟩
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,derX_X0]
     cases n with
     | zero=>simp
     | succ k=>
      rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       map_mul,map_natCast]
      simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,derZ_X0]
     simp
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 refine⟨?_, ?_⟩
 · rw[map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,(hpoly a).1,(hpoly b).1]
   simp only[smul_eq_mul,map_mul,map_sub,map_pow,map_inv₀]
 · rw[map_div₀,Derivation.leibniz_div,(hpoly a).2,(hpoly b).2]
   simp
omit [IsAlgClosed C] in
lemma derZ_polyHomX(q:Polynomial (RatFunc C)):
  derZ C K (polyHomX C K q)=polyHomX C K q.derivative:=by
 induction q using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,Polynomial.derivative_add,map_add,hf,hg]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
   map_mul,map_pow,polyHomX_C,polyHomX_X,Derivation.leibniz,(derX_and_derZ_baseHomX r).2,
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero,Derivation.leibniz_pow,derZ_z0]
  cases n with
  | zero=>simp
  | succ k=>
   rw[Nat.add_sub_cancel,map_mul,map_pow,polyHomX_C,polyHomX_X,map_mul,map_natCast]
   simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
omit [IsAlgClosed C] in
lemma derX_polyHomX(q:Polynomial (RatFunc C)):
  derX C K (polyHomX C K q)=polyHomX C K (polyCoeffDer (derRatFuncX C) q):=by
 induction q using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hpc:polyCoeffDer (derRatFuncX C) (Polynomial.C r*Polynomial.X^n) =
    Polynomial.C (derRatFuncX C r)*Polynomial.X^n:=by
   rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
   ext i;rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=i<;>simp[h]
  rw[hpc,map_mul (polyHomX C K),map_pow (polyHomX C K),map_mul (polyHomX C K),
   map_pow (polyHomX C K),polyHomX_C,polyHomX_C,polyHomX_X,
   Derivation.leibniz,Derivation.leibniz_pow,derX_z0,(derX_and_derZ_baseHomX r).1]
  simp[smul_eq_mul];ring
lemma derZ_and_derX_ratFuncZ(r:RatFunc C):
  derZ C K (ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K)) r) =
   ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K)) (derRatFuncX C r) ∧
  derX C K (ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K)) r)=0:=by
 let φz:=ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))
 have hpoly:∀p:C[X],
   derZ C K (φz (algebraMap C[X] (RatFunc C) p)) =
    φz (derRatFuncX C (algebraMap C[X] (RatFunc C) p)) ∧
   derX C K (φz (algebraMap C[X] (RatFunc C) p))=0:=fun p=>by
  rw[ratFuncHomOfTrans_algebraMap_poly,derRatFuncX_algebraMap_poly,ratFuncHomOfTrans_algebraMap_poly]
  induction p using Polynomial.induction_on' with
  | add f g hf hg=>
   refine⟨?_, ?_⟩
   · rw[map_add,map_add,map_add,map_add,hf.1,hg.1]
   · rw[map_add,map_add,hf.2,hg.2,add_zero]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   refine⟨?_, ?_⟩
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,derZ_z0]
     cases n with
     | zero=>simp
     | succ k=>
      rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       map_mul,map_natCast]
      simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,derX_z0]
     simp
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 refine⟨?_, ?_⟩
 · change derZ C K (φz (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b)) =
    φz (derRatFuncX C (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b))
   rw[map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,(hpoly a).1,(hpoly b).1]
   simp only[smul_eq_mul,map_mul,map_sub,map_pow,map_inv₀]
 · change derX C K (φz (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b))=0
   rw[map_div₀,Derivation.leibniz_div,(hpoly a).2,(hpoly b).2]
   simp
noncomputable def differentDiv(S:SmoothProjSurface C K):S.Div:=
 canonicalDiv S+(2:ℤ)•poleDivX S+(2:ℤ)•poleDivZ S
lemma differentDiv_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  differentDiv S D=canonicalDiv S D+2*poleDivX S D+2*poleDivZ S D:=by
 simp[differentDiv,Finsupp.add_apply,Finsupp.smul_apply]
lemma differentDiv_nonneg(S:SmoothProjSurface C K):0≤differentDiv S:=
 effective_different_nonneg S
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K] in
private lemma ramification_mul_inertia_le(v:CurveRR7000.Place (RatFunc C) (FiberX C K)):
  match v with
  | Sum.inl v₀=>
    v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C)) *
     v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))≤Module.finrank (K0Field C) K
  | Sum.inr w₀=>
    w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)) *
     w₀.asIdeal.inertiaDeg (CurveRR7000.InftyRing (RatFunc C))≤Module.finrank (K0Field C) K:=by
 classical
 cases v with
 | inl v₀=>
  have hunder_ne:v₀.asIdeal.under (Polynomial (RatFunc C))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (RatFunc C)) (FiberX C K)
   exact v₀.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let p:IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)):=
   ⟨v₀.asIdeal.under (Polynomial (RatFunc C)),inferInstance,hunder_ne⟩
  have:v₀.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
  let:Fintype (p.asIdeal.primesOver (CurveRR7000.O_fin (RatFunc C) (FiberX C K))):=Fintype.ofFinite _
  rw[←FiberX.finrank_eq C K, ←CurveRR7000.finrank_O_fin (RatFunc C) (FiberX C K),
   ←Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (CurveRR7000.O_fin (RatFunc C) (FiberX C K))]
  exact Finset.single_le_sum
   (f:=fun Q:p.asIdeal.primesOver (CurveRR7000.O_fin (RatFunc C) (FiberX C K))=>
    Q.1.ramificationIdx (Polynomial (RatFunc C))*Q.1.inertiaDeg (Polynomial (RatFunc C)))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨v₀.asIdeal,v₀.isPrime,inferInstance⟩)
 | inr w₀=>
  have:=CurveRR7000.inftyPlace_liesOver (RatFunc C) (FiberX C K) w₀
  let:Fintype ((CurveRR7000.inftyMaxIdeal (RatFunc C)).asIdeal.primesOver
   (CurveRR7000.O_inf (RatFunc C) (FiberX C K))):=Fintype.ofFinite _
  rw[←FiberX.finrank_eq C K, ←CurveRR7000.finrank_O_inf (RatFunc C) (FiberX C K),
   ←Ideal.sum_ramification_inertia_eq_finrank (CurveRR7000.inftyMaxIdeal (RatFunc C)).asIdeal
    (CurveRR7000.O_inf (RatFunc C) (FiberX C K))]
  exact Finset.single_le_sum
   (f:=fun Q:(CurveRR7000.inftyMaxIdeal (RatFunc C)).asIdeal.primesOver
     (CurveRR7000.O_inf (RatFunc C) (FiberX C K))=>
    Q.1.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)) *
     Q.1.inertiaDeg (CurveRR7000.InftyRing (RatFunc C)))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨w₀.asIdeal,w₀.isPrime,inferInstance⟩)
omit [IsAlgClosed C] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
 [Algebra.IsSeparable (K0Field C) K] in
private lemma cast_nat_ne_zero_of_tame
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  {e:ℕ}(he_pos:1≤e)(he_le:e≤Module.finrank (K0Field C) K):
  ((e:ℕ):K)≠0:=by
 intro h0
 have hcharK:CharP K (ringChar C):=
  (RingHom.charP_iff_charP (algebraMap C K) (ringChar C)).mp (ringChar.charP C)
 rcases htame with hchar0 | hlt
 · have:CharP K 0:=hchar0 ▸ hcharK
   have:CharZero K:=CharP.charP_to_charZero K
   exact absurd (Nat.cast_eq_zero.mp h0) (by omega)
 · have hdvd:ringChar C∣e:=(CharP.cast_eq_zero_iff K (ringChar C) e).mp h0
   have hle_d:=Nat.le_of_dvd he_pos hdvd
   omega
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma exists_unit_mul_pow_of_ordVal(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {π:D.1}(hπ:Irreducible π){t₀:D.1}{e:ℕ}
  (ht₀0:t₀≠0)(hord:S.ordVal D t₀.1=(e:ℤ)):
  ∃u:D.1ˣ,t₀=(u:D.1)*π^e:=by
 obtain⟨m,u,hu⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht₀0 hπ
 have hπ_ord:S.ordVal D π.1=1:=ordVal_of_irreducible S D hπ
 have huK:(u:D.1).1≠0:=fun h0=>u.isUnit.ne_zero (Subtype.ext h0)
 have hπK:π.1≠0:=fun h0=>hπ.ne_zero (Subtype.ext h0)
 have hu_ord:S.ordVal D (u:D.1).1=0:=(dvrOrd_eq_zero_iff_unit D.1 huK).mpr ⟨(u:D.1).2,u.isUnit⟩
 have hm_eq:S.ordVal D t₀.1=(m:ℤ):=by
  have ht_val:t₀.1=(u:D.1).1*π.1^m:=by rw[hu];rfl
  rw[ht_val,ordVal_mul S D huK (pow_ne_zero m hπK),hu_ord,
   ordVal_pow S D hπK m,hπ_ord,mul_one,zero_add]
 have hme:m=e:=by omega
 subst hme
 exact⟨u,hu⟩
private lemma differentDiv_apply_horiz_inf(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (w₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_inf (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inr w₀):
  differentDiv S D=(CurveRR7000.Place.ramificationIdx (RatFunc C) (FiberX C K) (Sum.inr w₀):ℤ)-1:=by
 let E:Subfield K:=(baseHomX C K).fieldRange
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,baseHomX_C c⟩
 have hE_D:∀a∈E,a∈D.1:=by rintro _ ⟨r,rfl⟩;exact hD r
 have hD₂_E:∀a∈E,derZ C K a=0:=by rintro _ ⟨r,rfl⟩;exact(derX_and_derZ_baseHomX r).2
 have hD₁_E:∀a∈E,derX C K a∈E:=by
  rintro _ ⟨r,rfl⟩;exact⟨derRatFuncX C r,(derX_and_derZ_baseHomX r).1.symm⟩
 have hx_E:∃x∈E,derX C K x=1:=
  ⟨algebraMap (K0Field C) K (K0Field.X0 C),⟨RatFunc.X,baseHomX_X⟩,derX_X0⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ramification_mul_inertia_le (C:=C) (K:=K) (Sum.inr w₀)
 dsimp only at hef_le
 set e:=w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C))
 set f:=w₀.asIdeal.inertiaDeg (CurveRR7000.InftyRing (RatFunc C))
 have he_pos:1≤e:=CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inr w₀)
 have hf_pos:1≤f:=Ideal.inertiaDeg_pos w₀.asIdeal (CurveRR7000.InftyRing (RatFunc C))
 have he_le:e≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
 have hf_le:f≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsep_res:
   let _:Algebra E (IsLocalRing.ResidueField D.1):=
    ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
   Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
  let:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  have hsub_iff:∀z:K,z∈D.1↔w₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
   change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
  let eQ:=dedekindQuotientEquivDvrResidue w₀ (toFX C K) D.1 hsub_iff
  let eRF:RatFunc C ≃+* E:=RingEquiv.ofBijective
   ((baseHomX C K).codRestrict E.toSubring (fun r=>⟨r,rfl⟩))
   ⟨fun r₁ r₂ h=>(baseHomX C K).injective (congr_arg Subtype.val h),
    fun ⟨_,⟨r,hr⟩⟩=>⟨r,Subtype.ext hr⟩⟩
  have:FiniteDimensional (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal):=
   CurveRR7000.Place.finiteDimensional_residue (RatFunc C) (FiberX C K) (Sum.inr w₀)
  have hdeg_f:Module.finrank (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal)=f:=
   CurveRR7000.Place.deg_inr (RatFunc C) (FiberX C K) w₀
  have:w₀.asIdeal.IsMaximal:=w₀.isMaximal
  let:Field (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal):=Ideal.Quotient.field w₀.asIdeal
  have heQ_smul:∀(r:RatFunc C) (q:CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal),
    eQ (r•q)=(eRF r)•(eQ q):=fun r q=>by
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   rw[Algebra.smul_def,Algebra.smul_def]
   change eQ (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)*Ideal.Quotient.mk w₀.asIdeal a) =
    IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩*eQ (Ideal.Quotient.mk w₀.asIdeal a)
   rw[eQ.map_mul]
   exact congr_arg (· * eQ (Ideal.Quotient.mk w₀.asIdeal a))
    (dedekindQuotientEquivDvrResidue_mk_eq w₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_inf_base r))
  obtain⟨hfinE,hfin_eq⟩:=finrank_eq_of_semilinear_ringEquiv eRF eQ heQ_smul
  rw[hdeg_f] at hfin_eq
  have hcharE:ringChar E=ringChar C:=by
   have:CharP E (ringChar C):=
    (RingHom.charP_iff_charP ((algebraMap C K).codRestrict E.toSubring hC_E) (ringChar C)).mp (ringChar.charP C)
   exact ringChar.eq E (ringChar C)
  exact isSeparable_of_finrank_lt_char (by rw[hcharE,hfin_eq];rcases htame with h0 | hlt;exact Or.inl h0;exact Or.inr (lt_of_le_of_lt hf_le hlt))
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk0:zk≠0:=fun h0=>zk_notMem_range (C:=C) (K:=K) ⟨0,by rw[map_zero];exact h0.symm⟩
 have hord_zinv:S.ordVal D zk⁻¹=(e:ℤ):=by
  rw[horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ zk⁻¹,hv]
  have:=CurveRR7000.inftyPlace_liesOver (RatFunc C) (FiberX C K) w₀
  have hzk_eq:toFX C K zk=algebraMap (RatFunc (RatFunc C)) (FiberX C K) RatFunc.X:=
   (FiberX.algebraMap_curve_X C K).symm
  have hval_inv:w₀.valuation (FiberX C K) (toFX C K zk⁻¹)=WithZero.exp (-(e:ℤ)):=by
   have hxinv:toFX C K zk⁻¹ =
     algebraMap (CurveRR7000.InftyRing (RatFunc C)) (FiberX C K) (CurveRR7000.tInv (RatFunc C)):=by
    rw[map_inv₀,hzk_eq,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
     (RatFunc (RatFunc C)) (FiberX C K)]
    change (algebraMap (RatFunc (RatFunc C)) (FiberX C K) RatFunc.X)⁻¹ =
     algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X:RatFunc (RatFunc C))⁻¹
    rw[map_inv₀]
   rw[hxinv,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
     (RatFunc (RatFunc C)) (FiberX C K),
    ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
     (A:=CurveRR7000.InftyRing (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=FiberX C K)
     (CurveRR7000.inftyMaxIdeal (RatFunc C)) w₀,
    CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
   change CurveRR7000.inftyVal (RatFunc C) (RatFunc.X:RatFunc (RatFunc C))⁻¹^e=_
   rw[CurveRR7000.inftyVal_X_inv, ←WithZero.exp_nsmul];simp
  have hzinvF:toFX C K zk⁻¹≠0:=
   (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr (inv_ne_zero hzk0)
  unfold CurveRR7000.Place.ord;rw[ite_eq_right hzinvF]
  change -WithZero.log (w₀.valuation (FiberX C K) (toFX C K zk⁻¹))=_
  rw[hval_inv,WithZero.log_exp,neg_neg]
 have hzinv_in:zk⁻¹∈D.1:=(dvrOrd_nonneg_iff D.1 (inv_ne_zero hzk0)).mp (by
  change 0≤S.ordVal D zk⁻¹;omega)
 let t₀:D.1:=⟨zk⁻¹,hzinv_in⟩
 have ht₀0:t₀≠0:=fun h0=>inv_ne_zero hzk0 (congr_arg Subtype.val h0)
 obtain⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 obtain⟨u,hu_eq⟩:=exists_unit_mul_pow_of_ordVal S D hπ ht₀0 hord_zinv
 have hD₂_t₀:derZ C K t₀.1= -(zk⁻¹^2):=by
  change derZ C K zk⁻¹=_
  rw[Derivation.leibniz_inv,derZ_z0,smul_eq_mul,mul_one]
 have hD₂_t₀_ne0:derZ C K t₀.1≠0:=by rw[hD₂_t₀];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hzk0))
 have hD₂_t₀_ord:S.ordVal D (derZ C K t₀.1)=2*(e:ℤ):=by
  rw[hD₂_t₀,ordVal_neg,ordVal_pow S D (inv_ne_zero hzk0) 2,hord_zinv];ring
 obtain⟨P,hPD⟩:=D.exists_closedPt_onDiv
 obtain⟨u₀,v₀,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
 have hjac:=ordVal_jac_of_tame_dvr S hPD hmax (derX C K) (derZ C K) 1 (Or.inl rfl)
  (fun a b=>by unfold jac;ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
  he_pos (cast_nat_ne_zero_of_tame htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
 have hX0:=((isHorizX_iff S D).mp hD).1
 rw[differentDiv_apply,canonicalDiv_eq_neg_ordVal_jac S hPD hmax,hjac,
  poleDivX_apply,hX0,neg_zero,max_self,poleDivZ_apply]
 have hord_z:S.ordVal D zk= -(e:ℤ):=by
  have:=ordVal_inv S D hzk0;omega
 rw[hord_z,neg_neg,max_eq_right (Nat.cast_nonneg e)]
 change -(2*(e:ℤ)-((e:ℤ)-1))+2*0+2*(e:ℤ)=(e:ℤ)-1
 ring
private lemma differentDiv_apply_horiz_fin_sep(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hp_deriv:p.derivative≠0):
  differentDiv S D=(CurveRR7000.Place.ramificationIdx (RatFunc C) (FiberX C K) (Sum.inl v₀):ℤ)-1:=by
 let E:Subfield K:=(baseHomX C K).fieldRange
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>⟨algebraMap C (RatFunc C) c,baseHomX_C c⟩
 have hE_D:∀a∈E,a∈D.1:=by rintro _ ⟨r,rfl⟩;exact hD r
 have hD₂_E:∀a∈E,derZ C K a=0:=by rintro _ ⟨r,rfl⟩;exact(derX_and_derZ_baseHomX r).2
 have hD₁_E:∀a∈E,derX C K a∈E:=by
  rintro _ ⟨r,rfl⟩;exact⟨derRatFuncX C r,(derX_and_derZ_baseHomX r).1.symm⟩
 have hx_E:∃x∈E,derX C K x=1:=
  ⟨algebraMap (K0Field C) K (K0Field.X0 C),⟨RatFunc.X,baseHomX_X⟩,derX_X0⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ramification_mul_inertia_le (C:=C) (K:=K) (Sum.inl v₀)
 dsimp only at hef_le
 set e:=v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
 set f:=v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
 have he_pos:1≤e:=CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inl v₀)
 have hf_pos:1≤f:=Ideal.inertiaDeg_pos v₀.asIdeal (Polynomial (RatFunc C))
 have he_le:e≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
 have hf_le:f≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsep_res:
   let _:Algebra E (IsLocalRing.ResidueField D.1):=
    ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
   Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
  let:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
   change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
  let eQ:=dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff
  let eRF:RatFunc C ≃+* E:=RingEquiv.ofBijective
   ((baseHomX C K).codRestrict E.toSubring (fun r=>⟨r,rfl⟩))
   ⟨fun r₁ r₂ h=>(baseHomX C K).injective (congr_arg Subtype.val h),
    fun ⟨_,⟨r,hr⟩⟩=>⟨r,Subtype.ext hr⟩⟩
  have hp_sep:p.Separable:=by
   refine hp_irred.coprime_iff_not_dvd.mpr fun hdvd=> ?_
   have hle:=Polynomial.natDegree_le_of_dvd hdvd hp_deriv
   have hpos:0<p.natDegree:=by
    by_contra h0;push Not at h0
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
    exact hp_deriv (by rw[hC,Polynomial.derivative_C])
   have hlt:=Polynomial.natDegree_derivative_lt (by omega:p.natDegree≠0)
   omega
  have hsep_RF:Algebra.IsSeparable (RatFunc C)
    (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=by
   let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
   have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
   have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
   have:v₀.asIdeal.LiesOver pI:=⟨rfl⟩
   let:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
   let:Field (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
   let:Algebra (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p:=pI)).le
   have:IsScalarTower (RatFunc C) (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    IsScalarTower.of_algebraMap_eq fun _=>rfl
   have hsep_base:Algebra.IsSeparable (RatFunc C) (Polynomial (RatFunc C) ⧸ pI):=by
    let eAdj:AdjoinRoot p ≃ₐ[RatFunc C] (Polynomial (RatFunc C) ⧸ pI):=
     Ideal.quotientEquivAlgOfEq (RatFunc C) hp_gen.symm
    have:Fact (Irreducible p):=⟨hp_irred⟩
    have hroot_sep:IsSeparable (RatFunc C) (AdjoinRoot.root p):=
     hp_sep.of_dvd (minpoly.dvd (RatFunc C) (AdjoinRoot.root p) (by
      rw[AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]))
    have htop_eq:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))= ⊤ := by
     have hq_mem:∀q:Polynomial (RatFunc C),
       Polynomial.aeval (AdjoinRoot.root p) q ∈
        IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p)):=fun q=>by
      induction q using Polynomial.induction_on' with
      | add f g hf hg=>rw[map_add];exact IntermediateField.add_mem _ hf hg
      | monomial n r=>
       rw[Polynomial.aeval_monomial]
       exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ r)
        ((IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))).toSubring.pow_mem
         (IntermediateField.subset_adjoin _ _ rfl) n)
     rw[eq_top_iff];intro y _
     obtain⟨q,rfl⟩:=AdjoinRoot.mk_surjective y
     rw[←AdjoinRoot.aeval_eq]
     exact hq_mem q
    have hsep_adj:Algebra.IsSeparable (RatFunc C) (AdjoinRoot p):=by
     have hsep_K:=(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc C) (AdjoinRoot p)).mpr hroot_sep
     refine⟨fun y=> ?_⟩
     have hy:y∈IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p)):=
      htop_eq.symm ▸ trivial
     have h1:(minpoly (RatFunc C) (⟨y,hy⟩:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p)))).Separable:=
      hsep_K.1 ⟨y,hy⟩
     have hev:Polynomial.aeval (R:=RatFunc C) y
       (minpoly (RatFunc C) (⟨y,hy⟩:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))))=0:=by
      have:=congr_arg (IntermediateField.val _) (minpoly.aeval (RatFunc C)
       (⟨y,hy⟩:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))))
      rw[map_zero, ←Polynomial.aeval_algHom_apply] at this;exact this
     exact h1.of_dvd (minpoly.dvd (RatFunc C) y hev)
    refine⟨fun y=> ?_⟩
    have h1:(minpoly (RatFunc C) (eAdj.symm y)).Separable:=hsep_adj.1 (eAdj.symm y)
    have hev:Polynomial.aeval (R:=RatFunc C) y (minpoly (RatFunc C) (eAdj.symm y))=0:=by
     have:=congr_arg eAdj (minpoly.aeval (RatFunc C) (eAdj.symm y))
     rw[map_zero,Polynomial.aeval_algHom_apply,eAdj.apply_symm_apply] at this;exact this
    exact h1.of_dvd (minpoly.dvd (RatFunc C) y hev)
   have hfin_top:FiniteDimensional (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    Module.Finite.of_restrictScalars_finite (Polynomial (RatFunc C)) _ _
   have hrank_f:Module.finrank (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal)=f:=
    (Ideal.inertiaDeg_eq_of_isMaximal pI v₀.asIdeal).symm
   have hchar_pI:ringChar (Polynomial (RatFunc C) ⧸ pI)=ringChar C:=by
    have:CharP (RatFunc C) (ringChar C):=
     (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) (ringChar C)).mp (ringChar.charP C)
    have:CharP (Polynomial (RatFunc C) ⧸ pI) (ringChar C):=
     (RingHom.charP_iff_charP (algebraMap (RatFunc C) (Polynomial (RatFunc C) ⧸ pI)) (ringChar C)).mp this
    exact ringChar.eq _ (ringChar C)
   have hsep_top:Algebra.IsSeparable (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    isSeparable_of_finrank_lt_char (by
     rw[hchar_pI,hrank_f]
     rcases htame with h0 | hlt
     · exact Or.inl h0
     · exact Or.inr (lt_of_le_of_lt hf_le hlt))
   exact Algebra.IsSeparable.trans (RatFunc C) (Polynomial (RatFunc C) ⧸ pI) _
  refine⟨fun y=> ?_⟩
  have hsep_y:(minpoly (RatFunc C) (eQ.symm y)).Separable:=hsep_RF.1 (eQ.symm y)
  let Q_E:Polynomial E:=(minpoly (RatFunc C) (eQ.symm y)).map eRF.toRingHom
  have hQ_sep:Q_E.Separable:=Polynomial.Separable.map hsep_y
  have hQ_ev:Polynomial.aeval (R:=E) y Q_E=0:=by
   have h1:=congr_arg eQ (minpoly.aeval (RatFunc C) (eQ.symm y))
   rw[map_zero] at h1
   have hcomm:∀g:Polynomial (RatFunc C),
     eQ (Polynomial.aeval (R:=RatFunc C) (eQ.symm y) g) =
      Polynomial.aeval (R:=E) y (g.map eRF.toRingHom):=fun g=>by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,eQ.map_add,map_add,h₁,h₂]
    | monomial n r=>
     rw[Polynomial.aeval_monomial,Polynomial.map_monomial,Polynomial.aeval_monomial,
      eQ.map_mul,eQ.map_pow,eQ.apply_symm_apply]
     exact congr_arg (· * y^n)
      (dedekindQuotientEquivDvrResidue_mk_eq v₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_fin_base r))
   rw[←hcomm,h1]
  exact hQ_sep.of_dvd (minpoly.dvd E y hQ_ev)
 have hp_mem_D:polyHomX C K p∈D.1:=by
  change polyHomX C K p∈dvrValuationSubring D.1
  rw[hsub]
  change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p)≤1
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
  exact v₀.valuation_le_one _
 let t₀:D.1:=⟨polyHomX C K p,hp_mem_D⟩
 have hord_t₀:S.ordVal D t₀.1=(e:ℤ):=by
  rw[horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ t₀.1,hv]
  let p_spec:IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)):=
   ⟨v₀.asIdeal.under (Polynomial (RatFunc C)),inferInstance,by
    rw[hp_gen];intro h0;exact hp_irred.ne_zero (Ideal.span_singleton_eq_bot.mp h0)⟩
  have:v₀.asIdeal.LiesOver p_spec.asIdeal:=⟨rfl⟩
  have hval_p:p_spec.intValuation p=WithZero.exp (-1:ℤ):=
   intValuation_prime_gen p_spec hp_irred.ne_zero hp_gen
  have hval_t₀:v₀.valuation (FiberX C K) (toFX C K t₀.1)=WithZero.exp (-(e:ℤ)):=by
   change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p)=_
   rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (FiberX C K),
    ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
     (A:=Polynomial (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=FiberX C K) p_spec v₀,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,hval_p, ←WithZero.exp_nsmul]
   simp[e]
  have ht₀F:toFX C K t₀.1≠0:=by
   intro h0
   rw[h0,map_zero] at hval_t₀
   exact WithZero.zero_ne_coe hval_t₀
  unfold CurveRR7000.Place.ord;rw[ite_eq_right ht₀F]
  change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K t₀.1))=_
  rw[hval_t₀,WithZero.log_exp,neg_neg]
 have ht₀0:t₀≠0:=fun h0=>by
  have h1:S.ordVal D t₀.1=0:=by
   rw[show t₀.1=0 from congr_arg Subtype.val h0];unfold SmoothProjSurface.ordVal;exact dvrOrd_zero D.1
  omega
 obtain⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 obtain⟨u,hu_eq⟩:=exists_unit_mul_pow_of_ordVal S D hπ ht₀0 hord_t₀
 have hD₂_t₀:derZ C K t₀.1=polyHomX C K p.derivative:=derZ_polyHomX p
 have hD₂_t₀_ne0:derZ C K t₀.1≠0:=by
  rw[hD₂_t₀]
  exact(map_ne_zero_iff (polyHomX C K) polyHomX_injective).mpr hp_deriv
 have hD₂_t₀_ord:S.ordVal D (derZ C K t₀.1)=0:=by
  rw[horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ (derZ C K t₀.1),hv]
  have hnot_mem:p.derivative∉v₀.asIdeal.under (Polynomial (RatFunc C)):=by
   rw[hp_gen,Ideal.mem_span_singleton]
   intro hdvd
   have hle:=Polynomial.natDegree_le_of_dvd hdvd hp_deriv
   have hpos:0<p.natDegree:=by
    by_contra h0;push Not at h0
    exact hp_deriv (by rw[Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0),Polynomial.derivative_C])
   have hlt:=Polynomial.natDegree_derivative_lt (by omega:p.natDegree≠0)
   omega
  have hnot_Ofin:algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) p.derivative ∉
    v₀.asIdeal:=hnot_mem
  have hval1:v₀.valuation (FiberX C K) (toFX C K (derZ C K t₀.1))=1:=by
   rw[hD₂_t₀,toFX_polyHomX]
   rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
    (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   exact v₀.intValuation_eq_one_iff.mpr hnot_Ofin
  have hDF:toFX C K (derZ C K t₀.1)≠0:=
   (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hD₂_t₀_ne0
  unfold CurveRR7000.Place.ord;rw[ite_eq_right hDF]
  change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K (derZ C K t₀.1)))=0
  rw[hval1, ←WithZero.exp_zero,WithZero.log_exp,neg_zero]
 obtain⟨P,hPD⟩:=D.exists_closedPt_onDiv
 obtain⟨u₀,v₀_p,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
 have hjac:=ordVal_jac_of_tame_dvr S hPD hmax (derX C K) (derZ C K) 1 (Or.inl rfl)
  (fun a b=>by unfold jac;ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
  he_pos (cast_nat_ne_zero_of_tame htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
 have hX0:=((isHorizX_iff S D).mp hD).1
 have hz_nn:0≤S.ordVal D (algebraMap (K0Field C) K (K0Field.z0 C)):=by
  have hzk0:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=
   fun h0=>zk_notMem_range (C:=C) (K:=K) ⟨0,by rw[map_zero,h0]⟩
  refine(dvrOrd_nonneg_iff D.1 hzk0).mpr ?_
  change algebraMap (K0Field C) K (K0Field.z0 C)∈dvrValuationSubring D.1
  rw[hsub]
  change v₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))≤1
  rw[show toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)) =
   algebraMap (Polynomial (RatFunc C)) (FiberX C K) Polynomial.X from (FiberX.algebraMap_curve_X C K).symm,
   IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
  exact v₀.valuation_le_one _
 rw[differentDiv_apply,canonicalDiv_eq_neg_ordVal_jac S hPD hmax,hjac,
  poleDivX_apply,hX0,neg_zero,max_self,poleDivZ_apply,max_eq_left (by omega)]
 change -(0-((e:ℤ)-1))+2*0+2*0=(e:ℤ)-1
 ring
private lemma swapPoly2_derivative{C:Type*} [Field C](F:Polynomial (Polynomial C)):
  (swapPoly2 C F).derivative=swapPoly2 C (polyCoeffDer (polyDerivDer (C:=C)) F):=by
 induction F using Polynomial.induction_on' with
 | add f g hf hg=>simp only[map_add,hf,hg]
 | monomial n f=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hpc:polyCoeffDer (polyDerivDer (C:=C)) (Polynomial.C f*Polynomial.X^n) =
    Polynomial.C f.derivative*Polynomial.X^n:=by
   rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
   ext k;rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=k<;>simp[h,polyDerivDer]
  rw[hpc,map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_X,
   map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_X,
   Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_C,
   mul_zero,mul_zero,add_zero]
  refine congr_arg (· * Polynomial.C Polynomial.X^n) ?_
  clear hpc
  induction f using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial m c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,mul_one,
    Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_mul,Polynomial.C_pow,
    map_mul (swapPoly2 C),map_mul (swapPoly2 C),map_pow (swapPoly2 C),
    map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_C_X]
   have hcc:swapPoly2 C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
    (swapPoly2 C).commutes c
   have hcm:swapPoly2 C (Polynomial.C (Polynomial.C (m:C)))=Polynomial.C (Polynomial.C (m:C)):=
    (swapPoly2 C).commutes (m:C)
   rw[hcc,hcm,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,mul_one]
   have hcm_eq:(Polynomial.C (m:C[X]):Polynomial (Polynomial C))=Polynomial.C (Polynomial.C (m:C)):=by
    rw[←map_natCast Polynomial.C m]
   rw[hcm_eq]
private lemma nm7K{C L:Type*} [Field C][Field L][Algebra C L]
  (u v:L)(F:Polynomial (Polynomial C)):
  evalPoly2 v u (swapPoly2 C F)=evalPoly2 u v F:=by
 induction F using Polynomial.induction_on' with
 | add f₁ f₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial i g=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul (swapPoly2 C),map_pow (swapPoly2 C),
   swapPoly2_X,map_mul (evalPoly2 v u),map_pow (evalPoly2 v u),evalPoly2_C_X,
   map_mul (evalPoly2 u v),map_pow (evalPoly2 u v),evalPoly2_C,evalPoly2_X]
  refine congr_arg (· * v^i) ?_
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial m c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,
    map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_C_X,
    map_mul (evalPoly2 v u),map_pow (evalPoly2 v u),evalPoly2_X,
    map_mul (Polynomial.aeval (R:=C) u),map_pow (Polynomial.aeval (R:=C) u),
    Polynomial.aeval_C,Polynomial.aeval_X]
   have hcc:swapPoly2 C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
    (swapPoly2 C).commutes c
   rw[hcc,evalPoly2_C,Polynomial.aeval_C]
private noncomputable def insepIota(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀):
  (Polynomial (RatFunc C) ⧸ v₀.asIdeal.under (Polynomial (RatFunc C))) →+*
   IsLocalRing.ResidueField D.1:=
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
  have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
  rw[hv] at hsub;change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
 (dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff).toRingHom.comp
  (Ideal.Quotient.lift (v₀.asIdeal.under (Polynomial (RatFunc C)))
   ((Ideal.Quotient.mk v₀.asIdeal).comp
    (algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K))))
   (fun _ ha=>Ideal.Quotient.eq_zero_iff_mem.mpr ha))
private lemma insepIota_mk_eq(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  (q:Polynomial (RatFunc C)){x:K}(hx:x∈D.1)(heq:polyHomX C K q=x):
  insepIota S hnoX D hD v₀ hv (Ideal.Quotient.mk _ q)=IsLocalRing.residue D.1 ⟨x,hx⟩:=by
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
  have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
  rw[hv] at hsub;change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
 unfold insepIota
 exact dedekindQuotientEquivDvrResidue_mk_eq v₀ (toFX C K) D.1 hsub_iff _ hx
  ((toFX_symm_O_fin_poly q).trans heq)
private lemma insep_E_mem_iota_fieldRange(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  ∀(a:(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange),
   IsLocalRing.residue D.1 ⟨a.1,hE_D a.1 a.2⟩∈(insepIota S hnoX D hD v₀ hv).fieldRange:=by
 intro pI hpI_max _ a
 let φz:=ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=zk_notMem_range
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩
 let ι₀:=insepIota S hnoX D hD v₀ hv
 obtain⟨r,hr⟩:=a.2
 obtain⟨u,w,hw,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 have hpoly_in:∀g:C[X],IsLocalRing.residue D.1
   ⟨Polynomial.aeval (R:=C) zk g,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩∈ι₀.fieldRange:=by
  intro g
  refine⟨Ideal.Quotient.mk pI (g.map (algebraMap C (RatFunc C))), ?_⟩
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>
   rw[Polynomial.map_add,map_add,map_add,h₁,h₂, ←map_add]
   congr 1;apply Subtype.ext;simp[map_add]
  | monomial n c=>
   rw[Polynomial.map_monomial, ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
    map_mul,map_pow]
   rw[insepIota_mk_eq S hnoX D hD v₀ hv _ (D.1.algebraMap_mem c) (by rw[polyHomX_C,baseHomX_C]),
    insepIota_mk_eq S hnoX D hD v₀ hv _ hzk_in polyHomX_X, ←map_pow, ←map_mul]
   congr 1;apply Subtype.ext
   exact(Polynomial.aeval_monomial (R:=C) zk).symm
 have hmem:IsLocalRing.residue D.1 ⟨a.1,hE_D a.1 a.2⟩ =
   IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk u,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩ /
   IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk w,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩:=by
  have hw0:w≠0:=nonZeroDivisors.ne_zero hw
  have hwK:Polynomial.aeval (R:=C) zk w≠0:=fun h=>
   hw0 (aeval_injective_of_notMem_range hzk_nc (h.trans (map_zero _).symm))
  have hw_ne0:IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk w,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩≠0:=by
   intro h0
   have hm:(⟨Polynomial.aeval (R:=C) zk w,by
     rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩:D.1) ∈
     maximalIdeal D.1:=Ideal.Quotient.eq_zero_iff_mem.mp h0
   have hinv:(Polynomial.aeval (R:=C) zk w)⁻¹∈D.1:=by
    have h1:(Polynomial.aeval (R:=C) zk w)⁻¹=φz ((algebraMap C[X] (RatFunc C) w)⁻¹):=by
     rw[map_inv₀,ratFuncHomOfTrans_algebraMap_poly]
    rw[h1];exact hE_D _ ⟨_,rfl⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hm
    (isUnit_iff_exists_inv.mpr ⟨⟨_,hinv⟩,Subtype.ext (mul_inv_cancel₀ hwK)⟩)
  rw[eq_div_iff hw_ne0, ←map_mul];congr 1;apply Subtype.ext
  change a.1*Polynomial.aeval (R:=C) zk w=Polynomial.aeval (R:=C) zk u
  rw[←hr,map_div₀]
  change φz (algebraMap C[X] (RatFunc C) u)/φz (algebraMap C[X] (RatFunc C) w) *
   Polynomial.aeval (R:=C) zk w=Polynomial.aeval (R:=C) zk u
  rw[ratFuncHomOfTrans_algebraMap_poly,ratFuncHomOfTrans_algebraMap_poly,div_mul_cancel₀ _ hwK]
 rw[hmem];exact ι₀.fieldRange.div_mem (hpoly_in u) (hpoly_in w)
private lemma insep_L0_separable_top(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (insepIota S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  Algebra.IsSeparable L₀ (IsLocalRing.ResidueField D.1):=by
 intro E _ pI hpI_max _ L₀
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).commutes c⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ramification_mul_inertia_le (C:=C) (K:=K) (Sum.inl v₀)
 dsimp only at hef_le
 set e:=v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
 set f:=v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
 have he_pos:1≤e:=CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inl v₀)
 have hf_le:f≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
  change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
 let eQ:=dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff
 have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
 have:v₀.asIdeal.LiesOver pI:=⟨rfl⟩
 let:Field (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
 let:Algebra (Polynomial (RatFunc C) ⧸ pI)
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p:=pI)).le
 have:FiniteDimensional (Polynomial (RatFunc C) ⧸ pI)
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
  Module.Finite.of_restrictScalars_finite (Polynomial (RatFunc C)) _ _
 have hrank_f:Module.finrank (Polynomial (RatFunc C) ⧸ pI)
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal)=f:=
  (Ideal.inertiaDeg_eq_of_isMaximal pI v₀.asIdeal).symm
 let ι₀:=insepIota S hnoX D hD v₀ hv
 let eL₀:(Polynomial (RatFunc C) ⧸ pI) ≃+* L₀:=RingEquiv.ofBijective
  (ι₀.codRestrict L₀.toSubring (fun q=>⟨q,rfl⟩))
  ⟨fun q₁ q₂ h=>ι₀.injective (congr_arg Subtype.val h),
   fun ⟨_,⟨q,hq⟩⟩=>⟨q,Subtype.ext hq⟩⟩
 have heQ_smul:∀(q:Polynomial (RatFunc C) ⧸ pI)
   (y:CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal),
   eQ (q•y)=(eL₀ q)•(eQ y):=fun q y=>by
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective q
  rw[Algebra.smul_def,Algebra.smul_def,map_mul]
  rfl
 obtain⟨_,hfin_eq⟩:=finrank_eq_of_semilinear_ringEquiv eL₀ eQ heQ_smul
 rw[hrank_f] at hfin_eq
 have hcharL₀:ringChar L₀=ringChar C:=by
  have:CharP E (ringChar C):=
   (RingHom.charP_iff_charP ((algebraMap C K).codRestrict E.toSubring hC_E) (ringChar C)).mp (ringChar.charP C)
  have:CharP L₀ (ringChar C):=
   (RingHom.charP_iff_charP (algebraMap E L₀) (ringChar C)).mp this
  exact ringChar.eq L₀ (ringChar C)
 exact isSeparable_of_finrank_lt_char (by
  rw[hcharL₀,hfin_eq]
  rcases htame with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_le_of_lt hf_le hlt))
private lemma insep_L0_eq_adjoin_Xbar(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (insepIota S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  have hXk_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
   rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
  have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩∈L₀:=
   ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
    insepIota_mk_eq S hnoX D hD v₀ hv _ hXk_in (by rw[polyHomX_C,baseHomX_X])⟩
  let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩,hXbar_L₀⟩
  IntermediateField.adjoin E ({Xbar}:Set L₀)= ⊤ := by
 intro E _ pI hpI_max _ L₀ hXk_in hXbar_L₀ Xbar
 let ι₀:=insepIota S hnoX D hD v₀ hv
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=zk_notMem_range
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,(ratFuncHomOfTrans (C:=C) hzk_nc).commutes c⟩
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩
 let A_adj:=IntermediateField.adjoin E ({Xbar}:Set L₀)
 have hC_in_adj:∀c:C,(⟨IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩,
   L₀.algebraMap_mem ⟨algebraMap C K c,hC_E c⟩⟩:L₀)∈A_adj:=fun c=>
  A_adj.algebraMap_mem ⟨algebraMap C K c,hC_E c⟩
 have hpolyX_in_adj:∀f:C[X],
   (⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f))),
    ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f)),rfl⟩⟩:L₀)∈A_adj:=by
  intro f
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>
   have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (f₁+f₂)))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (f₁+f₂))),rfl⟩⟩:L₀) =
     ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₁))),
      ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₁)),rfl⟩⟩ +
     ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₂))),
      ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₂)),rfl⟩⟩:=
    Subtype.ext (show ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (f₁+f₂)))) =
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₁))) +
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₂))) by
     rw[map_add,map_add,map_add,map_add])
   rw[heq];exact A_adj.add_mem h₁ h₂
  | monomial n c=>
   have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C)
     (Polynomial.monomial n c)))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C)
      (Polynomial.monomial n c))),rfl⟩⟩:L₀) =
     (⟨IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩,
      L₀.algebraMap_mem ⟨algebraMap C K c,hC_E c⟩⟩:L₀)*Xbar^n:=by
    apply Subtype.ext
    change ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)))) =
     IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩ *
      IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩^n
    rw[←map_pow, ←map_mul]
    exact insepIota_mk_eq S hnoX D hD v₀ hv _
     (D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in n))
     (by rw[polyHomX_C,baseHomX_poly,Polynomial.aeval_monomial])
   rw[heq]
   exact A_adj.mul_mem (hC_in_adj c)
    (A_adj.toSubring.pow_mem (IntermediateField.subset_adjoin E {Xbar} rfl) n)
 have hRF_in_adj:∀r:RatFunc C,
   (⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C r)),
    ⟨Ideal.Quotient.mk pI (Polynomial.C r),rfl⟩⟩:L₀)∈A_adj:=by
  intro r
  obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
    algebraMap C[X] (RatFunc C) b))),
    ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
     algebraMap C[X] (RatFunc C) b)),rfl⟩⟩:L₀) =
    ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a)),rfl⟩⟩ /
    ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b)),rfl⟩⟩:=by
   apply Subtype.ext
   change ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
    algebraMap C[X] (RatFunc C) b))) =
    ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a))) /
    ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b)))
   have h1:Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
     algebraMap C[X] (RatFunc C) b)) =
     Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a)) /
     Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b)):=
    map_div₀ ((Ideal.Quotient.mk pI).comp Polynomial.C) _ _
   rw[h1,map_div₀]
  rw[heq];exact A_adj.div_mem (hpolyX_in_adj a) (hpolyX_in_adj b)
 have hzbar_in_adj:(⟨ι₀ (Ideal.Quotient.mk pI Polynomial.X),
   ⟨Ideal.Quotient.mk pI Polynomial.X,rfl⟩⟩:L₀)∈A_adj:=by
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI Polynomial.X),
    ⟨Ideal.Quotient.mk pI Polynomial.X,rfl⟩⟩:L₀) =
    algebraMap E L₀ ⟨zk,⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩⟩:=by
   apply Subtype.ext
   exact insepIota_mk_eq S hnoX D hD v₀ hv _ hzk_in polyHomX_X
  rw[heq];exact A_adj.algebraMap_mem _
 rw[eq_top_iff]
 rintro ⟨y,⟨q,rfl⟩⟩ -
 obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective q
 induction g using Polynomial.induction_on' with
 | add g₁ g₂ h₁ h₂=>
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI (g₁+g₂)),⟨Ideal.Quotient.mk pI (g₁+g₂),rfl⟩⟩:L₀) =
    ⟨ι₀ (Ideal.Quotient.mk pI g₁),⟨Ideal.Quotient.mk pI g₁,rfl⟩⟩ +
    ⟨ι₀ (Ideal.Quotient.mk pI g₂),⟨Ideal.Quotient.mk pI g₂,rfl⟩⟩:=
   Subtype.ext (show ι₀ (Ideal.Quotient.mk pI (g₁+g₂)) =
    ι₀ (Ideal.Quotient.mk pI g₁)+ι₀ (Ideal.Quotient.mk pI g₂) by rw[map_add,map_add])
  rw[heq];exact A_adj.add_mem h₁ h₂
 | monomial n r=>
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.monomial n r)),
    ⟨Ideal.Quotient.mk pI (Polynomial.monomial n r),rfl⟩⟩:L₀) =
    ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C r)),⟨Ideal.Quotient.mk pI (Polynomial.C r),rfl⟩⟩ *
     ⟨ι₀ (Ideal.Quotient.mk pI Polynomial.X),⟨Ideal.Quotient.mk pI Polynomial.X,rfl⟩⟩^n:=by
   apply Subtype.ext
   change ι₀ (Ideal.Quotient.mk pI (Polynomial.monomial n r)) =
    ι₀ (Ideal.Quotient.mk pI (Polynomial.C r))*ι₀ (Ideal.Quotient.mk pI Polynomial.X)^n
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul (Ideal.Quotient.mk pI),
    map_pow (Ideal.Quotient.mk pI),map_mul ι₀,map_pow ι₀]
  rw[heq]
  exact A_adj.mul_mem (hRF_in_adj r) (A_adj.toSubring.pow_mem hzbar_in_adj n)
private lemma insep_Xbar_separable(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hpc_not_mem:polyCoeffDer (derRatFuncX C) p∉v₀.asIdeal.under (Polynomial (RatFunc C)))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (insepIota S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  have hXk_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
   rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
  have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩∈L₀:=
   ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
    insepIota_mk_eq S hnoX D hD v₀ hv _ hXk_in (by rw[polyHomX_C,baseHomX_X])⟩
  let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩,hXbar_L₀⟩
  IsSeparable E Xbar:=by
 intro E _ pI hpI_max _ L₀ hXk_in hXbar_L₀ Xbar
 let φz:=ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))
 let ι₀:=insepIota S hnoX D hD v₀ hv
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=zk_notMem_range
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>⟨algebraMap C (RatFunc C) c,φz.commutes c⟩
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩
 have hclear:∀i:ℕ, ∃a b:C[X],b≠0 ∧
   p.coeff i=algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b:=fun i=>by
  obtain⟨a,b,hb,h⟩:=IsFractionRing.div_surjective (A:=C[X]) (p.coeff i)
  exact⟨a,b,nonZeroDivisors.ne_zero hb,h.symm⟩
 choose ca cb hcb hcab using hclear
 let B_den:C[X]:= ∏i∈Finset.range (p.natDegree+1),cb i
 have hB0:B_den≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hcb i
 have hnum:∀i∈Finset.range (p.natDegree+1), ∃q:C[X],
   algebraMap C[X] (RatFunc C) B_den*p.coeff i=algebraMap C[X] (RatFunc C) q:=fun i hi=>by
  obtain⟨rem,hrem⟩:=Finset.dvd_prod_of_mem cb hi
  refine⟨ca i*rem, ?_⟩
  dsimp only[B_den];rw[hcab i,hrem,map_mul,map_mul]
  have hcbK:algebraMap C[X] (RatFunc C) (cb i)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
  field_simp [hcbK]
 let cq:ℕ→ C[X]:=fun i=>
  if hi:i∈Finset.range (p.natDegree+1) then (hnum i hi).choose else 0
 have hcq:∀i:ℕ,
   algebraMap C[X] (RatFunc C) B_den*p.coeff i=algebraMap C[X] (RatFunc C) (cq i):=fun i=>by
  dsimp only[cq]
  by_cases hi:i∈Finset.range (p.natDegree+1)
  · rw[dite_eq_left hi];exact(hnum i hi).choose_spec
  · rw[dite_eq_right hi,Polynomial.coeff_eq_zero_of_natDegree_lt (by
     simp only[Finset.mem_range] at hi;omega),mul_zero,map_zero]
 let Q:Polynomial (Polynomial C):=
  ∑i∈Finset.range (p.natDegree+1),Polynomial.monomial i (cq i)
 have hQ_map:Q.map (algebraMap C[X] (RatFunc C)) =
   Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*p:=by
  ext i
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul,
   show Q.coeff i= ∑j∈Finset.range (p.natDegree+1),(Polynomial.monomial j (cq j)).coeff i from
    map_sum (Polynomial.lcoeff C[X] i) _ _]
  by_cases hi:i<p.natDegree+1
  · rw[Finset.sum_eq_single i (fun j _ hj=>by simp[Polynomial.coeff_monomial,hj])
     (fun h=>absurd (Finset.mem_range.mpr hi) h),Polynomial.coeff_monomial_same,hcq i]
  · rw[Finset.sum_eq_zero (fun j hj=>by
      have:=Finset.mem_range.mp hj;simp[Polynomial.coeff_monomial,show j≠i by omega]),
     map_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
 let Qs:Polynomial (Polynomial C):=swapPoly2 C Q
 let φz_poly:C[X] →+* E:=
  (φz.toRingHom.comp (algebraMap C[X] (RatFunc C))).codRestrict E.toSubring (fun f=>⟨_,rfl⟩)
 let P_X:Polynomial E:=Qs.map φz_poly
 let:Algebra C L₀:=((algebraMap E L₀).comp ((algebraMap C K).codRestrict E.toSubring hC_E)).toAlgebra
 let zbar:L₀:=algebraMap E L₀ ⟨zk,⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩⟩
 have hzbar_val:(zbar:IsLocalRing.ResidueField D.1)=ι₀ (Ideal.Quotient.mk pI Polynomial.X):=
  (insepIota_mk_eq S hnoX D hD v₀ hv _ hzk_in polyHomX_X).symm
 have hφz_L₀:∀f:C[X],algebraMap E L₀ (φz_poly f)=Polynomial.aeval (R:=C) zbar f:=fun f=>by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   refine congr_arg₂ (· * ·) ?_ (congr_arg (· ^ n) ?_)
   · apply Subtype.ext
     change IsLocalRing.residue D.1 ⟨φz (algebraMap C[X] (RatFunc C) (Polynomial.C c)),_⟩ =
      IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩
     refine congr_arg (IsLocalRing.residue D.1) (Subtype.ext ?_)
     change φz (algebraMap C[X] (RatFunc C) (Polynomial.C c))=algebraMap C K c
     rw[ratFuncHomOfTrans_algebraMap_poly,Polynomial.aeval_C]
   · apply Subtype.ext
     change IsLocalRing.residue D.1 ⟨φz (algebraMap C[X] (RatFunc C) Polynomial.X),_⟩ =
      IsLocalRing.residue D.1 ⟨zk,hzk_in⟩
     refine congr_arg (IsLocalRing.residue D.1) (Subtype.ext ?_)
     change φz (algebraMap C[X] (RatFunc C) Polynomial.X)=zk
     rw[ratFuncHomOfTrans_algebraMap_poly,Polynomial.aeval_X]
 have hEval_Qs:∀F:Polynomial (Polynomial C),
   Polynomial.aeval (R:=E) Xbar ((swapPoly2 C F).map φz_poly)=evalPoly2 Xbar zbar F:=fun F=>by
  have h1:∀G:Polynomial (Polynomial C),
    Polynomial.aeval (R:=E) Xbar (G.map φz_poly)=evalPoly2 zbar Xbar G:=fun G=>by
   induction G using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>simp only[Polynomial.map_add,map_add,h₁,h₂]
   | monomial n f=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
     Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,Polynomial.aeval_C,
     Polynomial.aeval_X,hφz_L₀ f,map_mul,map_pow,evalPoly2_C,evalPoly2_X]
  rw[h1 (swapPoly2 C F),nm7K Xbar zbar F]
 have hEval_ι₀:∀F:Polynomial (Polynomial C),
   (evalPoly2 Xbar zbar F:IsLocalRing.ResidueField D.1) =
    ι₀ (Ideal.Quotient.mk pI (F.map (algebraMap C[X] (RatFunc C)))):=fun F=>by
  induction F using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>
   rw[map_add,Polynomial.map_add,map_add,map_add]
   exact congr_arg₂ (· + ·) h₁ h₂
  | monomial n g=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,evalPoly2_C,evalPoly2_X,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    map_mul,map_pow,map_mul,map_pow]
   change (Polynomial.aeval (R:=C) Xbar g:IsLocalRing.ResidueField D.1) *
     (zbar:IsLocalRing.ResidueField D.1)^n=_
   rw[hzbar_val]
   refine congr_arg (· * ι₀ (Ideal.Quotient.mk pI Polynomial.X)^n) ?_
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>
    rw[map_add,map_add,Polynomial.C_add,map_add,map_add]
    exact congr_arg₂ (· + ·) h₁ h₂
   | monomial m c=>
    rw[Polynomial.aeval_monomial]
    change IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩ *
      IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩^m =
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (Polynomial.monomial m c))))
    rw[←map_pow, ←map_mul]
    exact(insepIota_mk_eq S hnoX D hD v₀ hv _
     (D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in m))
     (by rw[polyHomX_C,baseHomX_poly,Polynomial.aeval_monomial])).symm
 have hPX_ev0:Polynomial.aeval (R:=E) Xbar P_X=0:=by
  apply Subtype.ext
  change (Polynomial.aeval (R:=E) Xbar ((swapPoly2 C Q).map φz_poly):IsLocalRing.ResidueField D.1)=0
  rw[hEval_Qs Q,hEval_ι₀ Q,hQ_map,map_mul,map_mul]
  have hp0:Ideal.Quotient.mk pI p=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change p∈v₀.asIdeal.under (Polynomial (RatFunc C));rw[hp_gen];exact Ideal.subset_span rfl)
  rw[hp0,map_zero,mul_zero]
 have hPX_deriv_ne0:Polynomial.aeval (R:=E) Xbar P_X.derivative≠0:=by
  intro h0
  have hval0:(Polynomial.aeval (R:=E) Xbar P_X.derivative:IsLocalRing.ResidueField D.1)=0:=
   congr_arg Subtype.val h0
  have hd_map:P_X.derivative=(swapPoly2 C (polyCoeffDer (polyDerivDer (C:=C)) Q)).map φz_poly:=by
   dsimp only[P_X,Qs];rw[Polynomial.derivative_map,swapPoly2_derivative Q]
  rw[hd_map,hEval_Qs,hEval_ι₀] at hval0
  have hQ_der_map:(polyCoeffDer (polyDerivDer (C:=C)) Q).map (algebraMap C[X] (RatFunc C)) =
    polyCoeffDer (derRatFuncX C) (Q.map (algebraMap C[X] (RatFunc C))):=by
   ext k
   rw[Polynomial.coeff_map,coeff_polyCoeffDer,coeff_polyCoeffDer,Polynomial.coeff_map]
   exact(derRatFuncX_algebraMap_poly C (Q.coeff k)).symm
  rw[hQ_der_map,hQ_map] at hval0
  have hprod_der:polyCoeffDer (derRatFuncX C) (Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*p) =
    Polynomial.C (derRatFuncX C (algebraMap C[X] (RatFunc C) B_den))*p +
    Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*polyCoeffDer (derRatFuncX C) p:=by
   ext k
   rw[coeff_polyCoeffDer,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,coeff_polyCoeffDer,Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring
  rw[hprod_der,map_add,map_add,map_mul,map_mul,map_mul,map_mul] at hval0
  have hp0:Ideal.Quotient.mk pI p=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change p∈v₀.asIdeal.under (Polynomial (RatFunc C));rw[hp_gen];exact Ideal.subset_span rfl)
  rw[hp0,map_zero,mul_zero,zero_add] at hval0
  have hB_ne0:ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) B_den)))≠0:=by
   intro hb0
   have h1:Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) B_den))=0:=
    ι₀.injective (hb0.trans ι₀.map_zero.symm)
   have h2:algebraMap C[X] (RatFunc C) B_den=0:=
    ((Ideal.Quotient.mk pI).comp Polynomial.C).injective (h1.trans (map_zero _).symm)
   exact hB0 (IsFractionRing.injective C[X] (RatFunc C) (h2.trans (map_zero _).symm))
  have hpc_q0:ι₀ (Ideal.Quotient.mk pI (polyCoeffDer (derRatFuncX C) p))=0:=
   (mul_eq_zero.mp hval0).resolve_left hB_ne0
  have hpc_mk0:Ideal.Quotient.mk pI (polyCoeffDer (derRatFuncX C) p)=0:=
   ι₀.injective (hpc_q0.trans ι₀.map_zero.symm)
  exact hpc_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hpc_mk0)
 have hPX_ne0:P_X≠0:=fun h0=>hPX_deriv_ne0 (by rw[h0,Polynomial.derivative_zero,map_zero])
 have hXbar_int:IsIntegral E Xbar:=IsAlgebraic.isIntegral ⟨P_X,hPX_ne0,hPX_ev0⟩
 let M:=minpoly E Xbar
 have hM_irred:Irreducible M:=minpoly.irreducible hXbar_int
 obtain⟨R,hR⟩:=minpoly.dvd E Xbar hPX_ev0
 have hM_deriv_ne0:M.derivative≠0:=by
  intro hd0
  have hder:=congr_arg Polynomial.derivative hR
  rw[Polynomial.derivative_mul,hd0,zero_mul,zero_add] at hder
  have hev:=congr_arg (Polynomial.aeval (R:=E) Xbar) hder
  rw[map_mul,minpoly.aeval E Xbar,zero_mul] at hev
  exact hPX_deriv_ne0 hev
 exact(Polynomial.separable_iff_derivative_ne_zero hM_irred).mpr hM_deriv_ne0
private lemma insep_residue_separable_over_E(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hpc_not_mem:polyCoeffDer (derRatFuncX C) p∉v₀.asIdeal.under (Polynomial (RatFunc C)))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
 intro E _
 let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
 have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
 let:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
 let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
  { (insepIota S hnoX D hD v₀ hv).fieldRange with
    algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
 have hsep_top:Algebra.IsSeparable L₀ (IsLocalRing.ResidueField D.1):=
  insep_L0_separable_top S htame hnoX D hD v₀ hv hp_irred hp_gen hE_D
 have hXk_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
  rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
 have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩∈L₀:=
  ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
   insepIota_mk_eq S hnoX D hD v₀ hv _ hXk_in (by rw[polyHomX_C,baseHomX_X])⟩
 let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩,hXbar_L₀⟩
 have hL₀_eq_adj:IntermediateField.adjoin E ({Xbar}:Set L₀)= ⊤ :=
  insep_L0_eq_adjoin_Xbar S hnoX D hD v₀ hv hp_irred hp_gen hE_D
 have hsep_Xbar:IsSeparable E Xbar:=
  insep_Xbar_separable S hnoX D hD v₀ hv hp_irred hp_gen hpc_not_mem hE_D
 have hsep_base:Algebra.IsSeparable E L₀:=by
  have hsep_adj:=(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E L₀).mpr hsep_Xbar
  refine⟨fun y=> ?_⟩
  have hy:y∈IntermediateField.adjoin E ({Xbar}:Set L₀):=hL₀_eq_adj.symm ▸ trivial
  exact IntermediateField.isSeparable_of_mem_isSeparable E L₀ hy
 exact Algebra.IsSeparable.trans E L₀ (IsLocalRing.ResidueField D.1)
private lemma differentDiv_apply_horiz_fin_insep (S : SmoothProjSurface C K)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnoX : NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
    (D : S.toProjModel.PrimeDiv) (hD : IsHorizX S D)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
    (hv : horizPrimeDivEquivPlace S hnoX ⟨D, hD⟩ = Sum.inl v₀)
    {p : Polynomial (RatFunc C)} (hp_mon : p.Monic) (hp_irred : Irreducible p)
    (hp_gen : v₀.asIdeal.under (Polynomial (RatFunc C)) = Ideal.span ({p} : Set (Polynomial (RatFunc C))))
    (hp_deriv0 : p.derivative = 0) :
    differentDiv S D = (CurveRR7000.Place.ramificationIdx (RatFunc C) (FiberX C K) (Sum.inl v₀) : ℤ) - 1 := by
  have hsub := horizPrimeDivEquivPlace_subring S hnoX ⟨D, hD⟩
  rw [hv] at hsub
  have hef_le := ramification_mul_inertia_le (C := C) (K := K) (Sum.inl v₀)
  dsimp only at hef_le
  set e := v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
  set f := v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
  have he_pos : 1 ≤ e := CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inl v₀)
  have hf_pos : 1 ≤ f := Ideal.inertiaDeg_pos v₀.asIdeal (Polynomial (RatFunc C))
  have he_le : e ≤ Module.finrank (K0Field C) K := le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
  have hf_le : f ≤ Module.finrank (K0Field C) K := le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
  have hpc_ne0 : polyCoeffDer (derRatFuncX C) p ≠ 0 :=
    polyCoeffDer_ne_zero_of_irreducible_of_derivative_eq_zero hp_irred hp_deriv0
  have hpc_lt : (polyCoeffDer (derRatFuncX C) p).natDegree < p.natDegree := by
    apply lt_of_le_of_ne
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [coeff_polyCoeffDer, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
    · intro heq
      have hlead := Polynomial.leadingCoeff_ne_zero.mpr hpc_ne0
      rw [Polynomial.leadingCoeff, heq, coeff_polyCoeffDer] at hlead
      have h1 : p.coeff p.natDegree = 1 := hp_mon.leadingCoeff
      rw [h1, Derivation.map_one_eq_zero] at hlead
      exact hlead rfl
  have hpc_not_mem : polyCoeffDer (derRatFuncX C) p ∉ v₀.asIdeal.under (Polynomial (RatFunc C)) := by
    rw [hp_gen, Ideal.mem_span_singleton]
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpc_ne0
    omega
  let φz := ratFuncHomOfTrans (C := C) (zk_notMem_range (K := K))
  let E : Subfield K := φz.toRingHom.fieldRange
  set zk := algebraMap (K0Field C) K (K0Field.z0 C)
  have hzk_nc : zk ∉ Set.range (algebraMap C K) := zk_notMem_range
  have hzk_in : zk ∈ D.1 := by
    change zk ∈ dvrValuationSubring D.1
    rw [hsub]
    change v₀.valuation (FiberX C K) (toFX C K zk) ≤ 1
    rw [show toFX C K zk = algebraMap (Polynomial (RatFunc C)) (FiberX C K) Polynomial.X from
      (FiberX.algebraMap_curve_X C K).symm,
      IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
    exact v₀.valuation_le_one _
  have hzk_sub_ord0 : ∀ c : C, S.ordVal D (zk - algebraMap C K c) = 0 := by
    intro c
    have hne0 : zk - algebraMap C K c ≠ 0 := fun h0 => hzk_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
    have hnn : 0 ≤ S.ordVal D (zk - algebraMap C K c) :=
      (dvrOrd_nonneg_iff D.1 hne0).mpr (D.1.sub_mem hzk_in (D.1.algebraMap_mem c))
    by_contra hne_ord
    have hpos : 0 < S.ordVal D (zk - algebraMap C K c) := by omega
    rw [horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ (zk - algebraMap C K c), hv] at hpos
    let lin : Polynomial (RatFunc C) := Polynomial.X - Polynomial.C (algebraMap C (RatFunc C) c)
    have hlin_eq : polyHomX C K lin = zk - algebraMap C K c := by
      dsimp only [lin]
      rw [map_sub, polyHomX_X, polyHomX_C, baseHomX_C]
    have hlin_mem : lin ∈ v₀.asIdeal.under (Polynomial (RatFunc C)) := by
      change algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) lin ∈ v₀.asIdeal
      rw [← v₀.intValuation_lt_one_iff_mem]
      rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := FiberX C K)]
      change v₀.valuation (FiberX C K)
        (algebraMap (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)
          (algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) lin)) < 1
      rw [← IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
        (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
      have hneF : toFX C K (zk - algebraMap C K c) ≠ 0 :=
        (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hne0
      have hval := CurveRR7000.Place.val_eq_exp_neg_ord (RatFunc C) (FiberX C K) (Sum.inl v₀) hneF
      change v₀.valuation (FiberX C K) (toFX C K (zk - algebraMap C K c)) = _ at hval
      rw [← toFX_polyHomX lin, hlin_eq, hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    rw [hp_gen, Ideal.mem_span_singleton] at hlin_mem
    obtain ⟨q, hq⟩ := hlin_mem
    have hq_unit : IsUnit q := by
      have hlin_irred : Irreducible lin := Polynomial.irreducible_X_sub_C _
      exact (hlin_irred.isUnit_or_isUnit hq).resolve_left hp_irred.not_isUnit
    have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hder := congr_arg Polynomial.derivative hq
    rw [hqC, Polynomial.derivative_mul, hp_deriv0, Polynomial.derivative_C, zero_mul, mul_zero, add_zero] at hder
    have hder_lin : lin.derivative = 1 := by simp [lin]
    rw [hder_lin] at hder
    exact one_ne_zero hder
  have hE_D : ∀ a ∈ E, a ∈ D.1 := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    have hpoly_in : ∀ q : C[X], Polynomial.aeval (R := C) zk q ∈ D.1 := fun q => by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact D.1.add_mem hf hg
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hzk_in n)
    have hpoly_ord0 : ∀ n : ℕ, ∀ q : C[X], q.natDegree ≤ n → q ≠ 0 →
        S.ordVal D (Polynomial.aeval (R := C) zk q) = 0 := by
      intro n; induction n with
      | zero =>
        intro q hdeg hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 ⊢
        rw [Polynomial.aeval_C]
        have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
        have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
        exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
          isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
            Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                            rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
      | succ m ih =>
        intro q hdeg hq0
        by_cases h0 : q.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 ⊢
          rw [Polynomial.aeval_C]
          have hc0 : q.coeff 0 ≠ 0 := fun h0' => hq0 (by rw [h0', map_zero])
          have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
            (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
          exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
            isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
              Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                              rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
        · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (fun hd0 =>
            h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le))
          obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hc
          have hq₁0 : q₁ ≠ 0 := fun h => hq0 (by simp [hq₁, h])
          have hdeg₁ : q₁.natDegree ≤ m := by
            have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq₁0
            rw [← hq₁, Polynomial.natDegree_X_sub_C] at hmul; omega
          have hzc0 : zk - algebraMap C K c ≠ 0 := fun h => hzk_nc ⟨c, (sub_eq_zero.mp h).symm⟩
          have hq₁K : Polynomial.aeval (R := C) zk q₁ ≠ 0 := fun h =>
            hq₁0 (aeval_injective_of_notMem_range hzk_nc (h.trans (map_zero _).symm))
          rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            ordVal_mul S D hzc0 hq₁K, hzk_sub_ord0 c, ih q₁ hdeg₁ hq₁0, zero_add]
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : Polynomial.aeval (R := C) zk b ≠ 0 := fun h =>
      hb0 (aeval_injective_of_notMem_range hzk_nc (h.trans (map_zero _).symm))
    have hbinv : (Polynomial.aeval (R := C) zk b)⁻¹ ∈ D.1 :=
      (dvrOrd_nonneg_iff D.1 (inv_ne_zero hbK)).mp (by
        change 0 ≤ S.ordVal D (Polynomial.aeval (R := C) zk b)⁻¹
        rw [ordVal_inv S D hbK, hpoly_ord0 b.natDegree b le_rfl hb0, neg_zero])
    change φz (algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b) ∈ D.1
    rw [map_div₀, ratFuncHomOfTrans_algebraMap_poly, ratFuncHomOfTrans_algebraMap_poly, div_eq_mul_inv]
    exact D.1.mul_mem (hpoly_in a) hbinv
  have hC_E : ∀ c : C, algebraMap C K c ∈ E := fun c => ⟨algebraMap C (RatFunc C) c, φz.commutes c⟩
  have hD₂_E : ∀ a ∈ E, derX C K a = 0 := by rintro _ ⟨r, rfl⟩; exact (derZ_and_derX_ratFuncZ r).2
  have hD₁_E : ∀ a ∈ E, derZ C K a ∈ E := by
    rintro _ ⟨r, rfl⟩; exact ⟨derRatFuncX C r, (derZ_and_derX_ratFuncZ r).1.symm⟩
  have hx_E : ∃ x ∈ E, derZ C K x = 1 :=
    ⟨zk, ⟨RatFunc.X, ratFuncHomOfTrans_X hzk_nc⟩, derZ_z0⟩
  have hsep_res :
      let _ : Algebra E (IsLocalRing.ResidueField D.1) :=
        ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2))).toAlgebra
      Algebra.IsSeparable E (IsLocalRing.ResidueField D.1) :=
    insep_residue_separable_over_E S htame hnoX D hD v₀ hv hp_irred hp_gen hpc_not_mem hE_D
  have hp_mem_D : polyHomX C K p ∈ D.1 := by
    change polyHomX C K p ∈ dvrValuationSubring D.1
    rw [hsub]
    change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p) ≤ 1
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
      (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
    exact v₀.valuation_le_one _
  let t₀ : D.1 := ⟨polyHomX C K p, hp_mem_D⟩
  have hord_t₀ : S.ordVal D t₀.1 = (e : ℤ) := by
    rw [horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ t₀.1, hv]
    let p_spec : IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)) :=
      ⟨v₀.asIdeal.under (Polynomial (RatFunc C)), inferInstance, by
        rw [hp_gen]; intro h0; exact hp_irred.ne_zero (Ideal.span_singleton_eq_bot.mp h0)⟩
    have : v₀.asIdeal.LiesOver p_spec.asIdeal := ⟨rfl⟩
    have hval_p : p_spec.intValuation p = WithZero.exp (-1 : ℤ) :=
      intValuation_prime_gen p_spec hp_irred.ne_zero hp_gen
    have hval_t₀ : v₀.valuation (FiberX C K) (toFX C K t₀.1) = WithZero.exp (-(e : ℤ)) := by
      change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p) = _
      rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (FiberX C K),
        ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
          (A := Polynomial (RatFunc C)) (K := RatFunc (RatFunc C)) (L := FiberX C K) p_spec v₀,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval_p, ← WithZero.exp_nsmul]
      simp [e]
    have ht₀F : toFX C K t₀.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_t₀; exact WithZero.zero_ne_coe hval_t₀
    unfold CurveRR7000.Place.ord; rw [ite_eq_right ht₀F]
    change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K t₀.1)) = _
    rw [hval_t₀, WithZero.log_exp, neg_neg]
  have ht₀0 : t₀ ≠ 0 := fun h0 => by
    have h1 : S.ordVal D t₀.1 = 0 := by
      rw [show t₀.1 = 0 from congr_arg Subtype.val h0]; unfold SmoothProjSurface.ordVal; exact dvrOrd_zero D.1
    omega
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
  obtain ⟨u, hu_eq⟩ := exists_unit_mul_pow_of_ordVal S D hπ ht₀0 hord_t₀
  have hD₂_t₀ : derX C K t₀.1 = polyHomX C K (polyCoeffDer (derRatFuncX C) p) := derX_polyHomX p
  have hD₂_t₀_ne0 : derX C K t₀.1 ≠ 0 := by
    rw [hD₂_t₀]
    exact (map_ne_zero_iff (polyHomX C K) polyHomX_injective).mpr hpc_ne0
  have hD₂_t₀_ord : S.ordVal D (derX C K t₀.1) = 0 := by
    rw [horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ (derX C K t₀.1), hv]
    have hnot_Ofin : algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K))
        (polyCoeffDer (derRatFuncX C) p) ∉ v₀.asIdeal := hpc_not_mem
    have hval1 : v₀.valuation (FiberX C K) (toFX C K (derX C K t₀.1)) = 1 := by
      rw [hD₂_t₀, toFX_polyHomX]
      rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
        (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K),
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact v₀.intValuation_eq_one_iff.mpr hnot_Ofin
    have hDF : toFX C K (derX C K t₀.1) ≠ 0 :=
      (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hD₂_t₀_ne0
    unfold CurveRR7000.Place.ord; rw [ite_eq_right hDF]
    change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K (derX C K t₀.1))) = 0
    rw [hval1, ← WithZero.exp_zero, WithZero.log_exp, neg_zero]
  obtain ⟨P, hPD⟩ := D.exists_closedPt_onDiv
  obtain ⟨u₀, v₀_p, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hjac := ordVal_jac_of_tame_dvr S hPD hmax (derZ C K) (derX C K) (-1) (Or.inr rfl)
    (fun a b => by unfold jac; ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
    he_pos (cast_nat_ne_zero_of_tame htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
  have hX0 := ((isHorizX_iff S D).mp hD).1
  have hz_nn : 0 ≤ S.ordVal D (algebraMap (K0Field C) K (K0Field.z0 C)) :=
    (dvrOrd_nonneg_iff D.1 (fun h0 => hzk_nc ⟨0, by rw [map_zero]; exact h0.symm⟩)).mpr hzk_in
  rw [differentDiv_apply, canonicalDiv_eq_neg_ordVal_jac S hPD hmax, hjac,
    poleDivX_apply, hX0, neg_zero, max_self, poleDivZ_apply, max_eq_left (by omega)]
  change -(0 - ((e : ℤ) - 1)) + 2 * 0 + 2 * 0 = (e : ℤ) - 1
  ring
theorem differentDiv_apply_horiz(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D):
  differentDiv S D =
   CurveRR7000.diffDiv (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩):=by
 have htame_rf:ringChar (RatFunc C)=0 ∨
   Module.finrank (RatFunc (RatFunc C)) (FiberX C K)<ringChar (RatFunc C):=by
  rw[FiberX.ringChar_ratFunc C,FiberX.finrank_eq C K];exact htame
 rw[CurveRR7000.tame_diffDiv_apply (RatFunc C) (FiberX C K) htame_rf]
 cases hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩ with
 | inr w₀=>exact differentDiv_apply_horiz_inf S htame hnoX D hD w₀ hv
 | inl v₀=>
  have hunder_ne:v₀.asIdeal.under (Polynomial (RatFunc C))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (RatFunc C)) (FiberX C K)
   exact v₀.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  obtain⟨g,hg⟩:=IsPrincipalIdealRing.principal (v₀.asIdeal.under (Polynomial (RatFunc C)))
  have hg_span:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({g}:Set (Polynomial (RatFunc C))):=by
   simpa[Ideal.submodule_span_eq] using hg
  have hg0:g≠0:=fun h0=>hunder_ne (by rw[hg_span,h0,Ideal.span_singleton_zero])
  let p:Polynomial (RatFunc C):=Polynomial.C (g.leadingCoeff)⁻¹*g
  have hp_mon:p.Monic:=Polynomial.monic_mul_leadingCoeff_inv hg0 |> fun h=>by
   dsimp only[p];rwa[mul_comm]
  have hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))):=by
   rw[hg_span]
   apply le_antisymm
   · rw[Ideal.span_singleton_le_span_singleton]
     refine⟨Polynomial.C g.leadingCoeff, ?_⟩
     dsimp only[p]
     rw[mul_comm (Polynomial.C (g.leadingCoeff)⁻¹*g), ←mul_assoc, ←Polynomial.C_mul,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0),map_one,one_mul]
   · rw[Ideal.span_singleton_le_span_singleton]
     exact⟨Polynomial.C (g.leadingCoeff)⁻¹,by dsimp only[p];ring⟩
  have hp_irred:Irreducible p:=by
   have hp_prime:Prime p:=by
    rw[←Ideal.span_singleton_prime hp_mon.ne_zero, ←hp_gen];infer_instance
   exact hp_prime.irreducible
  by_cases hder:p.derivative≠0
  · exact differentDiv_apply_horiz_fin_sep S htame hnoX D hD v₀ hv hp_irred hp_gen hder
  · push Not at hder
    exact differentDiv_apply_horiz_fin_insep S htame hnoX D hD v₀ hv hp_mon hp_irred hp_gen hder
theorem inter_differentDiv_poleDivX(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C))):
  inter S (differentDiv S) (poleDivX S) =
   CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
    (CurveRR7000.diffDiv (RatFunc C) (FiberX C K)):=
 inter_div_poleDivX_eq_curve_deg S hnoX (differentDiv S)
  (CurveRR7000.diffDiv (RatFunc C) (FiberX C K))
  (fun D hD=>differentDiv_apply_horiz S htame hnoX D hD)
theorem inter_differentDiv_poleDivZ(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoZ:NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C))):
  inter S (differentDiv S) (poleDivZ S) =
   CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
    (CurveRR7000.diffDiv (RatFunc C) (FiberZ C K)):=by
 have htame_sw:ringChar C=0∨Module.finrank (K0Field C) (SwapK C K)<ringChar C:=by
  rw[(SwapK.finrank_eq C K).2];exact htame
 have hnoX_sw:NoBasePt (SwapK.toSwap S) (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C)):=by
  intro P
  rw[SwapK.algebraMap_X0 C K]
  exact hnoZ P
 have h:=inter_differentDiv_poleDivX (C:=C) (K:=SwapK C K) (SwapK.toSwap S) htame_sw hnoX_sw
 have hdiff_sw:differentDiv (SwapK.toSwap S)=differentDiv S:=by
  unfold differentDiv
  rw[SwapK.canonicalDiv_eq C K S,SwapK.poleDivX_eq C K S,SwapK.poleDivZ_eq C K S]
  abel
 have hpx_sw:poleDivX (SwapK.toSwap S)=poleDivZ S:=SwapK.poleDivX_eq C K S
 rw[hdiff_sw,hpx_sw] at h
 exact h
end HorizontalDifferent
section MasterTheorem
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
theorem exists_tame_jung_resolution
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C):
  ∃S:SmoothProjSurface C K,
   let A:=poleDivX S
   let B:=poleDivZ S
   let R:=differentDiv S
   (0≤R) ∧
   (inter S A A=0) ∧
   (inter S B B=0) ∧
   (inter S A B=(Module.finrank (K0Field C) K:ℤ)) ∧
   (∀D:S.toProjModel.PrimeDiv,0≤ inter S A (Finsupp.single D 1)) ∧
   (∀D:S.toProjModel.PrimeDiv,0≤ inter S B (Finsupp.single D 1)) ∧
   (inter S R A =
    CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
     (CurveRR7000.diffDiv (RatFunc C) (FiberX C K))) ∧
   (inter S R B =
    CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
     (CurveRR7000.diffDiv (RatFunc C) (FiberZ C K))) ∧
   NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)) ∧
   NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C)):=by
 obtain⟨Y,hdomY,S,hdomS⟩:=exists_smooth_resolution_of_tame_cover (C:=C) (K:=K) htame
 obtain⟨hnoX,hnoZ⟩:=nq6o hdomY hdomS
 have hXk_nc:algebraMap (K0Field C) K (K0Field.X0 C)∉Set.range (algebraMap C K):=Xk_notMem_range
 have hzk_nc:algebraMap (K0Field C) K (K0Field.z0 C)∉Set.range (algebraMap C K):=zk_notMem_range
 have hXk0:algebraMap (K0Field C) K (K0Field.X0 C)≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
 have hzk0:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=fun h0=>hzk_nc ⟨0,by rw[map_zero,h0]⟩
 refine⟨S,differentDiv_nonneg S, ?_, ?_,inter_poleDivX_poleDivZ S hnoX, ?_, ?_,
  inter_differentDiv_poleDivX S htame hnoX,inter_differentDiv_poleDivZ S htame hnoZ,hnoX,hnoZ⟩
 · rw[←poleDiv_X0_eq S];exact inter_poleDiv_self_eq_zero S hXk0 hnoX
 · rw[←poleDiv_z0_eq S];exact inter_poleDiv_self_eq_zero S hzk0 hnoZ
 · intro D;rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S hXk_nc D
 · intro D;rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S hzk_nc D
end MasterTheorem
end TameJung7000
end
