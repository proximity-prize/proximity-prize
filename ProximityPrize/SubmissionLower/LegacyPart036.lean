-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart035
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Filtration
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace gfn
set_option autoImplicit false
open IsLocalRing k4t gfm
open scoped Classical
section k76
def k74(C:Type*)[Field C]:Type _:=
 RatFunc (RatFunc C)
namespace k74
variable(C:Type*)[Field C]
noncomputable instance instField:Field (k74 C):=
 inferInstanceAs (Field (RatFunc (RatFunc C)))
noncomputable instance k8u:Algebra (RatFunc C) (k74 C):=
 inferInstanceAs (Algebra (RatFunc C) (RatFunc (RatFunc C)))
noncomputable instance k8t:Algebra C (k74 C):=
 ((algebraMap (RatFunc C) (k74 C)).comp (algebraMap C (RatFunc C))).toAlgebra
instance instIsScalarTower:IsScalarTower C (RatFunc C) (k74 C):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
noncomputable def k8k:k74 C ≃ₐ[RatFunc C] RatFunc (RatFunc C):=
 AlgEquiv.refl
noncomputable def X0:k74 C:=
 algebraMap (RatFunc C) (k74 C) (k7W C)
noncomputable def z0:k74 C:=
 (k8k C).symm (k7W (RatFunc C))
lemma k78:X0 C≠0:=by
 unfold X0
 rw[map_ne_zero_iff _ (algebraMap (RatFunc C) (k74 C)).injective]
 exact(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial C) (RatFunc C))).mpr
  Polynomial.X_ne_zero
lemma k8S:z0 C≠0:=by
 unfold z0
 rw[map_ne_zero_iff _ (k8k C).symm.injective]
 exact(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc C))
  (RatFunc (RatFunc C)))).mpr Polynomial.X_ne_zero
end k74
noncomputable def k8l{C K:Type*} [Field C][Field K][Algebra C K](u v:K):
  Polynomial (Polynomial C) →ₐ[C] K:=
 { Polynomial.eval₂RingHom (Polynomial.aeval (R:=C) u).toRingHom v with
   commutes':=fun c=>by
    change Polynomial.eval₂ (Polynomial.aeval (R:=C) u).toRingHom v (Polynomial.C (Polynomial.C c)) =
     algebraMap C K c
    rw[Polynomial.eval₂_C]
    exact Polynomial.aeval_C u c }
lemma k8m{C K:Type*} [Field C][Field K][Algebra C K](u v:K)(p:Polynomial C):
  k8l u v (Polynomial.C p)=Polynomial.aeval u p:=by
 change Polynomial.eval₂ (Polynomial.aeval (R:=C) u).toRingHom v (Polynomial.C p)=_
 rw[Polynomial.eval₂_C];rfl
lemma k8o{C K:Type*} [Field C][Field K][Algebra C K](u v:K):
  k8l (C:=C) u v Polynomial.X=v:=by
 change Polynomial.eval₂ (Polynomial.aeval (R:=C) u).toRingHom v Polynomial.X=v
 exact Polynomial.eval₂_X _ _
lemma k8n{C K:Type*} [Field C][Field K][Algebra C K](u v:K):
  k8l (C:=C) u v (Polynomial.C Polynomial.X)=u:=by
 rw[k8m,Polynomial.aeval_X]
lemma k79{R L:Type*} [CommRing R][Nontrivial R][Field L][Algebra R L]
  {t:L}(ht_inj:Function.Injective (Polynomial.aeval (R:=R) t)):
  Function.Injective (Polynomial.aeval (R:=R) t⁻¹):=by
 have ht0:t≠0:=fun h0=>Polynomial.X_ne_zero (ht_inj (by simp[h0]))
 rw[RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
 intro f hf
 rw[RingHom.mem_ker] at hf
 rw[Ideal.mem_bot]
 by_contra hf0
 let d:=f.natDegree
 let g:Polynomial R:= ∑k∈Finset.range (d+1),Polynomial.monomial (d-k) (f.coeff k)
 have hg_eval:Polynomial.aeval t g=0:=by
  have hmul:t^d*Polynomial.aeval t⁻¹ f=Polynomial.aeval t g:=by
   rw[Polynomial.aeval_eq_sum_range,Finset.mul_sum]
   dsimp only[g]
   rw[map_sum]
   refine Finset.sum_congr rfl fun k hk=> ?_
   have hkle:k≤d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
   rw[Algebra.smul_def,Polynomial.aeval_monomial]
   have hpow:t^d*(t⁻¹)^k=t^(d-k):=by
    rw[inv_pow, ←div_eq_mul_inv,div_eq_iff (pow_ne_zero k ht0), ←pow_add,
     Nat.sub_add_cancel hkle]
   calc t^d*(algebraMap R L (f.coeff k)*(t⁻¹)^k)
     = algebraMap R L (f.coeff k)*(t^d*(t⁻¹)^k):=by ring
    _=algebraMap R L (f.coeff k)*t^(d-k):=by rw[hpow]
  rw[←hmul,hf,mul_zero]
 have hg0:g=0:=ht_inj (hg_eval.trans (map_zero _).symm)
 have hcoeff0:g.coeff 0=0:=by rw[hg0,Polynomial.coeff_zero]
 have hsum_c:g.coeff 0= ∑k∈Finset.range (d+1),(Polynomial.monomial (d-k) (f.coeff k)).coeff 0:=
  map_sum (Polynomial.lcoeff R 0) _ _
 rw[hsum_c] at hcoeff0
 rw[Finset.sum_eq_single d (fun k hk hkd=>by
  have hlt:k<d:=by have:=Finset.mem_range.mp hk;omega
  simp[Polynomial.coeff_monomial,show d-k≠0 by omega])
  (fun h=>absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h),
  Nat.sub_self,Polynomial.coeff_monomial_same] at hcoeff0
 exact Polynomial.leadingCoeff_ne_zero.mpr hf0 hcoeff0
lemma k8q{C K:Type*} [Field C][Field K][Algebra C K]
  {u v:K}(hu_inj:Function.Injective (Polynomial.aeval (R:=C) u))
  (hv_trans:∀q:Polynomial (Polynomial C),k8l (C:=C) u v q=0 →
   ∀k:ℕ,Polynomial.aeval (R:=C) u (q.coeff k)=0):
  Function.Injective (k8l (C:=C) u v):=by
 rw[RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
 intro q hq
 rw[RingHom.mem_ker] at hq
 rw[Ideal.mem_bot]
 exact AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k=>hu_inj ((hv_trans q hq k).trans (map_zero _).symm))
lemma k8p(C:Type*)[Field C](bX bz:Bool):
  Function.Injective (k8l (C:=C)
   (if bX then (k74.X0 C)⁻¹ else k74.X0 C)
   (if bz then (k74.z0 C)⁻¹ else k74.z0 C)):=by
 let u:k74 C:=if bX then (k74.X0 C)⁻¹ else k74.X0 C
 let v:k74 C:=if bz then (k74.z0 C)⁻¹ else k74.z0 C
 have hX0_inj:Function.Injective (Polynomial.aeval (R:=C) (k74.X0 C)):=by
  have heq:(Polynomial.aeval (R:=C) (k74.X0 C)).toRingHom =
    (algebraMap (RatFunc C) (k74 C)).comp (algebraMap (Polynomial C) (RatFunc C)):=by
   apply Polynomial.ringHom_ext
   · intro c
     simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C]
     exact IsScalarTower.algebraMap_apply C (RatFunc C) (k74 C) c
   · simp[k74.X0,k7W]
  have hfun:(Polynomial.aeval (R:=C) (k74.X0 C):Polynomial C→k74 C) =
    fun p=>algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) p):=
   congr_arg DFunLike.coe heq
  rw[hfun]
  exact(algebraMap (RatFunc C) (k74 C)).injective.comp
   (IsFractionRing.injective (Polynomial C) (RatFunc C))
 have hu_inj:Function.Injective (Polynomial.aeval (R:=C) u):=by
  cases bX
  · exact hX0_inj
  · exact k79 hX0_inj
 have hz0_inj:Function.Injective (Polynomial.aeval (R:=RatFunc C) (k74.z0 C)):=by
  have heq:(Polynomial.aeval (R:=RatFunc C) (k74.z0 C)).toRingHom =
    (k74.k8k C).symm.toRingHom.comp
     (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C))):=by
   apply Polynomial.ringHom_ext
   · intro r
     simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C]
     rfl
   · simp[k74.z0,k7W]
  have hfun:(Polynomial.aeval (R:=RatFunc C) (k74.z0 C):Polynomial (RatFunc C)→k74 C) =
    fun p=>(k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) p):=
   congr_arg DFunLike.coe heq
  rw[hfun]
  exact(k74.k8k C).symm.injective.comp
   (IsFractionRing.injective (Polynomial (RatFunc C)) (RatFunc (RatFunc C)))
 have hv_inj:Function.Injective (Polynomial.aeval (R:=RatFunc C) v):=by
  cases bz
  · exact hz0_inj
  · exact k79 hz0_inj
 let uF:RatFunc C:=if bX then (k7W C)⁻¹ else k7W C
 have hu_eq:u=algebraMap (RatFunc C) (k74 C) uF:=by
  cases bX
  · rfl
  · simp[u,uF,k74.X0,map_inv₀]
 have hcompat:∀q:Polynomial (Polynomial C),
   k8l u v q=Polynomial.aeval v (q.map (Polynomial.aeval (R:=C) uF).toRingHom):=by
  intro q
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,Polynomial.map_add,map_add,h₁,h₂]
  | monomial n p=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,k8m,k8o,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
   congr 1
   have h1:∀f:Polynomial C,Polynomial.aeval u f =
     algebraMap (RatFunc C) (k74 C) (Polynomial.aeval uF f):=fun f=>by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂=>rw[map_add,map_add,map_add,ih₁,ih₂]
    | monomial m c=>
     rw[Polynomial.aeval_monomial,Polynomial.aeval_monomial,map_mul,map_pow, ←hu_eq,
      ←IsScalarTower.algebraMap_apply C (RatFunc C) (k74 C)]
   exact h1 p
 refine k8q hu_inj fun q hq k=> ?_
 rw[hcompat q] at hq
 have hmap0:q.map (Polynomial.aeval (R:=C) uF).toRingHom=0:=
  hv_inj (hq.trans (map_zero _).symm)
 have hck:Polynomial.aeval uF (q.coeff k)=0:=by
  simpa[Polynomial.coeff_map] using congr_arg (fun p:Polynomial (RatFunc C)=>p.coeff k) hmap0
 have h1:∀f:Polynomial C,Polynomial.aeval u f =
   algebraMap (RatFunc C) (k74 C) (Polynomial.aeval uF f):=fun f=>by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂=>rw[map_add,map_add,map_add,ih₁,ih₂]
  | monomial m c=>
   rw[Polynomial.aeval_monomial,Polynomial.aeval_monomial,map_mul,map_pow, ←hu_eq,
    ←IsScalarTower.algebraMap_apply C (RatFunc C) (k74 C)]
 rw[h1,hck,map_zero]
theorem k8w{C K:Type*} [Field C][IsAlgClosed C]
  [Field K][Algebra C K](A:Subalgebra C K)
  (e:Polynomial (Polynomial C) ≃ₐ[C] A)(m:Ideal A) [m.IsMaximal]:
  k4t.k4s (k7A A m):=by
 have hA_ft:Algebra.FiniteType C A:=by
  have:Algebra.FiniteType C (Polynomial (Polynomial C)):=
   Algebra.FiniteType.trans (R:=C) (S:=Polynomial C) inferInstance inferInstance
  exact Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
 have hA_noeth:IsNoetherianRing A:=Algebra.FiniteType.isNoetherianRing C A
 have hbij:=k7Y (C:=C) (A:=A) m
 let u₀:A:=e (Polynomial.C Polynomial.X)
 obtain⟨c,hc⟩:=hbij.2 (Ideal.Quotient.mk m u₀)
 let u:A:=u₀-algebraMap C A c
 have k8s:u∈m:=by
  have:Ideal.Quotient.mk m u=0:=by
   change Ideal.Quotient.mk m (u₀-algebraMap C A c)=0
   rw[map_sub]
   change Ideal.Quotient.mk m u₀-algebraMap C (A ⧸ m) c=0
   rw[hc,sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.mp this
 have hu_eq:e (Polynomial.C (Polynomial.X-Polynomial.C c))=u:=by
  rw[Polynomial.C_sub,map_sub]
  congr 1
  exact e.commutes c
 have hu_ne0:u≠0:=by
  rw[←hu_eq]
  intro h0
  have h1:=e.injective (h0.trans (map_zero e).symm)
  have h2:Polynomial.X-Polynomial.C c=(0:Polynomial C):=by
   have:=congr_arg (fun p:Polynomial (Polynomial C)=>p.coeff 0) h1
   simpa using this
  have h3:=congr_arg (fun p:Polynomial C=>p.coeff 1) h2
  simp at h3
 let ev_c:Polynomial (Polynomial C) →+* Polynomial C:=
  Polynomial.mapRingHom (Polynomial.evalRingHom c)
 have hev_surj:Function.Surjective ev_c:=fun g=>by
  refine⟨g.map Polynomial.C, ?_⟩
  ext k;simp[ev_c]
 have hker_ev:RingHom.ker ev_c=Ideal.span ({Polynomial.C (Polynomial.X-Polynomial.C c)}:
   Set (Polynomial (Polynomial C))):=by
  ext f
  simp only[RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro hf
    have hdiv:∀k:ℕ,(Polynomial.X-Polynomial.C c)∣f.coeff k:=fun k=>by
     have hk:(ev_c f).coeff k=0:=by rw[hf,Polynomial.coeff_zero]
     rw[show(ev_c f).coeff k=Polynomial.eval c (f.coeff k) from
      Polynomial.coeff_map (Polynomial.evalRingHom c) k] at hk
     exact Polynomial.dvd_iff_isRoot.mpr hk
    choose q hq using hdiv
    refine⟨∑k∈Finset.range (f.natDegree+1),Polynomial.monomial k (q k),
     AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k=> ?_)⟩
    change f.coeff k=(Polynomial.C (Polynomial.X-Polynomial.C c) *
     ∑j∈Finset.range (f.natDegree+1),Polynomial.monomial j (q j)).coeff k
    rw[Polynomial.coeff_C_mul]
    rw[show(∑j∈Finset.range (f.natDegree+1),Polynomial.monomial j (q j)).coeff k =
      ∑j∈Finset.range (f.natDegree+1),(Polynomial.monomial j (q j)).coeff k from
     map_sum (Polynomial.lcoeff _ k) _ _]
    by_cases hk:k<f.natDegree+1
    · rw[Finset.sum_eq_single k (fun j _ hj=>by simp[Polynomial.coeff_monomial,hj])
       (fun h=>absurd (Finset.mem_range.mpr hk) h),Polynomial.coeff_monomial_same]
      exact hq k
    · rw[Finset.sum_eq_zero (fun j hj=>by
       have:j≠k:=by have:=Finset.mem_range.mp hj;omega
       simp[Polynomial.coeff_monomial,this]),mul_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (p:=f) (Nat.lt_of_succ_le (not_lt.mp hk))
  · rintro ⟨g,rfl⟩
    ext k
    simp only[ev_c,Polynomial.coe_mapRingHom,Polynomial.coeff_map,Polynomial.coeff_C_mul,
     Polynomial.coeff_zero]
    change Polynomial.eval c ((Polynomial.X-Polynomial.C c)*g.coeff k)=0
    simp
 let ψ:A →+* Polynomial C:=ev_c.comp e.symm.toRingHom
 have hψ_surj:Function.Surjective ψ:=hev_surj.comp e.symm.surjective
 have hker_ψ:RingHom.ker ψ=Ideal.span ({u}:Set A):=by
  ext a
  change ev_c (e.symm a)=0↔a∈Ideal.span ({u}:Set A)
  have h1:ev_c (e.symm a)=0↔e.symm a∈Ideal.span ({Polynomial.C (Polynomial.X-Polynomial.C c)}:
    Set (Polynomial (Polynomial C))):=by rw[←hker_ev];rfl
  rw[h1,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g,hg⟩
    refine⟨e g, ?_⟩
    have:=congr_arg e hg
    rw[AlgEquiv.apply_symm_apply,map_mul,hu_eq] at this
    exact this
  · rintro ⟨g,rfl⟩
    refine⟨e.symm g, ?_⟩
    rw[map_mul, ←hu_eq,AlgEquiv.symm_apply_apply]
 let eQuot:(A ⧸ Ideal.span ({u}:Set A)) ≃+* Polynomial C:=
  (Ideal.quotEquivOfEq hker_ψ.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
 have hsm_loc:k4t.k4s (Localization.AtPrime m):=
  k4Y.k5L u hu_ne0 m k8s eQuot
 exact k4t.k4s.of_ringEquiv (k7B A m)
noncomputable def k76(C:Type*)[Field C]:ProjModel C (k74 C) where
 k7N:=3
 coords:= ![1,k74.X0 C,k74.z0 C,k74.X0 C*k74.z0 C]
 k6P:=by
  intro i;fin_cases i
  · exact one_ne_zero
  · exact k74.k78 C
  · exact k74.k8S C
  · exact mul_ne_zero (k74.k78 C) (k74.k8S C)
 k7u:=by
  let A0:Subalgebra C (k74 C):=
   Algebra.adjoin C (Set.range fun i:Fin 4=>
    (![1,k74.X0 C,k74.z0 C,k74.X0 C*k74.z0 C]:Fin 4→k74 C) i /
    (![1,k74.X0 C,k74.z0 C,k74.X0 C*k74.z0 C]:Fin 4→k74 C) 0)
  have hX0_mem:k74.X0 C∈A0:=by
   have:k74.X0 C/1∈A0:=Algebra.subset_adjoin ⟨1,rfl⟩
   simpa using this
  have hz0_mem:k74.z0 C∈A0:=by
   have:k74.z0 C/1∈A0:=Algebra.subset_adjoin ⟨2,rfl⟩
   simpa using this
  have hpoly_mem:∀p:Polynomial C,algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) p)∈A0:=by
   intro p
   induction p using Polynomial.induction_on' with
   | add p₁ p₂ h₁ h₂=>rw[map_add,map_add];exact A0.add_mem h₁ h₂
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    have hC:algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) (Polynomial.C c)) =
      algebraMap C (k74 C) c:=rfl
    rw[hC]
    exact A0.mul_mem (A0.algebraMap_mem c) (A0.pow_mem hX0_mem n)
  refine⟨⟨?_, ?_, ?_⟩⟩
  · intro s
    exact isUnit_iff_ne_zero.mpr fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
  · intro f
    obtain⟨⟨num,den⟩,hnd⟩:=IsLocalization.surj
     (nonZeroDivisors (Polynomial (RatFunc C))) (k74.k8k C f)
    have hclear:∀q:Polynomial (RatFunc C),
      ∃d:Polynomial C,d≠0 ∧
       algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d) *
        (k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q)∈A0:=by
     intro q
     induction q using Polynomial.induction_on' with
     | add q₁ q₂ h₁ h₂=>
      obtain⟨d₁,hd₁,hm₁⟩:=h₁
      obtain⟨d₂,hd₂,hm₂⟩:=h₂
      refine⟨d₁*d₂,mul_ne_zero hd₁ hd₂, ?_⟩
      rw[map_add,map_add,mul_add,map_mul,map_mul]
      have h1':algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
        algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
        (k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₁) =
        algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
        (algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
         (k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₁)):=by ring
      have h2':algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
        algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
        (k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₂) =
        algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
        (algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
         (k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₂)):=by ring
      rw[h1',h2']
      exact A0.add_mem (A0.mul_mem (hpoly_mem d₂) hm₁) (A0.mul_mem (hpoly_mem d₁) hm₂)
     | monomial n r=>
      obtain⟨⟨a,s⟩,hsr⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial C)) r
      refine⟨s.1,nonZeroDivisors.ne_zero s.2, ?_⟩
      rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
      have hC:(k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (Polynomial.C r)) =
        algebraMap (RatFunc C) (k74 C) r:=rfl
      have hX:(k74.k8k C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) Polynomial.X) =
        k74.z0 C:=rfl
      rw[hC,hX, ←mul_assoc, ←map_mul,mul_comm (algebraMap (Polynomial C) (RatFunc C) s.1),hsr]
      exact A0.mul_mem (hpoly_mem a) (A0.pow_mem hz0_mem n)
    obtain⟨d₁,hd₁,hm₁⟩:=hclear num
    obtain⟨d₂,hd₂,hm₂⟩:=hclear den.1
    let D:k74 C:=algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) (d₁*d₂))
    have hD0:D≠0:=(map_ne_zero_iff _ (algebraMap (RatFunc C) (k74 C)).injective).mpr
     ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial C) (RatFunc C))).mpr (mul_ne_zero hd₁ hd₂))
    have hnum_mem:D*(k74.k8k C).symm
      (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num)∈A0:=by
     have:D*(k74.k8k C).symm
       (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num) =
       algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
       (algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
        (k74.k8k C).symm
         (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num)):=by
      simp only[D,map_mul];ring
     rw[this];exact A0.mul_mem (hpoly_mem d₂) hm₁
    have hden_mem:D*(k74.k8k C).symm
      (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)∈A0:=by
     have:D*(k74.k8k C).symm
       (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1) =
       algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
       (algebraMap (RatFunc C) (k74 C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
        (k74.k8k C).symm
         (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)):=by
      simp only[D,map_mul];ring
     rw[this];exact A0.mul_mem (hpoly_mem d₁) hm₂
    have hden_ne0:(⟨D*(k74.k8k C).symm
      (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1),hden_mem⟩:A0) ∈
      nonZeroDivisors A0:=
     mem_nonZeroDivisors_of_ne_zero fun h0=>by
      have h1:D*(k74.k8k C).symm
        (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)=0:=
       congr_arg Subtype.val h0
      have hden0:(k74.k8k C).symm
        (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)≠0:=
       (map_ne_zero_iff _ (k74.k8k C).symm.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc C))
         (RatFunc (RatFunc C)))).mpr (nonZeroDivisors.ne_zero den.2))
      exact mul_ne_zero hD0 hden0 h1
    refine⟨(⟨_,hnum_mem⟩,⟨⟨_,hden_mem⟩,hden_ne0⟩), ?_⟩
    change f*(D*(k74.k8k C).symm
     (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)) =
     D*(k74.k8k C).symm
      (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num)
    have hnd':=congr_arg (k74.k8k C).symm hnd
    rw[map_mul,AlgEquiv.symm_apply_apply] at hnd'
    calc f*(D*(k74.k8k C).symm
       (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1))
      = D*(f*(k74.k8k C).symm
        (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)):=by ring
     _=_:=by rw[hnd']
  · intro x y h
    exact⟨1,by simp[Subtype.ext h]⟩
noncomputable def k77(C:Type*)[Field C](j:Fin 4):
  Polynomial (Polynomial C) ≃ₐ[C] (k76 C).k6K j:=by
 let bX:Bool:=j == 1 || j == 3
 let bz:Bool:=j == 2 || j == 3
 let u:k74 C:=if bX then (k74.X0 C)⁻¹ else k74.X0 C
 let v:k74 C:=if bz then (k74.z0 C)⁻¹ else k74.z0 C
 have hX0:=k74.k78 C
 have hz0:=k74.k8S C
 have k8s:u∈(k76 C).k6K j:=by
  fin_cases j
  · change k74.X0 C∈(k76 C).k6K 0
    have h:=(k76 C).k7X 1 0
    have heq:(k76 C).coords 1/(k76 C).coords 0=k74.X0 C:=by
     change k74.X0 C/1=k74.X0 C;ring
    exact heq ▸ h
  · change (k74.X0 C)⁻¹∈(k76 C).k6K 1
    have h:=(k76 C).k7X 0 1
    have heq:(k76 C).coords 0/(k76 C).coords 1=(k74.X0 C)⁻¹:=by
     change 1/k74.X0 C=(k74.X0 C)⁻¹;exact one_div _
    exact heq ▸ h
  · change k74.X0 C∈(k76 C).k6K 2
    have h:=(k76 C).k7X 3 2
    have heq:(k76 C).coords 3/(k76 C).coords 2=k74.X0 C:=by
     change k74.X0 C*k74.z0 C/k74.z0 C=k74.X0 C;field_simp [hz0]
    exact heq ▸ h
  · change (k74.X0 C)⁻¹∈(k76 C).k6K 3
    have h:=(k76 C).k7X 2 3
    have heq:(k76 C).coords 2/(k76 C).coords 3=(k74.X0 C)⁻¹:=by
     change k74.z0 C/(k74.X0 C*k74.z0 C)=(k74.X0 C)⁻¹;field_simp [hX0,hz0]
    exact heq ▸ h
 have hv_mem:v∈(k76 C).k6K j:=by
  fin_cases j
  · change k74.z0 C∈(k76 C).k6K 0
    have h:=(k76 C).k7X 2 0
    have heq:(k76 C).coords 2/(k76 C).coords 0=k74.z0 C:=by
     change k74.z0 C/1=k74.z0 C;ring
    exact heq ▸ h
  · change k74.z0 C∈(k76 C).k6K 1
    have h:=(k76 C).k7X 3 1
    have heq:(k76 C).coords 3/(k76 C).coords 1=k74.z0 C:=by
     change k74.X0 C*k74.z0 C/k74.X0 C=k74.z0 C;field_simp [hX0]
    exact heq ▸ h
  · change (k74.z0 C)⁻¹∈(k76 C).k6K 2
    have h:=(k76 C).k7X 0 2
    have heq:(k76 C).coords 0/(k76 C).coords 2=(k74.z0 C)⁻¹:=by
     change 1/k74.z0 C=(k74.z0 C)⁻¹;exact one_div _
    exact heq ▸ h
  · change (k74.z0 C)⁻¹∈(k76 C).k6K 3
    have h:=(k76 C).k7X 1 3
    have heq:(k76 C).coords 1/(k76 C).coords 3=(k74.z0 C)⁻¹:=by
     change k74.X0 C/(k74.X0 C*k74.z0 C)=(k74.z0 C)⁻¹;field_simp [hX0,hz0]
    exact heq ▸ h
 let φ:Polynomial (Polynomial C) →ₐ[C] (k76 C).k6K j:=
  (k8l u v).codRestrict ((k76 C).k6K j) fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂=>rw[map_add];exact((k76 C).k6K j).add_mem h₁ h₂
   | monomial n p=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,k8m,k8o]
    refine((k76 C).k6K j).mul_mem ?_ (((k76 C).k6K j).pow_mem hv_mem n)
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂=>rw[map_add];exact((k76 C).k6K j).add_mem h₁ h₂
    | monomial m c=>
     rw[Polynomial.aeval_monomial]
     exact((k76 C).k6K j).mul_mem
      (((k76 C).k6K j).algebraMap_mem c)
      (((k76 C).k6K j).pow_mem k8s m)
 have hφ_inj:Function.Injective φ:=fun q₁ q₂ h=>
  k8p C bX bz (congr_arg Subtype.val h)
 have hφ_surj:Function.Surjective φ:=by
  rintro ⟨x,hx⟩
  suffices hx_rng:x∈(k8l u v).range by
   obtain⟨q,hq⟩:=hx_rng
   exact⟨q,Subtype.ext hq⟩
  have hle:(k76 C).k6K j≤(k8l u v).range:=by
   dsimp only[ProjModel.k6K]
   rw[Algebra.adjoin_le_iff]
   rintro _ ⟨i,rfl⟩
   have hu_rng:u∈(k8l (C:=C) u v).range:=⟨Polynomial.C Polynomial.X,k8n (C:=C) u v⟩
   have hv_rng:v∈(k8l (C:=C) u v).range:=⟨Polynomial.X,k8o (C:=C) u v⟩
   have h1_rng:(1:k74 C)∈(k8l (C:=C) u v).range:=(k8l (C:=C) u v).range.one_mem
   have hbX:bX=decide (j.1%2=1):=by fin_cases j<;>rfl
   have hbz:bz=decide (j.1/2=1):=by fin_cases j<;>rfl
   have hcoord:∀k:Fin 4,(k76 C).coords k =
     (if k.1%2=1 then k74.X0 C else 1)*(if k.1/2=1 then k74.z0 C else 1):=by
    intro k;fin_cases k<;>dsimp[k76]<;>ring
   dsimp only
   rw[hcoord i,hcoord j,mul_div_mul_comm]
   refine(k8l (C:=C) u v).range.mul_mem ?_ ?_
   · by_cases hi:i.1%2=1<;>by_cases hj:j.1%2=1
     · simp only[hi,hj, ↓reduceIte,div_self hX0];exact h1_rng
     · have hu_eq:u=k74.X0 C:=by simp[u,hbX,hj]
       simp only[hi,hj, ↓reduceIte,div_one];exact hu_eq ▸ hu_rng
     · have hu_eq:u=(k74.X0 C)⁻¹:=by simp[u,hbX,hj]
       simp only[hi,hj, ↓reduceIte,one_div];exact hu_eq ▸ hu_rng
     · simp only[hi,hj, ↓reduceIte,div_one];exact h1_rng
   · by_cases hi:i.1/2=1<;>by_cases hj:j.1/2=1
     · simp only[hi,hj, ↓reduceIte,div_self hz0];exact h1_rng
     · have aPv:v=k74.z0 C:=by simp[v,hbz,hj]
       simp only[hi,hj, ↓reduceIte,div_one];exact aPv ▸ hv_rng
     · have aPv:v=(k74.z0 C)⁻¹:=by simp[v,hbz,hj]
       simp only[hi,hj, ↓reduceIte,one_div];exact aPv ▸ hv_rng
     · simp only[hi,hj, ↓reduceIte,div_one];exact h1_rng
  exact hle hx
 exact AlgEquiv.ofBijective φ ⟨hφ_inj,hφ_surj⟩
noncomputable def k75(C:Type*)[Field C][IsAlgClosed C]:
  k6J C (k74 C) where
 toProjModel:=k76 C
 k71:=by
  intro P
  obtain⟨j,m,hm,hO⟩:=P.2
  have hsm:k4t.k4s
    (@k7A C (k74 C) _ _ _ ((k76 C).k6K j) m hm.isPrime):=
   @k8w C (k74 C) _ _ _ _ ((k76 C).k6K j)
    (k77 C j) m hm
  exact k4t.k4s.of_ringEquiv
   (Subalgebra.equivOfEq _ _ hO.symm).toRingEquiv
lemma k8v{C K:Type*} [Field C][Field K][Algebra C K]
  {R:Subalgebra C K} [IsLocalRing R]{x:K}(hx:x∈R)
  (hnot:(⟨x,hx⟩:R)∉maximalIdeal R):x⁻¹∈R:=by
 have hu:IsUnit (⟨x,hx⟩:R):=by
  by_contra hnu;exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 obtain⟨u,hu'⟩:=hu
 have h1:x*(u⁻¹:Rˣ).1.1=1:=
  congr_arg (fun z:R=>z.1)
   (show(⟨x,hx⟩:R)*(u⁻¹:Rˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
 have hx0:x≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
 have heq:x⁻¹=(u⁻¹:Rˣ).1.1:=by
  apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0,h1]
 exact heq ▸ (u⁻¹:Rˣ).1.2
end k76
section HomogBlowup
variable{C K:Type*} [Field C][Field K][Algebra C K]
def k73(S' S:ProjModel C K):Prop:=
 ∀P':S'.k6E, ∃P:S.k6E,P.1≤P'.1
lemma k73.refl(S:ProjModel C K):k73 S S:=
 fun P=>⟨P,le_rfl⟩
lemma k73.trans{S₂ S₁ S₀:ProjModel C K}
  (h₂₁:k73 S₂ S₁)(h₁₀:k73 S₁ S₀):k73 S₂ S₀:=fun P₂=>by
 obtain⟨P₁,h1⟩:=h₂₁ P₂
 obtain⟨P₀,h0⟩:=h₁₀ P₁
 exact⟨P₀,h0.trans h1⟩
lemma k8E[IsAlgClosed C]{S' S:ProjModel C K}
  {P':S'.k6E}{P₁ P₂:S.k6E}
  (h₁:P₁.1≤P'.1)(h₂:P₂.1≤P'.1):P₁=P₂:=by
 obtain⟨j₁,m₁,hm₁,hO₁⟩:=P₁.2
 obtain⟨j₂,m₂,hm₂,hO₂⟩:=P₂.2
 have hdom₁:=ProjModel.k6E.k7t P₁ P' h₁
 have hdom₂:=ProjModel.k6E.k7t P₂ P' h₂
 apply Subtype.ext
 rw[hO₁,hO₂]
 have hdom₁':letI:= @k7G C K _ _ _ (S.k6K j₁) m₁ hm₁.isPrime
   ProjModel.k6G (@k7A C K _ _ _ (S.k6K j₁) m₁ hm₁.isPrime) P'.1:=by
  obtain⟨hle,hm⟩:=hdom₁
  refine⟨hO₁ ▸ hle,fun x hx=> ?_⟩
  have hx':(⟨x.1,hO₁.symm ▸ x.2⟩:P₁.1)∈maximalIdeal P₁.1:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have hnu:¬ IsUnit x:=(@IsLocalRing.mem_maximalIdeal _ _
    (@k7G C K _ _ _ (S.k6K j₁) m₁ hm₁.isPrime) _).mp hx
   apply hnu
   obtain⟨u,hu'⟩:=hu
   refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₁ ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
   exact congr_arg (fun z:P₁.1=>z.1)
    (show(⟨x.1,hO₁.symm ▸ x.2⟩:P₁.1)*(u⁻¹:_).1=1 by rw[←hu'];exact Units.mul_inv u)
  exact hm _ hx'
 have hdom₂':letI:= @k7G C K _ _ _ (S.k6K j₂) m₂ hm₂.isPrime
   ProjModel.k6G (@k7A C K _ _ _ (S.k6K j₂) m₂ hm₂.isPrime) P'.1:=by
  obtain⟨hle,hm⟩:=hdom₂
  refine⟨hO₂ ▸ hle,fun x hx=> ?_⟩
  have hx':(⟨x.1,hO₂.symm ▸ x.2⟩:P₂.1)∈maximalIdeal P₂.1:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have hnu:¬ IsUnit x:=(@IsLocalRing.mem_maximalIdeal _ _
    (@k7G C K _ _ _ (S.k6K j₂) m₂ hm₂.isPrime) _).mp hx
   apply hnu
   obtain⟨u,hu'⟩:=hu
   refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₂ ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
   exact congr_arg (fun z:P₂.1=>z.1)
    (show(⟨x.1,hO₂.symm ▸ x.2⟩:P₂.1)*(u⁻¹:_).1=1 by rw[←hu'];exact Units.mul_inv u)
  exact hm _ hx'
 exact @ProjModel.k6O C K _ _ _ S P'.1 _ j₁ j₂ m₁ hm₁.isPrime
  m₂ hm₂.isPrime hdom₁' hdom₂'
noncomputable def k8B{S' S:ProjModel C K}(h:k73 S' S)
  (P':S'.k6E):S.k6E:=
 (h P').choose
lemma k8D{S' S:ProjModel C K}(h:k73 S' S)(P':S'.k6E):
  (k8B h P').1≤P'.1:=
 (h P').choose_spec
lemma k8C[IsAlgClosed C]{S' S:ProjModel C K}(h:k73 S' S)
  {P':S'.k6E}{P:S.k6E}(hle:P.1≤P'.1):
  k8B h P'=P:=
 k8E (k8D h P') hle
def k8a(N M:ℕ):
  Fin (N+1)×Fin (M+1) ≃ Fin (((N+1)*(M+1)-1)+1):=
 finProdFinEquiv.trans
  (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos M))).symm)
def k8b(S:ProjModel C K){M:ℕ}(h:Fin (M+1)→K)(hh:∀b,h b≠0):
  ProjModel C K:=
 let e:=k8a S.k7N M
 { k7N:=(S.k7N+1)*(M+1)-1
   coords:=fun k=>S.coords (e.symm k).1*h (e.symm k).2
   k6P:=fun k=>mul_ne_zero (S.k6P _) (hh _)
   k7u:=by
    let a₀:=(e.symm 0).1
    let b₀:=(e.symm 0).2
    let A':=Algebra.adjoin C (Set.range fun k=>
     (S.coords (e.symm k).1*h (e.symm k).2)/(S.coords a₀*h b₀))
    have hle:S.k6K a₀≤A':=by
     rw[ProjModel.k6K,Algebra.adjoin_le_iff]
     rintro _ ⟨i,rfl⟩
     have hmem:(S.coords (e.symm (e (i,b₀))).1*h (e.symm (e (i,b₀))).2) /
       (S.coords a₀*h b₀)∈A':=Algebra.subset_adjoin ⟨e (i,b₀),rfl⟩
     rw[Equiv.symm_apply_apply] at hmem
     have heq:(S.coords i*h b₀)/(S.coords a₀*h b₀)=S.coords i/S.coords a₀:=by
      field_simp [S.k6P a₀,hh b₀]
     change S.coords i/S.coords a₀∈A'
     rw[←heq];exact hmem
    have:IsFractionRing (S.k6K a₀) K:=S.k6M a₀
    refine⟨⟨?_, ?_, ?_⟩⟩
    · intro s;exact isUnit_iff_ne_zero.mpr fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    · intro z
      obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K a₀)) z
      have hs_nzd:(⟨s.1.1,hle s.1.2⟩:A')∈nonZeroDivisors A':=
       mem_nonZeroDivisors_of_ne_zero fun h0=>
        nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg (fun w:A'=>w.1) h0))
      exact⟨(⟨a.1,hle a.2⟩,⟨⟨s.1.1,hle s.1.2⟩,hs_nzd⟩),hzs⟩
    · intro x y h;exact⟨1,by simp[Subtype.ext h]⟩ }
abbrev k8c(S:ProjModel C K) {M:ℕ} (_h:Fin (M+1)→K) (_hh:∀b,_h b≠0):
  Fin (S.k7N+1)×Fin (M+1) ≃ Fin ((k8b S _h _hh).k7N+1):=
 k8a S.k7N M
lemma k8e(S:ProjModel C K){M:ℕ}(h:Fin (M+1)→K)(hh:∀b,h b≠0)
  (a:Fin (S.k7N+1))(b:Fin (M+1)):
  (k8b S h hh).coords (k8c S h hh (a,b))=S.coords a*h b:=by
 change S.coords ((k8a S.k7N M).symm (k8a S.k7N M (a,b))).1 *
  h ((k8a S.k7N M).symm (k8a S.k7N M (a,b))).2 =
  S.coords a*h b
 rw[Equiv.symm_apply_apply]
lemma k8d(S:ProjModel C K){M:ℕ}(h:Fin (M+1)→K)
  (hh:∀b,h b≠0)(a:Fin (S.k7N+1))(b:Fin (M+1)):
  S.k6K a≤(k8b S h hh).k6K (k8c S h hh (a,b)):=by
 dsimp only[ProjModel.k6K]
 rw[Algebra.adjoin_le_iff]
 rintro _ ⟨i,rfl⟩
 have hmem:=(k8b S h hh).k7X
  (k8c S h hh (i,b)) (k8c S h hh (a,b))
 rw[k8e,k8e] at hmem
 have heq:(S.coords i*h b)/(S.coords a*h b)=S.coords i/S.coords a:=by
  field_simp [S.k6P a,hh b]
 change S.coords i/S.coords a∈_
 rw[←heq];exact hmem
lemma k8h(S:ProjModel C K){M:ℕ}(h:Fin (M+1)→K)
  (hh:∀b,h b≠0)(a:Fin (S.k7N+1))(b₁ b₂:Fin (M+1)):
  h b₁/h b₂∈(k8b S h hh).k6K (k8c S h hh (a,b₂)):=by
 have hmem:=(k8b S h hh).k7X
  (k8c S h hh (a,b₁)) (k8c S h hh (a,b₂))
 rw[k8e,k8e] at hmem
 have heq:(S.coords a*h b₁)/(S.coords a*h b₂)=h b₁/h b₂:=by
  field_simp [S.k6P a,hh b₂]
 exact heq ▸ hmem
theorem k8f[IsAlgClosed C](S:ProjModel C K){M:ℕ}
  (h:Fin (M+1)→K)(hh:∀b,h b≠0):
  k73 (k8b S h hh) S:=by
 intro P'
 obtain⟨k,m',hm',hO'⟩:=P'.2
 let ab:=(k8c S h hh).symm k
 have hk:k=k8c S h hh ab:=(Equiv.apply_symm_apply _ k).symm
 have hleA:S.k6K ab.1≤P'.1:=by
  have h1:=k8d S h hh ab.1 ab.2
  rw[←hk] at h1
  exact h1.trans (hO'.symm ▸ k7z _ m')
 let m:Ideal (S.k6K ab.1):=
  (maximalIdeal P'.1).comap (Subalgebra.inclusion hleA).toRingHom
 have hm_max:m.IsMaximal:=by
  let evA:S.k6K ab.1 →ₐ[C] C:=P'.ev.comp (Subalgebra.inclusion hleA)
  have hker:RingHom.ker evA.toRingHom=m:=by
   ext a
   change P'.ev ⟨a.1,hleA a.2⟩=0↔(⟨a.1,hleA a.2⟩:P'.1)∈maximalIdeal P'.1
   exact ProjModel.k6E.k7c P' ⟨a.1,hleA a.2⟩
  have hsurj:Function.Surjective evA:=fun c=>⟨algebraMap C _ c,evA.commutes c⟩
  let eQ:(S.k6K ab.1 ⧸ m) ≃+* C:=
   (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient m |>.mpr
   (eQ.toMulEquiv.isField (Field.toIsField C))
 refine⟨⟨@k7A C K _ _ _ (S.k6K ab.1) m hm_max.isPrime,ab.1,m,hm_max,rfl⟩, ?_⟩
 rintro x ⟨a,s,hs,rfl⟩
 have hs_u:IsUnit (⟨s.1,hleA s.2⟩:P'.1):=by
  by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 obtain⟨u,hu⟩:=hs_u
 have hsinv:s.1⁻¹∈P'.1:=by
  have h1:s.1*(u⁻¹:P'.1ˣ).1.1=1:=
   congr_arg (fun z:P'.1=>z.1)
    (show(⟨s.1,hleA s.2⟩:P'.1)*(u⁻¹:P'.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
  have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
  have heq:s.1⁻¹=(u⁻¹:P'.1ˣ).1.1:=by
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
  exact heq ▸ (u⁻¹:P'.1ˣ).1.2
 rw[div_eq_mul_inv]
 exact P'.1.mul_mem (hleA a.2) hsinv
theorem k8g[IsAlgClosed C](S:ProjModel C K){M:ℕ}
  (h:Fin (M+1)→K)(hh:∀b,h b≠0)(P:S.k6E)
  (b₀:Fin (M+1))(hb₀:∀b:Fin (M+1),h b/h b₀∈P.1):
  (∀P':(k8b S h hh).k6E,P.1≤P'.1→ P'.1=P.1) ∧
  (∃P':(k8b S h hh).k6E,P'.1=P.1):=by
 obtain⟨a₀,m₀,hm₀,hO₀⟩:=P.2
 let k₀:=k8c S h hh (a₀,b₀)
 have hchart_le:(k8b S h hh).k6K k₀≤P.1:=by
  dsimp only[ProjModel.k6K]
  rw[Algebra.adjoin_le_iff]
  rintro _ ⟨k,rfl⟩
  let ab:=(k8c S h hh).symm k
  have hk:k=k8c S h hh ab:=(Equiv.apply_symm_apply _ k).symm
  dsimp only[k₀]
  rw[hk,k8e,k8e]
  have heq:(S.coords ab.1*h ab.2)/(S.coords a₀*h b₀) =
    (S.coords ab.1/S.coords a₀)*(h ab.2/h b₀):=by
   field_simp [S.k6P a₀,hh b₀]
  rw[heq]
  exact P.1.mul_mem (hO₀.symm ▸ k7z _ m₀ (S.k7X ab.1 a₀)) (hb₀ ab.2)
 let m':Ideal ((k8b S h hh).k6K k₀):=
  (maximalIdeal P.1).comap (Subalgebra.inclusion hchart_le).toRingHom
 have hm'_max:m'.IsMaximal:=by
  let evB:(k8b S h hh).k6K k₀ →ₐ[C] C:=
   P.ev.comp (Subalgebra.inclusion hchart_le)
  have hker:RingHom.ker evB.toRingHom=m':=by
   ext x;exact ProjModel.k6E.k7c P ⟨x.1,hchart_le x.2⟩
  have hsurj:Function.Surjective evB:=fun c=>⟨algebraMap C _ c,evB.commutes c⟩
  let eQ:((k8b S h hh).k6K k₀ ⧸ m') ≃+* C:=
   (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient m' |>.mpr
   (eQ.toMulEquiv.isField (Field.toIsField C))
 have hloc_eq: @k7A C K _ _ _ ((k8b S h hh).k6K k₀) m' hm'_max.isPrime=P.1:=by
  apply le_antisymm
  · rintro x ⟨a,s,hs,rfl⟩
    have hs_u:IsUnit (⟨s.1,hchart_le s.2⟩:P.1):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hs_u
    have hsinv:s.1⁻¹∈P.1:=by
     have h1:s.1*(u⁻¹:P.1ˣ).1.1=1:=
      congr_arg (fun z:P.1=>z.1)
       (show(⟨s.1,hchart_le s.2⟩:P.1)*(u⁻¹:P.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have heq:s.1⁻¹=(u⁻¹:P.1ˣ).1.1:=by
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
     exact heq ▸ (u⁻¹:P.1ˣ).1.2
    rw[div_eq_mul_inv];exact P.1.mul_mem (hchart_le a.2) hsinv
  · rw[hO₀]
    rintro x ⟨a,s,hs,rfl⟩
    have hA_le:=k8d S h hh a₀ b₀
    refine⟨⟨a.1,hA_le a.2⟩,⟨s.1,hA_le s.2⟩, ?_,rfl⟩
    intro hsm'
    have hnu:¬ IsUnit (⟨s.1,hchart_le (hA_le s.2)⟩:P.1):=
     (IsLocalRing.mem_maximalIdeal _).mp hsm'
    apply hs
    rw[k7L (S.k6K a₀) m₀ s]
    intro hu
    apply hnu
    obtain⟨u,hu'⟩:=hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₀.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
    exact congr_arg (fun z:k7A (S.k6K a₀) m₀=>z.1)
     (show(⟨s.1,k7z _ m₀ s.2⟩:k7A (S.k6K a₀) m₀)*(u⁻¹:_).1=1 by
      rw[←hu'];exact Units.mul_inv u)
 let P₀':(k8b S h hh).k6E:=
  ⟨@k7A C K _ _ _ ((k8b S h hh).k6K k₀) m' hm'_max.isPrime,
   k₀,m',hm'_max,rfl⟩
 refine⟨fun P' hle=> ?_,⟨P₀',hloc_eq⟩⟩
 have hP₀'_le:P₀'.1≤P'.1:=hloc_eq.le.trans hle
 have heq:P₀'=P':=k8E (h₁:=hP₀'_le) (h₂:=le_rfl)
 rw[←heq];exact hloc_eq
lemma k8I[IsAlgClosed C]
  (S:k6J C K)(P:S.toProjModel.k6E)
  (q:Ideal P.1) [q.IsPrime](hq_bot:q≠ ⊥)(hq_max:q≠maximalIdeal P.1):
  ∃D:S.toProjModel.gfg,P.k7O D∧D.1=k7A P.1 q:=by
 obtain⟨j,m,hm,hO⟩:=P.2
 have hleA:S.k6K j≤P.1:=hO.symm ▸ k7z (S.k6K j) m
 let p:Ideal (S.k6K j):=q.comap (Subalgebra.inclusion hleA).toRingHom
 have hp_prime:p.IsPrime:=Ideal.IsPrime.comap _
 let:Algebra (S.k6K j) P.1:=(Subalgebra.inclusion hleA).toRingHom.toAlgebra
 have hloc:IsLocalization.AtPrime P.1 m:=by
  refine⟨⟨?_, ?_, ?_⟩⟩
  · intro s
    have hs0:s.1.1≠0:=fun h0=>s.2 (by have:s.1=0:=Subtype.ext h0;rw[this];exact m.zero_mem)
    have hinv_mem:s.1.1⁻¹∈P.1:=hO.symm ▸ ⟨1,s.1,s.2,by simp⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨s.1.1⁻¹,hinv_mem⟩,Subtype.ext (mul_inv_cancel₀ hs0)⟩
  · intro x
    have hx:x.1∈ @k7A C K _ _ _ (S.k6K j) m hm.isPrime:=hO ▸ x.2
    obtain⟨a,s,hs,hxe⟩:=hx
    have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact m.zero_mem)
    refine⟨(a,⟨s,hs⟩),Subtype.ext ?_⟩
    change x.1*s.1=a.1;rw[hxe,div_mul_cancel₀ _ hs0]
  · intro x y h
    exact⟨1,by simp only[OneMemClass.coe_one,one_mul];exact Subtype.ext (congr_arg (fun z:P.1=>z.1) h)⟩
 have hdisj:Disjoint (m.primeCompl:Set (S.k6K j)) (p:Set (S.k6K j)):=
  IsLocalization.disjoint_under_iff m.primeCompl P.1 q |>.mpr (Ideal.IsPrime.ne_top ‹_›)
 have hmap:p.map (algebraMap (S.k6K j) P.1)=q:=
  IsLocalization.map_under m.primeCompl P.1 q
 have hp_bot:p≠ ⊥ := fun h0=>hq_bot (by rw[←hmap,h0,Ideal.map_bot])
 have hp_le_m:p≤ m:=fun a ha=>by
  by_contra hnot
  exact Set.disjoint_left.mp hdisj hnot ha
 have hp_nmax:¬ p.IsMaximal:=fun hpmax=>hq_max (by
  have hpm:p=m:=hpmax.eq_of_le hm.ne_top hp_le_m
  rw[←hmap,hpm]
  have hm_ne_top:m.map (algebraMap (S.k6K j) P.1)≠ ⊤ := by
   rw[←hpm,hmap];exact Ideal.IsPrime.ne_top ‹_›
  exact le_antisymm (IsLocalRing.le_maximalIdeal hm_ne_top) fun x hx=>by
   obtain⟨⟨a,s⟩,hxs⟩:=IsLocalization.surj m.primeCompl x
   have ha_m:a∈m:=by
    rw[k7L (S.k6K j) m]
    intro hu
    have hnu:¬ IsUnit x:=(IsLocalRing.mem_maximalIdeal _).mp hx
    apply hnu
    have hs_u:IsUnit (algebraMap (S.k6K j) P.1 s.1):=IsLocalization.map_units P.1 s
    have ha_u:IsUnit (algebraMap (S.k6K j) P.1 a):=by
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:k7A (S.k6K j) m=>z.1)
      (show(⟨a.1,k7z _ m a.2⟩:k7A (S.k6K j) m)*(u⁻¹:_).1=1 by
       rw[←hu'];exact Units.mul_inv u)
    rw[←hxs] at ha_u
    exact isUnit_of_mul_isUnit_left ha_u
   have hs_u:IsUnit (algebraMap (S.k6K j) P.1 s.1):=IsLocalization.map_units P.1 s
   obtain⟨us,hus⟩:=hs_u
   have hx_eq:x=(us⁻¹:P.1ˣ).1*algebraMap (S.k6K j) P.1 a:=by
    rw[←hxs,mul_comm x, ←mul_assoc, ←hus,Units.inv_mul,one_mul]
   rw[hx_eq]
   exact(Ideal.map _ m).mul_mem_left _ (Ideal.mem_map_of_mem _ ha_m))
 have hloc_eq:k7A (S.k6K j) p=k7A P.1 q:=by
  apply le_antisymm
  · rintro x ⟨a,s,hs,rfl⟩
    exact⟨⟨a.1,hleA a.2⟩,⟨s.1,hleA s.2⟩,hs,rfl⟩
  · rintro x ⟨a,s,hs,rfl⟩
    have hP_le:P.1≤k7A (S.k6K j) p:=by
     rw[hO]
     rintro y ⟨a₁,s₁,hs₁,rfl⟩
     exact⟨a₁,s₁,fun hsp=>hs₁ (hp_le_m hsp),rfl⟩
    have hs_inv:s.1⁻¹∈k7A (S.k6K j) p:=by
     obtain⟨⟨a₁,s₁⟩,hss₁⟩:=IsLocalization.surj m.primeCompl s
     have ha₁_not:a₁∉p:=by
      intro ha₁p
      have:algebraMap (S.k6K j) P.1 a₁∈q:=hmap ▸ Ideal.mem_map_of_mem _ ha₁p
      rw[←hss₁] at this
      rcases (‹q.IsPrime›.mem_or_mem this) with hsq | hs₁q
      · exact hs hsq
      · exact Set.disjoint_left.mp hdisj s₁.2 hs₁q
     refine⟨s₁.1,a₁,ha₁_not, ?_⟩
     have hss₁':s.1*s₁.1.1=a₁.1:=congr_arg (fun z:P.1=>z.1) hss₁
     have ha₁0:a₁.1≠0:=fun h0=>ha₁_not (by have:a₁=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact q.zero_mem)
     field_simp [ha₁0,hs0];linear_combination -hss₁'
    rw[div_eq_mul_inv]
    exact(k7A (S.k6K j) p).mul_mem (hP_le a.2) hs_inv
 refine⟨⟨k7A (S.k6K j) p,j,p,hp_prime,hp_bot,hp_nmax,rfl⟩, ?_,hloc_eq⟩
 change P.1≤k7A (S.k6K j) p
 rw[hloc_eq];exact k7z P.1 q
lemma k8H[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg)(h:P.k7O D):
  let q:Ideal P.1:=(maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom
  q.IsPrime∧q≠ ⊥ ∧ q≠maximalIdeal P.1∧D.1=k7A P.1 q:=by
 let q:Ideal P.1:=(maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom
 have hq_prime:q.IsPrime:=Ideal.IsPrime.comap _
 have hq_bot:q≠ ⊥ := by
  obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
  obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors P.1) ϖ.1
  have ha_q:a∈q:=by
   show(⟨a.1,h a.2⟩:D.1)∈maximalIdeal D.1
   have heq:(⟨a.1,h a.2⟩:D.1)=ϖ*⟨s.1.1,h s.1.2⟩:=Subtype.ext (by
    change a.1=ϖ.1*s.1.1;exact has.symm)
   rw[heq]
   exact(maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
  intro hbot
  rw[hbot,Ideal.mem_bot] at ha_q
  have has':ϖ.1*s.1.1=a.1:=has
  have h1:ϖ.1*s.1.1=0:=by rw[has'];exact congr_arg (fun z:P.1=>z.1) ha_q
  exact mul_ne_zero (fun h0=>hϖ.ne_zero (Subtype.ext h0))
   (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)) h1
 obtain⟨j,m,hm,hO⟩:=P.2
 have hleA:S.k6K j≤P.1:=hO.symm ▸ k7z (S.k6K j) m
 obtain⟨hp,_,hp_nmax,hD_eq⟩:=D.k7a j (hleA.trans h)
 have hq_max:q≠maximalIdeal P.1:=by
  intro hmax
  apply hp_nmax
  have hp_eq_m:(maximalIdeal D.1).comap (Subalgebra.inclusion (hleA.trans h)).toRingHom=m:=by
   ext a
   change (⟨a.1,h (hleA a.2)⟩:D.1)∈maximalIdeal D.1↔a∈m
   have h1:(⟨a.1,h (hleA a.2)⟩:D.1)∈maximalIdeal D.1↔(⟨a.1,hleA a.2⟩:P.1)∈q:=Iff.rfl
   rw[h1,hmax,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    @k7L C K _ _ _ (S.k6K j) m hm.isPrime a]
   constructor
   · intro hnu hu;apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z: @k7A C K _ _ _ (S.k6K j) m hm.isPrime=>z.1)
      (show(⟨a.1,k7z _ m a.2⟩: @k7A C K _ _ _ (S.k6K j) m hm.isPrime) *
       (u⁻¹:_).1=1 by rw[←hu'];exact Units.mul_inv u)
   · intro hnu hu;apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:P.1=>z.1)
      (show(⟨a.1,hleA a.2⟩:P.1)*(u⁻¹:_).1=1 by rw[←hu'];exact Units.mul_inv u)
  rw[hp_eq_m];exact hm
 have hD_loc:D.1=k7A P.1 q:=by
  apply le_antisymm
  · rw[hD_eq]
    rintro x ⟨a,s,hs,rfl⟩
    exact⟨⟨a.1,hleA a.2⟩,⟨s.1,hleA s.2⟩,hs,rfl⟩
  · rintro x ⟨a,s,hs,rfl⟩
    have hs_u:IsUnit (⟨s.1,h s.2⟩:D.1):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hs_u
    have hsinv:s.1⁻¹∈D.1:=by
     have h1:s.1*(u⁻¹:D.1ˣ).1.1=1:=
      congr_arg (fun z:D.1=>z.1)
       (show(⟨s.1,h s.2⟩:D.1)*(u⁻¹:D.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have heq:s.1⁻¹=(u⁻¹:D.1ˣ).1.1:=by
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
     exact heq ▸ (u⁻¹:D.1ˣ).1.2
    rw[div_eq_mul_inv];exact D.1.mul_mem (h a.2) hsinv
 exact⟨hq_prime,hq_bot,hq_max,hD_loc⟩
noncomputable def kZy[IsAlgClosed C](S:k6J C K)(P:S.toProjModel.k6E)
  (D:S.toProjModel.gfg):P.1:=
 if h:P.k7O D then
  have hq:=k8H S P D h
  have:((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrime:=hq.1
  have:((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrincipal:=
   k4t.k4s.k4B _ hq.2.1 hq.2.2.1
  Submodule.IsPrincipal.generator ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom)
 else 1
lemma k8z[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg)(h:P.k7O D):
  (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom =
   Ideal.span ({kZy S P D}:Set P.1):=by
 unfold kZy
 rw[dite_eq_left_of_eq_true (eq_true h)]
 have hq:=k8H S P D h
 have:((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrime:=hq.1
 have:((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrincipal:=
  k4t.k4s.k4B _ hq.2.1 hq.2.2.1
 exact(Submodule.IsPrincipal.span_singleton_generator _).symm
lemma k8y[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg)(h:¬ P.k7O D):
  kZy S P D=1:=by
 unfold kZy
 rw[dite_eq_right_of_eq_false (eq_false h)]
lemma k8x[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg):
  kZy S P D≠0:=by
 by_cases h:P.k7O D
 · intro h0
   have hsp:=k8z S P D h
   rw[h0,Ideal.span_singleton_zero] at hsp
   exact(k8H S P D h).2.1 hsp
 · rw[k8y S P D h];exact one_ne_zero
lemma k8A[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg):
  (kZy S P D).1≠0:=
 fun h0=>k8x S P D (Subtype.ext h0)
lemma k8G[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg)(h:P.k7O D):
  S.k7P D (kZy S P D).1=1:=by
 have hq:=k8H S P D h
 have:((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrime:=hq.1
 have hsp:=k8z S P D h
 set πP:P.1:=kZy S P D
 let πD:D.1:=⟨πP.1,h πP.2⟩
 have hπD_ne0:πD≠0:=fun h0=>k8A S P D (congr_arg (fun z:D.1=>z.1) h0)
 have hmaxD:maximalIdeal D.1=Ideal.span ({πD}:Set D.1):=by
  apply le_antisymm
  · intro x hx
    have hx_loc:x.1∈k7A P.1 ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom):=
     hq.2.2.2 ▸ x.2
    obtain⟨a,s,hs,hxe⟩:=hx_loc
    have ha_q:a∈(maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom:=by
     show(⟨a.1,h a.2⟩:D.1)∈maximalIdeal D.1
     have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact Ideal.zero_mem _)
     have hax:(⟨a.1,h a.2⟩:D.1)=x*⟨s.1,h s.2⟩:=Subtype.ext (by
      change a.1=x.1*s.1;rw[hxe,div_mul_cancel₀ _ hs0])
     rw[hax];exact(maximalIdeal D.1).mul_mem_right _ hx
    rw[hsp,Ideal.mem_span_singleton] at ha_q
    obtain⟨r,hr⟩:=ha_q
    have hs_u:IsUnit (⟨s.1,h s.2⟩:D.1):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hs_u
    have hsinv:s.1⁻¹∈D.1:=by
     have h1:s.1*(u⁻¹:D.1ˣ).1.1=1:=
      congr_arg (fun z:D.1=>z.1)
       (show(⟨s.1,h s.2⟩:D.1)*(u⁻¹:D.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have heq:s.1⁻¹=(u⁻¹:D.1ˣ).1.1:=by
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
     exact heq ▸ (u⁻¹:D.1ˣ).1.2
    rw[Ideal.mem_span_singleton]
    refine⟨⟨r.1,h r.2⟩*⟨s.1⁻¹,hsinv⟩,Subtype.ext ?_⟩
    change x.1=πP.1*(r.1*s.1⁻¹)
    have ha_eq:a.1=πP.1*r.1:=congr_arg (fun z:P.1=>z.1) hr
    rw[hxe,ha_eq,div_eq_mul_inv,mul_assoc]
  · rw[Ideal.span_singleton_le_iff_mem]
    show πP∈(maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom
    rw[hsp];exact Ideal.subset_span rfl
 set ϖ:=(IsDiscreteValuationRing.exists_irreducible D.1).choose
 have hϖ:Irreducible ϖ:=(IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
 have hϖ_span:maximalIdeal D.1=Ideal.span ({ϖ}:Set D.1):=by
  apply le_antisymm
  · intro x hx
    by_cases hx0:x=0
    · rw[hx0];exact Ideal.zero_mem _
    · obtain⟨u,hu⟩:=k6X hx0
      have hpos:0<k6R x:=(k6W hx0).mpr hx
      rw[Ideal.mem_span_singleton]
      refine⟨(u:D.1)*ϖ^(k6R x-1), ?_⟩
      conv_lhs=>rw[hu,show k6R x=(k6R x-1)+1 from by omega,pow_succ]
      change (u:D.1)*(ϖ^(k6R x-1)*ϖ)=ϖ*((u:D.1)*ϖ^(k6R x-1))
      ring
  · rw[Ideal.span_singleton_le_iff_mem,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact hϖ.not_isUnit
 have hdiv1:ϖ∣πD:=Ideal.mem_span_singleton.mp (hϖ_span ▸ hmaxD ▸ Ideal.subset_span rfl)
 have hdiv2:πD∣ϖ:=Ideal.mem_span_singleton.mp (hmaxD ▸ hϖ_span ▸ Ideal.subset_span rfl)
 obtain⟨u,hu⟩:=dvd_dvd_iff_associated.mp ⟨hdiv1,hdiv2⟩
 have hord:k6R πD=1:=
  k6S 1 u (by rw[pow_one,mul_comm];exact hu.symm)
 unfold k6J.k7P
 rw[show πP.1=πD.1 from rfl,k65 D.1 hπD_ne0,hord]
 rfl
lemma k8F[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E){D₁ D₂:S.toProjModel.gfg}
  (hP₂:P.k7O D₂)(hne:D₁≠D₂):
  S.k7P D₂ (kZy S P D₁).1=0:=by
 by_cases hP₁:P.k7O D₁
 · have hq₁:=k8H S P D₁ hP₁
   have hq₂:=k8H S P D₂ hP₂
   have:((maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁).toRingHom).IsPrime:=hq₁.1
   have:((maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom).IsPrime:=hq₂.1
   have hnot:kZy S P D₁∉(maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom:=by
    intro hmem
    have hle:(maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁).toRingHom ≤
      (maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom:=by
     rw[k8z S P D₁ hP₁,Ideal.span_singleton_le_iff_mem];exact hmem
    have hlt2:(maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom< maximalIdeal P.1:=
     lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq₂.1.ne_top) hq₂.2.2.1
    have heq_q:=k4t.k4s.k4v hq₁.2.1 hlt2 hle
    apply hne;apply Subtype.ext
    rw[hq₁.2.2.2,hq₂.2.2.2]
    exact k7D heq_q
   have hu:IsUnit (⟨(kZy S P D₁).1,hP₂ (kZy S P D₁).2⟩:D₂.1):=by
    by_contra hnu;exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
   exact(k61 D₂.1 (k8A S P D₁)).mpr ⟨hP₂ (kZy S P D₁).2,hu⟩
 · rw[k8y S P D₁ hP₁];exact k66 D₂.1
theorem k8i[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E){x y:P.1}(hy:y≠0)
  (hord:∀D:S.toProjModel.gfg,P.k7O D→ S.k7P D y.1≤S.k7P D x.1):
  x.1/y.1∈P.1:=by
 have:UniqueFactorizationMonoid P.1:=k4t.k4s.k4T
 have:IsIntegrallyClosed P.1:=UniqueFactorizationMonoid.instIsIntegrallyClosed
 have hmem_span:x∈Ideal.span ({y}:Set P.1):=by
  refine k4t.k4M hy fun q hq_prime hq_ht=> ?_
  have⟨hq_bot,hq_max⟩:=(k4t.k4s.k4A q).mp hq_ht
  obtain⟨D,hPD,hD_eq⟩:=k8I S P q hq_bot hq_max
  by_cases hx0:x=0
  · refine⟨1,q.primeCompl.one_mem, ?_⟩;rw[hx0,mul_zero];exact Ideal.zero_mem _
  · have hdiv_mem:x.1/y.1∈D.1:=
     (k64 D.1 (div_ne_zero (fun h0=>hx0 (Subtype.ext h0))
      (fun h0=>hy (Subtype.ext h0)))).mp (by
      rw[k6Z D.1 (fun h0=>hx0 (Subtype.ext h0)) (fun h0=>hy (Subtype.ext h0))]
      have:=hord D hPD;unfold k6J.k7P at this;omega)
    rw[hD_eq] at hdiv_mem
    obtain⟨a,s,hs,heq⟩:=hdiv_mem
    refine⟨s,hs,Ideal.mem_span_singleton.mpr ⟨a,Subtype.ext ?_⟩⟩
    change s.1*x.1=y.1*a.1
    have hy0:y.1≠0:=fun h0=>hy (Subtype.ext h0)
    have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact q.zero_mem)
    have h1:=congr_arg (fun t=>t*(y.1*s.1)) heq
    field_simp [hy0,hs0] at h1
    linear_combination h1
 rw[Ideal.mem_span_singleton] at hmem_span
 obtain⟨r,hr⟩:=hmem_span
 have hy0:y.1≠0:=fun h0=>hy (Subtype.ext h0)
 have heq:x.1/y.1=r.1:=by
  rw[div_eq_iff hy0,mul_comm]
  exact congr_arg (fun z:P.1=>z.1) hr
 exact heq ▸ r.2
theorem k8j[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E){f:P.1}(hf:f≠0):
  let supp:Finset S.toProjModel.gfg:=
   ((S.k7R (fun h0=>hf (Subtype.ext h0))).toFinset).filter
    fun D=>P.k7O D
  ∃u:P.1ˣ,
   f=(u:P.1) * ∏D∈supp,kZy S P D^(S.k7P D f.1).toNat:=by
 have hf1:f.1≠0:=fun h0=>hf (Subtype.ext h0)
 let supp:Finset S.toProjModel.gfg:=
  ((S.k7R hf1).toFinset).filter fun D=>P.k7O D
 let g:P.1:= ∏D∈supp,kZy S P D^(S.k7P D f.1).toNat
 have k8r:g≠0:=Finset.prod_ne_zero_iff.mpr fun D _=>pow_ne_zero _ (k8x S P D)
 have hg1:g.1≠0:=fun h0=>k8r (Subtype.ext h0)
 have hord_g:∀D:S.toProjModel.gfg,P.k7O D→ S.k7P D g.1=S.k7P D f.1:=by
  intro D hPD
  have hord_prod:∀(s:Finset S.toProjModel.gfg),
    S.k7P D (∏E∈s,(kZy S P E).1^(S.k7P E f.1).toNat) =
     ∑E∈s,((S.k7P E f.1).toNat:ℤ)*S.k7P D (kZy S P E).1:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>simp[k6J.k7P,k66]
   | insert E s hEs ih=>
    rw[Finset.prod_insert hEs,Finset.sum_insert hEs]
    have hp1:(kZy S P E).1^(S.k7P E f.1).toNat≠0:=
     pow_ne_zero _ (k8A S P E)
    have hp2: ∏x∈s,(kZy S P x).1^(S.k7P x f.1).toNat≠0:=
     Finset.prod_ne_zero_iff.mpr fun x _=>pow_ne_zero _ (k8A S P x)
    rw[k6J.k7P,k63 D.1 hp1 hp2]
    have hpow:∀n:ℕ,k6Q D.1 ((kZy S P E).1^n) =
      (n:ℤ)*k6Q D.1 (kZy S P E).1:=fun n=>by
     induction n with
     | zero=>simp[k66]
     | succ k ihk=>
      rw[pow_succ,k63 D.1 (pow_ne_zero k (k8A S P E))
       (k8A S P E),ihk]
      push_cast;ring
    rw[hpow]
    exact congr_arg (_ + ·) ih
  have hg_val:g.1= ∏E∈supp,(kZy S P E).1^(S.k7P E f.1).toNat:=by
   change P.1.val (∏E∈supp,kZy S P E^(S.k7P E f.1).toNat)=_
   rw[map_prod]
   refine Finset.prod_congr rfl fun E _=>map_pow P.1.val _ _
  rw[hg_val,hord_prod]
  by_cases hD_supp:D∈supp
  · rw[Finset.sum_eq_single D (fun E _ hED=>by rw[k8F S P hPD hED,mul_zero])
     (fun h=>absurd hD_supp h),k8G S P D hPD,mul_one]
    have hnn:0≤S.k7P D f.1:=(k64 D.1 hf1).mpr (hPD f.2)
    exact Int.toNat_of_nonneg hnn
  · rw[Finset.sum_eq_zero (fun E hE=>by
     have hED:E≠D:=fun h=>hD_supp (h ▸ hE)
     rw[k8F S P hPD hED,mul_zero])]
    by_contra hne0
    apply hD_supp
    exact Finset.mem_filter.mpr ⟨(S.k7R hf1).mem_toFinset.mpr (Ne.symm hne0),hPD⟩
 have k8s:f.1/g.1∈P.1:=
  k8i S P k8r fun D hPD=>(hord_g D hPD).le
 have huinv_mem:g.1/f.1∈P.1:=
  k8i S P hf fun D hPD=>(hord_g D hPD).ge
 let u:P.1ˣ:=
  { val:=⟨f.1/g.1,k8s⟩
    inv:=⟨g.1/f.1,huinv_mem⟩
    val_inv:=Subtype.ext (by change (f.1/g.1)*(g.1/f.1)=1;field_simp [hf1,hg1])
    inv_val:=Subtype.ext (by change (g.1/f.1)*(f.1/g.1)=1;field_simp [hf1,hg1]) }
 refine⟨u,Subtype.ext ?_⟩
 change f.1=(f.1/g.1)*g.1
 exact(div_mul_cancel₀ f.1 hg1).symm
noncomputable def k8O[IsAlgClosed C]
  (S' S:k6J C K)(D:S.toProjModel.gfg)(C':S'.toProjModel.gfg):ℤ:=
 if _heq:C'.1=D.1 then 1
 else if hP:∃P:S.toProjModel.k6E,ProjModel.k6G P.1 C'.1 then
  S'.k7P C' (kZy S hP.choose D).1
 else 0
lemma k8P[IsAlgClosed C]
  (S' S:k6J C K)(D:S.toProjModel.gfg)
  (C':S'.toProjModel.gfg)(P:S.toProjModel.k6E)
  (hdom:ProjModel.k6G P.1 C'.1):
  k8O S' S D C'=S'.k7P C' (kZy S P D).1:=by
 have hne:C'.1≠D.1:=by
  intro hCD
  have hP_on:P.k7O D:=show P.1≤D.1 from hCD ▸ hdom.1
  have hq:=k8H S P D hP_on
  apply hq.2.2.1
  apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
  intro x hx
  have hxC':(⟨x.1,hdom.1 x.2⟩:C'.1)∈maximalIdeal C'.1:=hdom.2 x hx
  show(⟨x.1,hP_on x.2⟩:D.1)∈maximalIdeal D.1
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  apply(IsLocalRing.mem_maximalIdeal _).mp hxC'
  obtain⟨u,hu'⟩:=hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:D.1ˣ).1.1,hCD.symm ▸ (u⁻¹:D.1ˣ).1.2⟩,Subtype.ext ?_⟩
  exact congr_arg (fun z:D.1=>z.1)
   (show(⟨x.1,hP_on x.2⟩:D.1)*(u⁻¹:D.1ˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
 unfold k8O
 rw[dite_eq_right_iff.mpr fun h=>absurd h hne]
 split_ifs with hP
 ·
  have heqP:hP.choose=P:=by
   obtain⟨j₁,m₁,hm₁,hO₁⟩:=hP.choose.2
   obtain⟨j₂,m₂,hm₂,hO₂⟩:=P.2
   have hdom₁:=hP.choose_spec
   apply Subtype.ext;rw[hO₁,hO₂]
   have hdom₁':letI:= @k7G C K _ _ _ (S.k6K j₁) m₁ hm₁.isPrime
     ProjModel.k6G (@k7A C K _ _ _ (S.k6K j₁) m₁ hm₁.isPrime) C'.1:=by
    obtain⟨hle,hm⟩:=hdom₁
    refine⟨hO₁ ▸ hle,fun x hx=> ?_⟩
    have hx':(⟨x.1,hO₁.symm ▸ x.2⟩:hP.choose.1)∈maximalIdeal hP.choose.1:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hnu:¬ IsUnit x:=(@IsLocalRing.mem_maximalIdeal _ _
      (@k7G C K _ _ _ (S.k6K j₁) m₁ hm₁.isPrime) _).mp hx
     apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₁ ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:hP.choose.1=>z.1)
      (show(⟨x.1,hO₁.symm ▸ x.2⟩:hP.choose.1)*(u⁻¹:_).1=1 by rw[←hu'];exact Units.mul_inv u)
    exact hm _ hx'
   have hdom₂':letI:= @k7G C K _ _ _ (S.k6K j₂) m₂ hm₂.isPrime
     ProjModel.k6G (@k7A C K _ _ _ (S.k6K j₂) m₂ hm₂.isPrime) C'.1:=by
    obtain⟨hle,hm⟩:=hdom
    refine⟨hO₂ ▸ hle,fun x hx=> ?_⟩
    have hx':(⟨x.1,hO₂.symm ▸ x.2⟩:P.1)∈maximalIdeal P.1:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hnu:¬ IsUnit x:=(@IsLocalRing.mem_maximalIdeal _ _
      (@k7G C K _ _ _ (S.k6K j₂) m₂ hm₂.isPrime) _).mp hx
     apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₂ ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:P.1=>z.1)
      (show(⟨x.1,hO₂.symm ▸ x.2⟩:P.1)*(u⁻¹:_).1=1 by rw[←hu'];exact Units.mul_inv u)
    exact hm _ hx'
   exact @ProjModel.k6O C K _ _ _ S.toProjModel C'.1 _ j₁ j₂ m₁ hm₁.isPrime
    m₂ hm₂.isPrime hdom₁' hdom₂'
  rw[heqP]
 · exact absurd ⟨P,hdom⟩ hP
theorem k8R[IsAlgClosed C]
  (S' S:k6J C K)(D:S.toProjModel.gfg):
  { C':S'.toProjModel.gfg | k8O S' S D C'≠0 }.Finite:=by
 have hex:∀j:Fin (S.k7N+1),
   ∃f:K,f≠0∧(∀h:S.k6K j≤D.1,
    ∃hfA:f∈S.k6K j,
     (⟨f,hfA⟩:S.k6K j)∈(maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom):=by
  intro j
  by_cases hle:S.k6K j≤D.1
  · obtain⟨_,hp_bot,_,_⟩:=D.k7a j hle
    obtain⟨a,ha_mem,ha_ne0⟩:∃a∈(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom,a≠0:=by
     by_contra h;push Not at h
     exact hp_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
    exact⟨a.1,fun h0=>ha_ne0 (Subtype.ext h0),fun _=>⟨a.2,ha_mem⟩⟩
  · exact⟨1,one_ne_zero,fun h=>absurd h hle⟩
 choose f hf0 hfp using hex
 let bigSet:Set S'.toProjModel.gfg:=
  { C' | C'.1=D.1 } ∪ ⋃ j:Fin (S.k7N+1),{ C' | S'.k7P C' (f j)≠0 }
 have hsing_fin:{ C':S'.toProjModel.gfg | C'.1=D.1 }.Finite:=by
  refine Set.Subsingleton.finite fun C₁ h₁ C₂ h₂=>Subtype.ext (h₁.trans h₂.symm)
 have hbig_fin:bigSet.Finite:=
  hsing_fin.union (Set.finite_iUnion fun j=>S'.k7R (hf0 j))
 refine hbig_fin.subset fun C' hne=> ?_
 by_cases hCD:C'.1=D.1
 · exact Or.inl hCD
 · right
   have hP_ex:∃P:S.toProjModel.k6E,ProjModel.k6G P.1 C'.1:=by
    have hne':k8O S' S D C'≠0:=hne
    unfold k8O at hne'
    split_ifs at hne' with h1
    · exact h1
    · exact absurd rfl hne'
   obtain⟨P,hdom⟩:=hP_ex
   change k8O S' S D C'≠0 at hne
   rw[k8P S' S D C' P hdom] at hne
   have hP_on:P.k7O D:=by
    by_contra hnot
    rw[k8y S P D hnot] at hne
    exact hne (k66 C'.1)
   obtain⟨j,m,hm,hO⟩:=P.2
   have hleA:S.k6K j≤P.1:=hO.symm ▸ k7z (S.k6K j) m
   obtain⟨hfA,hfm⟩:=hfp j (hleA.trans hP_on)
   have hf_mP:(⟨f j,hleA hfA⟩:P.1)∈maximalIdeal P.1:=by
    have hq:=k8H S P D hP_on
    exact IsLocalRing.le_maximalIdeal hq.1.ne_top hfm
   have hf_mC':(⟨f j,hdom.1 (hleA hfA)⟩:C'.1)∈maximalIdeal C'.1:=hdom.2 _ hf_mP
   have hpos:0<S'.k7P C' (f j):=
    (k67 C'.1 (hf0 j)).mpr ⟨hdom.1 (hleA hfA),hf_mC'⟩
   exact Set.mem_iUnion.mpr ⟨j,hpos.ne'⟩
noncomputable def k8N[IsAlgClosed C]
  (S' S:k6J C K)(D:S.toProjModel.gfg):S'.Div:=
 Finsupp.onFinset (k8R S' S D).toFinset
  (fun C'=>k8O S' S D C')
  (fun _C' hC'=>(k8R S' S D).mem_toFinset.mpr hC')
lemma k8Q[IsAlgClosed C]
  (S' S:k6J C K)(D:S.toProjModel.gfg)(C':S'.toProjModel.gfg):
  k8N S' S D C'=k8O S' S D C':=by
 simp[k8N]
noncomputable def k8J[IsAlgClosed C](S' S:k6J C K):
  S.Div →ₗ[ℤ] S'.Div:=
 Finsupp.lsum ℤ fun D=>LinearMap.toSpanSingleton ℤ S'.Div (k8N S' S D)
lemma k8M[IsAlgClosed C](S' S:k6J C K)
  (D:S.toProjModel.gfg)(n:ℤ):
  k8J S' S (Finsupp.single D n)=n•k8N S' S D:=by
 simp[k8J]
lemma k8K[IsAlgClosed C](S' S:k6J C K)
  (E:S.Div)(C':S'.toProjModel.gfg):
  k8J S' S E C'=E.sum fun D n=>n*k8O S' S D C':=by
 rw[k8J,Finsupp.lsum_apply,Finsupp.sum,Finsupp.sum]
 rw[show(∑a∈E.support,(LinearMap.toSpanSingleton ℤ S'.Div (k8N S' S a)) (E a)) C' =
   ∑a∈E.support,((LinearMap.toSpanSingleton ℤ S'.Div (k8N S' S a)) (E a)) C' from
  map_sum (Finsupp.applyAddHom C') _ _]
 refine Finset.sum_congr rfl fun D _=> ?_
 simp only[LinearMap.toSpanSingleton_apply,Finsupp.smul_apply,smul_eq_mul,k8Q]
theorem k8L[IsAlgClosed C](S' S:k6J C K)(f:K):
  k8J S' S (S.k3D f)=S'.k3D f:=by
 by_cases hf:f=0
 · subst hf;simp[k6J.k7U]
 ext C'
 rw[k8K,S'.k3E hf]
 rcases S.toProjModel.k7j C'.1 with ⟨P,hdom⟩ | ⟨D₀,hdom⟩
 ·
  obtain⟨⟨a,b⟩,hab⟩:=IsLocalization.surj (nonZeroDivisors P.1) f
  have hb:b.1≠0:=nonZeroDivisors.ne_zero b.2
  have hb1:b.1.1≠0:=fun h0=>hb (Subtype.ext h0)
  have hf_eq:f=a.1/b.1.1:=eq_div_of_mul_eq hb1 hab
  have ha:a≠0:=fun h0=>hf (by rw[hf_eq,show a.1=0 from congr_arg Subtype.val h0,zero_div])
  have ha1:a.1≠0:=fun h0=>ha (Subtype.ext h0)
  have hmem_case:∀x:P.1,x≠0 →
    (S.k3D x.1).sum (fun D n=>n*k8O S' S D C')=S'.k7P C' x.1:=by
   intro x hx
   have hx1:x.1≠0:=fun h0=>hx (Subtype.ext h0)
   obtain⟨u,hu⟩:=k8j S P hx
   let supp:Finset S.toProjModel.gfg:=
    ((S.k7R hx1).toFinset).filter fun D=>P.k7O D
   have hu_ord:S'.k7P C' (u:P.1).1=0:=by
    have hu_u:IsUnit (⟨(u:P.1).1,hdom.1 (u:P.1).2⟩:C'.1):=
     u.isUnit.map (Subalgebra.inclusion hdom.1).toRingHom
    exact(k61 C'.1 (fun h0=>u.ne_zero (Subtype.ext h0))).mpr
     ⟨hdom.1 (u:P.1).2,hu_u⟩
   have hx_ord:S'.k7P C' x.1= ∑D∈supp,S.k7P D x.1*S'.k7P C' (kZy S P D).1:=by
    have hval:x.1=(u:P.1).1 * ∏D∈supp,(kZy S P D).1^(S.k7P D x.1).toNat:=by
     have h1:=congr_arg P.1.val hu
     rw[map_mul,map_prod] at h1
     simpa only[Subalgebra.coe_val,map_pow] using h1
    have hprod_ne: ∏D∈supp,(kZy S P D).1^(S.k7P D x.1).toNat≠0:=
     Finset.prod_ne_zero_iff.mpr fun D _=>pow_ne_zero _ (k8A S P D)
    conv_lhs=>rw[hval]
    rw[k6J.k7P,k63 C'.1 (fun h0=>u.ne_zero (Subtype.ext h0)) hprod_ne]
    change S'.k7P C' (u:P.1).1+S'.k7P C' _=_
    rw[hu_ord,zero_add]
    have hprod_ord:∀(s:Finset S.toProjModel.gfg),
      (∀D∈s,P.k7O D) →
      S'.k7P C' (∏D∈s,(kZy S P D).1^(S.k7P D x.1).toNat) =
       ∑D∈s,S.k7P D x.1*S'.k7P C' (kZy S P D).1:=fun s hs=>by
     induction s using Finset.induction_on with
     | empty=>simp[k6J.k7P,k66]
     | insert D s hDs ih=>
      rw[Finset.prod_insert hDs,Finset.sum_insert hDs]
      have hp1:(kZy S P D).1^(S.k7P D x.1).toNat≠0:=
       pow_ne_zero _ (k8A S P D)
      have hp2: ∏E∈s,(kZy S P E).1^(S.k7P E x.1).toNat≠0:=
       Finset.prod_ne_zero_iff.mpr fun E _=>pow_ne_zero _ (k8A S P E)
      rw[k6J.k7P,k63 C'.1 hp1 hp2]
      have hpow:∀n:ℕ,k6Q C'.1 ((kZy S P D).1^n) =
        (n:ℤ)*k6Q C'.1 (kZy S P D).1:=fun n=>by
       induction n with
       | zero=>simp[k66]
       | succ k ihk=>
        rw[pow_succ,k63 C'.1 (pow_ne_zero k (k8A S P D))
         (k8A S P D),ihk]
        push_cast;ring
      have hnn:0≤S.k7P D x.1:=
       (k64 D.1 hx1).mpr (hs D (Finset.mem_insert_self _ _) x.2)
      rw[hpow,Int.toNat_of_nonneg hnn]
      exact congr_arg (_ + ·) (ih fun E hE=>hs E (Finset.mem_insert_of_mem hE))
    exact hprod_ord supp fun D hD=>(Finset.mem_filter.mp hD).2
   rw[hx_ord,Finsupp.sum]
   have hsupp_sub:supp⊆(S.k3D x.1).support:=fun D hD=>by
    rw[Finsupp.mem_support_iff,S.k3E hx1]
    exact(S.k7R hx1).mem_toFinset.mp (Finset.mem_filter.mp hD).1
   rw[←Finset.sum_subset hsupp_sub]
   · refine Finset.sum_congr rfl fun D _=> ?_
     rw[S.k3E hx1,k8P S' S D C' P hdom]
   · intro D hD hnot
     rw[k8P S' S D C' P hdom]
     have hnot_on:¬ P.k7O D:=fun hon=>hnot (Finset.mem_filter.mpr
      ⟨(S.k7R hx1).mem_toFinset.mpr
       (by simpa[S.k3E hx1] using Finsupp.mem_support_iff.mp hD),hon⟩)
     rw[k8y S P D hnot_on,Subalgebra.coe_one,k6J.k7P,
      k66,mul_zero]
  rw[hf_eq,S.k7Q ha1 hb1,k6J.k7P,k6Z C'.1 ha1 hb1]
  have hsub:(S.k3D a.1-S.k3D b.1.1).sum (fun D n=>n*k8O S' S D C') =
    (S.k3D a.1).sum (fun D n=>n*k8O S' S D C') -
    (S.k3D b.1.1).sum (fun D n=>n*k8O S' S D C'):=by
   rw[sub_eq_add_neg,Finsupp.sum_add_index' (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _),
    Finsupp.sum_neg_index (fun _=>zero_mul _)]
   simp only[neg_mul,Finsupp.sum_neg,sub_eq_add_neg]
  rw[hsub,hmem_case a ha,hmem_case b.1 hb]
  rfl
 ·
  have hCD₀:C'.1=D₀.1:=by
   apply le_antisymm _ hdom.1
   intro x hx
   by_cases hx0:x=0
   · rw[hx0];exact D₀.1.zero_mem
   · by_contra hnot
     have hinv_D₀:x⁻¹∈D₀.1:=by
      have:=(k69 D₀.1).mem_or_inv_mem x
      exact this.resolve_left hnot
     have hinv_mD₀:(⟨x⁻¹,hinv_D₀⟩:D₀.1)∈maximalIdeal D₀.1:=by
      rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
      intro hu
      obtain⟨u,hu'⟩:=hu
      have hx_in:x∈D₀.1:=by
       have h1:x⁻¹*(u⁻¹:D₀.1ˣ).1.1=1:=
        congr_arg (fun z:D₀.1=>z.1)
         (show(⟨x⁻¹,hinv_D₀⟩:D₀.1)*(u⁻¹:D₀.1ˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
       have heq:x=(u⁻¹:D₀.1ˣ).1.1:=by
        apply mul_left_cancel₀ (inv_ne_zero hx0);rw[inv_mul_cancel₀ hx0,h1]
       exact heq ▸ (u⁻¹:D₀.1ˣ).1.2
      exact hnot hx_in
     have hinv_mC':=hdom.2 ⟨x⁻¹,hinv_D₀⟩ hinv_mD₀
     have hu_C':IsUnit (⟨x⁻¹,hdom.1 hinv_D₀⟩:C'.1):=
      isUnit_iff_exists_inv.mpr ⟨⟨x,hx⟩,Subtype.ext (inv_mul_cancel₀ hx0)⟩
     exact((IsLocalRing.mem_maximalIdeal _).mp hinv_mC') hu_C'
  have hcoeff_D₀:∀D:S.toProjModel.gfg,
    k8O S' S D C'=if D=D₀ then 1 else 0:=by
   intro D
   unfold k8O
   by_cases hDD₀:D=D₀
   · subst hDD₀;simp[hCD₀]
   · have hne:C'.1≠D.1:=fun h=>hDD₀ (Subtype.ext (h.symm.trans hCD₀))
     simp only[hne,hDD₀, ↓reduceDIte, ↓reduceIte]
     split_ifs with hP
     · exfalso
       have hP_on:hP.choose.k7O D₀:=show hP.choose.1≤D₀.1 from hCD₀ ▸ hP.choose_spec.1
       have hq:=k8H S hP.choose D₀ hP_on
       apply hq.2.2.1
       apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
       intro x hx
       have hxC':=hP.choose_spec.2 x hx
       show(⟨x.1,hP_on x.2⟩:D₀.1)∈maximalIdeal D₀.1
       rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
       intro hu;apply(IsLocalRing.mem_maximalIdeal _).mp hxC'
       obtain⟨u,hu'⟩:=hu
       refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:D₀.1ˣ).1.1,hCD₀.symm ▸ (u⁻¹:D₀.1ˣ).1.2⟩,Subtype.ext ?_⟩
       exact congr_arg (fun z:D₀.1=>z.1)
        (show(⟨x.1,hP_on x.2⟩:D₀.1)*(u⁻¹:D₀.1ˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
     · rfl
  have hsum:(S.k3D f).sum (fun D n=>n*k8O S' S D C')=S.k7P D₀ f:=by
   rw[Finsupp.sum]
   by_cases hmem:D₀∈(S.k3D f).support
   · rw[Finset.sum_eq_single D₀ (fun D _ hD=>by simp[hcoeff_D₀ D,hD])
      (fun h=>absurd hmem h)]
     simp[hcoeff_D₀ D₀,S.k3E hf]
   · rw[Finset.sum_eq_zero (fun D hD=>by
      have hne:D≠D₀:=fun h=>hmem (h ▸ hD)
      simp[hcoeff_D₀ D,hne])]
     have h0:=Finsupp.notMem_support_iff.mp hmem
     rw[S.k3E hf] at h0
     exact h0.symm
  rw[hsum]
  unfold k6J.k7P
  have hord_eq:∀(R₁ R₂:Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
    [IsDiscreteValuationRing R₂][IsFractionRing R₂ K],R₁=R₂→k6Q R₁ f=k6Q R₂ f:=by
   intro R₁ R₂ _ _ _ _ hEq;subst hEq;rfl
  exact hord_eq D₀.1 C'.1 hCD₀.symm
end HomogBlowup
end gfn
