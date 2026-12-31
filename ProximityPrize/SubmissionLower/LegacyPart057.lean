import ProximityPrize.SubmissionLower.LegacyPart055
import ProximityPrize.SubmissionLower.LegacyPart047
import ProximityPrize.SubmissionLower.LegacyPart053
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

section
set_option autoImplicit false
namespace CastelnuovoSmooth7000
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SurfaceCanonical7000 SurfaceAsympRR7000 CastelnuovoLocal7000 CastelnuovoContract7000
section SmoothContractedPt
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable{S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
variable{S':ProjModel C K}{H':S.Div}{D:ContractedPtData S E S' H'}
private lemma exists_hom_Rnorm_to_C(ctx:BlowupNormContext S E S' H' D)
  (M':Ideal ctx.R_norm) [hM'_max:M'.IsMaximal]
  (huM':(⟨D.u,ctx.u_mem_Rnorm⟩:ctx.R_norm)∈M')
  (hvM':(⟨D.v,ctx.v_mem_Rnorm⟩:ctx.R_norm)∈M'):
  ∃φ:ctx.R_norm →+* C,
   (∀z:ctx.R_norm,z-algebraMap C ctx.R_norm (φ z)∈M') ∧
   (∀c:C,φ (algebraMap C ctx.R_norm c)=c) ∧
   RingHom.ker φ=M':=by
 choose φ hφ using ctx.res_mod_max_eq_C M' huM' hvM'
 have hscalar_zero:∀c:C,algebraMap C ctx.R_norm c∈M'→c=0:=by
  intro c hc
  by_contra hc0
  exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hc ((IsUnit.mk0 c hc0).map (algebraMap C ctx.R_norm)))
 have huniq:∀(z:ctx.R_norm) (c:C),z-algebraMap C ctx.R_norm c∈M'→φ z=c:=by
  intro z c hc
  have hdiff:algebraMap C ctx.R_norm (φ z-c)∈M':=by
   rw[map_sub]
   have heq:algebraMap C ctx.R_norm (φ z)-algebraMap C ctx.R_norm c =
     (z-algebraMap C ctx.R_norm c)-(z-algebraMap C ctx.R_norm (φ z)):=by ring
   rw[heq];exact M'.sub_mem hc (hφ z)
  exact sub_eq_zero.mp (hscalar_zero _ hdiff)
 let φ_hom:ctx.R_norm →+* C:=
  { toFun:=φ
    map_one':=huniq 1 1 (by rw[map_one,sub_self];exact M'.zero_mem)
    map_mul':=fun x y=>by
     apply huniq (x*y) (φ x*φ y)
     have heq:x*y-algebraMap C ctx.R_norm (φ x*φ y) =
       (x-algebraMap C ctx.R_norm (φ x))*y +
       algebraMap C ctx.R_norm (φ x)*(y-algebraMap C ctx.R_norm (φ y)):=by
      rw[map_mul];ring
     rw[heq];exact M'.add_mem (M'.mul_mem_right _ (hφ x)) (M'.mul_mem_left _ (hφ y))
    map_zero':=huniq 0 0 (by rw[map_zero,sub_self];exact M'.zero_mem)
    map_add':=fun x y=>by
     apply huniq (x+y) (φ x+φ y)
     have heq:x+y-algebraMap C ctx.R_norm (φ x+φ y) =
       (x-algebraMap C ctx.R_norm (φ x))+(y-algebraMap C ctx.R_norm (φ y)):=by
      rw[map_add];ring
     rw[heq];exact M'.add_mem (hφ x) (hφ y) }
 refine⟨φ_hom,hφ,fun c=>huniq _ c (by rw[sub_self];exact M'.zero_mem), ?_⟩
 ext z
 simp only[RingHom.mem_ker]
 constructor
 · intro hz;change φ z=0 at hz;simpa[hz] using hφ z
 · intro hz;exact huniq z 0 (by simpa using hz)
private lemma exists_hom_V0_to_Kt_compat(ctx:BlowupNormContext S E S' H' D)
  (M':Ideal ctx.R_norm) [hM'_max:M'.IsMaximal]
  (φ:ctx.R_norm →+* C)(hφ_ker:RingHom.ker φ=M')
  (hφ_alg:∀c:C,φ (algebraMap C ctx.R_norm c)=c):
  ∃ψ:ctx.bd.V0 →+* ctx.bd.Kt,
   (∀c:ctx.bd.Kt,ψ ⟨c.1,ctx.bd.hKt_le_V0 c.2⟩=c) ∧
   (∀a:ctx.Aloc,
    ψ ⟨a.1,ctx.bd.hAloc_le a.2⟩=algebraMap C ctx.bd.Kt (φ ⟨a.1,ctx.hAloc_le_Rnorm a.2⟩)):=by
 have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.hDVR
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 have:IsLocalRing ctx.Aloc:=ctx.hAloc ▸ locSubalgebra_isLocalRing ctx.A0 ctx.m0
 let mV0:Ideal ctx.bd.V0:=maximalIdeal ctx.bd.V0
 have hmV0_eq:mV0=Ideal.span ({⟨D.u,ctx.bd.hu_mem⟩}:Set ctx.bd.V0):=ctx.bd.hmax_eq
 choose ψ hψ using ctx.bd.hres_Kt
 have hKt_zero:∀c:ctx.bd.Kt,(⟨c.1,ctx.bd.hKt_le_V0 c.2⟩:ctx.bd.V0)∈mV0→c=0:=by
  intro c hc
  by_contra hc0
  have hu:IsUnit (⟨c.1,ctx.bd.hKt_le_V0 c.2⟩:ctx.bd.V0):=
   isUnit_iff_exists_inv.mpr ⟨⟨(c⁻¹).1,ctx.bd.hKt_le_V0 (c⁻¹).2⟩,
    Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hc0))⟩
  exact(maximalIdeal.isMaximal ctx.bd.V0).ne_top (Ideal.eq_top_of_isUnit_mem mV0 hc hu)
 have huniq:∀(a:ctx.bd.V0) (c:ctx.bd.Kt),
   a-⟨c.1,ctx.bd.hKt_le_V0 c.2⟩∈mV0→ψ a=c:=by
  intro a c hc
  have hdiff:(⟨(ψ a-c).1,ctx.bd.hKt_le_V0 (ψ a-c).2⟩:ctx.bd.V0)∈mV0:=by
   have heq:(⟨(ψ a-c).1,ctx.bd.hKt_le_V0 (ψ a-c).2⟩:ctx.bd.V0) =
     (a-⟨c.1,ctx.bd.hKt_le_V0 c.2⟩)-(a-⟨(ψ a).1,ctx.bd.hKt_le_V0 (ψ a).2⟩):=by
    apply Subtype.ext;change (ψ a).1-c.1=(a.1-c.1)-(a.1-(ψ a).1);ring
   rw[heq];exact mV0.sub_mem hc (hmV0_eq.symm ▸ hψ a)
  exact sub_eq_zero.mp (hKt_zero _ hdiff)
 let ψ_hom:ctx.bd.V0 →+* ctx.bd.Kt:=
  { toFun:=ψ
    map_one':=huniq 1 1 (by
     have h:(1:ctx.bd.V0)-⟨(1:ctx.bd.Kt).1,ctx.bd.hKt_le_V0 (1:ctx.bd.Kt).2⟩=0:=
      Subtype.ext (sub_self 1)
     rw[h];exact mV0.zero_mem)
    map_mul':=fun x y=>by
     apply huniq (x*y) (ψ x*ψ y)
     have heq:x*y-⟨(ψ x*ψ y).1,ctx.bd.hKt_le_V0 (ψ x*ψ y).2⟩ =
       (x-⟨(ψ x).1,ctx.bd.hKt_le_V0 (ψ x).2⟩)*y +
       ⟨(ψ x).1,ctx.bd.hKt_le_V0 (ψ x).2⟩*(y-⟨(ψ y).1,ctx.bd.hKt_le_V0 (ψ y).2⟩):=by
      apply Subtype.ext
      change x.1*y.1-(ψ x).1*(ψ y).1=(x.1-(ψ x).1)*y.1+(ψ x).1*(y.1-(ψ y).1)
      ring
     rw[heq]
     exact mV0.add_mem (mV0.mul_mem_right _ (hmV0_eq.symm ▸ hψ x))
      (mV0.mul_mem_left _ (hmV0_eq.symm ▸ hψ y))
    map_zero':=huniq 0 0 (by
     have h:(0:ctx.bd.V0)-⟨(0:ctx.bd.Kt).1,ctx.bd.hKt_le_V0 (0:ctx.bd.Kt).2⟩=0:=
      Subtype.ext (sub_self 0)
     rw[h];exact mV0.zero_mem)
    map_add':=fun x y=>by
     apply huniq (x+y) (ψ x+ψ y)
     have heq:x+y-⟨(ψ x+ψ y).1,ctx.bd.hKt_le_V0 (ψ x+ψ y).2⟩ =
       (x-⟨(ψ x).1,ctx.bd.hKt_le_V0 (ψ x).2⟩)+(y-⟨(ψ y).1,ctx.bd.hKt_le_V0 (ψ y).2⟩):=by
      apply Subtype.ext
      change x.1+y.1-((ψ x).1+(ψ y).1)=(x.1-(ψ x).1)+(y.1-(ψ y).1)
      ring
     rw[heq]
     exact mV0.add_mem (hmV0_eq.symm ▸ hψ x) (hmV0_eq.symm ▸ hψ y) }
 have huV0_mem:(⟨D.u,ctx.bd.hu_mem⟩:ctx.bd.V0)∈mV0:=hmV0_eq.symm ▸ Ideal.subset_span rfl
 have hvV0_mem:(⟨D.v,ctx.bd.hAloc_le ctx.v_mem_Aloc⟩:ctx.bd.V0)∈mV0:=by
  have ht_Kt:D.t∈ctx.bd.Kt:=ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
  have hveq:(⟨D.v,ctx.bd.hAloc_le ctx.v_mem_Aloc⟩:ctx.bd.V0) =
    ⟨D.t,ctx.bd.hKt_le_V0 ht_Kt⟩*⟨D.u,ctx.bd.hu_mem⟩:=
   Subtype.ext (div_mul_cancel₀ D.v D.u_ne_zero).symm
  rw[hveq];exact mV0.mul_mem_left _ huV0_mem
 have hm0_le_mV0:∀r:ctx.A0,r∈ctx.m0 →
   (⟨r.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩:ctx.bd.V0)∈mV0:=by
  intro r hr
  rw[ctx.hm0_eq,Ideal.mem_span_pair] at hr
  obtain⟨p0,q0,hpq0⟩:=hr
  have heq:(⟨r.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩:ctx.bd.V0) =
    ⟨p0.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 p0.2)⟩*⟨D.u,ctx.bd.hu_mem⟩ +
    ⟨q0.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 q0.2)⟩ *
     ⟨D.v,ctx.bd.hAloc_le ctx.v_mem_Aloc⟩:=
   Subtype.ext (congr_arg Subtype.val hpq0).symm
  rw[heq];exact mV0.add_mem (mV0.mul_mem_left _ huV0_mem) (mV0.mul_mem_left _ hvV0_mem)
 have hmAloc_le_mV0:∀a:ctx.Aloc,a∈maximalIdeal ctx.Aloc →
   (⟨a.1,ctx.bd.hAloc_le a.2⟩:ctx.bd.V0)∈mV0:=by
  intro a ha
  obtain⟨r,s,hs_not,ha_eq⟩:=show a.1∈locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ a.2
  have hr_m0:r∈ctx.m0:=by
   by_contra hr_not
   exact(IsLocalRing.mem_maximalIdeal a).mp ha (isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/r.1,ctx.hAloc ▸ ⟨s,r,hr_not,rfl⟩⟩,Subtype.ext (by
     have hr0:r.1≠0:=fun h0=>hr_not (by rw[show r=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     change a.1*(s.1/r.1)=1;rw[ha_eq];field_simp [hr0,hs0])⟩)
  have hprod:(⟨a.1,ctx.bd.hAloc_le a.2⟩:ctx.bd.V0) =
    ⟨r.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩ *
    ⟨s.1⁻¹,ctx.bd.hAloc_le (ctx.hAloc ▸ ⟨1,s,hs_not,by simp[one_div]⟩)⟩:=Subtype.ext (by
   change a.1=r.1*s.1⁻¹;rw[ha_eq,div_eq_mul_inv])
  rw[hprod];exact mV0.mul_mem_right _ (hm0_le_mV0 r hr_m0)
 refine⟨ψ_hom,fun c=>huniq _ c (by
  have h:(⟨c.1,ctx.bd.hKt_le_V0 c.2⟩:ctx.bd.V0)-⟨c.1,ctx.bd.hKt_le_V0 c.2⟩=0:=sub_self _
  rw[h];exact mV0.zero_mem),fun a=> ?_⟩
 let c:C:=φ ⟨a.1,ctx.hAloc_le_Rnorm a.2⟩
 have hsub_M':(⟨a.1,ctx.hAloc_le_Rnorm a.2⟩:ctx.R_norm)-algebraMap C ctx.R_norm c∈M':=by
  rw[←hφ_ker,RingHom.mem_ker,map_sub,hφ_alg c,sub_self]
 have hsub_mAloc:a-algebraMap C ctx.Aloc c∈maximalIdeal ctx.Aloc:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  have huR:IsUnit ((Subalgebra.inclusion ctx.hAloc_le_Rnorm) (a-algebraMap C ctx.Aloc c)):=
   hu.map (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom
  have heq:(Subalgebra.inclusion ctx.hAloc_le_Rnorm) (a-algebraMap C ctx.Aloc c) =
    ⟨a.1,ctx.hAloc_le_Rnorm a.2⟩-algebraMap C ctx.R_norm c:=Subtype.ext rfl
  rw[heq] at huR
  exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hsub_M' huR)
 exact huniq ⟨a.1,ctx.bd.hAloc_le a.2⟩ (algebraMap C ctx.bd.Kt c) (hmAloc_le_mV0 _ hsub_mAloc)
theorem unique_maximal_Rnorm_over_qE(ctx: BlowupNormContext S E S' H' D)
    (M': Ideal ctx.R_norm) [hM'_max: M'.IsMaximal]
    (hqE_le: ctx.qE≤ M'.comap (Subalgebra.inclusion ctx.hR0_le_Rnorm).toRingHom):
    M'= ctx.M1:= by
  have huR_M': (⟨D.u, ctx.u_mem_Rnorm⟩: ctx.R_norm)∈ M':= by
    have hu_qE: (⟨D.u, ctx.hA0_le_R0 (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v}))⟩: ctx.R0)∈ ctx.qE:=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u= 1 from D.ordVal_u];omega)).2
    exact hqE_le hu_qE
  have hvR_M': (⟨D.v, ctx.v_mem_Rnorm⟩: ctx.R_norm)∈ M':= by
    have hv_qE: (⟨D.v, ctx.hA0_le_R0 (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v)))⟩: ctx.R0)∈ ctx.qE:=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v= 1 from D.ordVal_v];omega)).2
    exact hqE_le hv_qE
  obtain⟨φ, _, hφ_alg, hφ_ker⟩:= exists_hom_Rnorm_to_C ctx M' huR_M' hvR_M'
  obtain⟨ψ, _, hψ_Aloc⟩:= exists_hom_V0_to_Kt_compat ctx M' φ hφ_ker hφ_alg

  have hcoord_uniq:∀(c₁ c₂: Fin ctx.r→ ctx.bd.V0),
      (∑i, (c₁ i).1 * (ctx.b i).1= ∑i, (c₂ i).1 * (ctx.b i).1)→ ∀i, c₁ i= c₂ i:= by
    intro c₁ c₂ heq i
    have hzero: ∑j, ((⟨(c₁ j).1 - (c₂ j).1, ctx.bd.K0.sub_mem (ctx.bd.hV0_le_K0 (c₁ j).2)
        (ctx.bd.hV0_le_K0 (c₂ j).2)⟩: ctx.bd.K0).1) * (ctx.b j).1= 0:= by
      simp only[sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    have hi:= ctx.hb_linIndep _ hzero i
    exact Subtype.ext (sub_eq_zero.mp (congr_arg Subtype.val hi))
  let coordC0: ctx.C0→ Fin ctx.r→ ctx.bd.V0:= fun x=>((ctx.hC0_iff x.1).mp x.2).choose
  have hcoordC0:∀x: ctx.C0, x.1= ∑i, (coordC0 x i).1 * (ctx.b i).1:=
    fun x=>((ctx.hC0_iff x.1).mp x.2).choose_spec
  let eval_fn: ctx.C0→ ctx.bd.Kt:=
    fun x=> ∑i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))
  have heval_eq:∀(x: ctx.C0) (c: Fin ctx.r→ ctx.bd.V0),
      x.1= ∑i, (c i).1 * (ctx.b i).1 →
      eval_fn x= ∑i, ψ (c i) * algebraMap C ctx.bd.Kt (φ (ctx.b i)):= by
    intro x c hc
    dsimp only[eval_fn]
    refine Finset.sum_congr rfl fun i _=> ?_
    rw[hcoord_uniq (coordC0 x) c ((hcoordC0 x).symm.trans hc) i]
  have heval_Rnorm:∀x: ctx.R_norm,
      eval_fn ⟨x.1, ctx.hRnorm_le_C0 x.2⟩= algebraMap C ctx.bd.Kt (φ x):= by
    intro x
    obtain⟨c, hc⟩:= ctx.hb_span x
    rw[heval_eq ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ (fun i=>⟨(c i).1, ctx.bd.hAloc_le (c i).2⟩) hc]
    have hx_sum: x= ∑i, ⟨(c i).1, ctx.hAloc_le_Rnorm (c i).2⟩ * ctx.b i:= by
      apply Subtype.ext;change x.1= (Subalgebra.val ctx.R_norm) (∑i, _)
      rw[map_sum];exact hc
    rw[hx_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _=> ?_
    rw[hψ_Aloc (c i), map_mul, map_mul]
  let phiC0: ctx.C0 →+* ctx.bd.Kt:=
    { toFun:= eval_fn
      map_one':= by
        have h1:= heval_Rnorm (1: ctx.R_norm)
        simpa[map_one] using h1
      map_zero':= by
        rw[heval_eq 0 0 (by simp)]
        simp
      map_add':= fun x y=>by
        rw[heval_eq (x + y) (coordC0 x + coordC0 y) (by
          change x.1 + y.1= ∑i, ((coordC0 x i).1 + (coordC0 y i).1) * (ctx.b i).1
          rw[hcoordC0 x, hcoordC0 y, ←Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _=>by ring)]
        dsimp only[eval_fn]
        rw[←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _=>by rw[Pi.add_apply, map_add, add_mul]
      map_mul':= fun x y=>by
        choose m hm using fun i j: Fin ctx.r=>ctx.hb_span (ctx.b i * ctx.b j)
        have hmul_c: (x * y).1= ∑k,
            (∑i, ∑j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩: ctx.bd.V0).1 *
              (ctx.b k).1:= by
          change x.1 * y.1= _
          rw[hcoordC0 x, hcoordC0 y]
          calc (∑i, (coordC0 x i).1 * (ctx.b i).1) * (∑j, (coordC0 y j).1 * (ctx.b j).1)
              = ∑i, ∑j, (coordC0 x i).1 * (coordC0 y j).1 * (ctx.b i * ctx.b j).1:= by
                rw[Finset.sum_mul];refine Finset.sum_congr rfl fun i _=> ?_
                rw[Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by
                  change (coordC0 x i).1 * (ctx.b i).1 * ((coordC0 y j).1 * (ctx.b j).1) =
                    (coordC0 x i).1 * (coordC0 y j).1 * ((ctx.b i).1 * (ctx.b j).1);ring
            _= ∑i, ∑j, ∑k, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1 * (ctx.b k).1:= by
                refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=> ?_
                rw[hm i j, Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>by ring
            _= ∑k, (∑i, ∑j, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1) * (ctx.b k).1:= by
                conv_lhs=>enter [2, i];rw[Finset.sum_comm]
                rw[Finset.sum_comm];refine Finset.sum_congr rfl fun k _=> ?_
                rw[Finset.sum_mul];refine Finset.sum_congr rfl fun i _=> ?_
                rw[Finset.sum_mul]
            _= _:= by
                refine Finset.sum_congr rfl fun k _=> ?_
                congr 1;symm
                change (Subalgebra.val ctx.bd.V0) (∑i, _)= _
                rw[map_sum]
                refine Finset.sum_congr rfl fun i _=> ?_
                rw[map_sum];rfl
        rw[heval_eq (x * y) _ hmul_c]
        have hm_phi:∀i j: Fin ctx.r,
            algebraMap C ctx.bd.Kt (φ (ctx.b i)) * algebraMap C ctx.bd.Kt (φ (ctx.b j)) =
            ∑k, ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)):= by
          intro i j
          have hb_eq: ctx.b i * ctx.b j= ∑k, ⟨(m i j k).1, ctx.hAloc_le_Rnorm (m i j k).2⟩ * ctx.b k:= by
            apply Subtype.ext;change (ctx.b i * ctx.b j).1= (Subalgebra.val ctx.R_norm) (∑k, _)
            rw[map_sum];exact hm i j
          rw[←map_mul, ←map_mul, hb_eq, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _=> ?_
          rw[hψ_Aloc (m i j k), map_mul, map_mul]
        dsimp only[eval_fn]
        calc ∑k, ψ (∑i, ∑j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩) *
              algebraMap C ctx.bd.Kt (φ (ctx.b k))
            = ∑k, ∑i, ∑j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)):= by
              refine Finset.sum_congr rfl fun k _=> ?_
              rw[map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _=> ?_
              rw[map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _=>by simp only[map_mul]
          _= ∑i, ∑j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                (∑k, ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k))):= by
              rw[Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _=> ?_
              rw[Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _=> ?_
              rw[Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>by ring
          _= ∑i, ∑j, (ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
                (ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))):= by
              refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=> ?_
              rw[←hm_phi i j];ring
          _= (∑i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
              (∑j, ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))):= by
              rw[Finset.sum_mul];refine Finset.sum_congr rfl fun i _=> ?_
              rw[Finset.mul_sum] }

  let N': Ideal ctx.C0:= RingHom.ker phiC0
  have hN'_prime: N'.IsPrime:= RingHom.ker_isPrime phiC0
  have hN'_inter: N'.comap (Subalgebra.inclusion ctx.hRnorm_le_C0).toRingHom= M':= by
    ext x
    change phiC0 ⟨x.1, ctx.hRnorm_le_C0 x.2⟩= 0↔x∈ M'
    change eval_fn ⟨x.1, ctx.hRnorm_le_C0 x.2⟩= 0↔x∈ M'
    rw[heval_Rnorm x, map_eq_zero_iff _ (algebraMap C ctx.bd.Kt).injective, ←hφ_ker]
    rfl
  let: Algebra ctx.C0 ctx.B0:= (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom.toAlgebra
  have hC0_B0_int: Algebra.IsIntegral ctx.C0 ctx.B0:= Algebra.isIntegral_def.mpr fun x=>by
    obtain⟨p, hp_mon, hp_ev⟩:= (ctx.hB0_iff x.1).mp x.2
    refine⟨p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom, hp_mon.map _, Subtype.ext ?_⟩
    change (Subalgebra.val ctx.B0).toRingHom
      (Polynomial.eval₂ (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom x
        (p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom))= 0
    rw[Polynomial.hom_eval₂, Polynomial.eval₂_map];exact hp_ev
  have hbot_le: (⊥ : Ideal ctx.B0).under ctx.C0≤ N':= by
    intro x hx
    have hx0: (⟨x.1, ctx.hC0_le_B0 x.2⟩: ctx.B0)= 0:= Ideal.mem_bot.mp hx
    have hx0': x= 0:= Subtype.ext (congr_arg (fun z: ctx.B0=>z.1) hx0)
    rw[hx0'];exact N'.zero_mem
  obtain⟨w', _, hw'_prime, hw'_over⟩:=
    Ideal.exists_ideal_over_prime_of_isIntegral N' (⊥ : Ideal ctx.B0) hbot_le
  have hw'_ne_bot: w'≠ ⊥ := by
    intro hbot
    have hu_N': (⟨D.u, ctx.hRnorm_le_C0 ctx.u_mem_Rnorm⟩: ctx.C0)∈ N':= by
      have: (⟨D.u, ctx.u_mem_Rnorm⟩: ctx.R_norm)∈ N'.comap (Subalgebra.inclusion ctx.hRnorm_le_C0).toRingHom:=
        hN'_inter.symm ▸ huR_M'
      exact this
    have hu_w': (⟨D.u, ctx.hC0_le_B0 (ctx.hRnorm_le_C0 ctx.u_mem_Rnorm)⟩: ctx.B0)∈ w':= by
      have: (⟨D.u, ctx.hRnorm_le_C0 ctx.u_mem_Rnorm⟩: ctx.C0)∈ w'.under ctx.C0:= hw'_over.symm ▸ hu_N'
      exact this
    rw[hbot, Ideal.mem_bot] at hu_w'
    exact D.u_ne_zero (congr_arg Subtype.val hu_w')
  have hqE_le_w': ctx.qE≤ w'.comap (Subalgebra.inclusion ctx.hR0_le_B0).toRingHom:= by
    intro x hx
    have hxM': (⟨x.1, ctx.hR0_le_Rnorm x.2⟩: ctx.R_norm)∈ M':= hqE_le hx
    have hxN': (⟨x.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm x.2)⟩: ctx.C0)∈ N':= by
      rw[←hN'_inter] at hxM';exact hxM'
    have hx_under: (⟨x.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm x.2)⟩: ctx.C0)∈ w'.under ctx.C0:=
      hw'_over.symm ▸ hxN'
    exact hx_under
  have hw'_eq_wE: w'= ctx.wE:= ctx.unique_B0_ext_eq_E w' hw'_ne_bot hqE_le_w'
  ext x
  have h1: x∈ M'↔(⟨x.1, ctx.hRnorm_le_C0 x.2⟩: ctx.C0)∈ N':= by
    rw[←hN'_inter];rfl
  have h2: (⟨x.1, ctx.hRnorm_le_C0 x.2⟩: ctx.C0)∈ N'↔
      (⟨x.1, ctx.hC0_le_B0 (ctx.hRnorm_le_C0 x.2)⟩: ctx.B0)∈ w':= by
    rw[←hw'_over];rfl
  rw[h1, h2, hw'_eq_wE, ctx.hwE_eq, ctx.hM1_eq]
  rfl
theorem O_QE_eq_R1(ctx:BlowupNormContext S E S' H' D):ctx.O_QE=ctx.R1:=by
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 have hlocOQE:IsLocalRing ctx.O_QE:=ctx.hOQE ▸ locSubalgebra_isLocalRing ctx.R0 ctx.qE
 have hlocR1:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
 have hlocAloc:IsLocalRing ctx.Aloc:=ctx.hAloc ▸ locSubalgebra_isLocalRing ctx.A0 ctx.m0

 let S_loc:Subalgebra C K:=
  { carrier:={x:K | ∃(a:ctx.R_norm)(t:ctx.R0),t∉ctx.qE∧x=a.1/t.1}
    zero_mem':=⟨0,1,fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    one_mem':=⟨1,1,fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    add_mem':=by
     rintro _ _ ⟨a1,t1,ht1,rfl⟩ ⟨a2,t2,ht2,rfl⟩
     have ht10:t1.1≠0:=fun h0=>ht1 (by rw[show t1=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     have ht20:t2.1≠0:=fun h0=>ht2 (by rw[show t2=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     refine⟨a1*⟨t2.1,ctx.hR0_le_Rnorm t2.2⟩+a2*⟨t1.1,ctx.hR0_le_Rnorm t1.2⟩,
      t1*t2,ctx.hqE_max.isPrime.mul_notMem ht1 ht2, ?_⟩
     simp only[Subalgebra.coe_add,Subalgebra.coe_mul];field_simp [ht10,ht20]
    mul_mem':=by
     rintro _ _ ⟨a1,t1,ht1,rfl⟩ ⟨a2,t2,ht2,rfl⟩
     exact⟨a1*a2,t1*t2,ctx.hqE_max.isPrime.mul_notMem ht1 ht2,by simp only[Subalgebra.coe_mul];ring⟩
    algebraMap_mem':=fun c=>⟨algebraMap C ctx.R_norm c,1,
     fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩ }
 have hOQE_le_Sloc:ctx.O_QE≤S_loc:=by
  rintro x hx
  obtain⟨a,t,ht,rfl⟩:=show x∈locSubalgebra ctx.R0 ctx.qE from ctx.hOQE ▸ hx
  exact⟨⟨a.1,ctx.hR0_le_Rnorm a.2⟩,t,ht,rfl⟩
 have hRnorm_le_Sloc:ctx.R_norm≤S_loc:=fun x hx=>
  ⟨⟨x,hx⟩,1,fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
 have hSloc_le_R1:S_loc≤ctx.R1:=by
  rintro x ⟨a,t,ht,rfl⟩
  have ht_notM1:(⟨t.1,ctx.hR0_le_Rnorm t.2⟩:ctx.R_norm)∉ctx.M1:=fun hm=>
   ht (by rw[ctx.hqE_eq];rw[ctx.hM1_eq] at hm;exact hm)
  exact ctx.hR1 ▸ ⟨a,⟨t.1,ctx.hR0_le_Rnorm t.2⟩,ht_notM1,rfl⟩
 let:Algebra ctx.O_QE S_loc:=(Subalgebra.inclusion hOQE_le_Sloc).toRingHom.toAlgebra
 have hSloc_span:∀x:S_loc, ∃c:Fin ctx.r→ctx.O_QE,
   x= ∑i,c i•(⟨(ctx.b i).1,hRnorm_le_Sloc (ctx.b i).2⟩:S_loc):=by
  rintro ⟨x,a,t,ht,rfl⟩
  obtain⟨ca,hca⟩:=ctx.hb_span a
  refine⟨fun i=>⟨(ca i).1/t.1,by
   rw[div_eq_mul_inv]
   exact ctx.O_QE.mul_mem (ctx.hAloc_le_OQE (ca i).2)
    (show t.1⁻¹∈ctx.O_QE from ctx.hOQE ▸ ⟨1,t,ht,by simp[one_div]⟩)⟩, ?_⟩
  apply Subtype.ext
  change a.1/t.1=(Subalgebra.val S_loc) (∑i,_)
  rw[map_sum,hca,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _=>by
   change (ca i).1*(ctx.b i).1*t.1⁻¹=((ca i).1/t.1)*(ctx.b i).1;ring
 have hSloc_fin:Module.Finite ctx.O_QE S_loc:=
  ⟨⟨Finset.univ.image (fun i:Fin ctx.r=>
   (⟨(ctx.b i).1,hRnorm_le_Sloc (ctx.b i).2⟩:S_loc)),by
    rw[eq_top_iff];intro x _
    obtain⟨c,rfl⟩:=hSloc_span x
    exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
     (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩⟩
 have hSloc_int_OQE:(Subalgebra.inclusion hOQE_le_Sloc).toRingHom.IsIntegral:=
  fun x=>Algebra.IsIntegral.isIntegral (R:=ctx.O_QE) x
 have hR1_le_Sloc:ctx.R1≤S_loc:=by
  intro x hx
  obtain⟨a,s,hs_notM1,rfl⟩:=show x∈locSubalgebra ctx.R_norm ctx.M1 from ctx.hR1 ▸ hx
  have hs_unit:IsUnit (⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc):=by
   by_contra hnu
   have hne_top:Ideal.span ({(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc)}:Set S_loc)≠ ⊤ :=
    fun htop=>hnu (Ideal.span_singleton_eq_top.mp htop)
   obtain⟨Q,hQ_max,hle_Q⟩:=Ideal.exists_le_maximal _ hne_top
   have hs_Q:(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc)∈Q:=hle_Q (Ideal.subset_span rfl)
   let M':Ideal ctx.R_norm:=Q.comap (Subalgebra.inclusion hRnorm_le_Sloc).toRingHom
   have hM'_prime:M'.IsPrime:=Ideal.IsPrime.comap _
   have hQ_OQE_max:(Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom).IsMaximal:=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hSloc_int_OQE Q
   have hQ_OQE_eq:Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom=maximalIdeal ctx.O_QE:=
    IsLocalRing.eq_maximalIdeal hQ_OQE_max
   have hM'_Aloc:M'.comap (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom=maximalIdeal ctx.Aloc:=by
    apply le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
    intro r hr
    have hr_mOQE:(⟨r.1,ctx.hAloc_le_OQE r.2⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hinvE:r.1⁻¹∈E.1:=by
      have hr0:r.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨r.1,ctx.hAloc_le_OQE r.2⟩:ctx.O_QE).1=(0:ctx.O_QE).1 from h0) ▸ hu)
      obtain⟨w,hw⟩:=hu
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=r.1:=congr_arg Subtype.val hw
      have hwinv:(w⁻¹:ctx.O_QEˣ).1.1=r.1⁻¹:=by
       apply mul_left_cancel₀ hr0;rw[mul_inv_cancel₀ hr0, ←h2];exact h1
      rw[←hwinv];exact ctx.hOQE_le_E (w⁻¹:ctx.O_QEˣ).1.2
     have hr_mE:(⟨r.1,ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩:E.1)∈maximalIdeal E.1:=by
      obtain⟨ra,rs,hrs_not,hr_eq⟩:=show r.1∈locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ r.2
      have hra_m0:ra∈ctx.m0:=by
       by_contra hra_not
       exact(IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
        ⟨⟨rs.1/ra.1,ctx.hAloc ▸ ⟨rs,ra,hra_not,rfl⟩⟩,Subtype.ext (by
         have hra0:ra.1≠0:=fun h0=>hra_not (by rw[show ra=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
         have hrs0:rs.1≠0:=fun h0=>hrs_not (by rw[show rs=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
         change r.1*(rs.1/ra.1)=1;rw[hr_eq];field_simp [hra0,hrs0])⟩)
      have hra_mE:(⟨ra.1,ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩:E.1)∈maximalIdeal E.1:=by
       rw[ctx.hm0_eq,Ideal.mem_span_pair] at hra_m0
       obtain⟨p0,q0,hpq0⟩:=hra_m0
       have hu_mE:(⟨D.u,D.u_mem_E⟩:E.1)∈maximalIdeal E.1:=
        ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
       have hv_mE:(⟨D.v,D.v_mem_E⟩:E.1)∈maximalIdeal E.1:=
        ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v=1 from D.ordVal_v];omega)).2
       have heq:(⟨ra.1,ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩:E.1) =
         ⟨p0.1,ctx.hR0_le_E (ctx.hA0_le_R0 p0.2)⟩*⟨D.u,D.u_mem_E⟩ +
         ⟨q0.1,ctx.hR0_le_E (ctx.hA0_le_R0 q0.2)⟩*⟨D.v,D.v_mem_E⟩:=
        Subtype.ext (congr_arg Subtype.val hpq0).symm
       rw[heq];exact(maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
        ((maximalIdeal E.1).mul_mem_left _ hv_mE)
      have hrs_inv:rs.1⁻¹∈E.1:=ctx.hOQE_le_E (ctx.hAloc_le_OQE (ctx.hAloc ▸ ⟨1,rs,hrs_not,by simp[one_div]⟩))
      have hprod:(⟨r.1,ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩:E.1) =
        ⟨ra.1,ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩*⟨rs.1⁻¹,hrs_inv⟩:=
       Subtype.ext (by change r.1=ra.1*rs.1⁻¹;rw[hr_eq,div_eq_mul_inv])
      rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ hra_mE
     have hr0:r.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨r.1,ctx.hAloc_le_OQE r.2⟩:ctx.O_QE).1=(0:ctx.O_QE).1 from h0) ▸ hu)
     have h1_mE:(1:E.1)∈maximalIdeal E.1:=by
      have hprod:(1:E.1)=⟨r.1,ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩*⟨r.1⁻¹,hinvE⟩:=
       Subtype.ext (mul_inv_cancel₀ hr0).symm
      rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ hr_mE
     exact(maximalIdeal.isMaximal E.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mE isUnit_one)
    rw[←hQ_OQE_eq] at hr_mOQE;exact hr_mOQE
   have hAloc_Rnorm_int:(Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom.IsIntegral:=fun y=>by
    obtain⟨p,hp_mon,hp_ev⟩:=(ctx.hRnorm_iff y.1).mp y.2
    refine⟨p,hp_mon,Subtype.ext ?_⟩
    change (Subalgebra.val ctx.R_norm).toRingHom
     (Polynomial.eval₂ (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom y p)=0
    rw[Polynomial.hom_eval₂];exact hp_ev
   have hM'_max:M'.IsMaximal:=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hAloc_Rnorm_int M'
     (hM'_Aloc ▸ maximalIdeal.isMaximal ctx.Aloc)
   have hqE_le_M':ctx.qE≤M'.comap (Subalgebra.inclusion ctx.hR0_le_Rnorm).toRingHom:=by
    intro r hr
    have hr_mOQE:(⟨r.1,ctx.hOQE ▸ le_locSubalgebra ctx.R0 ctx.qE r.2⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hu':IsUnit (⟨r.1,le_locSubalgebra ctx.R0 ctx.qE r.2⟩:locSubalgebra ctx.R0 ctx.qE):=
      hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE).toRingHom
     exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE r).mp hr hu'
    rw[←hQ_OQE_eq] at hr_mOQE;exact hr_mOQE
   have hM'_eq:M'=ctx.M1:=unique_maximal_Rnorm_over_qE ctx M' hqE_le_M'
   exact hs_notM1 (hM'_eq ▸ hs_Q)
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero
   (Subtype.ext (show(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc).1=(0:S_loc).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:S_locˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact S_loc.mul_mem (hRnorm_le_Sloc a.2) (w⁻¹:S_locˣ).1.2
 have hSloc_eq_R1:S_loc=ctx.R1:=le_antisymm hSloc_le_R1 hR1_le_Sloc

 let:Algebra ctx.O_QE ctx.R1:=(Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom.toAlgebra
 have hR1_fg:(⊤ : Submodule ctx.O_QE ctx.R1).FG:=by
  refine⟨Finset.univ.image (fun i:Fin ctx.r=>(⟨(ctx.b i).1,hSloc_le_R1 (hRnorm_le_Sloc (ctx.b i).2)⟩:ctx.R1)), ?_⟩
  rw[eq_top_iff];intro x _
  obtain⟨c,hc⟩:=hSloc_span ⟨x.1,hSloc_eq_R1.symm ▸ x.2⟩
  have hx_eq:x= ∑i,c i•(⟨(ctx.b i).1,hSloc_le_R1 (hRnorm_le_Sloc (ctx.b i).2)⟩:ctx.R1):=by
   apply Subtype.ext
   have h1:=congr_arg (Subalgebra.val S_loc) hc
   change x.1=(Subalgebra.val ctx.R1) (∑i,_)
   rw[map_sum] at h1 ⊢
   exact h1.trans (Finset.sum_congr rfl fun i _=>rfl)
  rw[hx_eq]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
   (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 let N:Submodule ctx.O_QE ctx.R1:=Submodule.span ctx.O_QE {(1:ctx.R1)}
 have htop_le:(⊤ : Submodule ctx.O_QE ctx.R1)≤N⊔(maximalIdeal ctx.O_QE)•(⊤ : Submodule ctx.O_QE ctx.R1):=by
  intro x _
  obtain⟨_,hres⟩:=ctx.R1_maximalIdeal_eq_span_uv
  obtain⟨c,hc⟩:=hres x
  rw[Ideal.mem_span_pair] at hc
  obtain⟨p,q,hpq⟩:=hc
  have hu_mOQE:(⟨D.u,ctx.hAloc_le_OQE ctx.u_mem_Aloc⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have huR1:IsUnit (⟨D.u,ctx.u_mem_R1⟩:ctx.R1):=hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom
   have hu_mR1:(⟨D.u,ctx.u_mem_R1⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
    rw[ctx.R1_maximalIdeal_eq_span_uv.1];exact Ideal.subset_span (Set.mem_insert _ _)
   exact(IsLocalRing.mem_maximalIdeal _).mp hu_mR1 huR1
  have hv_mOQE:(⟨D.v,ctx.hAloc_le_OQE ctx.v_mem_Aloc⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hv
   have hvR1:IsUnit (⟨D.v,ctx.v_mem_R1⟩:ctx.R1):=hv.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom
   have hv_mR1:(⟨D.v,ctx.v_mem_R1⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
    rw[ctx.R1_maximalIdeal_eq_span_uv.1];exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   exact(IsLocalRing.mem_maximalIdeal _).mp hv_mR1 hvR1
  have hx_eq:x=(algebraMap C ctx.O_QE c•(1:ctx.R1)) +
    ((⟨D.u,ctx.hAloc_le_OQE ctx.u_mem_Aloc⟩:ctx.O_QE)•p +
     (⟨D.v,ctx.hAloc_le_OQE ctx.v_mem_Aloc⟩:ctx.O_QE)•q):=by
   apply Subtype.ext
   have h1:p.1*D.u+q.1*D.v=x.1-algebraMap C K c:=congr_arg Subtype.val hpq
   change x.1=algebraMap C K c*1+(D.u*p.1+D.v*q.1)
   linear_combination -h1
  rw[hx_eq]
  refine Submodule.add_mem_sup
   (Submodule.smul_mem N _ (Submodule.subset_span rfl))
   (Submodule.add_mem _ (Submodule.smul_mem_smul hu_mOQE Submodule.mem_top)
    (Submodule.smul_mem_smul hv_mOQE Submodule.mem_top))
 have hIjac:maximalIdeal ctx.O_QE≤Ring.jacobson ctx.O_QE:=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R:=ctx.O_QE)).ge
 have htop_le_N:(⊤ : Submodule ctx.O_QE ctx.R1)≤N:=
  Submodule.le_of_le_smul_of_le_jacobson hR1_fg hIjac htop_le
 apply le_antisymm ctx.hOQE_le_R1
 intro x hx
 have hxN:(⟨x,hx⟩:ctx.R1)∈N:=htop_le_N Submodule.mem_top
 rw[Submodule.mem_span_singleton] at hxN
 obtain⟨r,hr⟩:=hxN
 have hval:r.1=x:=by
  have h1:(r•(1:ctx.R1)).1=x:=congr_arg Subtype.val hr
  change r.1*1=x at h1
  simpa using h1
 exact hval ▸ r.2
lemma O_QE_le_closedPt_on_E(ctx:BlowupNormContext S E S' H' D)
  {P:S.toProjModel.ClosedPt}(hPE:P.onDiv E):
  ctx.O_QE≤P.1:=by
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have hR0_le_P:ctx.R0≤P.1:=by
  rw[ctx.hR0];change Algebra.adjoin C _≤P.1;rw[Algebra.adjoin_le_iff]
  rintro _ ⟨α,rfl⟩
  obtain⟨u0,hu0⟩:=D.h_s0_E P hPE
  have hs0_ne0:S'.coords 0/localDivEq S P H'≠0:=
   div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S P H')
  have hu0_inv:(u0⁻¹:P.1ˣ).1.1=(S'.coords 0/localDivEq S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val u0.mul_inv
   have h2:u0.1.1=S'.coords 0/localDivEq S P H':=congr_arg Subtype.val hu0
   apply mul_left_cancel₀ hs0_ne0;rw[mul_inv_cancel₀ hs0_ne0, ←h2];exact h1
  have heq:S'.coords α/S'.coords 0=(S'.coords α/localDivEq S P H')*(u0⁻¹:P.1ˣ).1.1:=by
   rw[hu0_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero 0]
  dsimp only;rw[heq]
  exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem α)) (u0⁻¹:P.1ˣ).1.2
 have hmP_qE:(maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom=ctx.qE:=by
  have hle:ctx.qE≤(maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom:=by
   intro x hx
   rw[ctx.hqE_eq] at hx
   change (⟨x.1,hR0_le_P x.2⟩:P.1)∈maximalIdeal P.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have huE:IsUnit (⟨x.1,ctx.hR0_le_E x.2⟩:E.1):=hu.map (Subalgebra.inclusion hPE).toRingHom
   exact(IsLocalRing.mem_maximalIdeal _).mp hx huE
  exact(ctx.hqE_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm
 rw[ctx.hOQE]
 rintro x ⟨a,s,hs_not,rfl⟩
 have hs_unitP:IsUnit (⟨s.1,hR0_le_P s.2⟩:P.1):=
  IsLocalRing.notMem_maximalIdeal.mp fun hm=>hs_not (hmP_qE ▸ hm)
 have hs0:s.1≠0:=fun h0=>not_isUnit_zero
  (Subtype.ext (show(⟨s.1,hR0_le_P s.2⟩:P.1).1=(0:P.1).1 from h0) ▸ hs_unitP)
 obtain⟨w,hw⟩:=hs_unitP
 have hwinv:(w⁻¹:P.1ˣ).1.1=s.1⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=s.1:=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
 rw[div_eq_mul_inv, ←hwinv]
 exact P.1.mul_mem (hR0_le_P a.2) (w⁻¹:P.1ˣ).1.2
theorem exists_primeDiv_u_simple(_ctx:BlowupNormContext S E S' H' D):
  ∃C_u:S.toProjModel.PrimeDiv,
   C_u≠E∧D.P_u.onDiv C_u ∧
   S.ordVal C_u D.u=1∧S.ordVal C_u D.v=0 ∧
   ∀D':S.toProjModel.PrimeDiv,D'≠E→D'≠C_u →
    (∃P:S.toProjModel.ClosedPt,P.onDiv D'∧P.onDiv E) →
    S.ordVal D' D.u=0:=by

 have ha_rel:∀(P:S.toProjModel.ClosedPt) (hPE:P.onDiv E),
   let a_P:P.1:=⟨S'.coords 1/(localDivEq S P H'*(localEq S P E).1),D.h_s1_mem P hPE⟩
   a_P≠0∧S.ordVal E a_P.1=0 ∧
    ∀D':S.toProjModel.PrimeDiv,D'≠E→ P.onDiv D'→ S.ordVal D' D.u=S.ordVal D' a_P.1:=by
  intro P hPE a_P
  have ha0:a_P≠0:=fun h0=>
   div_ne_zero (S'.coords_ne_zero 1)
    (mul_ne_zero (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)))
    (congr_arg Subtype.val h0)
  have hord_aE:S.ordVal E a_P.1=0:=by
   have h1:=D.h1_ordE
   have hlocH:=ordVal_localDivEq S P H' E hPE
   have hlocE:=ordVal_localEq_self S P E hPE
   change S.ordVal E (S'.coords 1/(localDivEq S P H'*(localEq S P E).1))=0
   rw[ordVal_div S E (S'.coords_ne_zero 1)
    (mul_ne_zero (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E))),
    ordVal_mul S E (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)),
    hlocH,hlocE,h1];omega
  refine⟨ha0,hord_aE,fun D' hD'E hPD'=> ?_⟩
  obtain⟨u0,hu0⟩:=D.h_s0_E P hPE
  have hu0_ord:S.ordVal D' (S'.coords 0/localDivEq S P H')=0:=by
   have huD:IsUnit (⟨u0.1.1,hPD' u0.1.2⟩:D'.1):=u0.isUnit.map (Subalgebra.inclusion hPD').toRingHom
   have hval:S'.coords 0/localDivEq S P H'=u0.1.1:=(congr_arg Subtype.val hu0).symm
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit D'.1 (Subtype.coe_ne_coe.mpr u0.ne_zero)).mpr ⟨hPD' u0.1.2,huD⟩
  have hlocE_ord:S.ordVal D' (localEq S P E).1=0:=ordVal_localEq_ne S P hPD' hD'E.symm
  have hdu_eq:D.u=a_P.1*(localEq S P E).1/(S'.coords 0/localDivEq S P H'):=by
   change S'.coords 1/S'.coords 0 =
    (S'.coords 1/(localDivEq S P H'*(localEq S P E).1))*(localEq S P E).1 /
     (S'.coords 0/localDivEq S P H')
   field_simp [S'.coords_ne_zero 0,localDivEq_ne_zero S P H',localEq_val_ne_zero S P E]
  rw[hdu_eq,ordVal_div S D'
   (mul_ne_zero (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)))
   (div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S P H')),
   ordVal_mul S D' (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)),
   hlocE_ord,hu0_ord,add_zero,sub_zero]

 let aPu:D.P_u.1:=⟨S'.coords 1/(localDivEq S D.P_u H'*(localEq S D.P_u E).1),D.h_s1_mem D.P_u D.hPuE⟩
 obtain⟨haPu0,haPu_ordE,haPu_D⟩:=ha_rel D.P_u D.hPuE
 let T:Finset S.toProjModel.PrimeDiv:=
  ((S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).toFinset).filter fun D'=>D.P_u.onDiv D'
 have hsum1: ∑D'∈T,S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ)=1:=by
  have h1:=SurfaceInter7000.localInterLength_eq_sum_ordVal S D.P_u E D.hPuE haPu0 haPu_ordE T
   (fun D' hPD' hord=>Finset.mem_filter.mpr
    ⟨(S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hord,hPD'⟩)
  rw[D.h_s1_Pu] at h1
  exact h1.symm
 have hterm_nn:∀D'∈T,0≤S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ):=fun D' hD'=>by
  have hPD':D.P_u.onDiv D':=(Finset.mem_filter.mp hD').2
  have hord_nn:0≤S.ordVal D' aPu.1:=
   (dvrOrd_nonneg_iff D'.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hPD' aPu.2)
  exact mul_nonneg hord_nn (Nat.cast_nonneg _)
 have hex_pos:∃C_u∈T,0<S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ):=by
  by_contra hall;push Not at hall
  have h0: ∑D'∈T,S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ)=0:=
   Finset.sum_eq_zero fun D' hD'=>le_antisymm (hall D' hD') (hterm_nn D' hD')
  omega
 obtain⟨C_u,hCu_T,hCu_pos⟩:=hex_pos
 have hCu_Pu:D.P_u.onDiv C_u:=(Finset.mem_filter.mp hCu_T).2
 have hCu_ne_E:C_u≠E:=fun hEq=>by
  rw[hEq,haPu_ordE,zero_mul] at hCu_pos;omega
 have hCu_term_le1:S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ)≤1:=by
  rw[←hsum1]
  exact Finset.single_le_sum hterm_nn hCu_T
 have hCu_term_eq1:S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ)=1:=by omega
 have hCu_ord_pos:0<S.ordVal C_u aPu.1:=by
  have h1:0≤S.ordVal C_u aPu.1:=
   (dvrOrd_nonneg_iff C_u.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hCu_Pu aPu.2)
  by_contra hle;have h0:S.ordVal C_u aPu.1=0:=by omega
  rw[h0,zero_mul] at hCu_term_eq1;omega
 have hCu_inter_pos:0<localInter S D.P_u C_u E:=
  (localInter_pos_iff S D.P_u hCu_ne_E).mpr ⟨hCu_Pu,D.hPuE⟩
 have hCu_ord_a:S.ordVal C_u aPu.1=1:=by nlinarith
 have hCu_ord_u:S.ordVal C_u D.u=1:=by rw[haPu_D C_u hCu_ne_E hCu_Pu,hCu_ord_a]

 have hCu_ord_v:S.ordVal C_u D.v=0:=by
  have hunit2:=D.h_s2_Pu
  have hunit0:=D.h_s0_E D.P_u D.hPuE
  obtain⟨w2,hw2⟩:=hunit2
  obtain⟨w0,hw0⟩:=hunit0
  have hw2_ord:S.ordVal C_u (S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1))=0:=by
   have huD:IsUnit (⟨w2.1.1,hCu_Pu w2.1.2⟩:C_u.1):=w2.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
   have hval:S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1)=w2.1.1:=
    (congr_arg Subtype.val hw2).symm
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit C_u.1 (Subtype.coe_ne_coe.mpr w2.ne_zero)).mpr ⟨hCu_Pu w2.1.2,huD⟩
  have hw0_ord:S.ordVal C_u (S'.coords 0/localDivEq S D.P_u H')=0:=by
   have huD:IsUnit (⟨w0.1.1,hCu_Pu w0.1.2⟩:C_u.1):=w0.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
   have hval:S'.coords 0/localDivEq S D.P_u H'=w0.1.1:=(congr_arg Subtype.val hw0).symm
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit C_u.1 (Subtype.coe_ne_coe.mpr w0.ne_zero)).mpr ⟨hCu_Pu w0.1.2,huD⟩
  have hlocE_ord:S.ordVal C_u (localEq S D.P_u E).1=0:=ordVal_localEq_ne S D.P_u hCu_Pu hCu_ne_E.symm
  have hdv_eq:D.v=(S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1)) *
    (localEq S D.P_u E).1/(S'.coords 0/localDivEq S D.P_u H'):=by
   change S'.coords 2/S'.coords 0=_
   field_simp [S'.coords_ne_zero 0,localDivEq_ne_zero S D.P_u H',
    localEq_val_ne_zero S D.P_u E]
  rw[hdv_eq,ordVal_div S C_u
   (mul_ne_zero (div_ne_zero (S'.coords_ne_zero 2)
     (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E))))
    (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E)))
   (div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S D.P_u H')),
   ordVal_mul S C_u (div_ne_zero (S'.coords_ne_zero 2)
     (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E))))
    (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E)),
   hw2_ord,hlocE_ord,hw0_ord,add_zero,sub_zero]
 refine⟨C_u,hCu_ne_E,hCu_Pu,hCu_ord_u,hCu_ord_v,fun D' hD'E hD'Cu ⟨P,hPD',hPE⟩=> ?_⟩
 by_cases hPu:P=D.P_u
 · subst hPu
   rw[haPu_D D' hD'E hPD']
   by_cases hD'T:D'∈T
   · have hsum_rest:S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ) +
       S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ)≤1:=by
      rw[←hsum1]
      have hpair:({D',C_u}:Finset S.toProjModel.PrimeDiv)⊆T:=by
       intro X hX;rcases Finset.mem_insert.mp hX with rfl | hX
       · exact hD'T
       · rw[Finset.mem_singleton.mp hX];exact hCu_T
      have hle:=Finset.sum_le_sum_of_subset_of_nonneg hpair (fun X hXT _=>hterm_nn X hXT)
      rw[Finset.sum_pair hD'Cu] at hle;exact hle
     have hD'_nn:0≤S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ):=hterm_nn D' hD'T
     have hD'_zero:S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ)=0:=by omega
     have hposI:(0:ℤ)<(localInter S D.P_u D' E:ℤ):=
      Nat.cast_pos.mpr ((localInter_pos_iff S D.P_u hD'E).mpr ⟨hPD',D.hPuE⟩)
     exact(mul_eq_zero.mp hD'_zero).resolve_right (ne_of_gt hposI)
   · by_contra hne0
     exact hD'T (Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hne0,hPD'⟩)
 · obtain⟨haP0,_,haP_D⟩:=ha_rel P hPE
   rw[haP_D D' hD'E hPD']
   obtain⟨w,hw⟩:=D.h_s1_E P hPE hPu
   have huD:IsUnit (⟨w.1.1,hPD' w.1.2⟩:D'.1):=w.isUnit.map (Subalgebra.inclusion hPD').toRingHom
   have hval:S'.coords 1/(localDivEq S P H'*(localEq S P E).1)=w.1.1:=
    (congr_arg Subtype.val hw).symm
   change S.ordVal D' (S'.coords 1/(localDivEq S P H'*(localEq S P E).1))=0
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit D'.1 (Subtype.coe_ne_coe.mpr w.ne_zero)).mpr ⟨hPD' w.1.2,huD⟩
lemma height_one_lt_maximalIdeal_R1(ctx:BlowupNormContext S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  have:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
  p< maximalIdeal ctx.R1:=by
 intro hlocR1
 obtain⟨C_u,_,hPu_Cu,hord_u,hord_v,_⟩:=exists_primeDiv_u_simple ctx
 have hR1_le_Cu:ctx.R1≤C_u.1:=
  le_trans (le_trans (O_QE_eq_R1 ctx).symm.le (O_QE_le_closedPt_on_E ctx D.hPuE)) hPu_Cu
 let p_u:Ideal ctx.R1:=(maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
 have hpu_prime:p_u.IsPrime:=Ideal.IsPrime.comap _
 have hpu_ne_bot:p_u≠ ⊥ := fun hbot=>by
  have hu_pu:(⟨D.u,ctx.u_mem_R1⟩:ctx.R1)∈p_u:=
   ((dvrOrd_pos_iff C_u.1 D.u_ne_zero).mp (by rw[show dvrOrd C_u.1 D.u=1 from hord_u];omega)).2
  rw[hbot,Ideal.mem_bot] at hu_pu
  exact D.u_ne_zero (congr_arg Subtype.val hu_pu)
 have hv_not_pu:(⟨D.v,ctx.v_mem_R1⟩:ctx.R1)∉p_u:=by
  intro hv_pu
  have hpos:0<dvrOrd C_u.1 D.v:=
   (dvrOrd_pos_iff C_u.1 D.v_ne_zero).mpr ⟨hR1_le_Cu ctx.v_mem_R1,hv_pu⟩
  change 0<S.ordVal C_u D.v at hpos;omega
 have hv_max:(⟨D.v,ctx.v_mem_R1⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
  rw[ctx.R1_maximalIdeal_eq_span_uv.1];exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
 have hpu_lt_max:p_u< maximalIdeal ctx.R1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpu_prime.ne_top) fun hEq=>hv_not_pu (hEq ▸ hv_max)
 have hmax_ht_ge2:(2:ℕ∞)≤(maximalIdeal ctx.R1).height:=by
  have hbot_lt:(⊥ : Ideal ctx.R1)<p_u:=bot_lt_iff_ne_bot.mpr hpu_ne_bot
  have h1:(1:ℕ∞)≤p_u.height:=by
   have h0:=Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
   exact le_trans (by simp) h0
  exact le_trans (add_le_add h1 (le_refl (1:ℕ∞))) (Ideal.height_add_one_le_of_lt_of_isPrime hpu_lt_max)
 refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp_prime.ne_top) fun hEq=> ?_
 rw[hEq] at hp_ht
 rw[hp_ht] at hmax_ht_ge2
 exact absurd hmax_ht_ge2 (by decide)
private lemma hR1_isIntegrallyClosed(ctx:BlowupNormContext S E S' H' D):
  IsIntegrallyClosed ctx.R1:=by
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:IsIntegrallyClosed ctx.R_norm:=ctx.hRnorm_ic
 let L1:Subalgebra C K:=locSubalgebra ctx.R_norm ctx.M1
 let:Algebra ctx.R_norm L1:=(Subalgebra.inclusion (le_locSubalgebra ctx.R_norm ctx.M1)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime L1 ctx.M1:=locSubalgebra_isLocalization ctx.R_norm ctx.M1
 have hL1_ic:IsIntegrallyClosed L1:=
  isIntegrallyClosed_of_isLocalization (R:=ctx.R_norm) (S:=L1)
   ctx.M1.primeCompl ctx.M1.primeCompl_le_nonZeroDivisors
 exact ctx.hR1.symm ▸ hL1_ic
private lemma locSubalgebra_R1_height_one_isDVR(ctx:BlowupNormContext S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  IsDiscreteValuationRing (locSubalgebra ctx.R1 p) ∧
   IsFractionRing (locSubalgebra ctx.R1 p) K:=by
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:IsNoetherianRing ctx.R_norm:=ctx.hRnorm_noeth
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=hR1_isIntegrallyClosed ctx
 have hR1_frac:IsFractionRing ctx.R1 K:=by
  have:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.affineChart_isFractionRing 0
  have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
  have:IsFractionRing ctx.O_QE K:=ctx.hOQE ▸ locSubalgebra_isFractionRing ctx.R0 ctx.qE
  exact(O_QE_eq_R1 ctx) ▸ this
 let O_p:Subalgebra C K:=locSubalgebra ctx.R1 p
 have hOp_local:IsLocalRing O_p:=locSubalgebra_isLocalRing ctx.R1 p
 have hOp_noeth:IsNoetherianRing O_p:=locSubalgebra_isNoetherianRing ctx.R1 p
 have hOp_frac:IsFractionRing O_p K:=locSubalgebra_isFractionRing ctx.R1 p
 let:Algebra ctx.R1 O_p:=(Subalgebra.inclusion (le_locSubalgebra ctx.R1 p)).toRingHom.toAlgebra
 have hOp_isLoc:IsLocalization.AtPrime O_p p:=locSubalgebra_isLocalization ctx.R1 p
 have hOp_ic:IsIntegrallyClosed O_p:=
  isIntegrallyClosed_of_isLocalization (R:=ctx.R1) (S:=O_p) p.primeCompl p.primeCompl_le_nonZeroDivisors
 have hp_ne_bot:p≠ ⊥ := fun hbot=>by
  rw[hbot,Ideal.height_eq_zero_iff.mpr ⟨⟨Ideal.isPrime_bot,le_rfl⟩,fun _ _ _=>bot_le⟩] at hp_ht
  exact zero_ne_one hp_ht
 have hmax_ne_bot:maximalIdeal O_p≠ ⊥ := fun hbot=>by
  obtain⟨a,ha_p,ha0⟩:∃a∈p,a≠0:=by
   by_contra h;push Not at h
   exact hp_ne_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  have ha_max:(⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p)∈maximalIdeal O_p:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p a).mp ha_p
  rw[hbot,Ideal.mem_bot] at ha_max
  exact ha0 (Subtype.ext (congr_arg (fun z:O_p=>z.1) ha_max))
 have hnot_field:¬ IsField O_p:=fun hf=>
  hmax_ne_bot (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
 have huniq_prime:∃! q:Ideal O_p,q≠ ⊥ ∧ q.IsPrime:=by
  refine⟨maximalIdeal O_p,⟨hmax_ne_bot,(maximalIdeal.isMaximal O_p).isPrime⟩, ?_⟩
  rintro q ⟨hq_ne_bot,hq_prime⟩
  let q':Ideal ctx.R1:=q.comap (Subalgebra.inclusion (le_locSubalgebra ctx.R1 p)).toRingHom
  have hq'_prime:q'.IsPrime:=Ideal.IsPrime.comap _
  have hq'_le_p:q'≤p:=fun x hx=>by
   by_contra hx_not
   have hu:IsUnit (⟨x.1,le_locSubalgebra ctx.R1 p x.2⟩:O_p):=
    not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p x).not.mp hx_not)
   exact hq_prime.ne_top (Ideal.eq_top_of_isUnit_mem q hx hu)
  have hq'_ne_bot:q'≠ ⊥ := fun hbot=>by
   obtain⟨y,hy_q,hy0⟩:∃y∈q,y≠0:=by
    by_contra h;push Not at h
    exact hq_ne_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
   obtain⟨a,s,hs,hy_eq⟩:=y.2
   have ha_q':a∈q':=by
    have hprod:(⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p) =
      y*⟨s.1,le_locSubalgebra ctx.R1 p s.2⟩:=Subtype.ext (by
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
     change a.1=y.1*s.1;rw[hy_eq,div_mul_cancel₀ _ hs0])
    change (⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p)∈q
    rw[hprod];exact q.mul_mem_right _ hy_q
   rw[hbot,Ideal.mem_bot] at ha_q'
   exact hy0 (Subtype.ext (by change y.1=0;rw[hy_eq,show a.1=0 from congr_arg Subtype.val ha_q',zero_div]))
  have hq'_eq_p:q'=p:=by
   by_contra hne
   have hlt:q'<p:=lt_of_le_of_ne hq'_le_p hne
   have hbot_lt:(⊥ : Ideal ctx.R1)<q':=bot_lt_iff_ne_bot.mpr hq'_ne_bot
   have h1:(1:ℕ∞)≤q'.height:=le_trans (by simp) (Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt)
   have h2:(2:ℕ∞)≤p.height:=le_trans (add_le_add h1 (le_refl (1:ℕ∞))) (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
   rw[hp_ht] at h2;exact absurd h2 (by decide)
  apply le_antisymm (IsLocalRing.le_maximalIdeal hq_prime.ne_top)
  intro y hy
  obtain⟨a,s,ha_p,hs_not,hy_eq⟩:=(mem_maximalIdeal_locSubalgebra_iff ctx.R1 p y).mp hy
  have ha_q:(⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p)∈q:=by
   change a∈q';rw[hq'_eq_p];exact ha_p
  have hs_inv:(⟨s.1⁻¹,⟨1,s,hs_not,by simp[one_div]⟩⟩:O_p) *
    ⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩=y:=Subtype.ext (by
   change s.1⁻¹*a.1=y.1;rw[hy_eq,div_eq_inv_mul])
  rw[←hs_inv];exact q.mul_mem_left _ ha_q
 exact⟨((IsDiscreteValuationRing.TFAE O_p hnot_field).out 4 1).mp
  (show IsIntegrallyClosed O_p∧ ∃! q:Ideal O_p,q≠ ⊥ ∧ q.IsPrime from ⟨hOp_ic,huniq_prime⟩),hOp_frac⟩
theorem height_one_prime_of_R1_is_primeDiv_meeting_E(ctx:BlowupNormContext S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  ∃D_p:S.toProjModel.PrimeDiv,
   D_p≠E ∧
   locSubalgebra ctx.R1 p=D_p.1 ∧
   ∃P:S.toProjModel.ClosedPt,P.onDiv D_p∧P.onDiv E:=by
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have hlocR1:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
 have hlocOQE:IsLocalRing ctx.O_QE:=ctx.hOQE ▸ locSubalgebra_isLocalRing ctx.R0 ctx.qE
 have hp_lt_max:p< maximalIdeal ctx.R1:=height_one_lt_maximalIdeal_R1 ctx p hp_ht
 let O_p:Subalgebra C K:=locSubalgebra ctx.R1 p
 have hOp_local:IsLocalRing O_p:=locSubalgebra_isLocalRing ctx.R1 p
 obtain⟨hOp_dvr,hOp_frac⟩:=locSubalgebra_R1_height_one_isDVR ctx p hp_ht
 have hR0_le_OQE:ctx.R0≤ctx.O_QE:=ctx.hOQE ▸ le_locSubalgebra ctx.R0 ctx.qE
 have hR0_le_R1:ctx.R0≤ctx.R1:=le_trans hR0_le_OQE ctx.hOQE_le_R1
 have hR0_le_Op:ctx.R0≤O_p:=le_trans hR0_le_R1 (le_locSubalgebra ctx.R1 p)

 let p0:Ideal ctx.R0:=(maximalIdeal O_p).comap (Subalgebra.inclusion hR0_le_Op).toRingHom
 have hp0_prime:p0.IsPrime:=Ideal.IsPrime.comap _
 have hp0_not_max:¬ p0.IsMaximal:=by
  have hp0_le_qE:p0≤ctx.qE:=by
   intro x hx
   have hx_p:(⟨x.1,hR0_le_R1 x.2⟩:ctx.R1)∈p:=
    (mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp hx)
   have hx_mR1:(⟨x.1,hR0_le_R1 x.2⟩:ctx.R1)∈maximalIdeal ctx.R1:=hp_lt_max.le hx_p
   have hx_mOQE:(⟨x.1,hR0_le_OQE x.2⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    exact(IsLocalRing.mem_maximalIdeal _).mp hx_mR1 (hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom)
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE x).mpr
    (fun hu=>(IsLocalRing.mem_maximalIdeal _).mp hx_mOQE
     (hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE.symm).toRingHom))
  intro hmax
  have hp0_eq_qE:p0=ctx.qE:=hmax.eq_of_le ctx.hqE_max.ne_top hp0_le_qE

  apply hp_lt_max.not_ge
  intro y hy
  have hyOQE:y.1∈locSubalgebra ctx.R0 ctx.qE:=ctx.hOQE ▸ ((O_QE_eq_R1 ctx).symm ▸ y.2)
  obtain⟨a,s,hs_not,hy_eq⟩:=hyOQE
  have ha_qE:a∈ctx.qE:=by
   by_contra ha_not
   have hy_unit:IsUnit y:=isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/a.1,(O_QE_eq_R1 ctx) ▸ (ctx.hOQE ▸ ⟨s,a,ha_not,rfl⟩)⟩,Subtype.ext (by
     have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     change y.1*(s.1/a.1)=1;rw[hy_eq];field_simp [ha0,hs0])⟩
   exact(IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
  have ha_p:(⟨a.1,hR0_le_R1 a.2⟩:ctx.R1)∈p:=by
   have ha_p0:a∈p0:=hp0_eq_qE.symm ▸ ha_qE
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp ha_p0)
  have hprod:y=⟨s.1⁻¹,(O_QE_eq_R1 ctx) ▸ (ctx.hOQE ▸ ⟨1,s,hs_not,by simp[one_div]⟩)⟩ *
    ⟨a.1,hR0_le_R1 a.2⟩:=Subtype.ext (by change y.1=s.1⁻¹*a.1;rw[hy_eq,div_eq_inv_mul])
  rw[hprod];exact p.mul_mem_left _ ha_p

 have hDp_ex:∃D_p:S.toProjModel.PrimeDiv,O_p=D_p.1:=by
  rcases S.toProjModel.exists_unique_center_of_dvr O_p with ⟨P,hdomP⟩ | ⟨D_p,hdomD⟩
  · exfalso

    have hchart_ex:∃α:Fin (S'.numCoords+1),S'.affineChart α≤P.1:=by
     by_cases hPE:P.onDiv E
     · exact⟨0,ctx.hR0 ▸ le_trans hR0_le_OQE (O_QE_le_closedPt_on_E ctx hPE)⟩
     · obtain⟨α,_,huα⟩:=D.h_bpf_off_E P hPE
       obtain⟨uα,huα_eq⟩:=huα
       refine⟨α, ?_⟩
       change Algebra.adjoin C _≤P.1;rw[Algebra.adjoin_le_iff]
       rintro _ ⟨β,rfl⟩
       have hsα0:S'.coords α/localDivEq S P H'≠0:=
        div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
       have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/localDivEq S P H')⁻¹:=by
        have h1:=congr_arg Subtype.val uα.mul_inv
        have h2:uα.1.1=S'.coords α/localDivEq S P H':=congr_arg Subtype.val huα_eq
        apply mul_left_cancel₀ hsα0;rw[mul_inv_cancel₀ hsα0, ←h2];exact h1
       have heq:S'.coords β/S'.coords α=(S'.coords β/localDivEq S P H')*(uα⁻¹:P.1ˣ).1.1:=by
        rw[huα_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero α]
       dsimp only;rw[heq]
       exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem β)) (uα⁻¹:P.1ˣ).1.2
    obtain⟨α,hAα_le_P⟩:=hchart_ex
    have hAα_le_Op:S'.affineChart α≤O_p:=le_trans hAα_le_P hdomP.1

    let mPα:Ideal (S'.affineChart α):=(maximalIdeal P.1).comap (Subalgebra.inclusion hAα_le_P).toRingHom
    have hmPα_max:mPα.IsMaximal:=by
     let evα:S'.affineChart α →+* C:=P.ev.toRingHom.comp (Subalgebra.inclusion hAα_le_P).toRingHom
     have hker:RingHom.ker evα=mPα:=by
      ext x;exact P.ev_eq_zero_iff ⟨x.1,hAα_le_P x.2⟩
     have hsurj:Function.Surjective evα:=fun c=>⟨algebraMap C _ c,by
      change P.ev (algebraMap C P.1 c)=c;exact P.ev_algebraMap c⟩
     rw[←hker];exact RingHom.ker_isMaximal_of_surjective evα hsurj
    let pα:Ideal (S'.affineChart α):=(maximalIdeal O_p).comap (Subalgebra.inclusion hAα_le_Op).toRingHom
    have hpα_prime:pα.IsPrime:=Ideal.IsPrime.comap _
    have hpα_eq_mPα:pα=mPα:=
     (hmPα_max.eq_of_le hpα_prime.ne_top fun x hx=>hdomP.2 ⟨x.1,hAα_le_P x.2⟩ hx).symm
    have hpα_max:pα.IsMaximal:=hpα_eq_mPα ▸ hmPα_max

    have hA0_le_Op:S'.affineChart 0≤O_p:=ctx.hR0 ▸ hR0_le_Op
    let p0':Ideal (S'.affineChart 0):=(maximalIdeal O_p).comap (Subalgebra.inclusion hA0_le_Op).toRingHom
    have hp0'_prime:p0'.IsPrime:=Ideal.IsPrime.comap _
    have hnot_p0':(⟨S'.coords α/S'.coords 0,S'.ratio_mem_affineChart α 0⟩:S'.affineChart 0)∉p0':=by
     intro hmem
     have h1_mOp:(1:O_p)∈maximalIdeal O_p:=by
      have hprod:(1:O_p) =
        ⟨S'.coords α/S'.coords 0,hA0_le_Op (S'.ratio_mem_affineChart α 0)⟩ *
        ⟨S'.coords 0/S'.coords α,hAα_le_Op (S'.ratio_mem_affineChart 0 α)⟩:=Subtype.ext (by
       change (1:K)=(S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)
       field_simp [S'.coords_ne_zero α,S'.coords_ne_zero 0])
      rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ hmem
     exact(maximalIdeal.isMaximal O_p).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mOp isUnit_one)
    obtain⟨hle',_,heq_loc⟩:=S'.locSubalgebra_affineChart_eq_of_mem 0 α p0' hnot_p0'

    have hp0'_loc_le_Op:locSubalgebra (S'.affineChart 0) p0'≤O_p:=by
     rintro x ⟨a,s,hs,rfl⟩
     have hs_u:IsUnit (⟨s.1,hA0_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hs0:s.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨s.1,hA0_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
     obtain⟨w,hw⟩:=hs_u
     have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     rw[div_eq_mul_inv, ←hwinv]
     exact O_p.mul_mem (hA0_le_Op a.2) (w⁻¹:O_pˣ).1.2
    have:IsLocalRing (locSubalgebra (S'.affineChart 0) p0'):=locSubalgebra_isLocalRing _ p0'
    have:IsLocalRing (locSubalgebra (S'.affineChart α) pα):=locSubalgebra_isLocalRing _ pα
    have hdom0:ProjModel.IsDominatedBy (locSubalgebra (S'.affineChart 0) p0') O_p:=by
     refine⟨hp0'_loc_le_Op,fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hx_eq⟩:=(mem_maximalIdeal_locSubalgebra_iff _ p0' x).mp hx
     have hs_u:IsUnit (⟨s.1,hA0_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hs0:s.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨s.1,hA0_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
     obtain⟨w,hw⟩:=hs_u
     have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     have hprod:(⟨x.1,hp0'_loc_le_Op x.2⟩:O_p)=⟨a.1,hA0_le_Op a.2⟩*(w⁻¹:O_pˣ).1:=
      Subtype.ext (by change x.1=a.1*(w⁻¹:O_pˣ).1.1;rw[hx_eq,hwinv,div_eq_mul_inv])
     rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ ha
    have hdomα:ProjModel.IsDominatedBy (locSubalgebra (S'.affineChart α) pα) O_p:=by
     have hleα:locSubalgebra (S'.affineChart α) pα≤O_p:=by
      rintro x ⟨a,s,hs,rfl⟩
      have hs_u:IsUnit (⟨s.1,hAα_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
      have hs0:s.1≠0:=fun h0=>not_isUnit_zero
       (Subtype.ext (show(⟨s.1,hAα_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
      obtain⟨w,hw⟩:=hs_u
      have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
       have h1:=congr_arg Subtype.val w.mul_inv
       have h2:w.1.1=s.1:=congr_arg Subtype.val hw
       apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
      rw[div_eq_mul_inv, ←hwinv]
      exact O_p.mul_mem (hAα_le_Op a.2) (w⁻¹:O_pˣ).1.2
     refine⟨hleα,fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hx_eq⟩:=(mem_maximalIdeal_locSubalgebra_iff _ pα x).mp hx
     have hs_u:IsUnit (⟨s.1,hAα_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hs0:s.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨s.1,hAα_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
     obtain⟨w,hw⟩:=hs_u
     have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     have hprod:(⟨x.1,hleα x.2⟩:O_p)=⟨a.1,hAα_le_Op a.2⟩*(w⁻¹:O_pˣ).1:=
      Subtype.ext (by change x.1=a.1*(w⁻¹:O_pˣ).1.1;rw[hx_eq,hwinv,div_eq_mul_inv])
     rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ ha
    have hloc_eq:locSubalgebra (S'.affineChart 0) p0'=locSubalgebra (S'.affineChart α) pα:=
     S'.center_unique_of_dominated O_p 0 α p0' pα hdom0 hdomα
    have:Algebra.FiniteType C (S'.affineChart 0):=S'.affineChart_finiteType 0
    have:Algebra.FiniteType C (S'.affineChart α):=S'.affineChart_finiteType α
    have hsurjα:=(ProjModel.isMaximal_iff_residueField_surjective (S'.affineChart α) pα).mp hpα_max
    have hp0'_max:p0'.IsMaximal:=by
     rw[ProjModel.isMaximal_iff_residueField_surjective (S'.affineChart 0) p0']
     let eO:=Subalgebra.equivOfEq _ _ hloc_eq
     let eRes:=IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
     intro y
     obtain⟨c,hc⟩:=hsurjα (eRes y)
     refine⟨c,eRes.injective ?_⟩
     rw[←hc]
     exact residueField_mapEquiv_algebraMap eO c
    have hp0_max:p0.IsMaximal:=by
     let eR0:=Subalgebra.equivOfEq _ _ ctx.hR0
     have heq_p:p0=p0'.comap eR0.toRingHom:=by ext x;rfl
     rw[heq_p]
     exact Ideal.comap_isMaximal_of_surjective eR0.toRingHom eR0.surjective
    exact hp0_not_max hp0_max
  · exact⟨D_p,(eq_of_dvr_le_dvr_local hdomD).symm⟩
 obtain⟨D_p,hOp_eq_Dp⟩:=hDp_ex

 have hDp_ne_E:D_p≠E:=by
  intro hEq
  have hOp_eq_E:O_p=E.1:=hOp_eq_Dp.trans (congr_arg Subtype.val hEq)
  apply hp_lt_max.not_ge
  intro y hy
  have hy_mE:(⟨y.1,ctx.hR1_le_E y.2⟩:E.1)∈maximalIdeal E.1:=by
   have hy_uv:y∈Ideal.span ({⟨D.u,ctx.u_mem_R1⟩,⟨D.v,ctx.v_mem_R1⟩}:Set ctx.R1):=
    ctx.R1_maximalIdeal_eq_span_uv.1 ▸ hy
   rw[Ideal.mem_span_pair] at hy_uv
   obtain⟨a,b,hab⟩:=hy_uv
   have hu_mE:(⟨D.u,D.u_mem_E⟩:E.1)∈maximalIdeal E.1:=
    ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
   have hv_mE:(⟨D.v,D.v_mem_E⟩:E.1)∈maximalIdeal E.1:=
    ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v=1 from D.ordVal_v];omega)).2
   have heq:(⟨y.1,ctx.hR1_le_E y.2⟩:E.1) =
     ⟨a.1,ctx.hR1_le_E a.2⟩*⟨D.u,D.u_mem_E⟩+⟨b.1,ctx.hR1_le_E b.2⟩*⟨D.v,D.v_mem_E⟩:=
    Subtype.ext (congr_arg Subtype.val hab).symm
   rw[heq];exact(maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
    ((maximalIdeal E.1).mul_mem_left _ hv_mE)
  exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p y).mpr fun hu=>
   (IsLocalRing.mem_maximalIdeal _).mp hy_mE (hu.map (Subalgebra.equivOfEq _ _ hOp_eq_E).toRingHom)

 have hOQE_le_Dp:ctx.O_QE≤D_p.1:=
  hOp_eq_Dp ▸ le_trans ctx.hOQE_le_R1 (le_locSubalgebra ctx.R1 p)
 let f:ctx.O_QE →+* ResidueField D_p.1:=
  (IsLocalRing.residue D_p.1).comp (Subalgebra.inclusion hOQE_le_Dp).toRingHom
 obtain⟨V_L,hV_L,hloc_L⟩:=IsLocalRing.exists_factor_valuationRing f

 let W_sub:Subring K:=
  { carrier:={x:K | ∃hx:x∈D_p.1,IsLocalRing.residue D_p.1 ⟨x,hx⟩∈V_L}
    zero_mem':=⟨D_p.1.zero_mem,by
     rw[show(⟨0,D_p.1.zero_mem⟩:D_p.1)=0 from rfl,map_zero];exact V_L.zero_mem⟩
    one_mem':=⟨D_p.1.one_mem,by
     rw[show(⟨1,D_p.1.one_mem⟩:D_p.1)=1 from rfl,map_one];exact V_L.one_mem⟩
    add_mem':=fun ⟨hx,hrx⟩ ⟨hy,hry⟩=>
     ⟨D_p.1.add_mem hx hy,by
      rw[show(⟨_,D_p.1.add_mem hx hy⟩:D_p.1)=⟨_,hx⟩+⟨_,hy⟩ from rfl,map_add]
      exact V_L.add_mem _ _ hrx hry⟩
    neg_mem':=fun ⟨hx,hrx⟩=>
     ⟨D_p.1.neg_mem hx,by
      rw[show(⟨_,D_p.1.neg_mem hx⟩:D_p.1)= -⟨_,hx⟩ from rfl,map_neg]
      exact V_L.neg_mem _ hrx⟩
    mul_mem':=fun ⟨hx,hrx⟩ ⟨hy,hry⟩=>
     ⟨D_p.1.mul_mem hx hy,by
      rw[show(⟨_,D_p.1.mul_mem hx hy⟩:D_p.1)=⟨_,hx⟩*⟨_,hy⟩ from rfl,map_mul]
      exact V_L.mul_mem _ _ hrx hry⟩ }
 let W_comp:ValuationSubring K:=ValuationSubring.ofSubring W_sub fun x=>by
  by_cases hx:x=0
  · left;rw[hx];exact W_sub.zero_mem
  · by_cases hxD:x∈D_p.1
    · by_cases hxm:(⟨x,hxD⟩:D_p.1)∈maximalIdeal D_p.1
      · left;refine⟨hxD, ?_⟩
        rw[(IsLocalRing.residue_eq_zero_iff _).mpr hxm];exact V_L.zero_mem
      · have hx_u:IsUnit (⟨x,hxD⟩:D_p.1):=IsLocalRing.notMem_maximalIdeal.mp hxm
        obtain⟨w,hw⟩:=hx_u
        have hwinv:(w⁻¹:D_p.1ˣ).1.1=x⁻¹:=by
         have h1:=congr_arg Subtype.val w.mul_inv
         have h2:w.1.1=x:=congr_arg Subtype.val hw
         apply mul_left_cancel₀ hx;rw[mul_inv_cancel₀ hx, ←h2];exact h1
        have hxinvD:x⁻¹∈D_p.1:=hwinv ▸ (w⁻¹:D_p.1ˣ).1.2
        rcases V_L.mem_or_inv_mem (IsLocalRing.residue D_p.1 ⟨x,hxD⟩) with h1 | h2
        · left;exact⟨hxD,h1⟩
        · right;refine⟨hxinvD, ?_⟩
          have hres_inv:IsLocalRing.residue D_p.1 ⟨x⁻¹,hxinvD⟩ =
            (IsLocalRing.residue D_p.1 ⟨x,hxD⟩)⁻¹:=by
           have hne:IsLocalRing.residue D_p.1 ⟨x,hxD⟩≠0:=by
            rw[ne_eq,IsLocalRing.residue_eq_zero_iff];exact hxm
           apply mul_left_cancel₀ hne
           rw[←map_mul,mul_inv_cancel₀ hne]
           have hprod:(⟨x,hxD⟩:D_p.1)*⟨x⁻¹,hxinvD⟩=1:=Subtype.ext (mul_inv_cancel₀ hx)
           rw[hprod,map_one]
          rw[hres_inv];exact h2
    · right
      have hlt0:dvrOrd D_p.1 x<0:=by
       by_contra hge;exact hxD ((dvrOrd_nonneg_iff D_p.1 hx).mp (by omega))
      have hpos:0<dvrOrd D_p.1 x⁻¹:=by rw[dvrOrd_inv];omega
      obtain⟨hxinvD,hxinv_m⟩:=(dvrOrd_pos_iff D_p.1 (inv_ne_zero hx)).mp hpos
      exact⟨hxinvD,by rw[(IsLocalRing.residue_eq_zero_iff _).mpr hxinv_m];exact V_L.zero_mem⟩
 have hC_W:∀c:C,algebraMap C K c∈W_comp:=fun c=>
  ⟨D_p.1.algebraMap_mem c,hV_L (algebraMap C ctx.O_QE c)⟩
 have hW_le_Dp:∀x:K,x∈W_comp→x∈D_p.1:=fun _ hx=>hx.1

 have hW_ne_Dp:¬ (∀x:K,x∈D_p.1→x∈W_comp):=by
  intro hall
  obtain⟨z,hz_max,hz_notp⟩:∃z:ctx.R1,z∈maximalIdeal ctx.R1∧z∉p:=by
   by_contra h;push Not at h
   exact hp_lt_max.not_ge fun z hz=>by
    by_contra hz_not;exact hz_not (h z hz)
  have hz_OQE:z.1∈ctx.O_QE:=(O_QE_eq_R1 ctx).symm ▸ z.2
  have hz_mOQE:(⟨z.1,hz_OQE⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   exact(IsLocalRing.mem_maximalIdeal z).mp hz_max (hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom)
  have hfz_mVL:(⟨f ⟨z.1,hz_OQE⟩,hV_L ⟨z.1,hz_OQE⟩⟩:V_L)∈maximalIdeal V_L:=
   (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
    (IsLocalRing.mem_maximalIdeal _).mp hz_mOQE (hloc_L.map_nonunit _ hu)
  have hz_uDp:IsUnit (⟨z.1,hOQE_le_Dp hz_OQE⟩:D_p.1):=by
   have hz_uOp:IsUnit (⟨z.1,le_locSubalgebra ctx.R1 p z.2⟩:O_p):=
    not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p z).not.mp hz_notp)
   exact hz_uOp.map (Subalgebra.equivOfEq _ _ hOp_eq_Dp).toRingHom
  have hfz_ne0:f ⟨z.1,hz_OQE⟩≠0:=by
   change IsLocalRing.residue D_p.1 ⟨z.1,hOQE_le_Dp hz_OQE⟩≠0
   rw[ne_eq,IsLocalRing.residue_eq_zero_iff]
   exact IsLocalRing.notMem_maximalIdeal.mpr hz_uDp
  have hz0:z.1≠0:=fun h0=>hz_notp (by rw[show z=0 from Subtype.ext h0];exact p.zero_mem)
  obtain⟨w,hw⟩:=hz_uDp
  have hwinv:(w⁻¹:D_p.1ˣ).1.1=z.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=z.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hz0;rw[mul_inv_cancel₀ hz0, ←h2];exact h1
  have hzinv_Dp:z.1⁻¹∈D_p.1:=hwinv ▸ (w⁻¹:D_p.1ˣ).1.2
  have hzinv_VL:IsLocalRing.residue D_p.1 ⟨z.1⁻¹,hzinv_Dp⟩∈V_L:=(hall z.1⁻¹ hzinv_Dp).2
  have hprod_VL:(⟨f ⟨z.1,hz_OQE⟩,hV_L ⟨z.1,hz_OQE⟩⟩:V_L) *
    ⟨IsLocalRing.residue D_p.1 ⟨z.1⁻¹,hzinv_Dp⟩,hzinv_VL⟩=1:=by
   apply Subtype.ext
   change IsLocalRing.residue D_p.1 ⟨z.1,hOQE_le_Dp hz_OQE⟩ *
    IsLocalRing.residue D_p.1 ⟨z.1⁻¹,hzinv_Dp⟩=1
   rw[←map_mul,show(⟨z.1,hOQE_le_Dp hz_OQE⟩:D_p.1)*⟨z.1⁻¹,hzinv_Dp⟩=1 from
    Subtype.ext (mul_inv_cancel₀ hz0),map_one]
  exact(IsLocalRing.mem_maximalIdeal _).mp hfz_mVL (isUnit_iff_exists_inv.mpr ⟨_,hprod_VL⟩)
 have hW_ne_top:W_comp≠ ⊤ := fun htop=>
  hW_ne_Dp fun x _=>htop ▸ ValuationSubring.mem_top x

 obtain⟨j,q,hq_prime,hdomW,hq_ne_bot_fn,_⟩:=
  S.toProjModel.exists_unique_center_of_valuationSubring W_comp hC_W
 have hq_ne_bot:q≠ ⊥ := hq_ne_bot_fn hW_ne_top
 have hq_max:q.IsMaximal:=by
  by_contra hnot_max
  let D':S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart j) q,j,q,hq_prime,hq_ne_bot,hnot_max,rfl⟩
  have:IsDiscreteValuationRing D'.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D'
  have:IsLocalRing D'.1:=inferInstance
  have:IsFractionRing D'.1 K:=ProjModel.PrimeDiv.instIsFractionRing D'
  have hD'_le_Dp:D'.1≤D_p.1:=fun x hx=>hW_le_Dp x (hdomW.1 hx)

  have hD'_eq_Dp:D'.1=D_p.1:=by
   have hdom':ProjModel.IsDominatedBy D'.1 D_p.1:=by
    refine⟨hD'_le_Dp,fun x hx=> ?_⟩
    by_contra hnot_m
    have hx_u:IsUnit (⟨x.1,hD'_le_Dp x.2⟩:D_p.1):=IsLocalRing.notMem_maximalIdeal.mp hnot_m

    have hx0:x.1≠0:=fun h0=>not_isUnit_zero
     (Subtype.ext (show(⟨x.1,hD'_le_Dp x.2⟩:D_p.1).1=(0:D_p.1).1 from h0) ▸ hx_u)
    obtain⟨w,hw⟩:=hx_u
    have hwinv:(w⁻¹:D_p.1ˣ).1.1=x.1⁻¹:=by
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=x.1:=congr_arg Subtype.val hw
     apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0, ←h2];exact h1
    have hxinv_Dp:x.1⁻¹∈D_p.1:=hwinv ▸ (w⁻¹:D_p.1ˣ).1.2
    have hx_pos:0<dvrOrd D'.1 x.1:=(dvrOrd_pos_iff D'.1 hx0).mpr ⟨x.2,hx⟩

    obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D_p.1
    have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
    let n:ℕ:=(-dvrOrd D'.1 ϖ.1⁻¹).toNat
    have hmul_D':x.1^n*ϖ.1⁻¹∈D'.1:=by
     have hord_nn:0≤dvrOrd D'.1 (x.1^n*ϖ.1⁻¹):=by
      rw[dvrOrd_mul D'.1 (pow_ne_zero n hx0) (inv_ne_zero hϖ0)]
      have hpow:dvrOrd D'.1 (x.1^n)=(n:ℤ)*dvrOrd D'.1 x.1:=by
       induction n with
       | zero=>simp[dvrOrd_one]
       | succ k ih=>rw[pow_succ,dvrOrd_mul D'.1 (pow_ne_zero k hx0) hx0,ih];push_cast;ring
      have hn_ge: -dvrOrd D'.1 ϖ.1⁻¹≤(n:ℤ):=Int.self_le_toNat _
      have hn_nn:(0:ℤ)≤(n:ℤ):=Int.natCast_nonneg n
      rw[hpow];nlinarith
     exact(dvrOrd_nonneg_iff D'.1 (mul_ne_zero (pow_ne_zero n hx0) (inv_ne_zero hϖ0))).mp hord_nn
    have hϖinv_Dp:ϖ.1⁻¹∈D_p.1:=by
     have heq:ϖ.1⁻¹=(x.1⁻¹)^n*(x.1^n*ϖ.1⁻¹):=by
      rw[inv_pow, ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n hx0),one_mul]
     rw[heq];exact D_p.1.mul_mem (D_p.1.pow_mem hxinv_Dp n) (hD'_le_Dp hmul_D')
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hϖinv_Dp⟩,Subtype.ext (mul_inv_cancel₀ hϖ0)⟩)
   exact eq_of_dvr_le_dvr_local hdom'
  exact hW_ne_Dp fun x hx=>hdomW.1 (show x∈D'.1 from hD'_eq_Dp.symm ▸ hx)
 let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) q,j,q,hq_max,rfl⟩
 have hPDp:P.onDiv D_p:=fun x hx=>hW_le_Dp x (hdomW.1 hx)

 have hPE:P.onDiv E:=by
  by_contra hnotE
  obtain⟨α,hα0,huα⟩:=D.h_bpf_off_E P hnotE
  obtain⟨uα,huα_eq⟩:=huα
  have hsα0:S'.coords α/localDivEq S P H'≠0:=
   div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
  have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/localDivEq S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val uα.mul_inv
   have h2:uα.1.1=S'.coords α/localDivEq S P H':=congr_arg Subtype.val huα_eq
   apply mul_left_cancel₀ hsα0;rw[mul_inv_cancel₀ hsα0, ←h2];exact h1
  have hinv_P:S'.coords 0/S'.coords α∈P.1:=by
   have heq:S'.coords 0/S'.coords α=(S'.coords 0/localDivEq S P H')*(uα⁻¹:P.1ˣ).1.1:=by
    rw[huα_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero α]
   rw[heq]
   exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem 0)) (uα⁻¹:P.1ˣ).1.2
  have hinv_W:S'.coords 0/S'.coords α∈W_comp:=hdomW.1 hinv_P

  have hratio_qE:(⟨S'.coords α/S'.coords 0,ctx.hR0 ▸ S'.ratio_mem_affineChart α 0⟩:ctx.R0)∈ctx.qE:=by
   have hpos:0<S.ordVal E (S'.coords α/S'.coords 0):=by
    rw[ordVal_div S E (S'.coords_ne_zero α) (S'.coords_ne_zero 0),D.h0_ordE]
    have:=D.h_i_ordE α hα0;omega
   exact ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero α) (S'.coords_ne_zero 0))).mp hpos).2
  have hratio_mOQE:(⟨S'.coords α/S'.coords 0,
    hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE _).mp hratio_qE
    (hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE).toRingHom)
  have hratio_mVL:(⟨f ⟨S'.coords α/S'.coords 0,hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩,
    hV_L _⟩:V_L)∈maximalIdeal V_L:=
   (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
    (IsLocalRing.mem_maximalIdeal _).mp hratio_mOQE (hloc_L.map_nonunit _ hu)
  have hprod_VL:(⟨f ⟨S'.coords α/S'.coords 0,hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩,
    hV_L _⟩:V_L)*⟨IsLocalRing.residue D_p.1 ⟨S'.coords 0/S'.coords α,hinv_W.1⟩,hinv_W.2⟩=1:=by
   apply Subtype.ext
   change IsLocalRing.residue D_p.1 ⟨S'.coords α/S'.coords 0,_⟩ *
    IsLocalRing.residue D_p.1 ⟨S'.coords 0/S'.coords α,hinv_W.1⟩=1
   rw[←map_mul]
   have h1:(⟨S'.coords α/S'.coords 0,hOQE_le_Dp (hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0))⟩:D_p.1) *
     ⟨S'.coords 0/S'.coords α,hinv_W.1⟩=1:=Subtype.ext (by
    change (S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)=1
    field_simp [S'.coords_ne_zero α,S'.coords_ne_zero 0])
   rw[h1,map_one]
  exact(IsLocalRing.mem_maximalIdeal _).mp hratio_mVL (isUnit_iff_exists_inv.mpr ⟨_,hprod_VL⟩)
 exact⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩
theorem isSmoothLocal2D_contracted_pt(ctx:BlowupNormContext S E S' H' D):
  IsSmoothLocal2D ctx.O_QE:=by
 have hOQE_eq:ctx.O_QE=ctx.R1:=O_QE_eq_R1 ctx
 suffices hR1_sm:IsSmoothLocal2D ctx.R1 from
  IsSmoothLocal2D.of_ringEquiv (Subalgebra.equivOfEq _ _ hOQE_eq.symm).toRingEquiv
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:IsNoetherianRing ctx.R_norm:=ctx.hRnorm_noeth
 have:IsIntegrallyClosed ctx.R_norm:=ctx.hRnorm_ic
 have hR1_local:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=hR1_isIntegrallyClosed ctx
 obtain⟨C_u,hCu_ne_E,hPu_Cu,hord_u,hord_v,hord_other⟩:=exists_primeDiv_u_simple ctx
 have hR1_le_Cu:ctx.R1≤C_u.1:=
  le_trans (le_trans hOQE_eq.symm.le (O_QE_le_closedPt_on_E ctx D.hPuE)) hPu_Cu
 let u1:ctx.R1:=⟨D.u,ctx.u_mem_R1⟩
 let v1:ctx.R1:=⟨D.v,ctx.v_mem_R1⟩
 have hu1_ne0:u1≠0:=fun h0=>D.u_ne_zero (congr_arg Subtype.val h0)
 let p_u:Ideal ctx.R1:=(maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
 have hpu_prime:p_u.IsPrime:=Ideal.IsPrime.comap _

 have hspan_u_eq:Ideal.span ({u1}:Set ctx.R1)=p_u:=by
  apply le_antisymm
  · rw[Ideal.span_singleton_le_iff_mem]
    exact((dvrOrd_pos_iff C_u.1 D.u_ne_zero).mp (by rw[show dvrOrd C_u.1 D.u=1 from hord_u];omega)).2
  · intro x hx_pu
    refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hu1_ne0 ?_
    intro p hp_prime hp_ht
    obtain⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩:=
     height_one_prime_of_R1_is_primeDiv_meeting_E ctx p hp_ht
    have hdiv_Dp:x.1/D.u∈D_p.1:=by
     by_cases hx0:x.1=0
     · rw[hx0,zero_div];exact D_p.1.zero_mem
     · refine(dvrOrd_nonneg_iff D_p.1 (div_ne_zero hx0 D.u_ne_zero)).mp ?_
       rw[dvrOrd_div D_p.1 hx0 D.u_ne_zero]
       by_cases hEq:D_p=C_u
       · rw[hEq]
         have hx_pos:0<dvrOrd C_u.1 x.1:=(dvrOrd_pos_iff C_u.1 hx0).mpr ⟨hR1_le_Cu x.2,hx_pu⟩
         rw[show dvrOrd C_u.1 D.u=1 from hord_u];omega
       · have hu_zero:dvrOrd D_p.1 D.u=0:=hord_other D_p hDp_ne_E hEq ⟨P,hPDp,hPE⟩
         have hx_nn:0≤dvrOrd D_p.1 x.1:=
          (dvrOrd_nonneg_iff D_p.1 hx0).mpr (hOp_eq_Dp ▸ le_locSubalgebra ctx.R1 p x.2)
         omega
    obtain⟨a,s,hs_not,hdiv_eq⟩:=show x.1/D.u∈locSubalgebra ctx.R1 p from hOp_eq_Dp.symm ▸ hdiv_Dp
    refine⟨s,hs_not,Ideal.mem_span_singleton.mpr ⟨a,Subtype.ext ?_⟩⟩
    have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
    change s.1*x.1=D.u*a.1
    have h1:=congr_arg (· * (D.u*s.1)) hdiv_eq
    field_simp [D.u_ne_zero,hs0] at h1
    linear_combination h1
 have hspan_u_prime:(Ideal.span ({u1}:Set ctx.R1)).IsPrime:=hspan_u_eq ▸ hpu_prime
 let Q:=ctx.R1 ⧸ Ideal.span ({u1}:Set ctx.R1)
 have hQ_dom:IsDomain Q:=(Ideal.Quotient.isDomain_iff_prime _).mpr hspan_u_prime
 have hQ_noeth:IsNoetherianRing Q:=isNoetherianRing_of_surjective ctx.R1 Q _ Ideal.Quotient.mk_surjective
 have hQ_local:IsLocalRing Q:=IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
 have hv_not_u:v1∉Ideal.span ({u1}:Set ctx.R1):=by
  rw[hspan_u_eq]
  intro hv_pu
  have hpos:0<dvrOrd C_u.1 D.v:=(dvrOrd_pos_iff C_u.1 D.v_ne_zero).mpr ⟨hR1_le_Cu ctx.v_mem_R1,hv_pu⟩
  change 0<S.ordVal C_u D.v at hpos;omega
 have hmaxQ:maximalIdeal Q=Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)) v1}:Set Q):=by
  have h1:=IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)))
   Ideal.Quotient.mk_surjective
  rw[←h1,ctx.R1_maximalIdeal_eq_span_uv.1,Ideal.map_span]
  apply le_antisymm
  · rw[Ideal.span_le];rintro _ ⟨y,hy | hy,rfl⟩
    · rw[hy];rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u1))];exact Ideal.zero_mem _
    · rw[Set.mem_singleton_iff.mp hy];exact Ideal.subset_span rfl
  · rw[Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨v1,Set.mem_insert_of_mem u1 rfl,rfl⟩
 have hQ_not_field:¬ IsField Q:=fun hf=>by
  have hbot:maximalIdeal Q= ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hv_zero:Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)) v1=0:=by
   rw[←Ideal.mem_bot, ←hbot,hmaxQ];exact Ideal.subset_span rfl
  exact hv_not_u (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
 have hQ_dvr:IsDiscreteValuationRing Q:=
  ((IsDiscreteValuationRing.TFAE Q hQ_not_field).out 5 1).mp (show(maximalIdeal Q).IsPrincipal from ⟨⟨_,hmaxQ⟩⟩)
 exact⟨⟨u1,v1,hu1_ne0,ctx.R1_maximalIdeal_eq_span_uv.1,hQ_dom,hQ_dvr⟩⟩
theorem mem_contracted_pt_of_poleDiv_inter_zero(ctx:BlowupNormContext S E S' H' D)
  {f:K}
  (hf:∀D':S.toProjModel.PrimeDiv,D'≠E →
   (∃P:S.toProjModel.ClosedPt,P.onDiv D'∧P.onDiv E)→0≤S.ordVal D' f):
  f∈ctx.O_QE:=by
 rw[O_QE_eq_R1 ctx]
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have:IsNoetherianRing ctx.R_norm:=ctx.hRnorm_noeth
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=hR1_isIntegrallyClosed ctx
 have hR1_frac:IsFractionRing ctx.R1 K:=by
  have:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.affineChart_isFractionRing 0
  have:IsFractionRing ctx.O_QE K:=ctx.hOQE ▸ locSubalgebra_isFractionRing ctx.R0 ctx.qE
  exact(O_QE_eq_R1 ctx) ▸ this
 obtain⟨⟨x,y⟩,hxy⟩:=IsLocalization.surj (nonZeroDivisors ctx.R1) f
 have hy0:y.1≠0:=nonZeroDivisors.ne_zero y.2
 have hy10:y.1.1≠0:=Subtype.coe_ne_coe.mpr hy0
 have hf_eq:f=x.1/y.1.1:=eq_div_of_mul_eq hy10 hxy
 have hx_dvd:x∈Ideal.span ({y.1}:Set ctx.R1):=by
  refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hy0 ?_
  intro p hp_prime hp_ht
  obtain⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩:=
   height_one_prime_of_R1_is_primeDiv_meeting_E ctx p hp_ht
  have hf_Dp:f∈D_p.1:=by
   by_cases hf0:f=0
   · rw[hf0];exact D_p.1.zero_mem
   · exact(dvrOrd_nonneg_iff D_p.1 hf0).mp (hf D_p hDp_ne_E ⟨P,hPDp,hPE⟩)
  obtain⟨a,s,hs_not,hfas⟩:=show f∈locSubalgebra ctx.R1 p from hOp_eq_Dp.symm ▸ hf_Dp
  refine⟨s,hs_not,Ideal.mem_span_singleton.mpr ⟨a,Subtype.ext ?_⟩⟩
  have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
  change s.1*x.1=y.1.1*a.1
  rw[hf_eq] at hfas
  have h1:=congr_arg (· * (y.1.1*s.1)) hfas
  field_simp [hy10,hs0] at h1
  linear_combination h1
 obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp hx_dvd
 have hfq:f=q.1:=by
  rw[hf_eq,show x.1=y.1.1*q.1 from congr_arg Subtype.val hq,mul_div_cancel_left₀ _ hy10]
 exact hfq ▸ q.2
end SmoothContractedPt
end
end CastelnuovoSmooth7000
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace Castelnuovo7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000
open SurfaceCanonical7000 hiding ordVal_mul ordVal_inv ordVal_pow
open SmoothAdjunction7000 EmbeddedSNC7000 CurveFiberDeg7000 TameJung7000
open ProjNoetherP27000 P2CechCore7000 P2CechSerre7000 SurfaceAsympRR7000 P2CechHodge7000
open SerreVanish7000 CastelnuovoLocal7000 CastelnuovoContract7000 CastelnuovoSmooth7000
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
section BasicHelpers
theorem isSmoothCurve_of_adjunction_eq_neg_two
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  (hadj:inter S (canonicalDiv S+Finsupp.single C₀ 1) (Finsupp.single C₀ 1)= -2):
  IsSmoothCurve S C₀:=by
 intro P hPC₀
 have hpos:1≤ multAt P.1 (localEq S P C₀):=
  (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S P C₀)).mpr
   (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hPC₀ ▸
    (primeDiv_comap_height_one S P C₀ hPC₀).1).ne_top (Ideal.subset_span rfl))
 by_contra hne1
 have hm2:2≤ multAt P.1 (localEq S P C₀):=by omega
 have hdrop:=blowup_adjunction_drop S P C₀
 have hge:=general_adjunction_ge_neg_two (blowupPoint S P)
  (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) C₀)
 have hm_int:(2:ℤ)≤(multAt P.1 (localEq S P C₀):ℤ):=by exact_mod_cast hm2
 nlinarith
theorem minus_one_curve_of_different_inter_neg
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  (hneg:inter S (differentDiv S) (Finsupp.single E 1)<0):
  (1≤differentDiv S E) ∧
  (inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1) ∧
  (inter S (canonicalDiv S) (Finsupp.single E 1)= -1) ∧
  (inter S (poleDivX S) (Finsupp.single E 1)=0) ∧
  (inter S (poleDivZ S) (Finsupp.single E 1)=0) ∧
  IsSmoothCurve S E:=by
 have hR_nn:0≤differentDiv S:=differentDiv_nonneg S
 have hA_nn:0≤ inter S (poleDivX S) (Finsupp.single E 1):=by
  rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S Xk_notMem_range E
 have hB_nn:0≤ inter S (poleDivZ S) (Finsupp.single E 1):=by
  rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S zk_notMem_range E
 have hRE_exp:inter S (differentDiv S) (Finsupp.single E 1) =
   ∑D∈(differentDiv S).support,differentDiv S D*inter S (Finsupp.single D 1) (Finsupp.single E 1):=by
  conv_lhs=>arg 1;rw[←Finsupp.sum_single (differentDiv S)]
  rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D _=> ?_
  rw[show Finsupp.single D (differentDiv S D)=differentDiv S D•Finsupp.single D (1:ℤ) from by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 have hother_nn:∀D:S.toProjModel.PrimeDiv,D≠E →
   0≤differentDiv S D*inter S (Finsupp.single D 1) (Finsupp.single E 1):=fun D hDE=>by
  rw[inter_single_single S D E,one_mul,one_mul,primeInter_of_ne S hDE]
  exact mul_nonneg (hR_nn D) (Nat.cast_nonneg _)
 have hRE_pos:1≤differentDiv S E:=by
  by_contra hlt
  have hE0:(0:ℤ)≤differentDiv S E:=hR_nn E
  have h0:differentDiv S E=0:=by omega
  have hnn:0≤ inter S (differentDiv S) (Finsupp.single E 1):=by
   rw[hRE_exp]
   refine Finset.sum_nonneg fun D _=> ?_
   by_cases hDE:D=E
   · rw[hDE,h0,zero_mul]
   · exact hother_nn D hDE
  omega
 have hE2_neg:inter S (Finsupp.single E 1) (Finsupp.single E 1)<0:=by
  by_contra hnn
  push Not at hnn
  have hsum_nn:0≤ inter S (differentDiv S) (Finsupp.single E 1):=by
   rw[hRE_exp]
   refine Finset.sum_nonneg fun D _=> ?_
   by_cases hDE:D=E
   · rw[hDE];exact mul_nonneg (hR_nn E) hnn
   · exact hother_nn D hDE
  omega
 have hR_split:inter S (differentDiv S) (Finsupp.single E 1) =
   inter S (canonicalDiv S) (Finsupp.single E 1) +
   2*inter S (poleDivX S) (Finsupp.single E 1) +
   2*inter S (poleDivZ S) (Finsupp.single E 1):=by
  unfold differentDiv
  simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 have hadj_ge:=general_adjunction_ge_neg_two S E
 rw[map_add,LinearMap.add_apply] at hadj_ge
 have hKE:inter S (canonicalDiv S) (Finsupp.single E 1)= -1:=by omega
 have hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1:=by omega
 have hAE:inter S (poleDivX S) (Finsupp.single E 1)=0:=by omega
 have hBE:inter S (poleDivZ S) (Finsupp.single E 1)=0:=by omega
 have hadj_eq:inter S (canonicalDiv S+Finsupp.single E 1) (Finsupp.single E 1)= -2:=by
  rw[map_add,LinearMap.add_apply,hKE,hE2];omega
 exact⟨hRE_pos,hE2,hKE,hAE,hBE,isSmoothCurve_of_adjunction_eq_neg_two S E hadj_eq⟩
omit [IsAlgClosed C] in
private lemma inv_mem_of_isUnit_subalgebra{R:Subalgebra C K}{x:K}(hx:x∈R)
  (hu:IsUnit (⟨x,hx⟩:R)):x⁻¹∈R:=by
 have hx0:x≠0:=fun h0=>by
  have h0R:(⟨x,hx⟩:R)=0:=Subtype.ext h0
  exact not_isUnit_zero (h0R ▸ hu)
 obtain⟨u,hu_eq⟩:=hu
 have h1:u.1.1*(u⁻¹:Rˣ).1.1=1:=congr_arg Subtype.val u.mul_inv
 have h2:u.1.1=x:=congr_arg Subtype.val hu_eq
 have heq:x⁻¹=(u⁻¹:Rˣ).1.1:=by
  apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0, ←h2];exact h1.symm
 exact heq ▸ (u⁻¹:Rˣ).1.2
omit [IsAlgClosed C] in
private lemma unit_inv_val_eq{R:Subalgebra C K}{x:K}(hx:x∈R)
  {u:Rˣ}(hu:(u:R)=⟨x,hx⟩)(hx0:x≠0):
  (u⁻¹:Rˣ).1.1=x⁻¹:=by
 have h1:u.1.1*(u⁻¹:Rˣ).1.1=1:=congr_arg Subtype.val u.mul_inv
 have h2:u.1.1=x:=congr_arg Subtype.val hu
 apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0, ←h2];exact h1
lemma div_unit_closedPt_of_ordVal_eq(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {a b:K}(ha:a≠0)(hb:b≠0)
  (hord:∀D:S.toProjModel.PrimeDiv,P.onDiv D→ S.ordVal D a=S.ordVal D b):
  ∃h:a/b∈P.1,IsUnit (⟨a/b,h⟩:P.1):=by
 have hab:a/b∈P.1:=mem_closedPt_of_ordVal_nonneg S P (Or.inr fun D hPD=>by
  rw[ordVal_div S D ha hb,hord D hPD,sub_self])
 have hba:b/a∈P.1:=mem_closedPt_of_ordVal_nonneg S P (Or.inr fun D hPD=>by
  rw[ordVal_div S D hb ha,hord D hPD,sub_self])
 refine⟨hab,isUnit_iff_exists_inv.mpr ⟨⟨b/a,hba⟩,Subtype.ext ?_⟩⟩
 change (a/b)*(b/a)=1;field_simp [ha,hb]
private lemma exists_maximal_ge_prime_notMem{A:Type*} [CommRing A][Algebra C A]
  [Algebra.FiniteType C A](p:Ideal A) [hp:p.IsPrime]{f:A}(hf:f∉p):
  ∃m:Ideal A,m.IsMaximal∧p≤ m∧f∉m:=by
 let R:=A ⧸ p
 have:IsDomain R:=(Ideal.Quotient.isDomain_iff_prime p).mpr hp
 have:Algebra.FiniteType C R:=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C p) Ideal.Quotient.mk_surjective
 let fR:R:=Ideal.Quotient.mk p f
 have hfR:fR≠0:=fun h0=>hf (Ideal.Quotient.eq_zero_iff_mem.mp h0)
 let B:=Localization.Away fR
 have hnt:Nontrivial B:=⟨⟨0,1,fun h01=>by
  have h01':algebraMap R B 0=algebraMap R B 1:=by rw[map_zero,map_one];exact h01
  obtain⟨⟨_,k,rfl⟩,hk⟩:=(IsLocalization.eq_iff_exists (Submonoid.powers fR) B).mp h01'
  simp only[mul_zero,mul_one] at hk
  exact pow_ne_zero k hfR hk.symm⟩⟩
 have:Algebra.FiniteType C B:=
  Algebra.FiniteType.trans (inferInstance:Algebra.FiniteType C R)
   (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers fR) B)
 obtain⟨M,hM_max⟩:=Ideal.exists_maximal B
 let φ:A →ₐ[C] B:=(IsScalarTower.toAlgHom C R B).comp (Ideal.Quotient.mkₐ C p)
 let m:Ideal A:=M.comap φ.toRingHom
 have hpm:p≤ m:=fun a ha=>by
  change φ a∈M
  have h0:φ a=0:=by
   dsimp only[φ];rw[AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  rw[h0];exact M.zero_mem
 have hf_notm:f∉m:=fun hfm=>by
  have hu:IsUnit (φ f):=IsLocalization.Away.algebraMap_isUnit fR
  exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M hfm hu)
 have hm_max:m.IsMaximal:=by
  have hbij:=residueField_bijective_of_isAlgClosed (C:=C) (A:=B) M
  let ψ:A →ₐ[C] (B ⧸ M):=(Ideal.Quotient.mkₐ C M).comp φ
  have hker:RingHom.ker ψ.toRingHom=m:=by ext a;exact Ideal.Quotient.eq_zero_iff_mem
  have hsurj:Function.Surjective ψ.toRingHom:=fun y=>by
   obtain⟨c,rfl⟩:=hbij.2 y
   exact⟨algebraMap C A c,ψ.commutes c⟩
  let:Field (B ⧸ M):=Ideal.Quotient.field M
  rw[←hker]
  exact RingHom.ker_isMaximal_of_surjective ψ.toRingHom hsurj
 exact⟨m,hm_max,hpm,hf_notm⟩
lemma exists_closedPt_onDiv_not_onDiv(S:SmoothProjSurface C K)
  {D E:S.toProjModel.PrimeDiv}(hne:D≠E):
  ∃P:S.toProjModel.ClosedPt,P.onDiv D∧ ¬ P.onDiv E:=by
 obtain⟨j,p,hp,_,_,hD_O⟩:=D.2
 have hAjD:S.affineChart j≤D.1:=hD_O.symm ▸ le_locSubalgebra (S.affineChart j) p
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 by_cases hAjE:S.affineChart j≤E.1
 · obtain⟨hpD,_,_,hD_loc⟩:=D.eq_locSubalgebra_of_le j hAjD
   obtain⟨hpE,hpE_ne_bot,_,hE_loc⟩:=E.eq_locSubalgebra_of_le j hAjE
   set pD:=(maximalIdeal D.1).comap (Subalgebra.inclusion hAjD).toRingHom
   set pE:=(maximalIdeal E.1).comap (Subalgebra.inclusion hAjE).toRingHom
   have hnot_le:¬ (pE≤pD):=fun hle=>by
    have hEq:=SmoothProjSurface.PrimeDiv.no_prime_between_bot S D j hAjD hpE_ne_bot hle
    exact hne (Subtype.ext (hD_loc.trans ((locSubalgebra_eq_iff _ _ _).mpr hEq.symm |>.trans hE_loc.symm)))
   obtain⟨f,hfE,hfD⟩:∃f∈pE,f∉pD:=IsConcreteLE.not_le_iff_exists.mp hnot_le
   have:pD.IsPrime:=hpD
   obtain⟨m,hm_max,hpDm,hf_notm⟩:=exists_maximal_ge_prime_notMem (C:=C) pD hfD
   let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) m,j,m,hm_max,rfl⟩
   refine⟨P, ?_, ?_⟩
   · change P.1≤D.1;rw[hD_loc]
     rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpDm h),rfl⟩
   · intro hPE
     have hfu:IsUnit (⟨f.1,le_locSubalgebra (S.affineChart j) m f.2⟩:P.1):=
      not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra (S.affineChart j) m f).not.mp hf_notm)
     exact(IsLocalRing.mem_maximalIdeal _).mp hfE (hfu.map (Subalgebra.inclusion hPE).toRingHom)
 · obtain⟨m,hm_max,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
   let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) m,j,m,hm_max,rfl⟩
   refine⟨P, ?_,fun hPE=>hAjE (le_trans (le_locSubalgebra (S.affineChart j) m) hPE)⟩
   change P.1≤D.1;rw[hD_O]
   rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpm h),rfl⟩
lemma exists_two_closedPts_onDiv(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv):
  ∃P_u P_v:S.toProjModel.ClosedPt,P_u.onDiv E∧P_v.onDiv E∧P_u≠P_v:=by
 obtain⟨j,p,hp,_,hp_nmax,hE_O⟩:=E.2
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 obtain⟨m₁,hm₁_max,hpm₁⟩:=Ideal.exists_le_maximal p hp.ne_top
 have hne_pm₁:p≠m₁:=fun h=>hp_nmax (h ▸ hm₁_max)
 obtain⟨f,hfm₁,hfp⟩:∃f∈m₁,f∉p:=IsConcreteLE.not_le_iff_exists.mp fun hle=>hne_pm₁ (le_antisymm hpm₁ hle)
 have:p.IsPrime:=hp
 obtain⟨m₂,hm₂_max,hpm₂,hf_notm₂⟩:=exists_maximal_ge_prime_notMem (C:=C) p hfp
 let P_u:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) m₁,j,m₁,hm₁_max,rfl⟩
 let P_v:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) m₂,j,m₂,hm₂_max,rfl⟩
 refine⟨P_u,P_v, ?_, ?_, ?_⟩
 · change P_u.1≤E.1;rw[hE_O]
   rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpm₁ h),rfl⟩
 · change P_v.1≤E.1;rw[hE_O]
   rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpm₂ h),rfl⟩
 · intro hEq
   have hmEq:m₁=m₂:=(locSubalgebra_eq_iff (S.affineChart j) m₁ m₂).mp (congr_arg Subtype.val hEq)
   exact hf_notm₂ (hmEq ▸ hfm₁)
end BasicHelpers
section ContractionSystem
private lemma coords_div_y0_mem_divSpace{S:SmoothProjSurface C K}(π:P2Projection S)
  (i:Fin (S.numCoords+1)):
  S.coords i/π.y 0∈divSpace S (π.hyperplaneDiv 0):=by
 right;intro D
 obtain⟨a,hBa⟩:=π.cover_primeDiv D
 have h1:0≤S.ordVal D (S.coords i/π.y a):=
  (ordVal_nonneg_iff S D (div_ne_zero (S.coords_ne_zero i) (π.y_ne0 a))).mpr
   (hBa (Algebra.subset_adjoin ⟨i,rfl⟩))
 have h2:S.ordVal D (π.y a/π.y 0)= -π.hyperplaneDiv 0 D:=by
  have hlin:=congr_arg (fun div:S.Div=>div D) (π.hyperplaneDiv_eq_add_principalDiv 0 a)
  rw[Finsupp.add_apply,(π.hyperplaneDiv_eq_zero_iff a D).mpr hBa,
   S.principalDiv_apply (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))] at hlin
  omega
 have heq:S.coords i/π.y 0=(S.coords i/π.y a)*(π.y a/π.y 0):=by
  field_simp [π.y_ne0 0,π.y_ne0 a]
 rw[heq,ordVal_mul S D (div_ne_zero (S.coords_ne_zero i) (π.y_ne0 a))
  (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)),h2]
 omega
private lemma coords_div_y0_ordVal_eq_neg_H0{S:SmoothProjSurface C K}(π:P2Projection S)
  (r:Fin (S.numCoords+1))(D:S.toProjModel.PrimeDiv)(hAr:S.affineChart r≤D.1):
  S.ordVal D (S.coords r/π.y 0)= -π.hyperplaneDiv 0 D:=by
 obtain⟨a,hBa⟩:=π.cover_primeDiv D
 have hya_r:π.y a/S.coords r∈D.1:=hAr (ProjNoetherP27000.linFormK_div_mem_affineChart S.toProjModel (π.coeff a) r)
 have hr_ya:S.coords r/π.y a∈D.1:=hBa (Algebra.subset_adjoin ⟨r,rfl⟩)
 have hord0:S.ordVal D (S.coords r/π.y a)=0:=by
  have h1:=(ordVal_nonneg_iff S D (div_ne_zero (S.coords_ne_zero r) (π.y_ne0 a))).mpr hr_ya
  have h2:=(ordVal_nonneg_iff S D (div_ne_zero (π.y_ne0 a) (S.coords_ne_zero r))).mpr hya_r
  rw[show π.y a/S.coords r=(S.coords r/π.y a)⁻¹ from (inv_div _ _).symm,ordVal_inv] at h2
  omega
 have h2:S.ordVal D (π.y a/π.y 0)= -π.hyperplaneDiv 0 D:=by
  have hlin:=congr_arg (fun div:S.Div=>div D) (π.hyperplaneDiv_eq_add_principalDiv 0 a)
  rw[Finsupp.add_apply,(π.hyperplaneDiv_eq_zero_iff a D).mpr hBa,
   S.principalDiv_apply (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))] at hlin
  omega
 have heq:S.coords r/π.y 0=(S.coords r/π.y a)*(π.y a/π.y 0):=by
  field_simp [π.y_ne0 0,π.y_ne0 a]
 rw[heq,ordVal_mul S D (div_ne_zero (S.coords_ne_zero r) (π.y_ne0 a))
  (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)),hord0,h2,zero_add]
private lemma global_gen_bpf_and_ord_off_E{S:SmoothProjSurface C K}(π:P2Projection S)
  (E:S.toProjModel.PrimeDiv)(hBE:∀a:Fin 3,π.B a≤E.1)
  (m e:ℕ){N:ℕ}
  (t:Fin N→divSpace S ((m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single E 1))
  (hgen:∀(a:Fin 3)(x:K),
   chartSectPred π a ((m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single E 1) x →
   ∃c:Fin N→π.P a,x= ∑j,(c j).1*(t j).1):
  let De:S.Div:=(m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single E 1
  (∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E →
   ∃j:Fin N,(t j).1≠0 ∧
    IsUnit (⟨(t j).1/localDivEq S P De,div_localDivEq_mem_of_mem_divSpace S P De (t j).2⟩:P.1)) ∧
  (∀D':S.toProjModel.PrimeDiv,D'≠E →
   ∃j:Fin N,(t j).1≠0∧S.ordVal D' (t j).1= -De D'):=by
 intro De
 have hord_ya_pow:∀(a:Fin 3) (D':S.toProjModel.PrimeDiv),π.B a≤D'.1 →
   S.ordVal D' ((π.y a/π.y 0)^m)= -((m:ℤ)•π.hyperplaneDiv 0) D':=fun a D' hBa=>by
  have hlin:=congr_arg (fun div:S.Div=>div D') (π.hyperplaneDiv_eq_add_principalDiv 0 a)
  rw[Finsupp.add_apply,(π.hyperplaneDiv_eq_zero_iff a D').mpr hBa,
   S.principalDiv_apply (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))] at hlin
  rw[ordVal_pow S D' (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)) m,Finsupp.smul_apply,smul_eq_mul]
  have hord1:S.ordVal D' (π.y a/π.y 0)= -π.hyperplaneDiv 0 D':=by omega
  rw[hord1];ring
 constructor
 · intro P hnotE
   obtain⟨a,hBaP⟩:=π.cover_closedPt P
   let pE:Ideal (π.B a):=(maximalIdeal E.1).comap (Subalgebra.inclusion (hBE a)).toRingHom
   let mP:Ideal (π.B a):=(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom
   have hnot_le:¬ (pE≤ mP):=fun hle=>by
    apply hnotE
    have hPloc:=(SurfaceAsympRR7000.locSubalgebra_B_eq_closedPt π a P hBaP).2
    have hEloc:=(P2CechSerre7000.locSubalgebra_B_eq_primeDiv π a E (hBE a)).2.2
    change P.1≤E.1;rw[hPloc,hEloc]
    rintro z ⟨r,s,hs,rfl⟩;exact⟨r,s,fun h=>hs (hle h),rfl⟩
   obtain⟨f,hfE,hfP⟩:∃f∈pE,f∉mP:=IsConcreteLE.not_le_iff_exists.mp hnot_le
   have hf0:f.1≠0:=fun h0=>hfP (by rw[show f=0 from Subtype.ext h0];exact mP.zero_mem)
   let x:K:=(π.y a/π.y 0)^m*f.1^e
   have hx0:x≠0:=mul_ne_zero (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))) (pow_ne_zero e hf0)
   have hx_pred:chartSectPred π a De x:=by
    right;intro D' hBa'
    rw[ordVal_mul S D' (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))) (pow_ne_zero e hf0),
     hord_ya_pow a D' hBa',ordVal_pow S D' hf0 e]
    by_cases hDE:D'=E
    · subst hDE
      have hpos:0<S.ordVal D' f.1:=(dvrOrd_pos_iff D'.1 hf0).mpr ⟨hBE a f.2,hfE⟩
      change -(((m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single D' 1:S.Div) D')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
      nlinarith
    · have hnn:0≤S.ordVal D' f.1:=(ordVal_nonneg_iff S D' hf0).mpr (hBa' f.2)
      change -(((m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single E 1:S.Div) D')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hDE,smul_zero,sub_zero]
      nlinarith
   obtain⟨c,hc⟩:=hgen a x hx_pred
   have hx_unit:IsUnit (⟨x/localDivEq S P De,div_localDivEq_mem π a P hBaP De hx_pred⟩:P.1):=by
    obtain⟨hmem,hu⟩:=div_unit_closedPt_of_ordVal_eq S P hx0 (localDivEq_ne_zero S P De) fun D' hPD'=>by
     have hD'E:D'≠E:=fun hEq=>hnotE (hEq ▸ hPD')
     have hfu:IsUnit (⟨f.1,hBaP f.2⟩:P.1):=IsLocalRing.notMem_maximalIdeal.mp hfP
     have hford0:S.ordVal D' f.1=0:=
      (dvrOrd_eq_zero_iff_unit D'.1 hf0).mpr ⟨hPD' (hBaP f.2),hfu.map (Subalgebra.inclusion hPD').toRingHom⟩
     rw[ordVal_localDivEq S P De D' hPD',
      ordVal_mul S D' (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))) (pow_ne_zero e hf0),
      hord_ya_pow a D' (le_trans hBaP hPD'),ordVal_pow S D' hf0 e,hford0,mul_zero,add_zero]
     simp only[De,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero]
    exact hu
   by_contra hall;push Not at hall
   have hsum_m:(⟨x/localDivEq S P De,div_localDivEq_mem π a P hBaP De hx_pred⟩:P.1)∈maximalIdeal P.1:=by
    have heq:(⟨x/localDivEq S P De,div_localDivEq_mem π a P hBaP De hx_pred⟩:P.1) =
      ∑j:Fin N,(⟨(c j).1,hBaP (π.P_le_B a (c j).2)⟩:P.1) *
       ⟨(t j).1/localDivEq S P De,div_localDivEq_mem_of_mem_divSpace S P De (t j).2⟩:=by
     apply Subtype.ext
     change x/localDivEq S P De=(Subalgebra.val P.1) (∑j:Fin N,_)
     rw[map_sum,hc,div_eq_mul_inv,Finset.sum_mul]
     refine Finset.sum_congr rfl fun j _=>by
      change (c j).1*(t j).1*(localDivEq S P De)⁻¹=(c j).1*((t j).1/localDivEq S P De);ring
    rw[heq]
    refine(maximalIdeal P.1).sum_mem fun j _=>(maximalIdeal P.1).mul_mem_left _ ?_
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    by_cases ht0:(t j).1=0
    · have h0:(⟨(t j).1/localDivEq S P De,div_localDivEq_mem_of_mem_divSpace S P De (t j).2⟩:P.1)=0:=
       Subtype.ext (by change (t j).1/localDivEq S P De=0;rw[ht0,zero_div])
      exact not_isUnit_zero (h0 ▸ hu)
    · exact hall j ht0 hu
   exact(IsLocalRing.mem_maximalIdeal _).mp hsum_m hx_unit
 · intro D' hD'E
   obtain⟨a,hBaD⟩:=π.cover_primeDiv D'
   let pE:Ideal (π.B a):=(maximalIdeal E.1).comap (Subalgebra.inclusion (hBE a)).toRingHom
   let pD:Ideal (π.B a):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hBaD).toRingHom
   have hnot_le:¬ (pE≤pD):=fun hle=>by
    have hEloc:=(P2CechSerre7000.locSubalgebra_B_eq_primeDiv π a E (hBE a)).2.2
    have hDloc:=(P2CechSerre7000.locSubalgebra_B_eq_primeDiv π a D' hBaD).2.2
    have hD_le_E:D'.1≤E.1:=by
     rw[hDloc,hEloc]
     rintro z ⟨r,s,hs,rfl⟩;exact⟨r,s,fun h=>hs (hle h),rfl⟩
    have hdom:ProjModel.IsDominatedBy D'.1 E.1:=by
     refine⟨hD_le_E,fun z hz=> ?_⟩
     by_contra hnotm
     have hzu:IsUnit (⟨z.1,hD_le_E z.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hnotm
     have hz0:z.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨z.1,hD_le_E z.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hzu)
     have hzinv:z.1⁻¹∈E.1:=inv_mem_of_isUnit_subalgebra (hD_le_E z.2) hzu
     have hord_pos:0<dvrOrd D'.1 z.1:=(dvrOrd_pos_iff D'.1 hz0).mpr ⟨z.2,hz⟩
     obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible E.1
     have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
     let n:ℕ:=(-dvrOrd D'.1 ϖ.1⁻¹).toNat
     have hpow:dvrOrd D'.1 (z.1^n)=(n:ℤ)*dvrOrd D'.1 z.1:=by
      induction n with
      | zero=>simp[dvrOrd_one]
      | succ k ih=>rw[pow_succ,dvrOrd_mul D'.1 (pow_ne_zero k hz0) hz0,ih];push_cast;ring
     have hmul_D:z.1^n*ϖ.1⁻¹∈D'.1:=(dvrOrd_nonneg_iff D'.1 (mul_ne_zero (pow_ne_zero n hz0) (inv_ne_zero hϖ0))).mp (by
      rw[dvrOrd_mul D'.1 (pow_ne_zero n hz0) (inv_ne_zero hϖ0),hpow]
      have hn1: -dvrOrd D'.1 ϖ.1⁻¹≤(n:ℤ):=Int.self_le_toNat _
      have hn2:(0:ℤ)≤(n:ℤ):=Int.natCast_nonneg n
      nlinarith)
     have hϖinv:ϖ.1⁻¹∈E.1:=by
      have heq:ϖ.1⁻¹=(z.1⁻¹)^n*(z.1^n*ϖ.1⁻¹):=by
       rw[inv_pow, ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n hz0),one_mul]
      rw[heq];exact E.1.mul_mem (E.1.pow_mem hzinv n) (hD_le_E hmul_D)
     exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hϖinv⟩,Subtype.ext (mul_inv_cancel₀ hϖ0)⟩)
    exact hD'E (Subtype.ext (eq_of_dvr_le_dvr_local hdom))
   obtain⟨f,hfE,hfD⟩:∃f∈pE,f∉pD:=IsConcreteLE.not_le_iff_exists.mp hnot_le
   have hf0:f.1≠0:=fun h0=>hfD (by rw[show f=0 from Subtype.ext h0];exact pD.zero_mem)
   let x:K:=(π.y a/π.y 0)^m*f.1^e
   have hx0:x≠0:=mul_ne_zero (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))) (pow_ne_zero e hf0)
   have hx_pred:chartSectPred π a De x:=by
    right;intro D'' hBa''
    rw[ordVal_mul S D'' (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))) (pow_ne_zero e hf0),
     hord_ya_pow a D'' hBa'',ordVal_pow S D'' hf0 e]
    by_cases hDE:D''=E
    · subst hDE
      have hpos:0<S.ordVal D'' f.1:=(dvrOrd_pos_iff D''.1 hf0).mpr ⟨hBE a f.2,hfE⟩
      change -(((m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single D'' 1:S.Div) D'')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
      nlinarith
    · have hnn:0≤S.ordVal D'' f.1:=(ordVal_nonneg_iff S D'' hf0).mpr (hBa'' f.2)
      change -(((m:ℤ)•π.hyperplaneDiv 0-(e:ℤ)•Finsupp.single E 1:S.Div) D'')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hDE,smul_zero,sub_zero]
      nlinarith
   obtain⟨c,hc⟩:=hgen a x hx_pred
   have hx_ord:S.ordVal D' x= -De D':=by
    have hfu:IsUnit (⟨f.1,hBaD f.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hfD
    have hford0:S.ordVal D' f.1=0:=(dvrOrd_eq_zero_iff_unit D'.1 hf0).mpr ⟨hBaD f.2,hfu⟩
    rw[ordVal_mul S D' (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))) (pow_ne_zero e hf0),
     hord_ya_pow a D' hBaD,ordVal_pow S D' hf0 e,hford0,mul_zero,add_zero]
    simp only[De,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero]
   by_contra hall;push Not at hall
   have hgt_all:∀j:Fin N,(c j).1*(t j).1=0∨ -De D'<S.ordVal D' ((c j).1*(t j).1):=fun j=>by
    by_cases hcj:(c j).1=0
    · exact Or.inl (by rw[hcj,zero_mul])
    · by_cases htj:(t j).1=0
      · exact Or.inl (by rw[htj,mul_zero])
      · right
        have h1:0≤S.ordVal D' (c j).1:=(ordVal_nonneg_iff S D' hcj).mpr (hBaD (π.P_le_B a (c j).2))
        have h2: -De D'≤S.ordVal D' (t j).1:=(mem_divSpace_iff.mp (t j).2).resolve_left htj D'
        have hne:=hall j htj
        rw[ordVal_mul S D' hcj htj];omega
   have hsum_gt:∀T:Finset (Fin N),
     (∑j∈T,(c j).1*(t j).1)=0∨ -De D'<S.ordVal D' (∑j∈T,(c j).1*(t j).1):=fun T=>by
    induction T using Finset.induction_on with
    | empty=>exact Or.inl rfl
    | insert j T hj ih=>
     rw[Finset.sum_insert hj]
     by_cases h10:(c j).1*(t j).1=0
     · rw[h10,zero_add];exact ih
     · by_cases h20:(∑k∈T,(c k).1*(t k).1)=0
       · rw[h20,add_zero];exact hgt_all j
       · by_cases h0:(c j).1*(t j).1 + ∑k∈T,(c k).1*(t k).1=0
         · exact Or.inl h0
         · right
           have h1:=(hgt_all j).resolve_left h10
           have h2:=ih.resolve_left h20
           have hmin:=ordVal_add_ge_min S D' h10 h20 h0
           omega
   rcases hsum_gt Finset.univ with h0 | hgt
   · exact hx0 (hc.trans h0)
   · rw[←hc,hx_ord] at hgt;omega
private lemma lift_rrSpace_to_divSpace_E{S:SmoothProjSurface C K}(π:P2Projection S)
  (E:S.toProjModel.PrimeDiv)(hsmooth:IsSmoothCurve S E)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(a:P.1.1),
   a≠0→ S.ordVal E a.1=0 →
    (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E):ℤ) =
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  (Dr:S.Div)
  (hsurj:Function.Surjective (P2Coh.H0_map (cokerProj (incDivHom π Dr E))))
  {g:K}(hg0:g≠0)(hnotE:E∉(Dr+S.principalDiv g).support)
  (f:CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e (Dr+S.principalDiv g))):
  ∃x:divSpace S (Dr+S.principalDiv g),
   ∃hxE:x.1∈E.1,IsLocalRing.residue E.1 ⟨x.1,hxE⟩=f.1:=by
 obtain⟨Φ,hΦ_compat⟩:=H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
 let eO:=mulIsoOSheaf π Dr hg0
 let eQ:=mulIsoQSheaf π E Dr hg0

 obtain⟨s_Dr,hs_Dr⟩:=hsurj (eQ.H0_equiv (Φ.symm f))
 let s_sh:P2Coh.H0 (OSheaf π (Dr+S.principalDiv g)):=eO.H0_equiv.symm s_Dr
 let x:divSpace S (Dr+S.principalDiv g):=H0_OSheaf_equiv_divSpace π (Dr+S.principalDiv g) s_sh
 have hcomm:eQ.H0_equiv (P2Coh.H0_map (cokerProj (incDivHom π (Dr+S.principalDiv g) E)) s_sh) =
   P2Coh.H0_map (cokerProj (incDivHom π Dr E)) s_Dr:=by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Submodule.Quotient.mk (eO.hom.f0 (eO.inv.f0 s_Dr.1.1))=Submodule.Quotient.mk s_Dr.1.1
    rw[eO.right0]
  · change Submodule.Quotient.mk (eO.hom.f1 (eO.inv.f1 s_Dr.1.2.1))=Submodule.Quotient.mk s_Dr.1.2.1
    rw[eO.right1]
  · change Submodule.Quotient.mk (eO.hom.f2 (eO.inv.f2 s_Dr.1.2.2))=Submodule.Quotient.mk s_Dr.1.2.2
    rw[eO.right2]
 have hEq:P2Coh.H0_map (cokerProj (incDivHom π (Dr+S.principalDiv g) E)) s_sh=Φ.symm f:=
  eQ.H0_equiv.injective (hcomm.trans hs_Dr)
 have h1:=hΦ_compat x
 rw[LinearEquiv.symm_apply_apply,hEq,Φ.apply_symm_apply] at h1
 exact⟨x,_,h1.symm⟩
private lemma exists_exact_section_deg_zero{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L][IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (hg0:CurveRR7000.genus C L=0)
  (Δ:CurveRR7000.Divisor C L)(hdeg:CurveRR7000.Divisor.deg C L Δ=0):
  ∃f:CurveRR7000.rrSpace C L Δ,f.1≠0 ∧
   ∀v:CurveRR7000.Place C L,CurveRR7000.Place.ord C L v f.1= -Δ v:=by
 have hrr:=CurveRR7000.riemannRoch C L Δ
 have hKsub:CurveRR7000.Divisor.deg C L (CurveRR7000.canonicalDiv C L-Δ)<0:=by
  rw[CurveRR7000.Divisor.deg_sub,CurveRR7000.deg_canonicalDiv C L,hg0,hdeg];omega
 have hrrK0:=CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C L hKsub
 have hdim1:CurveRR7000.rrDim C L Δ=1:=by
  rw[hrrK0,hdeg,hg0] at hrr;omega
 have hne_bot:CurveRR7000.rrSpace C L Δ≠ ⊥ := fun hbot=>by
  have:CurveRR7000.rrDim C L Δ=0:=by unfold CurveRR7000.rrDim;rw[hbot,finrank_bot]
  omega
 obtain⟨f,hf_mem,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
 refine⟨⟨f,hf_mem⟩,hf0,fun v=> ?_⟩
 let E_eff:CurveRR7000.Divisor C L:=CurveRR7000.principalDiv C L f+Δ
 have hnn:∀w:CurveRR7000.Place C L,0≤E_eff w:=fun w=>by
  dsimp only[E_eff]
  rw[Finsupp.add_apply,CurveRR7000.principalDiv_apply C L hf0]
  have hle:=(CurveRR7000.Place.val_le_exp_iff C L w hf0 (Δ w)).mp (hf_mem w)
  omega
 have hdegE:CurveRR7000.Divisor.deg C L E_eff=0:=by
  dsimp only[E_eff]
  rw[CurveRR7000.Divisor.deg_add,CurveRR7000.deg_principalDiv C L hf0,hdeg,zero_add]
 have hEv0:E_eff v=0:=by
  by_contra hne
  have hv_mem:v∈E_eff.support:=Finsupp.mem_support_iff.mpr hne
  have hpos:1≤E_eff v*(CurveRR7000.Place.deg C L v:ℤ):=by
   rw[CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v,Nat.cast_one,mul_one]
   have:=hnn v;omega
  have hsum_ge:=Finset.single_le_sum
   (f:=fun w=>E_eff w*(CurveRR7000.Place.deg C L w:ℤ))
   (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
  have hdeg0: ∑w∈E_eff.support,E_eff w*(CurveRR7000.Place.deg C L w:ℤ)=0:=hdegE
  linarith
 have h1:CurveRR7000.Place.ord C L v f+Δ v=0:=by
  simpa[E_eff,Finsupp.add_apply,CurveRR7000.principalDiv_apply C L hf0] using hEv0
 change CurveRR7000.Place.ord C L v f= -Δ v;omega
private lemma localInterLength_from_shifted_section{S:SmoothProjSurface C K}
  (E:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(a:P.1.1),
   a≠0→ S.ordVal E a.1=0 →
    (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E):ℤ) =
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  {Dr:S.Div}{g:K}(hg0:g≠0)(hnotE:E∉(Dr+S.principalDiv g).support)
  {x:divSpace S (Dr+S.principalDiv g)}{hxE:x.1∈E.1}
  (hres_ne0:IsLocalRing.residue E.1 ⟨x.1,hxE⟩≠0)
  (P:{ P:S.toProjModel.ClosedPt // P.onDiv E })
  {denom:K}(hdenom0:denom≠0)
  (hdenom_ord:∀D':S.toProjModel.PrimeDiv,P.1.onDiv D'→ S.ordVal D' denom= -Dr D'):
  ∃hmem:(g*x.1)/denom∈P.1.1,
   (LocalSurface2D7000.localInterLength P.1.1 ⟨(g*x.1)/denom,hmem⟩ (localEq S P.1 E):ℤ) =
    CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) (IsLocalRing.residue E.1 ⟨x.1,hxE⟩) +
    restrictDiv S E e (Dr+S.principalDiv g) (e P):=by
 have hx0:x.1≠0:=fun h0=>hres_ne0 (by rw[show(⟨x.1,hxE⟩:E.1)=0 from Subtype.ext h0,map_zero])
 have hx_ordE:S.ordVal E x.1=0:=by
  have hnn:=(ordVal_nonneg_iff S E hx0).mpr hxE
  by_contra hne0
  have hpos:0<S.ordVal E x.1:=by omega
  exact hres_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hx0).mp hpos).2)
 let Dsh:=Dr+S.principalDiv g
 have hunit_fac:∃hu:(g*localDivEq S P.1 Dsh)/denom∈P.1.1,
   IsUnit (⟨(g*localDivEq S P.1 Dsh)/denom,hu⟩:P.1.1):=
  div_unit_closedPt_of_ordVal_eq S P.1 (mul_ne_zero hg0 (localDivEq_ne_zero S P.1 Dsh)) hdenom0 fun D' hPD'=>by
   rw[ordVal_mul S D' hg0 (localDivEq_ne_zero S P.1 Dsh),ordVal_localDivEq S P.1 Dsh D' hPD',
    hdenom_ord D' hPD']
   dsimp only[Dsh];rw[Finsupp.add_apply,S.principalDiv_apply hg0];ring
 obtain⟨hu_mem,hu_unit⟩:=hunit_fac
 have ha_mem:x.1/localDivEq S P.1 Dsh∈P.1.1:=div_localDivEq_mem_of_mem_divSpace S P.1 Dsh x.2
 let aP:P.1.1:=⟨x.1/localDivEq S P.1 Dsh,ha_mem⟩
 let uP:P.1.1:=⟨(g*localDivEq S P.1 Dsh)/denom,hu_mem⟩
 have hprod_eq:(g*x.1)/denom=aP.1*uP.1:=by
  dsimp only[aP,uP];field_simp [localDivEq_ne_zero S P.1 Dsh,hdenom0]
 have hmem:(g*x.1)/denom∈P.1.1:=hprod_eq ▸ P.1.1.mul_mem aP.2 uP.2
 refine⟨hmem, ?_⟩
 have hsub_eq:(⟨(g*x.1)/denom,hmem⟩:P.1.1)=aP*uP:=Subtype.ext hprod_eq
 rw[hsub_eq]
 have ha_ne0:aP≠0:=fun h0=>div_ne_zero hx0 (localDivEq_ne_zero S P.1 Dsh) (congr_arg Subtype.val h0)
 have hu_ne0:uP≠0:=hu_unit.ne_zero
 have hDshE0:Dsh E=0:=Finsupp.notMem_support_iff.mp hnotE
 have ha_ordE:S.ordVal E aP.1=0:=by
  change S.ordVal E (x.1/localDivEq S P.1 Dsh)=0
  rw[ordVal_div S E hx0 (localDivEq_ne_zero S P.1 Dsh),hx_ordE,ordVal_localDivEq S P.1 Dsh E P.2,hDshE0]
  omega
 have hcop_a:∀(p:Ideal P.1.1) [p.IsPrime],p.height=1→ ¬ (aP∈p∧localEq S P.1 E∈p):=fun p hp hht ⟨hap,hep⟩=>by
  have hq:=primeDiv_comap_height_one S P.1 E P.2
  have hq_span:=localEq_span_of_onDiv S P.1 E P.2
  have hle:Ideal.span ({localEq S P.1 E}:Set P.1.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr hep
  have:(Ideal.span ({localEq S P.1 E}:Set P.1.1)).IsPrime:=hq_span ▸ hq.1
  have hp_lt:p< maximalIdeal P.1.1:=
   lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2
  have hEq_p:=(IsSmoothLocal2D.eq_of_prime_lt_prime (hq_span ▸ hq.2.1) hp_lt hle).symm
  rw[hEq_p] at hap
  obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
  have hq0:q.1≠0:=fun h0=>ha_ne0 (by rw[show q=0 from Subtype.ext h0,mul_zero] at hq_eq;exact hq_eq)
  have hval:aP.1=(localEq S P.1 E).1*q.1:=congr_arg Subtype.val hq_eq
  rw[hval,ordVal_mul S E (localEq_val_ne_zero S P.1 E) hq0,ordVal_localEq_self S P.1 E P.2] at ha_ordE
  have hq_nn:0≤S.ordVal E q.1:=(ordVal_nonneg_iff S E hq0).mpr (P.2 q.2)
  omega
 have hcop_u:∀(p:Ideal P.1.1) [p.IsPrime],p.height=1→ ¬ (uP∈p∧localEq S P.1 E∈p):=
  fun p hp _ ⟨hup,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hup hu_unit)
 rw[LocalSurface2D7000.localInterLength_mul_left ha_ne0 hu_ne0 (localEq_ne_zero S P.1 E) hcop_a hcop_u,
  LocalSurface2D7000.localInterLength_unit_left P.1.1 hu_unit,add_zero,he_len P aP ha_ne0 ha_ordE]

 have hld_ordE:S.ordVal E (localDivEq S P.1 Dsh)=0:=by
  rw[ordVal_localDivEq S P.1 Dsh E P.2,hDshE0,neg_zero]
 have hld_E:localDivEq S P.1 Dsh∈E.1:=(ordVal_nonneg_iff S E (localDivEq_ne_zero S P.1 Dsh)).mp hld_ordE.ge
 have hld_res0:IsLocalRing.residue E.1 ⟨localDivEq S P.1 Dsh,hld_E⟩≠0:=fun h0=>by
  have hpos:0<S.ordVal E (localDivEq S P.1 Dsh):=
   (dvrOrd_pos_iff E.1 (localDivEq_ne_zero S P.1 Dsh)).mpr ⟨hld_E,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
  omega
 have hres_div:IsLocalRing.residue E.1 ⟨aP.1,P.2 aP.2⟩ =
   IsLocalRing.residue E.1 ⟨x.1,hxE⟩/IsLocalRing.residue E.1 ⟨localDivEq S P.1 Dsh,hld_E⟩:=by
  rw[eq_div_iff hld_res0, ←map_mul];congr 1;apply Subtype.ext
  change (x.1/localDivEq S P.1 Dsh)*localDivEq S P.1 Dsh=x.1
  exact div_mul_cancel₀ _ (localDivEq_ne_zero S P.1 Dsh)
 rw[hres_div,CurveRR7000.Place.ord_div C (IsLocalRing.ResidueField E.1) (e P) hres_ne0 hld_res0]

 have hld_place:CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
   (IsLocalRing.residue E.1 ⟨localDivEq S P.1 Dsh,hld_E⟩)= -restrictDiv S E e Dsh (e P):=by
  rw[restrictDiv_apply S E e hnotE P]
  have hprod_ord:∀T:Finset S.toProjModel.PrimeDiv,E∉T →
    ∃(hm:(∏D'∈T,(localEq S P.1 D').1^(-Dsh D'))∈E.1),
     IsLocalRing.residue E.1 ⟨∏D'∈T,(localEq S P.1 D').1^(-Dsh D'),hm⟩≠0 ∧
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨∏D'∈T,(localEq S P.1 D').1^(-Dsh D'),hm⟩) =
      ∑D'∈T,(-Dsh D')*(localInter S P.1 D' E:ℤ):=fun T=>by
   induction T using Finset.induction_on with
   | empty=>
    intro _
    refine⟨E.1.one_mem,by change IsLocalRing.residue E.1 1≠0;rw[map_one];exact one_ne_zero, ?_⟩
    simp only[Finset.prod_empty,Finset.sum_empty]
    exact CurveRR7000.Place.ord_one C (IsLocalRing.ResidueField E.1) (e P)
   | insert D' T hD'T ih=>
    intro hEn
    have hD'E:D'≠E:=fun hEq=>hEn (hEq ▸ Finset.mem_insert_self _ _)
    obtain⟨hmT,hresT,hordT⟩:=ih (fun h=>hEn (Finset.mem_insert_of_mem h))
    have hloc_ord0:S.ordVal E (localEq S P.1 D').1=0:=ordVal_localEq_ne S P.1 P.2 hD'E
    have hloc_ne0:=localEq_val_ne_zero S P.1 D'
    have hpow_ne0:(localEq S P.1 D').1^(-Dsh D')≠0:=zpow_ne_zero _ hloc_ne0
    have hpow_ord0:S.ordVal E ((localEq S P.1 D').1^(-Dsh D'))=0:=by
     have hzpow:∀k:ℤ,S.ordVal E ((localEq S P.1 D').1^k)=k*S.ordVal E (localEq S P.1 D').1:=fun k=>by
      cases k with
      | ofNat n=>change S.ordVal E ((localEq S P.1 D').1^(n:ℤ))=_;rw[zpow_natCast,ordVal_pow S E hloc_ne0 n];rfl
      | negSucc n=>
       rw[zpow_negSucc,ordVal_inv S E ((localEq S P.1 D').1^(n+1)),ordVal_pow S E hloc_ne0 (n+1)]
       change -(((n+1:ℕ):ℤ)*_)= -(↑(n+1):ℤ)*_;ring
     rw[hzpow,hloc_ord0,mul_zero]
    have hmPow:(localEq S P.1 D').1^(-Dsh D')∈E.1:=(ordVal_nonneg_iff S E hpow_ne0).mp hpow_ord0.ge
    have hresLoc_ne0:IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩≠0:=fun h0=>by
     have hpos:0<S.ordVal E (localEq S P.1 D').1:=
      (dvrOrd_pos_iff E.1 hloc_ne0).mpr ⟨P.2 (localEq S P.1 D').2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
     omega
    have hresPow_gen:∀(k:ℤ) (hk:(localEq S P.1 D').1^k∈E.1),
      IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1^k,hk⟩ =
       (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^k:=fun k=>by
     cases k with
     | ofNat n=>
      intro hk
      have heq:(⟨(localEq S P.1 D').1^Int.ofNat n,hk⟩:E.1) =
        ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩^n:=
       Subtype.ext (by change (localEq S P.1 D').1^(n:ℤ)=_;rw[zpow_natCast,Subalgebra.coe_pow])
      rw[heq,map_pow]
      change (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^n =
       (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^(n:ℤ)
      rw[zpow_natCast]
     | negSucc n=>
      intro hk
      conv_rhs=>rw[zpow_negSucc]
      apply mul_right_cancel₀ (pow_ne_zero (n+1) hresLoc_ne0)
      rw[inv_mul_cancel₀ (pow_ne_zero (n+1) hresLoc_ne0), ←map_pow, ←map_mul]
      have h1:(⟨(localEq S P.1 D').1^Int.negSucc n,hk⟩:E.1) *
        ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩^(n+1)=1:=
       Subtype.ext (by
        change (localEq S P.1 D').1^Int.negSucc n*(localEq S P.1 D').1^(n+1)=1
        rw[zpow_negSucc,inv_mul_cancel₀ (pow_ne_zero _ hloc_ne0)])
      rw[h1,map_one]
    have hresPow_eq:=hresPow_gen (-Dsh D') hmPow
    have hresPow_ne0:IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1^(-Dsh D'),hmPow⟩≠0:=by
     rw[hresPow_eq];exact zpow_ne_zero _ hresLoc_ne0
    have hmIns:(∏z∈insert D' T,(localEq S P.1 z).1^(-Dsh z))∈E.1:=by
     rw[Finset.prod_insert hD'T];exact E.1.mul_mem hmPow hmT
    have hresIns:IsLocalRing.residue E.1 ⟨∏z∈insert D' T,(localEq S P.1 z).1^(-Dsh z),hmIns⟩ =
      IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1^(-Dsh D'),hmPow⟩ *
      IsLocalRing.residue E.1 ⟨∏z∈T,(localEq S P.1 z).1^(-Dsh z),hmT⟩:=by
     rw[←map_mul];congr 1;apply Subtype.ext;exact Finset.prod_insert hD'T
    refine⟨hmIns,by rw[hresIns];exact mul_ne_zero hresPow_ne0 hresT, ?_⟩
    have hplace_zpow:∀k:ℤ,CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      ((IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^k) =
      k*CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
       (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩):=fun k=>by
     have hnat:∀n:ℕ,CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
       ((IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^n) =
       (n:ℤ)*CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
        (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩):=fun n=>by
      induction n with
      | zero=>simp[CurveRR7000.Place.ord_one]
      | succ m ih=>
       rw[pow_succ,CurveRR7000.Place.ord_mul C _ (e P) (pow_ne_zero m hresLoc_ne0) hresLoc_ne0,ih]
       push_cast;ring
     cases k with
     | ofNat n=>change CurveRR7000.Place.ord C _ (e P) (_^(n:ℤ))=_;rw[zpow_natCast,hnat n];rfl
     | negSucc n=>
      rw[zpow_negSucc,CurveRR7000.Place.ord_inv C _ (e P) (pow_ne_zero (n+1) hresLoc_ne0),hnat (n+1)]
      change -(((n+1:ℕ):ℤ)*_)= -(↑(n+1):ℤ)*_;ring
    rw[hresIns,CurveRR7000.Place.ord_mul C _ (e P) hresPow_ne0 hresT,hordT,hresPow_eq,hplace_zpow,
     ←he_len P (localEq S P.1 D') (localEq_ne_zero S P.1 D') hloc_ord0,Finset.sum_insert hD'T]
    rfl
  obtain⟨hm,_,hord⟩:=hprod_ord Dsh.support hnotE
  have hEq:(⟨localDivEq S P.1 Dsh,hld_E⟩:E.1)=⟨∏D'∈Dsh.support,(localEq S P.1 D').1^(-Dsh D'),hm⟩:=rfl
  rw[hEq,hord, ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun D' _=>by ring
 dsimp only[Dsh] at hld_place
 rw[hld_place];omega
private lemma isUnit_of_localInterLength_eq_zero(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {P:S.toProjModel.ClosedPt}(hPE:P.onDiv E){a:P.1}(ha0:a≠0)(ha_ordE:S.ordVal E a.1=0)
  (hlen:LocalSurface2D7000.localInterLength P.1 a (localEq S P E)=0):
  IsUnit a:=by
 by_contra hnu
 have ham:a∈maximalIdeal P.1:=(IsLocalRing.mem_maximalIdeal _).mpr hnu
 have hle_m:Ideal.span ({a,localEq S P E}:Set P.1)≤ maximalIdeal P.1:=by
  rw[Ideal.span_le];rintro z (rfl | rfl)
  · exact ham
  · exact IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P E hPE ▸
     (primeDiv_comap_height_one S P E hPE).1).ne_top (Ideal.subset_span rfl)
 have hnt:Nontrivial (P.1 ⧸ Ideal.span ({a,localEq S P E}:Set P.1)):=
  Ideal.Quotient.nontrivial_iff.mpr fun htop=>
   (maximalIdeal.isMaximal P.1).ne_top (eq_top_iff.mpr (htop ▸ hle_m))
 have hfin:Module.length P.1 (P.1 ⧸ Ideal.span ({a,localEq S P E}:Set P.1))≠ ⊤ :=
  LocalSurface2D7000.length_quotient_span_pair_ne_top ha0 fun p hp hht ⟨hap,hep⟩=>by
   have hq:=primeDiv_comap_height_one S P E hPE
   have hq_span:=localEq_span_of_onDiv S P E hPE
   have hle:Ideal.span ({localEq S P E}:Set P.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr hep
   have:(Ideal.span ({localEq S P E}:Set P.1)).IsPrime:=hq_span ▸ hq.1
   have hp_lt:p< maximalIdeal P.1:=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2
   have hEq_p:=(IsSmoothLocal2D.eq_of_prime_lt_prime (hq_span ▸ hq.2.1) hp_lt hle).symm
   rw[hEq_p] at hap
   obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
   have hq0:q.1≠0:=fun h0=>ha0 (by rw[show q=0 from Subtype.ext h0,mul_zero] at hq_eq;exact hq_eq)
   have hval:a.1=(localEq S P E).1*q.1:=congr_arg Subtype.val hq_eq
   rw[hval,ordVal_mul S E (localEq_val_ne_zero S P E) hq0,ordVal_localEq_self S P E hPE] at ha_ordE
   have hq_nn:0≤S.ordVal E q.1:=(ordVal_nonneg_iff S E hq0).mpr (hPE q.2)
   omega
 have hpos:=(Module.length_pos_iff (R:=P.1)).mpr hnt
 have h0:Module.length P.1 (P.1 ⧸ Ideal.span ({a,localEq S P E}:Set P.1))=0:=by
  rw[←ENat.natCast_toNat hfin]
  change (LocalSurface2D7000.localInterLength P.1 a (localEq S P E):ℕ∞)=0
  rw[hlen];rfl
 exact(ne_of_gt hpos) h0
private lemma add_divSpace_sub_twoE_preserves_E'(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  (H':S.Div){s δ:K}(hs0:s≠0)
  (hs:s∈divSpace S (H'-Finsupp.single E 1))
  (hs_ordE:S.ordVal E s= -H' E+1)
  (hδ:δ∈divSpace S (H'-(2:ℤ)•Finsupp.single E 1)):
  (s+δ∈divSpace S (H'-Finsupp.single E 1)) ∧
  (s+δ≠0) ∧
  (S.ordVal E (s+δ)= -H' E+1) ∧
  (∀(P:S.toProjModel.ClosedPt),P.onDiv E →
    ∀(hm1:s/(localDivEq S P H'*(localEq S P E).1)∈P.1),
   ∃hm2:(s+δ)/(localDivEq S P H'*(localEq S P E).1)∈P.1,
    (IsUnit (⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩:P.1) →
     IsUnit (⟨(s+δ)/(localDivEq S P H'*(localEq S P E).1),hm2⟩:P.1)) ∧
    LocalSurface2D7000.localInterLength P.1
     ⟨(s+δ)/(localDivEq S P H'*(localEq S P E).1),hm2⟩ (localEq S P E) =
    LocalSurface2D7000.localInterLength P.1
     ⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩ (localEq S P E)):=by
 have hδ_in_H1:δ∈divSpace S (H'-Finsupp.single E 1):=by
  by_cases hδ0:δ=0
  · exact Or.inl hδ0
  · right;intro D'
    have h1:=(mem_divSpace_iff.mp hδ).resolve_left hδ0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1 ⊢;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1 ⊢;omega
 have hsum_mem:s+δ∈divSpace S (H'-Finsupp.single E 1):=
  (divSpace S (H'-Finsupp.single E 1)).add_mem hs hδ_in_H1
 have hsum_ne0:s+δ≠0:=by
  by_cases hδ0:δ=0
  · simpa[hδ0] using hs0
  · intro h0
    have hδ_eq:δ= -s:=eq_neg_of_add_eq_zero_right h0
    have hordδ:=(mem_divSpace_iff.mp hδ).resolve_left hδ0 E
    rw[hδ_eq,ordVal_neg,hs_ordE,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,
     smul_eq_mul,mul_one] at hordδ
    omega
 have hsum_ordE:S.ordVal E (s+δ)= -H' E+1:=by
  by_cases hδ0:δ=0
  · simpa[hδ0] using hs_ordE
  · have hordδ: -H' E+2≤S.ordVal E δ:=by
     have h1:=(mem_divSpace_iff.mp hδ).resolve_left hδ0 E
     rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    have h1:=ordVal_add_ge_min S E hs0 hδ0 hsum_ne0
    have h2:=ordVal_add_ge_min S E hsum_ne0 (neg_ne_zero.mpr hδ0) (by simpa using hs0)
    rw[add_neg_cancel_right,ordVal_neg] at h2
    omega
 refine⟨hsum_mem,hsum_ne0,hsum_ordE,fun P hPE hm1=> ?_⟩
 have hq_mem:δ/(localDivEq S P H'*(localEq S P E).1^2)∈P.1:=by
  by_cases hδ0:δ=0
  · rw[hδ0,zero_div];exact P.1.zero_mem
  · refine mem_closedPt_of_ordVal_nonneg S P (Or.inr fun D' hPD'=> ?_)
    rw[ordVal_div S D' hδ0 (mul_ne_zero (localDivEq_ne_zero S P H') (pow_ne_zero 2 (localEq_val_ne_zero S P E))),
     ordVal_mul S D' (localDivEq_ne_zero S P H') (pow_ne_zero 2 (localEq_val_ne_zero S P E)),
     ordVal_localDivEq S P H' D' hPD',ordVal_pow S D' (localEq_val_ne_zero S P E) 2]
    have h1:=(mem_divSpace_iff.mp hδ).resolve_left hδ0 D'
    by_cases hEq:D'=E
    · subst hEq;rw[ordVal_localEq_self S P D' hPE]
      rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    · rw[ordVal_localEq_ne S P hPD' (Ne.symm hEq)]
      rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1;omega
 let qP:P.1:=⟨δ/(localDivEq S P H'*(localEq S P E).1^2),hq_mem⟩
 have hδ_div_eq:δ/(localDivEq S P H'*(localEq S P E).1)=(localEq S P E).1*qP.1:=by
  dsimp only[qP];field_simp [localDivEq_ne_zero S P H',localEq_val_ne_zero S P E]
 have hm2:(s+δ)/(localDivEq S P H'*(localEq S P E).1)∈P.1:=by
  rw[add_div,hδ_div_eq];exact P.1.add_mem hm1 (P.1.mul_mem (localEq S P E).2 qP.2)
 refine⟨hm2, ?_, ?_⟩
 · intro hu
   have heq:(⟨(s+δ)/(localDivEq S P H'*(localEq S P E).1),hm2⟩:P.1) =
     ⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩+localEq S P E*qP:=
    Subtype.ext (by change (s+δ)/_=s/_+(localEq S P E).1*qP.1;rw[add_div,hδ_div_eq])
   rw[heq]
   have hle_m:localEq S P E∈maximalIdeal P.1:=
    IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P E hPE ▸
     (primeDiv_comap_height_one S P E hPE).1).ne_top (Ideal.subset_span rfl)
   by_contra hnu
   have hm_sum:(⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩:P.1)+localEq S P E*qP∈maximalIdeal P.1:=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
   have hm_s:(⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩:P.1)∈maximalIdeal P.1:=by
    have:=(maximalIdeal P.1).sub_mem hm_sum ((maximalIdeal P.1).mul_mem_right qP hle_m)
    simpa using this
   exact(IsLocalRing.mem_maximalIdeal _).mp hm_s hu
 · unfold LocalSurface2D7000.localInterLength
   have hspan:Ideal.span ({(⟨(s+δ)/(localDivEq S P H'*(localEq S P E).1),hm2⟩:P.1),localEq S P E}:Set P.1) =
     Ideal.span ({(⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩:P.1),localEq S P E}:Set P.1):=by
    apply le_antisymm<;>rw[Ideal.span_le]
    · rintro z (rfl | rfl)
      · have heq:(⟨(s+δ)/(localDivEq S P H'*(localEq S P E).1),hm2⟩:P.1) =
          ⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩+qP*localEq S P E:=
         Subtype.ext (by change (s+δ)/_=s/_+qP.1*(localEq S P E).1;rw[add_div,hδ_div_eq];ring)
        rw[heq]
        exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
         (Ideal.mul_mem_left _ qP (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rintro z (rfl | rfl)
      · have heq:(⟨s/(localDivEq S P H'*(localEq S P E).1),hm1⟩:P.1) =
          ⟨(s+δ)/(localDivEq S P H'*(localEq S P E).1),hm2⟩-qP*localEq S P E:=
         Subtype.ext (by change s/_=(s+δ)/_-qP.1*(localEq S P E).1;rw[add_div,hδ_div_eq];ring)
        rw[heq]
        exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
         (Ideal.mul_mem_left _ qP (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   rw[hspan]
private lemma adjust_s1_avoid_Z0_final{S:SmoothProjSurface C K}(E:S.toProjModel.PrimeDiv)
  (H_big H':S.Div)(hH'_off:∀D':S.toProjModel.PrimeDiv,D'≠E→H' D'=H_big D')
  (hH'E_ge:(2:ℤ)≤H' E)(hHbigE:H_big E=0)
  (s0 s1_0:K)(hs0_ne:s0≠0)(hs0_ordE:S.ordVal E s0= -H' E)
  (hs1_mem:s1_0∈divSpace S H')
  (hgen2:∀D':S.toProjModel.PrimeDiv,D'≠E →
   ∃δ∈divSpace S (H_big-(2:ℤ)•Finsupp.single E 1),δ≠0∧S.ordVal D' δ= -H_big D'):
  ∃δ∈divSpace S (H'-(2:ℤ)•Finsupp.single E 1),
   ∀D':S.toProjModel.PrimeDiv,D'∈(H'+S.principalDiv s0).support →
    s1_0+δ≠0∧S.ordVal D' (s1_0+δ)= -H' D':=by
 let V₂:=divSpace S (H_big-(2:ℤ)•Finsupp.single E 1)
 have hV2_le:∀x∈V₂,x∈divSpace S (H'-(2:ℤ)•Finsupp.single E 1):=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(mem_divSpace_iff.mp hx).resolve_left hx0 D'
    by_cases hEq:D'=E
    · subst hEq
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,hHbigE] at h1 ⊢
      omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero,
       hH'_off D' hEq] at h1 ⊢
      exact h1
 let Z0:Finset S.toProjModel.PrimeDiv:=(H'+S.principalDiv s0).support
 have hZ0_neE:∀D'∈Z0,D'≠E:=fun D' hD' hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hD'
  rw[Finsupp.add_apply,S.principalDiv_apply hs0_ne,hs0_ordE] at hne;omega
 let W:S.toProjModel.PrimeDiv→ Submodule C V₂:=fun D'=>
  { carrier:={ v:V₂ | v.1=0∨ -H_big D'<S.ordVal D' v.1 }
    zero_mem':=Or.inl rfl
    add_mem':=fun {a b} ha hb=>by
     change (a+b).1=0∨ -H_big D'<S.ordVal D' (a+b).1
     by_cases ha0:a.1=0
     · rw[show(a+b).1=b.1 by change a.1+b.1=b.1;rw[ha0,zero_add]];exact hb
     · by_cases hb0:b.1=0
       · rw[show(a+b).1=a.1 by change a.1+b.1=a.1;rw[hb0,add_zero]];exact ha
       · by_cases hab:a.1+b.1=0
         · exact Or.inl hab
         · right
           have hmin:=ordVal_add_ge_min S D' ha0 hb0 hab
           have ha':=ha.resolve_left ha0
           have hb':=hb.resolve_left hb0
           change -H_big D'<S.ordVal D' (a.1+b.1);omega
    smul_mem':=fun c {v} hv=>by
     change (c•v).1=0∨ -H_big D'<S.ordVal D' (c•v).1
     rw[Submodule.coe_smul,Algebra.smul_def]
     by_cases hc:c=0
     · left;rw[hc,map_zero,zero_mul]
     · by_cases hv0:v.1=0
       · left;rw[hv0,mul_zero]
       · right
         have hcK:algebraMap C K c≠0:=(map_ne_zero_iff _ (algebraMap C K).injective).mpr hc
         have hcu:IsUnit (algebraMap C D'.1 c):=(isUnit_iff_ne_zero.mpr hc).map (algebraMap C D'.1)
         have hc_ord:S.ordVal D' (algebraMap C K c)=0:=
          (dvrOrd_eq_zero_iff_unit D'.1 hcK).mpr ⟨D'.1.algebraMap_mem c,hcu⟩
         rw[ordVal_mul S D' hcK hv0,hc_ord,zero_add]
         exact hv.resolve_left hv0 }
 have hW_proper:∀D'∈Z0,W D'≠ ⊤ := fun D' hD' htop=>by
  obtain⟨δ,hδ_mem,hδ0,hδ_ord⟩:=hgen2 D' (hZ0_neE D' hD')
  have hmem:(⟨δ,hδ_mem⟩:V₂)∈W D':=htop.symm ▸ Submodule.mem_top
  have hgt: -H_big D'<S.ordVal D' δ:=hmem.resolve_left hδ0
  omega
 obtain⟨t,ht⟩:=ProjNoetherP27000.exists_notMem_finset_proper_subspace Z0 W hW_proper
 have ht_ord:∀D'∈Z0,t.1≠0∧S.ordVal D' t.1= -H' D':=fun D' hD'=>by
  have hnot:t∉W D':=ht D' hD'
  have ht0:t.1≠0:=fun h0=>hnot (Or.inl h0)
  have hnot_gt:¬ (-H_big D'<S.ordVal D' t.1):=fun hgt=>hnot (Or.inr hgt)
  have hge: -H_big D'≤S.ordVal D' t.1:=by
   have h1:=(mem_divSpace_iff.mp t.2).resolve_left ht0 D'
   rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne (hZ0_neE D' hD'),smul_zero,sub_zero] at h1
   exact h1
  rw[hH'_off D' (hZ0_neE D' hD')]
  exact⟨ht0,by omega⟩
 let bad:Set C:= ⋃ D'∈Z0,{ c:C | s1_0+algebraMap C K c*t.1=0∨ -H' D'<S.ordVal D' (s1_0+algebraMap C K c*t.1) }
 have hbad_fin:bad.Finite:=Z0.finite_toSet.biUnion fun D' hD'=>by
  refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂=> ?_
  by_contra hne
  obtain⟨ht0,ht_ordD⟩:=ht_ord D' hD'
  have hdiff_ne0:algebraMap C K (c₁-c₂)*t.1≠0:=
   mul_ne_zero ((map_ne_zero_iff _ (algebraMap C K).injective).mpr (sub_ne_zero.mpr hne)) ht0
  have hdiff_ord:S.ordVal D' (algebraMap C K (c₁-c₂)*t.1)= -H' D':=by
   have hcu:IsUnit (algebraMap C D'.1 (c₁-c₂)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap C D'.1)
   have hc_ord:S.ordVal D' (algebraMap C K (c₁-c₂))=0:=
    (dvrOrd_eq_zero_iff_unit D'.1 ((map_ne_zero_iff _ (algebraMap C K).injective).mpr (sub_ne_zero.mpr hne))).mpr
     ⟨D'.1.algebraMap_mem _,hcu⟩
   rw[ordVal_mul S D' ((map_ne_zero_iff _ (algebraMap C K).injective).mpr (sub_ne_zero.mpr hne)) ht0,
    hc_ord,zero_add,ht_ordD]
  have hsub_eq:algebraMap C K (c₁-c₂)*t.1 =
    (s1_0+algebraMap C K c₁*t.1) + -(s1_0+algebraMap C K c₂*t.1):=by
   rw[map_sub];ring
  by_cases h10:s1_0+algebraMap C K c₁*t.1=0
  · by_cases h20:s1_0+algebraMap C K c₂*t.1=0
    · rw[h10,h20,neg_zero,add_zero] at hsub_eq;exact hdiff_ne0 hsub_eq
    · rw[hsub_eq,h10,zero_add,ordVal_neg] at hdiff_ord
      have:=hc₂.resolve_left h20;omega
  · by_cases h20:s1_0+algebraMap C K c₂*t.1=0
    · rw[hsub_eq,h20,neg_zero,add_zero] at hdiff_ord
      have:=hc₁.resolve_left h10;omega
    · have hmin:=ordVal_add_ge_min S D' h10 (neg_ne_zero.mpr h20) (hsub_eq ▸ hdiff_ne0)
      rw[←hsub_eq,hdiff_ord,ordVal_neg] at hmin
      have:=hc₁.resolve_left h10;have:=hc₂.resolve_left h20;omega
 obtain⟨c,hc_not⟩:=(Set.infinite_univ.sdiff hbad_fin).nonempty
 have hδ_H':algebraMap C K c*t.1∈divSpace S (H'-(2:ℤ)•Finsupp.single E 1):=
  hV2_le _ (by rw[←Algebra.smul_def];exact V₂.smul_mem c t.2)
 have hδ_in_H':algebraMap C K c*t.1∈divSpace S H':=by
  by_cases h0:algebraMap C K c*t.1=0
  · exact Or.inl h0
  · right;intro D'
    have h1:=(mem_divSpace_iff.mp hδ_H').resolve_left h0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1;exact h1
 have hsum_H':s1_0+algebraMap C K c*t.1∈divSpace S H':=(divSpace S H').add_mem hs1_mem hδ_in_H'
 refine⟨algebraMap C K c*t.1,hδ_H',fun D' hD'=> ?_⟩
 have hnot_bad:¬ (s1_0+algebraMap C K c*t.1=0∨ -H' D'<S.ordVal D' (s1_0+algebraMap C K c*t.1)):=
  fun hb=>hc_not.2 (Set.mem_biUnion hD' hb)
 push Not at hnot_bad
 exact⟨hnot_bad.1,le_antisymm hnot_bad.2 ((mem_divSpace_iff.mp hsum_H').resolve_left hnot_bad.1 D')⟩
private lemma adjust_s2_avoid_finset{S:SmoothProjSurface C K}(E:S.toProjModel.PrimeDiv)
  (H_big H':S.Div)(hH'_off:∀D':S.toProjModel.PrimeDiv,D'≠E→H' D'=H_big D')
  (hH'E_ge:(2:ℤ)≤H' E)(hHbigE:H_big E=0)
  (F:Finset S.toProjModel.ClosedPt)(hF_off:∀P∈F, ¬ P.onDiv E)
  (s2_0:K)(hs2_mem:s2_0∈divSpace S H')
  (hgen2_pt:∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E →
   ∃(δ:K) (hδ:δ∈divSpace S (H_big-(2:ℤ)•Finsupp.single E 1)),
    IsUnit (⟨δ/localDivEq S P (H_big-(2:ℤ)•Finsupp.single E 1),
     div_localDivEq_mem_of_mem_divSpace S P _ hδ⟩:P.1)):
  ∃(δ:K),δ∈divSpace S (H'-(2:ℤ)•Finsupp.single E 1) ∧
   ∃hsum:s2_0+δ∈divSpace S H',
    ∀P∈F,
     IsUnit (⟨(s2_0+δ)/localDivEq S P H',
      div_localDivEq_mem_of_mem_divSpace S P H' hsum⟩:P.1):=by
 let V₂:=divSpace S (H_big-(2:ℤ)•Finsupp.single E 1)
 have hV2_le:∀x∈V₂,x∈divSpace S (H'-(2:ℤ)•Finsupp.single E 1):=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(mem_divSpace_iff.mp hx).resolve_left hx0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,hHbigE] at h1 ⊢;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero,hH'_off D' hEq] at h1 ⊢;exact h1
 have hV2_H':∀x∈V₂,x∈divSpace S H':=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(mem_divSpace_iff.mp (hV2_le x hx)).resolve_left hx0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1;exact h1
 let W:S.toProjModel.ClosedPt→ Submodule C V₂:=fun P=>
  { carrier:={ v:V₂ | (⟨v.1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' v.1 v.2)⟩:P.1)∈maximalIdeal P.1 }
    zero_mem':=by
     change (⟨(0:K)/localDivEq S P H',_⟩:P.1)∈maximalIdeal P.1
     rw[show(⟨(0:K)/localDivEq S P H',_⟩:P.1)=0 from Subtype.ext (zero_div _)]
     exact(maximalIdeal P.1).zero_mem
    add_mem':=fun {a b} ha hb=>by
     change (⟨(a+b).1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' (a+b).1 (a+b).2)⟩:P.1)∈maximalIdeal P.1
     have heq:(⟨(a+b).1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' (a+b).1 (a+b).2)⟩:P.1) =
       ⟨a.1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' a.1 a.2)⟩ +
       ⟨b.1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' b.1 b.2)⟩:=
      Subtype.ext (add_div a.1 b.1 _)
     rw[heq];exact(maximalIdeal P.1).add_mem ha hb
    smul_mem':=fun c {v} hv=>by
     change (⟨(c•v).1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' (c•v).1 (c•v).2)⟩:P.1)∈maximalIdeal P.1
     have heq:(⟨(c•v).1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' (c•v).1 (c•v).2)⟩:P.1) =
       algebraMap C P.1 c*⟨v.1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' v.1 v.2)⟩:=
      Subtype.ext (by change (c•v.1)/localDivEq S P H'=algebraMap C K c*(v.1/localDivEq S P H');rw[Algebra.smul_def,mul_div_assoc])
     rw[heq];exact(maximalIdeal P.1).mul_mem_left _ hv }
 have hW_proper:∀P∈F,W P≠ ⊤ := fun P hP htop=>by
  obtain⟨δ,hδ_mem,hδ_u⟩:=hgen2_pt P (hF_off P hP)
  have hmem:(⟨δ,hδ_mem⟩:V₂)∈W P:=htop.symm ▸ Submodule.mem_top
  obtain⟨hfac_mem,hfac_u⟩:=div_unit_closedPt_of_ordVal_eq S P
   (localDivEq_ne_zero S P (H_big-(2:ℤ)•Finsupp.single E 1)) (localDivEq_ne_zero S P H') fun D' hPD'=>by
    have hD'E:D'≠E:=fun hEq=>hF_off P hP (hEq ▸ hPD')
    rw[ordVal_localDivEq S P _ D' hPD',ordVal_localDivEq S P H' D' hPD',
     Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero,
     hH'_off D' hD'E]
  have hprod_u:IsUnit (⟨δ/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' δ hδ_mem)⟩:P.1):=by
   have heq:(⟨δ/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' δ hδ_mem)⟩:P.1) =
     ⟨δ/localDivEq S P (H_big-(2:ℤ)•Finsupp.single E 1),
      div_localDivEq_mem_of_mem_divSpace S P _ hδ_mem⟩ *
     ⟨localDivEq S P (H_big-(2:ℤ)•Finsupp.single E 1)/localDivEq S P H',hfac_mem⟩:=
    Subtype.ext (by
     change δ/localDivEq S P H' =
      (δ/localDivEq S P (H_big-(2:ℤ)•Finsupp.single E 1)) *
      (localDivEq S P (H_big-(2:ℤ)•Finsupp.single E 1)/localDivEq S P H')
     rw[div_mul_div_cancel₀ (localDivEq_ne_zero S P (H_big-(2:ℤ)•Finsupp.single E 1))])
   rw[heq];exact hδ_u.mul hfac_u
  exact(IsLocalRing.mem_maximalIdeal _).mp hmem hprod_u
 obtain⟨t,ht⟩:=ProjNoetherP27000.exists_notMem_finset_proper_subspace F W hW_proper
 have hsmul_V2:∀c:C,algebraMap C K c*t.1∈V₂:=fun c=>by
  rw[←Algebra.smul_def];exact V₂.smul_mem c t.2
 let bad:Set C:= ⋃ P∈F,{ c:C |
  (⟨(s2_0+algebraMap C K c*t.1)/localDivEq S P H',
   div_localDivEq_mem_of_mem_divSpace S P H' ((divSpace S H').add_mem hs2_mem (hV2_H' _ (hsmul_V2 c)))⟩:P.1) ∈
  maximalIdeal P.1 }
 have hbad_fin:bad.Finite:=F.finite_toSet.biUnion fun P hP=>by
  refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂=> ?_
  by_contra hne
  have hsub:=(maximalIdeal P.1).sub_mem hc₁ hc₂
  have heq:(⟨(s2_0+algebraMap C K c₁*t.1)/localDivEq S P H',
     div_localDivEq_mem_of_mem_divSpace S P H' ((divSpace S H').add_mem hs2_mem (hV2_H' _ (hsmul_V2 c₁)))⟩:P.1) -
    ⟨(s2_0+algebraMap C K c₂*t.1)/localDivEq S P H',
     div_localDivEq_mem_of_mem_divSpace S P H' ((divSpace S H').add_mem hs2_mem (hV2_H' _ (hsmul_V2 c₂)))⟩ =
    algebraMap C P.1 (c₁-c₂) *
     ⟨t.1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' t.1 t.2)⟩:=
   Subtype.ext (by
    change (s2_0+algebraMap C K c₁*t.1)/localDivEq S P H' -
     (s2_0+algebraMap C K c₂*t.1)/localDivEq S P H' =
     algebraMap C K (c₁-c₂)*(t.1/localDivEq S P H')
    rw[map_sub];ring)
  rw[heq] at hsub
  have hcu:IsUnit (algebraMap C P.1 (c₁-c₂)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap C P.1)
  obtain⟨u,hu⟩:=hcu
  have ht_m:(⟨t.1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hV2_H' t.1 t.2)⟩:P.1)∈maximalIdeal P.1:=by
   have h1:=(maximalIdeal P.1).mul_mem_left (u⁻¹:P.1ˣ).1 hsub
   rw[←mul_assoc, ←hu,Units.inv_mul,one_mul] at h1
   exact h1
  exact ht P hP ht_m
 obtain⟨c,hc_not⟩:=(Set.infinite_univ.sdiff hbad_fin).nonempty
 refine⟨algebraMap C K c*t.1,hV2_le _ (hsmul_V2 c),
  (divSpace S H').add_mem hs2_mem (hV2_H' _ (hsmul_V2 c)),fun P hP=> ?_⟩
 have hnot_m:(⟨(s2_0+algebraMap C K c*t.1)/localDivEq S P H',
   div_localDivEq_mem_of_mem_divSpace S P H' ((divSpace S H').add_mem hs2_mem (hV2_H' _ (hsmul_V2 c)))⟩:P.1) ∉
   maximalIdeal P.1:=fun hm=>hc_not.2 (Set.mem_biUnion hP hm)
 exact IsLocalRing.notMem_maximalIdeal.mp hnot_m
structure ContractionModel(S:SmoothProjSurface C K) (E:S.toProjModel.PrimeDiv) where
 H':S.Div
 S':ProjModel C K
 data:ContractedPtData S E S' H'
 prodIdx:Finset (Fin (S'.numCoords+1))
 hprod_ne0:∀α∈prodIdx,α≠0
 hprod_chart:∀α∈prodIdx, ∃r:Fin (S.numCoords+1),S.affineChart r≤S'.affineChart α
 hprod_pt:∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E →
  ∃α∈prodIdx,IsUnit (⟨S'.coords α/localDivEq S P H',
   div_localDivEq_mem_of_mem_divSpace S P H' (data.hcoords_mem α)⟩:P.1)
 hprod_div:∀D':S.toProjModel.PrimeDiv,D'≠E →
  ∃α∈prodIdx,S'.affineChart α≤D'.1
private structure ContractionSections(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv) where
 π:P2Projection S
 hBE:∀a:Fin 3,π.B a≤E.1
 hH0E0:π.hyperplaneDiv 0 E=0
 hH0H0_pos:0< inter S (π.hyperplaneDiv 0) (π.hyperplaneDiv 0)
 m₀:ℕ
 k:ℕ
 hk_ge2:2≤k
 H':S.Div
 hH'E:H' E=(k:ℤ)
 hH'_off:∀D':S.toProjModel.PrimeDiv,D'≠E→H' D'=(((m₀+1:ℕ):ℤ)•π.hyperplaneDiv 0) D'
 P_u:S.toProjModel.ClosedPt
 P_v:S.toProjModel.ClosedPt
 hPuE:P_u.onDiv E
 hPvE:P_v.onDiv E
 hPuv:P_u≠P_v
 s0:K
 s1:K
 s2:K
 hs0_ne:s0≠0
 hs1_ne:s1≠0
 hs2_ne:s2≠0
 hs0_mem:s0∈divSpace S H'
 hs1_mem:s1∈divSpace S H'
 hs2_mem:s2∈divSpace S H'
 hs0_ordE:S.ordVal E s0= -H' E
 hs1_ordE:S.ordVal E s1= -H' E+1
 hs2_ordE:S.ordVal E s2= -H' E+1
 hs0_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
  IsUnit (⟨s0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs0_mem⟩:P.1)
 hs1_mem_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
  s1/(localDivEq S P H'*(localEq S P E).1)∈P.1
 hs2_mem_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
  s2/(localDivEq S P H'*(localEq S P E).1)∈P.1
 hs1_E:∀P:S.toProjModel.ClosedPt,(hPE:P.onDiv E)→ P≠P_u →
  IsUnit (⟨s1/(localDivEq S P H'*(localEq S P E).1),hs1_mem_E P hPE⟩:P.1)
 hs1_Pu:LocalSurface2D7000.localInterLength P_u.1
  ⟨s1/(localDivEq S P_u H'*(localEq S P_u E).1),hs1_mem_E P_u hPuE⟩ (localEq S P_u E)=1
 hs2_Pv:LocalSurface2D7000.localInterLength P_v.1
  ⟨s2/(localDivEq S P_v H'*(localEq S P_v E).1),hs2_mem_E P_v hPvE⟩ (localEq S P_v E)=1
 hs2_Pu:IsUnit (⟨s2/(localDivEq S P_u H'*(localEq S P_u E).1),hs2_mem_E P_u hPuE⟩:P_u.1)
 h_no_common:∀P:S.toProjModel.ClosedPt,
  IsUnit (⟨s0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs0_mem⟩:P.1) ∨
  IsUnit (⟨s1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs1_mem⟩:P.1) ∨
  IsUnit (⟨s2/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs2_mem⟩:P.1)
 N1:ℕ
 t1:Fin N1→divSpace S ((m₀:ℤ)•π.hyperplaneDiv 0-((1:ℕ):ℤ)•Finsupp.single E 1)
 ht1_bpf:∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E →
  ∃j:Fin N1,(t1 j).1≠0 ∧
   IsUnit (⟨(t1 j).1/localDivEq S P ((m₀:ℤ)•π.hyperplaneDiv 0-((1:ℕ):ℤ)•Finsupp.single E 1),
    div_localDivEq_mem_of_mem_divSpace S P _ (t1 j).2⟩:P.1)
 ht1_ord:∀D':S.toProjModel.PrimeDiv,D'≠E →
  ∃j:Fin N1,(t1 j).1≠0 ∧
   S.ordVal D' (t1 j).1= -((((m₀:ℤ)•π.hyperplaneDiv 0-((1:ℕ):ℤ)•Finsupp.single E 1:S.Div)) D')
private lemma build_contraction_sections
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K]
  (S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  (hE_smooth:IsSmoothCurve S E)
  (hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (hg0:CurveRR7000.genus C (IsLocalRing.ResidueField E.1)=0):
  Nonempty (ContractionSections S E):=by
 obtain⟨π,hπ_av⟩:=exists_p2Projection S {E}
 have hBE:∀a:Fin 3,π.B a≤E.1:=(hπ_av E (Finset.mem_singleton_self E)).1
 let H₀:S.Div:=π.hyperplaneDiv 0
 have hH0E0:H₀ E=0:=(π.hyperplaneDiv_eq_zero_iff 0 E).mpr (hBE 0)
 have hH0E_pos:0< inter S H₀ (Finsupp.single E 1):=π.inter_hyperplaneDiv_primeDiv_pos E
 have hH0H0_pos:0< inter S H₀ H₀:=π.inter_hyperplaneDiv_self_pos
 obtain⟨M,hM⟩:=exists_dual_bound_H2 π
 obtain⟨m_sv,hm_sv⟩:=exists_serre_vanishing_OSheaf π 0
 obtain⟨k₁,hk₁⟩:=exists_global_gen_divSpace π (-Finsupp.single E 1)
 obtain⟨k₂,hk₂⟩:=exists_global_gen_divSpace π (-(2:ℤ)•Finsupp.single E 1)
 let m₀:ℕ:=max 1 (max m_sv (max k₁ (max k₂ (inter S M H₀).toNat)))
 have hm0_ge1:1≤ m₀:=le_max_left _ _
 have hm0_k1:k₁≤ m₀:=le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
 have hm0_k2:k₂≤ m₀+1:=by
  have:k₂≤ m₀:=le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  omega
 have hm0_sv:m_sv≤ m₀+1:=by
  have:m_sv≤ m₀:=le_trans (le_max_left _ _) (le_max_right _ _)
  omega
 let H_big:S.Div:=((m₀+1:ℕ):ℤ)•H₀
 have hHbigE0:H_big E=0:=by dsimp only[H_big];rw[Finsupp.smul_apply,hH0E0,smul_zero]
 have hHbig_inter_E:inter S H_big (Finsupp.single E 1)=((m₀+1:ℕ):ℤ)*inter S H₀ (Finsupp.single E 1):=by
  dsimp only[H_big];rw[map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 let k:ℕ:=(inter S H_big (Finsupp.single E 1)).toNat
 have hk_eq:(k:ℤ)=inter S H_big (Finsupp.single E 1):=by
  dsimp only[k];rw[Int.toNat_of_nonneg];rw[hHbig_inter_E];nlinarith
 have hk_ge2:2≤k:=by
  have hm0_2:(2:ℤ)≤((m₀+1:ℕ):ℤ):=by omega
  have h1:(2:ℤ)≤(k:ℤ):=by rw[hk_eq,hHbig_inter_E];nlinarith
  exact_mod_cast h1
 let H':S.Div:=H_big+(k:ℤ)•Finsupp.single E 1
 have hH'E:H' E=(k:ℤ):=by
  dsimp only[H'];rw[Finsupp.add_apply,hHbigE0,zero_add,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
 have hH'_off:∀D':S.toProjModel.PrimeDiv,D'≠E→H' D'=H_big D':=fun D' hD'E=>by
  simp only[H',Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,add_zero]

 have hH1_base:Subsingleton (P2Coh.H1 (OSheaf π H_big)):=by
  have:=(hm_sv (m₀+1) hm0_sv).1;rwa[zero_add] at this
 have hH2_all:∀r:ℕ,r≤k→ Subsingleton (P2Coh.H2 (OSheaf π (H_big+(r:ℤ)•Finsupp.single E 1))):=fun r _=>by
  refine subsingleton_H2_OSheaf_of_dual_inter_neg π hM ?_
  rw[map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,
   map_zsmul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,inter_comm S (Finsupp.single E 1) (π.hyperplaneDiv 0)]
  change inter S M H₀-(((m₀+1:ℕ):ℤ)*inter S H₀ H₀+(r:ℤ)*inter S H₀ (Finsupp.single E 1))<0
  have hm0_M:inter S M H₀≤(m₀:ℤ):=by
   have h1:(inter S M H₀).toNat≤ m₀:=le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
   exact le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr h1)
  have hr_nn:(0:ℤ)≤(r:ℤ)*inter S H₀ (Finsupp.single E 1):=mul_nonneg (Int.natCast_nonneg r) hH0E_pos.le
  have hm0_int:(m₀:ℤ)+1=((m₀+1:ℕ):ℤ):=by push_cast;rfl
  nlinarith
 have hsurj_all:=(castelnuovo_inductive_vanishing π E hE_smooth hE2 hg0 H_big k hk_eq.symm hH1_base hH2_all).2

 obtain⟨e,_,he_len⟩:=SmoothAdjunction7000.smooth_place_bijection S E hE_smooth
 obtain⟨P_u,P_v,hPuE,hPvE,hPuv⟩:=exists_two_closedPts_onDiv S E
 obtain⟨ϖ,hϖ0,hϖ1⟩:=SurfaceInter7000.exists_ordVal_eq_one S E
 have hϖ_zpow:∀n:ℤ,S.ordVal E (ϖ^n)=n:=fun n=>by
  cases n with
  | ofNat m=>change S.ordVal E (ϖ^(m:ℤ))=_;rw[zpow_natCast,ordVal_pow S E hϖ0 m,hϖ1,mul_one];rfl
  | negSucc m=>
   rw[zpow_negSucc,ordVal_inv S E (ϖ^(m+1)),ordVal_pow S E hϖ0 (m+1),hϖ1,mul_one]
   change -((m+1:ℕ):ℤ)= -(↑(m+1):ℤ);ring

 let g0:K:=ϖ^(-(k:ℤ))
 have hg0_ne:g0≠0:=zpow_ne_zero _ hϖ0
 have hnotE0:E∉(H'+S.principalDiv g0).support:=by
  rw[Finsupp.notMem_support_iff,Finsupp.add_apply,hH'E,S.principalDiv_apply hg0_ne,hϖ_zpow];omega
 let Δ0:=restrictDiv S E e (H'+S.principalDiv g0)
 have hdegΔ0:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ0=0:=by
  rw[deg_restrictDiv S E e hnotE0,map_add,LinearMap.add_apply,inter_principalDiv_left S g0,add_zero]
  dsimp only[H'];rw[map_add,LinearMap.add_apply, ←hk_eq,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hE2];ring
 obtain⟨f0,hf0_ne,hf0_ord⟩:=exists_exact_section_deg_zero hg0 Δ0 hdegΔ0
 obtain⟨x0,hx0E,hx0_res⟩:=lift_rrSpace_to_divSpace_E π E hE_smooth e he_len H'
  (hsurj_all k (by omega) le_rfl) hg0_ne hnotE0 f0
 let s0:K:=g0*x0.1
 have hx0_ne:x0.1≠0:=fun h0=>hf0_ne (by rw[←hx0_res,show(⟨x0.1,hx0E⟩:E.1)=0 from Subtype.ext h0,map_zero])
 have hx0_ordE:S.ordVal E x0.1=0:=by
  have hnn:=(ordVal_nonneg_iff S E hx0_ne).mpr hx0E
  by_contra hne0
  have hpos:0<S.ordVal E x0.1:=by omega
  exact hf0_ne (hx0_res.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hx0_ne).mp hpos).2))
 have hs0_ne:s0≠0:=mul_ne_zero hg0_ne hx0_ne
 have hs0_mem:s0∈divSpace S H':=by
  right;intro D'
  have h1:=(mem_divSpace_iff.mp x0.2).resolve_left hx0_ne D'
  rw[Finsupp.add_apply,S.principalDiv_apply hg0_ne] at h1
  rw[ordVal_mul S D' hg0_ne hx0_ne];omega
 have hs0_ordE:S.ordVal E s0= -H' E:=by
  rw[ordVal_mul S E hg0_ne hx0_ne,hϖ_zpow,hx0_ordE,hH'E,add_zero]
 have hs0_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
   IsUnit (⟨s0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs0_mem⟩:P.1):=fun P hPE=>by
  obtain⟨hm,hlen⟩:=localInterLength_from_shifted_section E e he_len hg0_ne hnotE0
   (hx0_res.symm ▸ hf0_ne) ⟨P,hPE⟩ (localDivEq_ne_zero S P H') (fun D' hPD'=>ordVal_localDivEq S P H' D' hPD')
  rw[hx0_res,hf0_ord (e ⟨P,hPE⟩)] at hlen
  dsimp only[Δ0] at hlen
  rw[neg_add_cancel] at hlen
  have hlen0:LocalSurface2D7000.localInterLength P.1 ⟨s0/localDivEq S P H',hm⟩ (localEq S P E)=0:=by
   exact_mod_cast hlen
  have ha0:(⟨s0/localDivEq S P H',hm⟩:P.1)≠0:=fun h0=>
   div_ne_zero hs0_ne (localDivEq_ne_zero S P H') (congr_arg Subtype.val h0)
  have ha_ordE:S.ordVal E (s0/localDivEq S P H')=0:=by
   rw[ordVal_div S E hs0_ne (localDivEq_ne_zero S P H'),hs0_ordE,ordVal_localDivEq S P H' E hPE];omega
  exact isUnit_of_localInterLength_eq_zero S E hPE ha0 ha_ordE hlen0

 let H1:S.Div:=H'-Finsupp.single E 1
 have hH1_eq:H1=H_big+((k-1:ℕ):ℤ)•Finsupp.single E 1:=by
  dsimp only[H1,H']
  have h1:(k:ℤ)=((k-1:ℕ):ℤ)+1:=by omega
  rw[h1,add_smul,one_smul];abel
 let g1:K:=ϖ^(-((k-1:ℕ):ℤ))
 have hg1_ne:g1≠0:=zpow_ne_zero _ hϖ0
 have hnotE1:E∉(H1+S.principalDiv g1).support:=by
  rw[Finsupp.notMem_support_iff,Finsupp.add_apply,hH1_eq,Finsupp.add_apply,hHbigE0,zero_add,
   Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,S.principalDiv_apply hg1_ne,hϖ_zpow];omega
 let Δ1:=restrictDiv S E e (H1+S.principalDiv g1)
 have hdegΔ1:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ1=1:=by
  rw[deg_restrictDiv S E e hnotE1,map_add,LinearMap.add_apply,inter_principalDiv_left S g1,add_zero,hH1_eq,
   map_add,LinearMap.add_apply, ←hk_eq,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hE2]
  have:(k:ℤ)=((k-1:ℕ):ℤ)+1:=by omega
  omega
 have hsurj1:Function.Surjective (P2Coh.H0_map (cokerProj (incDivHom π H1 E))):=by
  rw[hH1_eq];exact hsurj_all (k-1) (by omega) (by omega)
 have hbuild_si:∀(Q:S.toProjModel.ClosedPt) (hQE:Q.onDiv E),
   ∃s:K,s≠0∧s∈divSpace S H1∧S.ordVal E s= -H' E+1 ∧
    (∀P:S.toProjModel.ClosedPt,(hPE:P.onDiv E) →
     ∃hmem:s/(localDivEq S P H'*(localEq S P E).1)∈P.1,
      (P≠Q→IsUnit (⟨s/(localDivEq S P H'*(localEq S P E).1),hmem⟩:P.1)) ∧
      (P=Q→ LocalSurface2D7000.localInterLength P.1
       ⟨s/(localDivEq S P H'*(localEq S P E).1),hmem⟩ (localEq S P E)=1)):=by
  intro Q hQE
  let vQ:=e ⟨Q,hQE⟩
  let ΔQ:=Δ1-Finsupp.single vQ 1
  have hdegQ:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) ΔQ=0:=by
   dsimp only[ΔQ]
   rw[CurveRR7000.Divisor.deg_sub,hdegΔ1,CurveRR7000.Divisor.deg_single,
    CurveRR7000.Place.deg_eq_one_of_isAlgClosed C _,Nat.cast_one,mul_one,sub_self]
  obtain⟨fQ,hfQ_ne,hfQ_ord⟩:=exists_exact_section_deg_zero hg0 ΔQ hdegQ
  have hfQ_in_Δ1:fQ.1∈CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) Δ1:=fun v=>by
   by_cases hf0':fQ.1=0
   · rw[hf0',map_zero];exact zero_le
   · rw[CurveRR7000.Place.val_le_exp_iff C _ v hf0',hfQ_ord v]
     dsimp only[ΔQ];rw[Finsupp.sub_apply]
     by_cases hv:v=vQ
     · rw[hv,Finsupp.single_eq_same];omega
     · rw[Finsupp.single_eq_of_ne hv,sub_zero]
  obtain⟨xQ,hxQE,hxQ_res⟩:=lift_rrSpace_to_divSpace_E π E hE_smooth e he_len H1 hsurj1 hg1_ne hnotE1 ⟨fQ.1,hfQ_in_Δ1⟩
  have hxQ_ne:xQ.1≠0:=fun h0=>hfQ_ne (by rw[←hxQ_res,show(⟨xQ.1,hxQE⟩:E.1)=0 from Subtype.ext h0,map_zero])
  have hxQ_ordE:S.ordVal E xQ.1=0:=by
   have hnn:=(ordVal_nonneg_iff S E hxQ_ne).mpr hxQE
   by_contra hne0
   have hpos:0<S.ordVal E xQ.1:=by omega
   exact hfQ_ne (hxQ_res.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hxQ_ne).mp hpos).2))
  let sQ:K:=g1*xQ.1
  have hsQ_ne:sQ≠0:=mul_ne_zero hg1_ne hxQ_ne
  have hsQ_mem:sQ∈divSpace S H1:=by
   right;intro D'
   have h1:=(mem_divSpace_iff.mp xQ.2).resolve_left hxQ_ne D'
   rw[Finsupp.add_apply,S.principalDiv_apply hg1_ne] at h1
   rw[ordVal_mul S D' hg1_ne hxQ_ne];omega
  have hsQ_ordE:S.ordVal E sQ= -H' E+1:=by
   rw[ordVal_mul S E hg1_ne hxQ_ne,hϖ_zpow,hxQ_ordE,hH'E];omega
  refine⟨sQ,hsQ_ne,hsQ_mem,hsQ_ordE,fun P hPE=> ?_⟩
  obtain⟨hm,hlen⟩:=localInterLength_from_shifted_section E e he_len hg1_ne hnotE1
   (hxQ_res.symm ▸ hfQ_ne) ⟨P,hPE⟩ (mul_ne_zero (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E))
   (fun D' hPD'=>by
    rw[ordVal_mul S D' (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E),
     ordVal_localDivEq S P H' D' hPD']
    dsimp only[H1];rw[Finsupp.sub_apply]
    by_cases hEq:D'=E
    · subst hEq;rw[ordVal_localEq_self S P D' hPE,Finsupp.single_eq_same];omega
    · rw[ordVal_localEq_ne S P hPD' (Ne.symm hEq),Finsupp.single_eq_of_ne hEq,sub_zero,add_zero])
  rw[hxQ_res,hfQ_ord (e ⟨P,hPE⟩)] at hlen
  refine⟨hm,fun hnePQ=> ?_,fun hEqPQ=> ?_⟩
  · have hv_ne:e ⟨P,hPE⟩≠vQ:=fun hEq=>hnePQ (congr_arg Subtype.val (e.injective hEq))
    dsimp only[ΔQ,Δ1] at hlen;rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hv_ne,sub_zero,neg_add_cancel] at hlen
    have hlen0:LocalSurface2D7000.localInterLength P.1 ⟨sQ/(localDivEq S P H'*(localEq S P E).1),hm⟩ (localEq S P E)=0:=by
     exact_mod_cast hlen
    have ha0:(⟨sQ/(localDivEq S P H'*(localEq S P E).1),hm⟩:P.1)≠0:=fun h0=>
     div_ne_zero hsQ_ne (mul_ne_zero (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E)) (congr_arg Subtype.val h0)
    have ha_ordE:S.ordVal E (sQ/(localDivEq S P H'*(localEq S P E).1))=0:=by
     rw[ordVal_div S E hsQ_ne (mul_ne_zero (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E)),
      ordVal_mul S E (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E),
      ordVal_localDivEq S P H' E hPE,ordVal_localEq_self S P E hPE,hsQ_ordE];omega
    exact isUnit_of_localInterLength_eq_zero S E hPE ha0 ha_ordE hlen0
  · subst hEqPQ
    dsimp only[ΔQ,Δ1,vQ] at hlen;rw[Finsupp.sub_apply,Finsupp.single_eq_same] at hlen
    have hlen1:(LocalSurface2D7000.localInterLength P.1 ⟨sQ/(localDivEq S P H'*(localEq S P E).1),hm⟩ (localEq S P E):ℤ)=1:=by
     linarith
    exact_mod_cast hlen1
 obtain⟨s1_0,hs1_0_ne,hs1_0_mem,hs1_0_ordE,hs1_0_E⟩:=hbuild_si P_u hPuE
 obtain⟨s2_0,hs2_0_ne,hs2_0_mem,hs2_0_ordE,hs2_0_E⟩:=hbuild_si P_v hPvE

 obtain⟨N1_raw,t1_raw,ht1_gen⟩:=hk₁ m₀ hm0_k1
 obtain⟨N2_raw,t2_raw,ht2_gen⟩:=hk₂ (m₀+1) hm0_k2
 have hD1_eq: -Finsupp.single E (1:ℤ)+(m₀:ℤ)•π.hyperplaneDiv 0 =
   (m₀:ℤ)•π.hyperplaneDiv 0-((1:ℕ):ℤ)•Finsupp.single E 1:=by
  simp[sub_eq_add_neg,add_comm]
 have hD2_eq: -(2:ℤ)•Finsupp.single E (1:ℤ)+((m₀+1:ℕ):ℤ)•π.hyperplaneDiv 0 =
   ((m₀+1:ℕ):ℤ)•π.hyperplaneDiv 0-((2:ℕ):ℤ)•Finsupp.single E 1:=by
  change -(2:ℤ)•Finsupp.single E 1+((m₀+1:ℕ):ℤ)•π.hyperplaneDiv 0 =
   ((m₀+1:ℕ):ℤ)•π.hyperplaneDiv 0-(2:ℤ)•Finsupp.single E 1
  abel
 let t1:Fin N1_raw→divSpace S ((m₀:ℤ)•π.hyperplaneDiv 0-((1:ℕ):ℤ)•Finsupp.single E 1):=
  fun j=>⟨(t1_raw j).1,hD1_eq ▸ (t1_raw j).2⟩
 let t2:Fin N2_raw→divSpace S (((m₀+1:ℕ):ℤ)•π.hyperplaneDiv 0-((2:ℕ):ℤ)•Finsupp.single E 1):=
  fun j=>⟨(t2_raw j).1,hD2_eq ▸ (t2_raw j).2⟩
 have ht1_bpf_ord:=global_gen_bpf_and_ord_off_E π E hBE m₀ 1 t1
  (fun a x hx=>ht1_gen a x (hD1_eq.symm ▸ hx))
 have ht2_bpf_ord:=global_gen_bpf_and_ord_off_E π E hBE (m₀+1) 2 t2
  (fun a x hx=>ht2_gen a x (hD2_eq.symm ▸ hx))

 have hH1_le_H':∀x∈divSpace S H1,x∈divSpace S H':=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(mem_divSpace_iff.mp hx).resolve_left hx0 D'
    dsimp only[H1] at h1
    by_cases hEq:D'=E
    · subst hEq;rw[Finsupp.sub_apply,Finsupp.single_eq_same] at h1;omega
    · rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hEq,sub_zero] at h1;exact h1
 obtain⟨δ1,hδ1_mem,hδ1_avoid⟩:=adjust_s1_avoid_Z0_final E H_big H' hH'_off (by rw[hH'E];exact_mod_cast hk_ge2)
  hHbigE0 s0 s1_0 hs0_ne hs0_ordE (hH1_le_H' s1_0 hs1_0_mem)
  (fun D' hD'E=>by
   obtain⟨j,hj0,hj_ord⟩:=ht2_bpf_ord.2 D' hD'E
   refine⟨(t2 j).1,(t2 j).2,hj0, ?_⟩
   simp only[hj_ord,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero]
   dsimp only[H_big,H₀];rw[Finsupp.smul_apply])
 obtain⟨hs1_memH1,hs1_ne,hs1_ordE,hs1_pres⟩:=add_divSpace_sub_twoE_preserves_E' S E H' hs1_0_ne hs1_0_mem hs1_0_ordE hδ1_mem
 let s1:K:=s1_0+δ1
 have hs1_mem:s1∈divSpace S H':=hH1_le_H' s1 hs1_memH1
 let Z0:Finset S.toProjModel.PrimeDiv:=(H'+S.principalDiv s0).support
 let Z1:Finset S.toProjModel.PrimeDiv:=(H'+S.principalDiv s1).support
 have hZ01_disj:∀D0∈Z0, ∀D1∈Z1,D0≠D1:=fun D0 hD0 D1 hD1 hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hD1
  rw[Finsupp.add_apply,S.principalDiv_apply hs1_ne,(hδ1_avoid D0 hD0).2] at hne;omega
 let F_01:Finset S.toProjModel.ClosedPt:=
  (Z0.biUnion fun D0=>Z1.biUnion fun D1=>
   if h:D0=D1 then ∅ else (finite_common_closedPt S h).toFinset).filter fun P=> ¬ P.onDiv E
 have hF01_off:∀P∈F_01, ¬ P.onDiv E:=fun _ hP=>(Finset.mem_filter.mp hP).2
 have hcommon_mem_F01:∀P:S.toProjModel.ClosedPt,
   ¬ IsUnit (⟨s0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs0_mem⟩:P.1) →
   ¬ IsUnit (⟨s1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs1_mem⟩:P.1) →
   P∈F_01:=fun P hnu0 hnu1=>by
  have hnotE:¬ P.onDiv E:=fun hPE=>hnu0 (hs0_E P hPE)
  have hex_div:∀(s:K) (hs0':s≠0) (hs_m:s∈divSpace S H'),
    ¬ IsUnit (⟨s/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs_m⟩:P.1) →
    ∃D∈(H'+S.principalDiv s).support,P.onDiv D:=fun s hs0' hs_m hnu=>by
   by_contra hall;push Not at hall
   have hord_eq:∀D:S.toProjModel.PrimeDiv,P.onDiv D→ S.ordVal D s=S.ordVal D (localDivEq S P H'):=fun D hPD=>by
    rw[ordVal_localDivEq S P H' D hPD]
    by_contra hne
    exact hall D (Finsupp.mem_support_iff.mpr (by rw[Finsupp.add_apply,S.principalDiv_apply hs0'];omega)) hPD
   obtain⟨_,hu⟩:=div_unit_closedPt_of_ordVal_eq S P hs0' (localDivEq_ne_zero S P H') hord_eq
   exact hnu hu
  obtain⟨D0,hD0,hPD0⟩:=hex_div s0 hs0_ne hs0_mem hnu0
  obtain⟨D1,hD1,hPD1⟩:=hex_div s1 hs1_ne hs1_mem hnu1
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨D0,hD0,Finset.mem_biUnion.mpr ⟨D1,hD1, ?_⟩⟩,hnotE⟩
  rw[dite_eq_right (hZ01_disj D0 hD0 D1 hD1)]
  exact(finite_common_closedPt S (hZ01_disj D0 hD0 D1 hD1)).mem_toFinset.mpr ⟨hPD0,hPD1⟩
 obtain⟨δ2,hδ2_mem,hs2_mem,hδ2_avoid⟩:=adjust_s2_avoid_finset E H_big H' hH'_off (by rw[hH'E];exact_mod_cast hk_ge2)
  hHbigE0 F_01 hF01_off s2_0 (hH1_le_H' s2_0 hs2_0_mem)
  (fun P hnotE=>by
   obtain⟨j,_,hju⟩:=ht2_bpf_ord.1 P hnotE
   exact⟨(t2 j).1,(t2 j).2,hju⟩)
 obtain⟨_,hs2_ne,hs2_ordE,hs2_pres⟩:=add_divSpace_sub_twoE_preserves_E' S E H' hs2_0_ne hs2_0_mem hs2_0_ordE hδ2_mem
 let s2:K:=s2_0+δ2
 have hs1_mem_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
   s1/(localDivEq S P H'*(localEq S P E).1)∈P.1:=fun P hPE=>(hs1_pres P hPE (hs1_0_E P hPE).1).1
 have hs2_mem_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
   s2/(localDivEq S P H'*(localEq S P E).1)∈P.1:=fun P hPE=>(hs2_pres P hPE (hs2_0_E P hPE).1).1
 exact⟨⟨π,hBE,hH0E0,hH0H0_pos,m₀,k,hk_ge2,H',hH'E,hH'_off,P_u,P_v,hPuE,hPvE,hPuv,
  s0,s1,s2,hs0_ne,hs1_ne,hs2_ne,hs0_mem,hs1_mem,hs2_mem,hs0_ordE,hs1_ordE,hs2_ordE,
  hs0_E,hs1_mem_E,hs2_mem_E,
  fun P hPE hne=>(hs1_pres P hPE (hs1_0_E P hPE).1).2.1 ((hs1_0_E P hPE).2.1 hne),
  (hs1_pres P_u hPuE (hs1_0_E P_u hPuE).1).2.2.trans ((hs1_0_E P_u hPuE).2.2 rfl),
  (hs2_pres P_v hPvE (hs2_0_E P_v hPvE).1).2.2.trans ((hs2_0_E P_v hPvE).2.2 rfl),
  (hs2_pres P_u hPuE (hs2_0_E P_u hPuE).1).2.1 ((hs2_0_E P_u hPuE).2.1 hPuv),
  fun P=>by
   by_cases h0:IsUnit (⟨s0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs0_mem⟩:P.1)
   · exact Or.inl h0
   · by_cases h1:IsUnit (⟨s1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' hs1_mem⟩:P.1)
     · exact Or.inr (Or.inl h1)
     · exact Or.inr (Or.inr (hδ2_avoid P (hcommon_mem_F01 P h0 h1))),
  N1_raw,t1,ht1_bpf_ord.1,ht1_bpf_ord.2⟩⟩
theorem exists_contractionModel
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K]
  (S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  (hE_smooth:IsSmoothCurve S E)
  (hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (hg0:CurveRR7000.genus C (IsLocalRing.ResidueField E.1)=0):
  Nonempty (ContractionModel S E):=by
 obtain⟨cs⟩:=build_contraction_sections S E hE_smooth hE2 hg0
 let π:=cs.π
 let H₀:=π.hyperplaneDiv 0
 let H':=cs.H'

 let nzFin:Finset (Fin cs.N1):=Finset.univ.filter fun j=>(cs.t1 j).1≠0
 have hnz_nonempty:nzFin.Nonempty:=by
  have hH0_nonempty:H₀.support.Nonempty:=by
   by_contra hempty;rw[Finset.not_nonempty_iff_eq_empty] at hempty
   have h0:H₀=0:=Finsupp.support_eq_empty.mp hempty
   have hpos:=cs.hH0H0_pos
   change 0< inter S H₀ H₀ at hpos
   rw[h0,map_zero] at hpos;exact lt_irrefl 0 hpos
  obtain⟨D₀,hD₀⟩:=hH0_nonempty
  have hD₀_neE:D₀≠E:=fun hEq=>(Finsupp.mem_support_iff.mp hD₀) (hEq ▸ cs.hH0E0)
  obtain⟨j,hj0,_⟩:=cs.ht1_ord D₀ hD₀_neE
  exact⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj0⟩⟩
 let nzList:List (Fin cs.N1):=nzFin.toList
 let N_nz:ℕ:=nzList.length
 have hN_pos:0<N_nz:=by
  dsimp only[N_nz,nzList];rw[Finset.length_toList];exact hnz_nonempty.card_pos
 let tIdx:Fin N_nz→Fin cs.N1:=fun j=>nzList.get j
 have htIdx_ne0:∀j:Fin N_nz,(cs.t1 (tIdx j)).1≠0:=fun j=>
  (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem nzList j))).2
 have htIdx_surj:∀j0:Fin cs.N1,(cs.t1 j0).1≠0→ ∃j:Fin N_nz,tIdx j=j0:=fun j0 hj0=>by
  have hmem:j0∈nzList:=Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j0,hj0⟩)
  obtain⟨j,rfl⟩:=List.mem_iff_get.mp hmem
  exact⟨j,rfl⟩
 let numC:ℕ:=2+(S.numCoords+1)*N_nz
 let idxProd:Fin (S.numCoords+1)→Fin N_nz→Fin (numC+1):=fun i j=>
  ⟨3+i.1*N_nz+j.1,by
   dsimp only[numC]
   have hi:=i.2;have hj:=j.2
   have h1:(i.1+1)*N_nz≤(S.numCoords+1)*N_nz:=Nat.mul_le_mul_right N_nz hi
   nlinarith⟩
 have h1_val:(1:Fin (numC+1)).1=1:=Nat.mod_eq_of_lt (by dsimp only[numC];omega)
 have h2_val:(2:Fin (numC+1)).1=2:=Nat.mod_eq_of_lt (by dsimp only[numC];omega)
 let coords':Fin (numC+1)→K:=fun α=>
  if h0:α.1=0 then cs.s0
  else if h1:α.1=1 then cs.s1
  else if h2:α.1=2 then cs.s2
  else
   have hq:(α.1-3)/N_nz<S.numCoords+1:=by
    refine Nat.div_lt_of_lt_mul ?_
    have hα:α.1<2+N_nz*(S.numCoords+1)+1:=by
     have:=α.2;dsimp only[numC] at this;nlinarith
    omega
   have hr:(α.1-3)%N_nz<N_nz:=Nat.mod_lt _ hN_pos
   (S.coords ⟨(α.1-3)/N_nz,hq⟩/π.y 0)*(cs.t1 (tIdx ⟨(α.1-3)%N_nz,hr⟩)).1
 have hcoords'_0:coords' 0=cs.s0:=rfl
 have hcoords'_1:coords' 1=cs.s1:=by
  dsimp only[coords']
  rw[dite_eq_right (by rw[h1_val];omega),dite_eq_left h1_val]
 have hcoords'_2:coords' 2=cs.s2:=by
  dsimp only[coords']
  rw[dite_eq_right (by rw[h2_val];omega),dite_eq_right (by rw[h2_val];omega),dite_eq_left h2_val]
 have hcoords'_prod:∀(i:Fin (S.numCoords+1)) (j:Fin N_nz),
   coords' (idxProd i j)=(S.coords i/π.y 0)*(cs.t1 (tIdx j)).1:=fun i j=>by
  dsimp only[coords',idxProd]
  have hge3:3+i.1*N_nz+j.1≠0∧3+i.1*N_nz+j.1≠1∧3+i.1*N_nz+j.1≠2:=by omega
  rw[dite_eq_right hge3.1,dite_eq_right hge3.2.1,dite_eq_right hge3.2.2]
  have hsub:3+i.1*N_nz+j.1-3=j.1+N_nz*i.1:=by ring_nf;omega
  have hdiv:(3+i.1*N_nz+j.1-3)/N_nz=i.1:=by
   rw[hsub,Nat.add_mul_div_left _ _ hN_pos,Nat.div_eq_of_lt j.2,zero_add]
  have hmod:(3+i.1*N_nz+j.1-3)%N_nz=j.1:=by
   rw[hsub,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.2]
  congr 2<;>[exact congr_arg (fun a=>S.coords a) (Fin.ext hdiv);exact congr_arg (fun a=>cs.t1 (tIdx a)) (Fin.ext hmod)]
 have hcoords'_ne0:∀α:Fin (numC+1),coords' α≠0:=fun α=>by
  dsimp only[coords']
  split_ifs with h0 h1 h2
  · exact cs.hs0_ne
  · exact cs.hs1_ne
  · exact cs.hs2_ne
  · exact mul_ne_zero (div_ne_zero (S.coords_ne_zero _) (π.y_ne0 0)) (htIdx_ne0 _)
 have hfrac0:IsFractionRing (Algebra.adjoin C (Set.range fun α:Fin (numC+1)=>coords' α/coords' 0)) K:=by
  let A':=Algebra.adjoin C (Set.range fun α:Fin (numC+1)=>coords' α/coords' 0)
  have hA0_in:∀x∈S.affineChart 0, ∃(a s:A'),s≠0∧x*s.1=a.1:=fun x hx=>by
   refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
   · rintro _ ⟨i,rfl⟩
     let j0:Fin N_nz:=⟨0,hN_pos⟩
     refine⟨⟨coords' (idxProd i j0)/coords' 0,Algebra.subset_adjoin ⟨idxProd i j0,rfl⟩⟩,
      ⟨coords' (idxProd 0 j0)/coords' 0,Algebra.subset_adjoin ⟨idxProd 0 j0,rfl⟩⟩,
      fun h0=>div_ne_zero (hcoords'_ne0 _) (hcoords'_ne0 _) (congr_arg Subtype.val h0), ?_⟩
     change (S.coords i/S.coords 0)*(coords' (idxProd 0 j0)/coords' 0)=coords' (idxProd i j0)/coords' 0
     rw[hcoords'_prod i j0,hcoords'_prod 0 j0]
     field_simp [S.coords_ne_zero 0,π.y_ne0 0,cs.hs0_ne]
   · intro c;exact⟨algebraMap C A' c,1,one_ne_zero,by simp⟩
   · rintro x y _ _ ⟨ax,sx,hsx,hxeq⟩ ⟨ay,sy,hsy,hyeq⟩
     refine⟨ax*sy+ay*sx,sx*sy,mul_ne_zero hsx hsy, ?_⟩
     change (x+y)*(sx.1*sy.1)=ax.1*sy.1+ay.1*sx.1
     calc (x+y)*(sx.1*sy.1)=(x*sx.1)*sy.1+(y*sy.1)*sx.1:=by ring
      _=ax.1*sy.1+ay.1*sx.1:=by rw[hxeq,hyeq]
   · rintro x y _ _ ⟨ax,sx,hsx,hxeq⟩ ⟨ay,sy,hsy,hyeq⟩
     refine⟨ax*ay,sx*sy,mul_ne_zero hsx hsy, ?_⟩
     change (x*y)*(sx.1*sy.1)=ax.1*ay.1
     calc (x*y)*(sx.1*sy.1)=(x*sx.1)*(y*sy.1):=by ring
      _=ax.1*ay.1:=by rw[hxeq,hyeq]
  refine⟨⟨fun s=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),fun z=> ?_,fun h=>⟨1,by simp[Subtype.ext h]⟩⟩⟩
  have:IsFractionRing (S.affineChart 0) K:=S.isFractionRing_zero
  obtain⟨⟨x,y⟩,hxy⟩:=IsLocalization.surj (nonZeroDivisors (S.affineChart 0)) z
  obtain⟨ax,sx,hsx,hxeq⟩:=hA0_in x.1 x.2
  obtain⟨ay,sy,hsy,hyeq⟩:=hA0_in y.1.1 y.1.2
  have hay0:ay≠0:=fun h0=>by
   have h1:y.1.1*sy.1=0:=hyeq.trans (congr_arg Subtype.val h0)
   have hy0:y.1.1≠0:=fun h=>nonZeroDivisors.ne_zero y.2 (Subtype.ext h)
   have hsy0:sy.1≠0:=fun h=>hsy (Subtype.ext h)
   exact mul_ne_zero hy0 hsy0 h1
  refine⟨(ax*sy,⟨sx*ay,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hsx hay0)⟩), ?_⟩
  change z*(sx.1*ay.1)=ax.1*sy.1
  have hxy':z*y.1.1=x.1:=hxy
  have hsy0:sy.1≠0:=fun h=>hsy (Subtype.ext h)
  apply mul_right_cancel₀ hsy0
  calc z*(sx.1*ay.1)*sy.1=z*(y.1.1*sy.1)*sx.1*sy.1:=by rw[hyeq];ring
   _=(z*y.1.1)*sx.1*sy.1*sy.1:=by ring
   _=x.1*sx.1*sy.1*sy.1:=by rw[hxy']
   _=ax.1*sy.1*sy.1:=by rw[hxeq]
 let S':ProjModel C K:=⟨numC,coords',hcoords'_ne0,hfrac0⟩
 have hprod_ordE:∀(i:Fin (S.numCoords+1)) (j:Fin N_nz),
   1≤S.ordVal E (coords' (idxProd i j)):=fun i j=>by
  rw[hcoords'_prod i j,ordVal_mul S E (div_ne_zero (S.coords_ne_zero i) (π.y_ne0 0)) (htIdx_ne0 j)]
  have h1:=(mem_divSpace_iff.mp (coords_div_y0_mem_divSpace π i)).resolve_left
   (div_ne_zero (S.coords_ne_zero i) (π.y_ne0 0)) E
  rw[cs.hH0E0,neg_zero] at h1
  have h2:=(mem_divSpace_iff.mp (cs.t1 (tIdx j)).2).resolve_left (htIdx_ne0 j) E
  rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,cs.hH0E0,smul_zero,
   Finsupp.single_eq_same,smul_eq_mul,mul_one] at h2
  omega
 have hprod_memH':∀(i:Fin (S.numCoords+1)) (j:Fin N_nz),coords' (idxProd i j)∈divSpace S H':=fun i j=>by
  right;intro D'
  rw[hcoords'_prod i j,ordVal_mul S D' (div_ne_zero (S.coords_ne_zero i) (π.y_ne0 0)) (htIdx_ne0 j)]
  have h1:=(mem_divSpace_iff.mp (coords_div_y0_mem_divSpace π i)).resolve_left
   (div_ne_zero (S.coords_ne_zero i) (π.y_ne0 0)) D'
  have h2:=(mem_divSpace_iff.mp (cs.t1 (tIdx j)).2).resolve_left (htIdx_ne0 j) D'
  by_cases hEq:D'=E
  · subst hEq
    rw[cs.hH0E0,neg_zero] at h1
    rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,cs.hH0E0,smul_zero,
     Finsupp.single_eq_same,smul_eq_mul,mul_one] at h2
    rw[cs.hH'E];omega
  · rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,
     smul_zero,sub_zero,smul_eq_mul] at h2
    rw[cs.hH'_off D' hEq,Finsupp.smul_apply,smul_eq_mul];push_cast;linarith
 have hcoords'_memH':∀α:Fin (S'.numCoords+1),S'.coords α∈divSpace S H':=fun α=>by
  by_cases h0:α.1=0
  · rw[show α=0 from Fin.ext h0];exact cs.hs0_mem
  · by_cases h1:α.1=1
    · rw[show α=1 from Fin.ext (h1.trans h1_val.symm)];change coords' 1∈_;rw[hcoords'_1];exact cs.hs1_mem
    · by_cases h2:α.1=2
      · rw[show α=2 from Fin.ext (h2.trans h2_val.symm)];change coords' 2∈_;rw[hcoords'_2];exact cs.hs2_mem
      · let q:Fin (S.numCoords+1):=⟨(α.1-3)/N_nz,Nat.div_lt_of_lt_mul (by
         have hα:α.1<2+N_nz*(S.numCoords+1)+1:=by
          have:=α.2;dsimp only[S',numC] at this;nlinarith
         omega)⟩
        let r:Fin N_nz:=⟨(α.1-3)%N_nz,Nat.mod_lt _ hN_pos⟩
        have hα:α=idxProd q r:=Fin.ext (by
         dsimp only[idxProd,q,r]
         have:=Nat.div_add_mod (α.1-3) N_nz
         rw[mul_comm] at this;omega)
        rw[hα];exact hprod_memH' q r
 let prodIdx:Finset (Fin (S'.numCoords+1)):=
  Finset.univ.biUnion fun i:Fin (S.numCoords+1)=>Finset.univ.image fun j:Fin N_nz=>idxProd i j
 have hprod_ne0:∀α∈prodIdx,α≠0:=fun α hα=>by
  obtain⟨i,_,hα'⟩:=Finset.mem_biUnion.mp hα
  obtain⟨j,_,rfl⟩:=Finset.mem_image.mp hα'
  intro h0
  have h0v:(idxProd i j).1=(0:Fin (S'.numCoords+1)).1:=congr_arg Fin.val h0
  change 3+i.1*N_nz+j.1=0 at h0v;omega
 have hprod_chart:∀α∈prodIdx, ∃r:Fin (S.numCoords+1),S.affineChart r≤S'.affineChart α:=fun α hα=>by
  obtain⟨r,_,hα'⟩:=Finset.mem_biUnion.mp hα
  obtain⟨j,_,rfl⟩:=Finset.mem_image.mp hα'
  refine⟨r,Algebra.adjoin_le ?_⟩
  rintro _ ⟨i,rfl⟩
  change S.coords i/S.coords r∈S'.affineChart (idxProd r j)
  have heq:S.coords i/S.coords r=S'.coords (idxProd i j)/S'.coords (idxProd r j):=by
   change _=coords' (idxProd i j)/coords' (idxProd r j)
   rw[hcoords'_prod i j,hcoords'_prod r j]
   field_simp [S.coords_ne_zero r,π.y_ne0 0,htIdx_ne0 j]
  rw[heq];exact S'.ratio_mem_affineChart (idxProd i j) (idxProd r j)
 have hprod_pt:∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E →
   ∃α∈prodIdx,IsUnit (⟨S'.coords α/localDivEq S P H',
    div_localDivEq_mem_of_mem_divSpace S P H' (hcoords'_memH' α)⟩:P.1):=fun P hnotE=>by
  obtain⟨r,m,hm,hP_O⟩:=P.2
  have hArP:S.affineChart r≤P.1:=hP_O.symm ▸ le_locSubalgebra (S.affineChart r) m
  obtain⟨j0,hj0_ne,hj0_u⟩:=cs.ht1_bpf P hnotE
  obtain⟨j,rfl⟩:=htIdx_surj j0 hj0_ne
  refine⟨idxProd r j,Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ r,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩, ?_⟩
  obtain⟨hu1_m,hu1⟩:=div_unit_closedPt_of_ordVal_eq S P (div_ne_zero (S.coords_ne_zero r) (π.y_ne0 0))
   (localDivEq_ne_zero S P H₀) fun D' hPD'=>by
    rw[ordVal_localDivEq S P H₀ D' hPD',coords_div_y0_ordVal_eq_neg_H0 π r D' (le_trans hArP hPD')]
  obtain⟨hfac_m,hfac_u⟩:=div_unit_closedPt_of_ordVal_eq S P
   (mul_ne_zero (localDivEq_ne_zero S P H₀) (localDivEq_ne_zero S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1)))
   (localDivEq_ne_zero S P H') fun D' hPD'=>by
    have hD'E:D'≠E:=fun hEq=>hnotE (hEq ▸ hPD')
    rw[ordVal_mul S D' (localDivEq_ne_zero S P H₀) (localDivEq_ne_zero S P _),
     ordVal_localDivEq S P H₀ D' hPD',ordVal_localDivEq S P _ D' hPD',ordVal_localDivEq S P H' D' hPD']
    simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,
     H',cs.hH'_off D' hD'E,smul_eq_mul,mul_zero,sub_zero]
    change -(cs.π.hyperplaneDiv 0 D') + -((cs.m₀:ℤ)*cs.π.hyperplaneDiv 0 D') =
     -(((cs.m₀+1:ℕ):ℤ)*cs.π.hyperplaneDiv 0 D')
    push_cast;ring
  have heq:(⟨S'.coords (idxProd r j)/localDivEq S P H',
     div_localDivEq_mem_of_mem_divSpace S P H' (hcoords'_memH' (idxProd r j))⟩:P.1) =
    ⟨(S.coords r/π.y 0)/localDivEq S P H₀,hu1_m⟩ *
    ⟨(cs.t1 (tIdx j)).1/localDivEq S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1),
     div_localDivEq_mem_of_mem_divSpace S P _ (cs.t1 (tIdx j)).2⟩ *
    ⟨(localDivEq S P H₀*localDivEq S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1))/localDivEq S P H',hfac_m⟩:=by
   apply Subtype.ext
   change coords' (idxProd r j)/localDivEq S P H' =
    ((S.coords r/π.y 0)/localDivEq S P H₀) *
    ((cs.t1 (tIdx j)).1/localDivEq S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1)) *
    ((localDivEq S P H₀*localDivEq S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1))/localDivEq S P H')
   rw[hcoords'_prod r j]
   field_simp [localDivEq_ne_zero S P H₀,
    localDivEq_ne_zero S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1),
    localDivEq_ne_zero S P H']
   rw[mul_div_mul_right _ _ (localDivEq_ne_zero S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1))]
  rw[heq];exact(hu1.mul hj0_u).mul hfac_u
 have hprod_div:∀D':S.toProjModel.PrimeDiv,D'≠E →
   ∃α∈prodIdx,S'.affineChart α≤D'.1:=fun D' hD'E=>by
  obtain⟨r,p,hp,_,_,hD_O⟩:=D'.2
  have hArD:S.affineChart r≤D'.1:=hD_O.symm ▸ le_locSubalgebra (S.affineChart r) p
  obtain⟨j0,hj0_ne,hj0_ord⟩:=cs.ht1_ord D' hD'E
  obtain⟨j,rfl⟩:=htIdx_surj j0 hj0_ne
  refine⟨idxProd r j,Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ r,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩, ?_⟩
  refine Algebra.adjoin_le ?_
  rintro _ ⟨γ,rfl⟩
  refine(ordVal_nonneg_iff S D' (div_ne_zero (S'.coords_ne_zero γ) (S'.coords_ne_zero (idxProd r j)))).mp ?_
  rw[ordVal_div S D' (S'.coords_ne_zero γ) (S'.coords_ne_zero (idxProd r j))]
  have hγ:=(mem_divSpace_iff.mp (hcoords'_memH' γ)).resolve_left (S'.coords_ne_zero γ) D'
  have hden:S.ordVal D' (S'.coords (idxProd r j))= -H' D':=by
   change S.ordVal D' (coords' (idxProd r j))= -H' D'
   rw[hcoords'_prod r j,ordVal_mul S D' (div_ne_zero (S.coords_ne_zero r) (π.y_ne0 0)) (htIdx_ne0 j),
    coords_div_y0_ordVal_eq_neg_H0 π r D' hArD,hj0_ord]
   simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,
    H',cs.hH'_off D' hD'E,smul_eq_mul,mul_zero,sub_zero]
   change -(cs.π.hyperplaneDiv 0 D') + -((cs.m₀:ℤ)*cs.π.hyperplaneDiv 0 D') =
    -(((cs.m₀+1:ℕ):ℤ)*cs.π.hyperplaneDiv 0 D')
   push_cast;ring
  omega
 let data:ContractedPtData S E S' H':=
  { hE_smooth:=hE_smooth
    hnum:=by dsimp only[S',numC];omega
    hcoords_mem:=hcoords'_memH'
    h0_ordE:=cs.hs0_ordE
    h1_ordE:=by change S.ordVal E (coords' 1)=_;rw[hcoords'_1];exact cs.hs1_ordE
    h2_ordE:=by change S.ordVal E (coords' 2)=_;rw[hcoords'_2];exact cs.hs2_ordE
    h_i_ordE:=fun α hα0=>by
     by_cases h1:α.1=1
     · rw[show α=1 from Fin.ext (h1.trans h1_val.symm)];change -H' E+1≤S.ordVal E (coords' 1)
       rw[hcoords'_1,cs.hs1_ordE]
     · by_cases h2:α.1=2
       · rw[show α=2 from Fin.ext (h2.trans h2_val.symm)];change -H' E+1≤S.ordVal E (coords' 2)
         rw[hcoords'_2,cs.hs2_ordE]
       · have hα_ne0:α.1≠0:=fun h0=>hα0 (Fin.ext h0)
         let q:Fin (S.numCoords+1):=⟨(α.1-3)/N_nz,Nat.div_lt_of_lt_mul (by
          have hα:α.1<2+N_nz*(S.numCoords+1)+1:=by
           have:=α.2;dsimp only[S',numC] at this;nlinarith
          omega)⟩
         let r:Fin N_nz:=⟨(α.1-3)%N_nz,Nat.mod_lt _ hN_pos⟩
         have hα:α=idxProd q r:=Fin.ext (by
          dsimp only[idxProd,q,r]
          have:=Nat.div_add_mod (α.1-3) N_nz
          rw[mul_comm] at this;omega)
         rw[hα]
         change -H' E+1≤S.ordVal E (coords' (idxProd q r))
         have h1':=hprod_ordE q r
         have hk2:=cs.hk_ge2
         change -(cs.H' E)+1≤_;rw[cs.hH'E];omega
    h_no_common:=fun P=>by
     have h:=cs.h_no_common P
     change IsUnit (⟨coords' 0/localDivEq S P H',_⟩:P.1) ∨
      IsUnit (⟨coords' 1/localDivEq S P H',_⟩:P.1) ∨
      IsUnit (⟨coords' 2/localDivEq S P H',_⟩:P.1)
     simp only[hcoords'_0,hcoords'_1,hcoords'_2]
     exact h
    h_s0_E:=cs.hs0_E
    P_u:=cs.P_u
    P_v:=cs.P_v
    hPuE:=cs.hPuE
    hPvE:=cs.hPvE
    hPuv:=cs.hPuv
    h_s1_mem:=fun P hPE=>by change coords' 1/_∈P.1;rw[hcoords'_1];exact cs.hs1_mem_E P hPE
    h_s2_mem:=fun P hPE=>by change coords' 2/_∈P.1;rw[hcoords'_2];exact cs.hs2_mem_E P hPE
    h_s1_E:=fun P hPE hne=>by
     convert cs.hs1_E P hPE hne using 2
     change coords' 1/_=_;rw[hcoords'_1]
    h_s1_Pu:=by
     convert cs.hs1_Pu using 2
     apply Subtype.ext;change coords' 1/_=_;rw[hcoords'_1]
    h_s2_Pv:=by
     convert cs.hs2_Pv using 2
     apply Subtype.ext;change coords' 2/_=_;rw[hcoords'_2]
    h_s2_Pu:=by
     convert cs.hs2_Pu using 2
     change coords' 2/_=_;rw[hcoords'_2]
    h_bpf_off_E:=fun P hnotE=>by
     obtain⟨α,hα,hu⟩:=hprod_pt P hnotE
     exact⟨α,hprod_ne0 α hα,hu⟩ }
 exact⟨⟨H',S',data,prodIdx,hprod_ne0,hprod_chart,hprod_pt,hprod_div⟩⟩
end ContractionSystem
section GlobalContraction
private lemma ratio_mem_maximalIdeal_on_E{S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E){Q:S.toProjModel.ClosedPt}(hQE:Q.onDiv E)
  {α:Fin (cm.S'.numCoords+1)}(hα:α≠0):
  ∃hmem:cm.S'.coords α/cm.S'.coords 0∈Q.1,
   (⟨cm.S'.coords α/cm.S'.coords 0,hmem⟩:Q.1)∈maximalIdeal Q.1:=by
 have h0u:=cm.data.h_s0_E Q hQE
 obtain⟨u0,hu0⟩:=h0u
 have hs00:cm.S'.coords 0/localDivEq S Q cm.H'≠0:=
  div_ne_zero (cm.S'.coords_ne_zero 0) (localDivEq_ne_zero S Q cm.H')
 have hu0_inv:(u0⁻¹:Q.1ˣ).1.1=(cm.S'.coords 0/localDivEq S Q cm.H')⁻¹:=
  unit_inv_val_eq _ hu0 hs00
 have hα_memQ:cm.S'.coords α/localDivEq S Q cm.H'∈Q.1:=
  div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem α)
 have hα_ordE:0<S.ordVal E (cm.S'.coords α/localDivEq S Q cm.H'):=by
  rw[ordVal_div S E (cm.S'.coords_ne_zero α) (localDivEq_ne_zero S Q cm.H'),
   ordVal_localDivEq S Q cm.H' E hQE]
  have:=cm.data.h_i_ordE α hα;omega
 have hα_mQ:(⟨cm.S'.coords α/localDivEq S Q cm.H',hα_memQ⟩:Q.1)∈maximalIdeal Q.1:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  have hpos:=(dvrOrd_pos_iff E.1 (div_ne_zero (cm.S'.coords_ne_zero α) (localDivEq_ne_zero S Q cm.H'))).mp hα_ordE
  exact(IsLocalRing.mem_maximalIdeal _).mp hpos.2 (hu.map (Subalgebra.inclusion hQE).toRingHom)
 have heq:cm.S'.coords α/cm.S'.coords 0 =
   (cm.S'.coords α/localDivEq S Q cm.H')*(u0⁻¹:Q.1ˣ).1.1:=by
  rw[hu0_inv];field_simp [localDivEq_ne_zero S Q cm.H',cm.S'.coords_ne_zero 0]
 have hmem:cm.S'.coords α/cm.S'.coords 0∈Q.1:=heq ▸ Q.1.mul_mem hα_memQ (u0⁻¹:Q.1ˣ).1.2
 refine⟨hmem, ?_⟩
 have hprod:(⟨cm.S'.coords α/cm.S'.coords 0,hmem⟩:Q.1) =
   ⟨cm.S'.coords α/localDivEq S Q cm.H',hα_memQ⟩*(u0⁻¹:Q.1ˣ).1:=Subtype.ext heq
 rw[hprod];exact(maximalIdeal Q.1).mul_mem_right _ hα_mQ
private lemma prodIdx_span_eq_top{S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E){α:Fin (cm.S'.numCoords+1)}(hα0:α≠0):
  Ideal.span ((fun β:Fin (cm.S'.numCoords+1)=>
   (⟨cm.S'.coords β/cm.S'.coords α,cm.S'.ratio_mem_affineChart β α⟩:cm.S'.affineChart α)) ''
    (cm.prodIdx:Set (Fin (cm.S'.numCoords+1))))= ⊤ := by
 by_contra hne_top
 obtain⟨m,hm_max,hle_m⟩:=Ideal.exists_le_maximal _ hne_top
 let P':cm.S'.ClosedPt:=⟨locSubalgebra (cm.S'.affineChart α) m,α,m,hm_max,rfl⟩
 have:IsLocalRing P'.1:=ProjModel.ClosedPt.instIsLocalRing P'
 have hAα_le_P':cm.S'.affineChart α≤P'.1:=le_locSubalgebra (cm.S'.affineChart α) m

 obtain⟨V,hV_le,hV_loc⟩:=IsLocalRing.exists_factor_valuationRing (Subalgebra.val P'.1).toRingHom
 have hP'_le_V:∀x∈P'.1,x∈V:=fun x hx=>hV_le ⟨x,hx⟩
 have hC_V:∀c:C,algebraMap C K c∈V:=fun c=>hP'_le_V _ (P'.1.algebraMap_mem c)

 have hV_ne_top:V≠ ⊤ := by
  intro htop
  have hm_ne_bot:m≠ ⊥ := by
   intro hbot
   have hK_eq_C:∀z:K,z∈Set.range (algebraMap C K):=fun z=>by
    have:IsFractionRing (cm.S'.affineChart α) K:=cm.S'.affineChart_isFractionRing α
    have:Algebra.FiniteType C (cm.S'.affineChart α):=cm.S'.affineChart_finiteType α
    have hbij:=residueField_bijective_of_isAlgClosed (C:=C) (A:=cm.S'.affineChart α) m
    have hfield:IsField (cm.S'.affineChart α):=by
     let:Field (cm.S'.affineChart α ⧸ m):=Ideal.Quotient.field m
     have:(cm.S'.affineChart α ⧸ m) ≃+* cm.S'.affineChart α:=
      (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot _)
     exact this.symm.toMulEquiv.isField (Field.toIsField (cm.S'.affineChart α ⧸ m))
    have hsurj:Function.Surjective (algebraMap C (cm.S'.affineChart α)):=fun a=>by
     obtain⟨c,hc⟩:=hbij.2 (Ideal.Quotient.mk m a)
     refine⟨c, ?_⟩
     have hsub:algebraMap C (cm.S'.affineChart α) c-a∈m:=Ideal.Quotient.eq.mp hc
     rw[hbot,Ideal.mem_bot,sub_eq_zero] at hsub;exact hsub
    obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors (cm.S'.affineChart α)) z
    obtain⟨ca,rfl⟩:=hsurj a
    obtain⟨cs,hcs⟩:=hsurj s.1
    have hcs0:cs≠0:=fun h0=>nonZeroDivisors.ne_zero s.2 (by rw[←hcs,h0,map_zero])
    refine⟨ca/cs, ?_⟩
    have hcsK:algebraMap C K cs≠0:=(map_ne_zero_iff _ (algebraMap C K).injective).mpr hcs0
    apply mul_right_cancel₀ hcsK
    rw[map_div₀,div_mul_cancel₀ _ hcsK]
    change algebraMap C K ca=z*algebraMap C K cs
    have hzs':z*(s.1:K)=algebraMap C K ca:=hzs
    rw[←hzs', ←hcs];rfl

   obtain⟨ϖ,hϖ0,hϖ1⟩:=SurfaceInter7000.exists_ordVal_eq_one S E
   obtain⟨c,hc⟩:=hK_eq_C ϖ
   have hc0:c≠0:=fun h0=>hϖ0 (by rw[←hc,h0,map_zero])
   have hord0:S.ordVal E ϖ=0:=by
    rw[←hc]
    exact(dvrOrd_eq_zero_iff_unit E.1 (hc ▸ hϖ0)).mpr ⟨E.1.algebraMap_mem c,
     (isUnit_iff_ne_zero.mpr hc0).map (algebraMap C E.1)⟩
   omega
  obtain⟨x,hxm,hx0⟩:∃x∈m,x≠0:=by
   by_contra h;push Not at h
   exact hm_ne_bot (eq_bot_iff.mpr fun z hz=>Ideal.mem_bot.mpr (h z hz))
  have hx_mP':(⟨x.1,le_locSubalgebra _ m x.2⟩:P'.1)∈maximalIdeal P'.1:=
   (IsLocalRing.mem_maximalIdeal _).mpr ((mem_prime_iff_not_isUnit_locSubalgebra _ m x).mp hxm)
  have hx_inv_V:x.1⁻¹∈V:=htop ▸ ValuationSubring.mem_top _
  have hx_uV:IsUnit (⟨x.1,hV_le ⟨x.1,le_locSubalgebra _ m x.2⟩⟩:V):=
   isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹,hx_inv_V⟩,Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hx0))⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp hx_mP' (hV_loc.map_nonunit _ hx_uV)

 obtain⟨j,q,hq_prime,hdomV,hq_ne_bot_fn,_⟩:=
  S.toProjModel.exists_unique_center_of_valuationSubring V hC_V
 have hq_ne_bot:q≠ ⊥ := hq_ne_bot_fn hV_ne_top

 have hβ_mV:∀β∈cm.prodIdx,
   (⟨cm.S'.coords β/cm.S'.coords α,hP'_le_V _ (hAα_le_P' (cm.S'.ratio_mem_affineChart β α))⟩:V) ∈
   maximalIdeal V:=fun β hβ=>by
  have hmem_m:(⟨cm.S'.coords β/cm.S'.coords α,cm.S'.ratio_mem_affineChart β α⟩:cm.S'.affineChart α)∈m:=
   hle_m (Ideal.subset_span ⟨β,hβ,rfl⟩)
  have hmem_mP':(⟨cm.S'.coords β/cm.S'.coords α,hAα_le_P' (cm.S'.ratio_mem_affineChart β α)⟩:P'.1) ∈
    maximalIdeal P'.1:=
   (IsLocalRing.mem_maximalIdeal _).mpr ((mem_prime_iff_not_isUnit_locSubalgebra _ m _).mp hmem_m)
  exact(IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
   (IsLocalRing.mem_maximalIdeal _).mp hmem_mP' (hV_loc.map_nonunit _ hu)
 have hcontra_of_inv_in_V:∀β∈cm.prodIdx,cm.S'.coords α/cm.S'.coords β∈V→False:=fun β hβ hinvV=>by
  have hu:IsUnit (⟨cm.S'.coords β/cm.S'.coords α,
    hP'_le_V _ (hAα_le_P' (cm.S'.ratio_mem_affineChart β α))⟩:V):=
   isUnit_iff_exists_inv.mpr ⟨⟨cm.S'.coords α/cm.S'.coords β,hinvV⟩,Subtype.ext (by
    change (cm.S'.coords β/cm.S'.coords α)*(cm.S'.coords α/cm.S'.coords β)=1
    field_simp [cm.S'.coords_ne_zero α,cm.S'.coords_ne_zero β])⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp (hβ_mV β hβ) hu
 by_cases hq_max:q.IsMaximal
 · let Q:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) q,j,q,hq_max,rfl⟩
   have:IsLocalRing Q.1:=ProjModel.ClosedPt.instIsLocalRing Q
   have hnotE:¬ Q.onDiv E:=fun hQE=>by
    obtain⟨hm,hα_mQ⟩:=ratio_mem_maximalIdeal_on_E cm hQE hα0
    have hα_mV:(⟨cm.S'.coords α/cm.S'.coords 0,hdomV.1 hm⟩:V)∈maximalIdeal V:=hdomV.2 _ hα_mQ
    have hinvV:cm.S'.coords 0/cm.S'.coords α∈V:=hP'_le_V _ (hAα_le_P' (cm.S'.ratio_mem_affineChart 0 α))
    exact(IsLocalRing.mem_maximalIdeal _).mp hα_mV
     (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvV⟩,Subtype.ext (by
      change (cm.S'.coords α/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords α)=1
      field_simp [cm.S'.coords_ne_zero α,cm.S'.coords_ne_zero 0])⟩)
   obtain⟨β,hβ,huβ⟩:=cm.hprod_pt Q hnotE
   obtain⟨uβ,huβ_eq⟩:=huβ
   have hsβ0:cm.S'.coords β/localDivEq S Q cm.H'≠0:=
    div_ne_zero (cm.S'.coords_ne_zero β) (localDivEq_ne_zero S Q cm.H')
   have huβ_inv:(uβ⁻¹:Q.1ˣ).1.1=(cm.S'.coords β/localDivEq S Q cm.H')⁻¹:=
    unit_inv_val_eq _ huβ_eq hsβ0
   have hinvQ:cm.S'.coords α/cm.S'.coords β∈Q.1:=by
    have heq:cm.S'.coords α/cm.S'.coords β =
      (cm.S'.coords α/localDivEq S Q cm.H')*(uβ⁻¹:Q.1ˣ).1.1:=by
     rw[huβ_inv];field_simp [localDivEq_ne_zero S Q cm.H',cm.S'.coords_ne_zero β]
    rw[heq];exact Q.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem α)) (uβ⁻¹:Q.1ˣ).1.2
   exact hcontra_of_inv_in_V β hβ (hdomV.1 hinvQ)
 · let D':S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart j) q,j,q,hq_prime,hq_ne_bot,hq_max,rfl⟩
   have:IsLocalRing D'.1:=ProjModel.PrimeDiv.instIsLocalRing D'
   have hD'E:D'≠E:=fun hEq=>by
    have hpos:0<S.ordVal E (cm.S'.coords α/cm.S'.coords 0):=by
     rw[ordVal_div S E (cm.S'.coords_ne_zero α) (cm.S'.coords_ne_zero 0),cm.data.h0_ordE]
     have:=cm.data.h_i_ordE α hα0;omega
    obtain⟨hmE,hα_mE⟩:=(dvrOrd_pos_iff E.1 (div_ne_zero (cm.S'.coords_ne_zero α) (cm.S'.coords_ne_zero 0))).mp hpos
    have hα_mD:(⟨cm.S'.coords α/cm.S'.coords 0,hEq.symm ▸ hmE⟩:D'.1)∈maximalIdeal D'.1:=by
     subst hEq;exact hα_mE
    have hα_mV:(⟨cm.S'.coords α/cm.S'.coords 0,hdomV.1 (hEq.symm ▸ hmE)⟩:V)∈maximalIdeal V:=
     hdomV.2 _ hα_mD
    have hinvV:cm.S'.coords 0/cm.S'.coords α∈V:=hP'_le_V _ (hAα_le_P' (cm.S'.ratio_mem_affineChart 0 α))
    exact(IsLocalRing.mem_maximalIdeal _).mp hα_mV
     (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvV⟩,Subtype.ext (by
      change (cm.S'.coords α/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords α)=1
      field_simp [cm.S'.coords_ne_zero α,cm.S'.coords_ne_zero 0])⟩)
   obtain⟨β,hβ,hAβ_le⟩:=cm.hprod_div D' hD'E
   exact hcontra_of_inv_in_V β hβ (hdomV.1 (hAβ_le (cm.S'.ratio_mem_affineChart α β)))
private lemma closedPt_dichotomy
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E):
  let ctx:=mkBlowupNormContext cm.data
  (∀P':cm.S'.ClosedPt,P'.1=ctx.O_QE∨ ∃Q:S.toProjModel.ClosedPt, ¬ Q.onDiv E∧P'.1=Q.1) ∧
  (∀Q:S.toProjModel.ClosedPt, ¬ Q.onDiv E→cm.S'.IsClosedPtRing Q.1):=by
 intro ctx
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 constructor
 · intro P'

   by_cases hex_ne0:∃α:Fin (cm.S'.numCoords+1),α≠0∧cm.S'.affineChart α≤P'.1
   · right
     obtain⟨α,hα0,hAα_le⟩:=hex_ne0
     let mα:Ideal (cm.S'.affineChart α):=(maximalIdeal P'.1).comap (Subalgebra.inclusion hAα_le).toRingHom
     have hmα_max:mα.IsMaximal:=(P'.eq_locSubalgebra_of_le α hAα_le).1

     have hex_β:∃β∈cm.prodIdx,
       (⟨cm.S'.coords β/cm.S'.coords α,cm.S'.ratio_mem_affineChart β α⟩:cm.S'.affineChart α)∉mα:=by
      by_contra hall;push Not at hall
      have htop_le:(⊤ : Ideal (cm.S'.affineChart α))≤ mα:=by
       rw[←prodIdx_span_eq_top cm hα0,Ideal.span_le]
       rintro _ ⟨β,hβ,rfl⟩;exact hall β hβ
      exact hmα_max.ne_top (top_unique htop_le)
     obtain⟨β,hβ,hβ_notm⟩:=hex_β
     have hAβ_le:cm.S'.affineChart β≤P'.1:=by
      have hP'_loc:=(P'.eq_locSubalgebra_of_le α hAα_le).2
      have hglue:=cm.S'.locSubalgebra_affineChart_eq_of_mem α β mα hβ_notm
      exact hP'_loc.symm ▸ hglue.1
     obtain⟨r,hAr_le⟩:=cm.hprod_chart β hβ
     have hAr_P':S.affineChart r≤P'.1:=le_trans hAr_le hAβ_le
     let mS:Ideal (S.affineChart r):=(maximalIdeal P'.1).comap (Subalgebra.inclusion hAr_P').toRingHom
     have hmS_max:mS.IsMaximal:=by
      let evS:S.affineChart r →ₐ[C] C:=P'.ev.comp (Subalgebra.inclusion hAr_P')
      have hker:RingHom.ker evS.toRingHom=mS:=by ext x;exact P'.ev_eq_zero_iff ⟨x.1,hAr_P' x.2⟩
      rw[←hker];exact RingHom.ker_isMaximal_of_surjective evS.toRingHom fun c=>⟨algebraMap C _ c,evS.commutes c⟩
     let Q:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart r) mS,r,mS,hmS_max,rfl⟩
     have:IsLocalRing Q.1:=ProjModel.ClosedPt.instIsLocalRing Q
     have hQ_le_P':Q.1≤P'.1:=by
      rintro x ⟨a,s,hs,rfl⟩
      have hsu:IsUnit (⟨s.1,hAr_P' s.2⟩:P'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
      rw[div_eq_mul_inv];exact P'.1.mul_mem (hAr_P' a.2) (inv_mem_of_isUnit_subalgebra (hAr_P' s.2) hsu)
     have hdomQP':ProjModel.IsDominatedBy Q.1 P'.1:=ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQ_le_P'
     have hQ_notE:¬ Q.onDiv E:=fun hQE=>by
      obtain⟨hm,hβ_mQ⟩:=ratio_mem_maximalIdeal_on_E cm hQE (cm.hprod_ne0 β hβ)
      have hβ_mP':(⟨cm.S'.coords β/cm.S'.coords 0,hQ_le_P' hm⟩:P'.1)∈maximalIdeal P'.1:=hdomQP'.2 _ hβ_mQ
      have hinvP':cm.S'.coords 0/cm.S'.coords β∈P'.1:=hAβ_le (cm.S'.ratio_mem_affineChart 0 β)
      exact(IsLocalRing.mem_maximalIdeal _).mp hβ_mP'
       (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvP'⟩,Subtype.ext (by
        change (cm.S'.coords β/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords β)=1
        field_simp [cm.S'.coords_ne_zero β,cm.S'.coords_ne_zero 0])⟩)

     have hβ_unitQ:IsUnit (⟨cm.S'.coords β/localDivEq S Q cm.H',
       div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem β)⟩:Q.1):=by
      by_contra hnu
      have hβ_mQ:(⟨cm.S'.coords β/localDivEq S Q cm.H',
        div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem β)⟩:Q.1)∈maximalIdeal Q.1:=
       (IsLocalRing.mem_maximalIdeal _).mpr hnu
      obtain⟨γ,_,huγ⟩:=cm.hprod_pt Q hQ_notE
      obtain⟨uγ,huγ_eq⟩:=huγ
      have hsγ0:cm.S'.coords γ/localDivEq S Q cm.H'≠0:=
       div_ne_zero (cm.S'.coords_ne_zero γ) (localDivEq_ne_zero S Q cm.H')
      have huγ_inv:(uγ⁻¹:Q.1ˣ).1.1=(cm.S'.coords γ/localDivEq S Q cm.H')⁻¹:=
       unit_inv_val_eq _ huγ_eq hsγ0
      have hratio_eq:cm.S'.coords β/cm.S'.coords γ =
        (cm.S'.coords β/localDivEq S Q cm.H')*(uγ⁻¹:Q.1ˣ).1.1:=by
       rw[huγ_inv];field_simp [localDivEq_ne_zero S Q cm.H',cm.S'.coords_ne_zero γ]
      have hratio_Q:cm.S'.coords β/cm.S'.coords γ∈Q.1:=
       hratio_eq ▸ Q.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem β)) (uγ⁻¹:Q.1ˣ).1.2
      have hratio_mQ:(⟨cm.S'.coords β/cm.S'.coords γ,hratio_Q⟩:Q.1)∈maximalIdeal Q.1:=by
       rw[show(⟨cm.S'.coords β/cm.S'.coords γ,hratio_Q⟩:Q.1) =
        ⟨cm.S'.coords β/localDivEq S Q cm.H',
         div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem β)⟩*(uγ⁻¹:Q.1ˣ).1 from
        Subtype.ext hratio_eq]
       exact(maximalIdeal Q.1).mul_mem_right _ hβ_mQ
      have hratio_mP':=hdomQP'.2 _ hratio_mQ
      have hinv_P':cm.S'.coords γ/cm.S'.coords β∈P'.1:=hAβ_le (cm.S'.ratio_mem_affineChart γ β)
      exact(IsLocalRing.mem_maximalIdeal _).mp hratio_mP'
       (isUnit_iff_exists_inv.mpr ⟨⟨_,hinv_P'⟩,Subtype.ext (by
        change (cm.S'.coords β/cm.S'.coords γ)*(cm.S'.coords γ/cm.S'.coords β)=1
        field_simp [cm.S'.coords_ne_zero β,cm.S'.coords_ne_zero γ])⟩)
     have hAβ_le_Q:cm.S'.affineChart β≤Q.1:=by
      obtain⟨uβ,huβ_eq⟩:=hβ_unitQ
      have hsβ0:cm.S'.coords β/localDivEq S Q cm.H'≠0:=
       div_ne_zero (cm.S'.coords_ne_zero β) (localDivEq_ne_zero S Q cm.H')
      have huβ_inv:(uβ⁻¹:Q.1ˣ).1.1=(cm.S'.coords β/localDivEq S Q cm.H')⁻¹:=
       unit_inv_val_eq _ huβ_eq hsβ0
      refine Algebra.adjoin_le ?_
      rintro _ ⟨γ,rfl⟩
      change cm.S'.coords γ/cm.S'.coords β∈Q.1
      have heq:cm.S'.coords γ/cm.S'.coords β =
        (cm.S'.coords γ/localDivEq S Q cm.H')*(uβ⁻¹:Q.1ˣ).1.1:=by
       rw[huβ_inv];field_simp [localDivEq_ne_zero S Q cm.H',cm.S'.coords_ne_zero β]
      rw[heq];exact Q.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem γ)) (uβ⁻¹:Q.1ˣ).1.2
     have hP'_le_Q:P'.1≤Q.1:=by
      have hP'_loc:=(P'.eq_locSubalgebra_of_le β hAβ_le).2
      rw[hP'_loc]
      rintro x ⟨a,s,hs,rfl⟩
      have hsuQ:IsUnit (⟨s.1,hAβ_le_Q s.2⟩:Q.1):=by
       by_contra hnu;exact hs (hdomQP'.2 ⟨s.1,hAβ_le_Q s.2⟩ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
      rw[div_eq_mul_inv];exact Q.1.mul_mem (hAβ_le_Q a.2) (inv_mem_of_isUnit_subalgebra (hAβ_le_Q s.2) hsuQ)
     exact⟨Q,hQ_notE,le_antisymm hP'_le_Q hQ_le_P'⟩
   ·
    left
    obtain⟨j,m,hm,hP'_O⟩:=P'.2
    have hj0:j=0:=by
     by_contra hj
     exact hex_ne0 ⟨j,hj,hP'_O.symm ▸ le_locSubalgebra (cm.S'.affineChart j) m⟩
    subst hj0
    have hA0_le:cm.S'.affineChart 0≤P'.1:=hP'_O.symm ▸ le_locSubalgebra (cm.S'.affineChart 0) m

    have hall_m:∀α:Fin (cm.S'.numCoords+1),α≠0 →
      (⟨cm.S'.coords α/cm.S'.coords 0,cm.S'.ratio_mem_affineChart α 0⟩:cm.S'.affineChart 0)∈m:=fun α hα0=>by
     by_contra hnot
     have hglue:=cm.S'.locSubalgebra_affineChart_eq_of_mem 0 α m hnot
     exact hex_ne0 ⟨α,hα0,hP'_O.symm ▸ hglue.1⟩

    have hqE_le:∀x:cm.S'.affineChart 0,
      (⟨x.1,ctx.hR0.symm ▸ x.2⟩:ctx.R0)∈ctx.qE→x∈m:=fun x hx=>by

     let m0:Ideal (cm.S'.affineChart 0):=
      Ideal.span { z:cm.S'.affineChart 0 | ∃(α:Fin (cm.S'.numCoords+1)),α≠0∧z.1=cm.S'.coords α/cm.S'.coords 0 }
     have hm0_le_m:m0≤ m:=by
      rw[Ideal.span_le];rintro z ⟨α,hα0,hz⟩
      exact(show z=⟨cm.S'.coords α/cm.S'.coords 0,cm.S'.ratio_mem_affineChart α 0⟩ from Subtype.ext hz) ▸ hall_m α hα0
     have hquot_C:∀z:cm.S'.affineChart 0, ∃c:C,z-algebraMap C _ c∈m0:=fun z=>by
      refine Algebra.adjoin_induction (p:=fun w hw=> ∃c:C,(⟨w,hw⟩:cm.S'.affineChart 0)-algebraMap C _ c∈m0) ?_ ?_ ?_ ?_ z.2
      · rintro _ ⟨α,rfl⟩
        by_cases hα0:α=0
        · subst hα0;refine⟨1, ?_⟩
          have h0eq:(⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.affineChart 0) -
            algebraMap C (cm.S'.affineChart 0) 1=0:=
           Subtype.ext (by simp[div_self (cm.S'.coords_ne_zero 0)])
          change (⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.affineChart 0) -
           algebraMap C (cm.S'.affineChart 0) 1∈m0
          rw[h0eq];exact m0.zero_mem
        · exact⟨0,by rw[map_zero,sub_zero];exact Ideal.subset_span ⟨α,hα0,rfl⟩⟩
      · intro c;exact⟨c,by rw[show(⟨algebraMap C K c,_⟩:cm.S'.affineChart 0)=algebraMap C _ c from rfl,sub_self];exact m0.zero_mem⟩
      · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
        refine⟨ca+cb, ?_⟩
        have heq:(⟨a+b,(cm.S'.affineChart 0).add_mem ha hb⟩:cm.S'.affineChart 0)-algebraMap C _ (ca+cb) =
          (⟨a,ha⟩-algebraMap C _ ca)+(⟨b,hb⟩-algebraMap C _ cb):=Subtype.ext (by simp[map_add];ring)
        rw[heq];exact m0.add_mem hca hcb
      · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
        refine⟨ca*cb, ?_⟩
        have heq:(⟨a*b,(cm.S'.affineChart 0).mul_mem ha hb⟩:cm.S'.affineChart 0)-algebraMap C _ (ca*cb) =
          ⟨a,ha⟩*(⟨b,hb⟩-algebraMap C _ cb)+algebraMap C _ cb*(⟨a,ha⟩-algebraMap C _ ca):=
         Subtype.ext (by simp[map_mul];ring)
        rw[heq];exact m0.add_mem (m0.mul_mem_left _ hcb) (m0.mul_mem_left _ hca)
     obtain⟨c,hc⟩:=hquot_C x
     have hm0_le_qE:∀z∈m0,(⟨z.1,ctx.hR0.symm ▸ z.2⟩:ctx.R0)∈ctx.qE:=fun z hz=>by
      refine Submodule.span_induction (p:=fun w _=>(⟨w.1,ctx.hR0.symm ▸ w.2⟩:ctx.R0)∈ctx.qE) ?_ ?_ ?_ ?_ hz
      · rintro w ⟨α,hα0,hw⟩
        have hpos:0<S.ordVal E (cm.S'.coords α/cm.S'.coords 0):=by
         rw[ordVal_div S E (cm.S'.coords_ne_zero α) (cm.S'.coords_ne_zero 0),cm.data.h0_ordE]
         have:=cm.data.h_i_ordE α hα0;omega
        obtain⟨hmemE,hmE⟩:=(dvrOrd_pos_iff E.1 (div_ne_zero (cm.S'.coords_ne_zero α) (cm.S'.coords_ne_zero 0))).mp hpos
        rw[ctx.hqE_eq]
        change (⟨w.1,ctx.hR0_le_E (ctx.hR0.symm ▸ w.2)⟩:E.1)∈maximalIdeal E.1
        have:(⟨w.1,ctx.hR0_le_E (ctx.hR0.symm ▸ w.2)⟩:E.1)=⟨cm.S'.coords α/cm.S'.coords 0,hmemE⟩:=Subtype.ext hw
        rw[this];exact hmE
      · exact ctx.qE.zero_mem
      · intro a b _ _ ha hb;exact ctx.qE.add_mem ha hb
      · intro r a _ ha;exact ctx.qE.mul_mem_left ⟨r.1,ctx.hR0.symm ▸ r.2⟩ ha
     have hc_qE:algebraMap C ctx.R0 c∈ctx.qE:=by
      have hsub:=ctx.qE.sub_mem hx (hm0_le_qE _ hc)
      have heq:(⟨x.1,ctx.hR0.symm ▸ x.2⟩:ctx.R0)-⟨(x-algebraMap C _ c).1,ctx.hR0.symm ▸ (x-algebraMap C _ c).2⟩ =
        algebraMap C ctx.R0 c:=Subtype.ext (by simp)
      rwa[heq] at hsub
     have hc0:c=0:=by
      by_contra hc_ne0
      exact ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem ctx.qE hc_qE ((isUnit_iff_ne_zero.mpr hc_ne0).map (algebraMap C ctx.R0)))
     rw[hc0,map_zero,sub_zero] at hc
     exact hm0_le_m hc
    have hEq_m:m=ctx.qE.map (Subalgebra.equivOfEq _ _ ctx.hR0).toRingHom:=by
     have hle:ctx.qE.map (Subalgebra.equivOfEq _ _ ctx.hR0).toRingHom≤ m:=by
      rw[Ideal.map_le_iff_le_comap]
      intro r hr;exact hqE_le _ hr
     have:ctx.qE.IsMaximal:=ctx.hqE_max
     have hmax':(ctx.qE.map (Subalgebra.equivOfEq _ _ ctx.hR0).toRingHom).IsMaximal:=
      Ideal.map_isMaximal_of_equiv (Subalgebra.equivOfEq _ _ ctx.hR0).toRingEquiv
     exact(hmax'.eq_of_le hm.ne_top hle).symm
    rw[hP'_O,ctx.hOQE]
    ext z
    constructor
    · rintro ⟨a,s,hs,rfl⟩
      refine⟨⟨a.1,ctx.hR0.symm ▸ a.2⟩,⟨s.1,ctx.hR0.symm ▸ s.2⟩, ?_,rfl⟩
      intro hsq;exact hs (hqE_le s hsq)
    · rintro ⟨a,s,hs,rfl⟩
      refine⟨⟨a.1,ctx.hR0 ▸ a.2⟩,⟨s.1,ctx.hR0 ▸ s.2⟩, ?_,rfl⟩
      intro hsm
      rw[hEq_m] at hsm
      obtain⟨s',hs'_q,hs'_eq⟩:=(Ideal.mem_map_iff_of_surjective _ (Subalgebra.equivOfEq _ _ ctx.hR0).surjective).mp hsm
      have:s=s':=Subtype.ext (congr_arg Subtype.val hs'_eq).symm
      exact hs (this ▸ hs'_q)
 ·
  intro Q hnotE
  obtain⟨β,hβ,huβ⟩:=cm.hprod_pt Q hnotE
  obtain⟨r,hAr_le⟩:=cm.hprod_chart β hβ
  obtain⟨uβ,huβ_eq⟩:=huβ
  have hsβ0:cm.S'.coords β/localDivEq S Q cm.H'≠0:=
   div_ne_zero (cm.S'.coords_ne_zero β) (localDivEq_ne_zero S Q cm.H')
  have huβ_inv:(uβ⁻¹:Q.1ˣ).1.1=(cm.S'.coords β/localDivEq S Q cm.H')⁻¹:=
   unit_inv_val_eq _ huβ_eq hsβ0
  have hAβ_le_Q:cm.S'.affineChart β≤Q.1:=by
   refine Algebra.adjoin_le ?_
   rintro _ ⟨γ,rfl⟩
   change cm.S'.coords γ/cm.S'.coords β∈Q.1
   have heq:cm.S'.coords γ/cm.S'.coords β =
     (cm.S'.coords γ/localDivEq S Q cm.H')*(uβ⁻¹:Q.1ˣ).1.1:=by
    rw[huβ_inv];field_simp [localDivEq_ne_zero S Q cm.H',cm.S'.coords_ne_zero β]
   rw[heq];exact Q.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S Q cm.H' (cm.data.hcoords_mem γ)) (uβ⁻¹:Q.1ˣ).1.2
  let m':Ideal (cm.S'.affineChart β):=(maximalIdeal Q.1).comap (Subalgebra.inclusion hAβ_le_Q).toRingHom
  have hm'_max:m'.IsMaximal:=by
   let ev':cm.S'.affineChart β →ₐ[C] C:=Q.ev.comp (Subalgebra.inclusion hAβ_le_Q)
   have hker:RingHom.ker ev'.toRingHom=m':=by ext x;exact Q.ev_eq_zero_iff ⟨x.1,hAβ_le_Q x.2⟩
   rw[←hker];exact RingHom.ker_isMaximal_of_surjective ev'.toRingHom fun c=>⟨algebraMap C _ c,ev'.commutes c⟩
  refine⟨β,m',hm'_max, ?_⟩
  have hAr_le_Q:S.affineChart r≤Q.1:=le_trans hAr_le hAβ_le_Q
  have hQ_loc:=(Q.eq_locSubalgebra_of_le r hAr_le_Q).2
  apply le_antisymm
  · rw[hQ_loc]
    rintro x ⟨a,s,hs,rfl⟩
    exact⟨⟨a.1,hAr_le a.2⟩,⟨s.1,hAr_le s.2⟩,hs,rfl⟩
  · rintro x ⟨a,s,hs,rfl⟩
    have hsu:IsUnit (⟨s.1,hAβ_le_Q s.2⟩:Q.1):=IsLocalRing.notMem_maximalIdeal.mp hs
    rw[div_eq_mul_inv];exact Q.1.mul_mem (hAβ_le_Q a.2) (inv_mem_of_isUnit_subalgebra (hAβ_le_Q s.2) hsu)
def contractedSurface
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E):SmoothProjSurface C K where
 toProjModel:=cm.S'
 smooth_at:=fun P'=>by
  let ctx:=mkBlowupNormContext cm.data
  rcases (closedPt_dichotomy cm).1 P' with hEq | ⟨Q,_,hEq⟩
  · exact hEq.symm ▸ isSmoothLocal2D_contracted_pt ctx
  · exact hEq.symm ▸ S.smooth_at Q
private lemma primeDiv_iff_ne_E
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E)(O:Subalgebra C K):
  (contractedSurface cm).toProjModel.IsPrimeDivRing O↔
   S.toProjModel.IsPrimeDivRing O∧O≠E.1:=by
 let S':=contractedSurface cm
 let ctx:=mkBlowupNormContext cm.data
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 constructor
 · intro hO'
   let D':cm.S'.PrimeDiv:=⟨O,hO'⟩
   have:IsLocalRing D'.1:=ProjModel.PrimeDiv.instIsLocalRing D'
   have hD'_dvr:IsDiscreteValuationRing D'.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S' D'
   have hD'_frac:IsFractionRing D'.1 K:=ProjModel.PrimeDiv.instIsFractionRing D'

   have hfrom_prod:∀β∈cm.prodIdx,cm.S'.affineChart β≤D'.1 →
     S.toProjModel.IsPrimeDivRing O∧O≠E.1:=fun β hβ hAβ_le=>by
    obtain⟨r,hAr_le⟩:=cm.hprod_chart β hβ
    have hAr_D':S.affineChart r≤D'.1:=le_trans hAr_le hAβ_le
    let pS:Ideal (S.affineChart r):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hAr_D').toRingHom
    have hpS_prime:pS.IsPrime:=Ideal.IsPrime.comap _
    have hpS_ne_bot:pS≠ ⊥ := fun hbot=>by
     obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D'.1
     have:IsFractionRing (S.affineChart r) K:=S.affineChart_isFractionRing r
     obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors (S.affineChart r)) ϖ.1
     have hs0:s.1≠0:=nonZeroDivisors.ne_zero s.2
     have ha_pS:a∈pS:=by
      change (⟨a.1,hAr_D' a.2⟩:D'.1)∈maximalIdeal D'.1
      have hprod:(⟨a.1,hAr_D' a.2⟩:D'.1)=ϖ*⟨s.1.1,hAr_D' s.1.2⟩:=Subtype.ext has.symm
      rw[hprod];exact(maximalIdeal D'.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
     rw[hbot,Ideal.mem_bot] at ha_pS
     have hϖ0:ϖ.1*s.1.1=0:=has.trans (congr_arg Subtype.val ha_pS)
     exact hϖ.ne_zero (Subtype.ext ((mul_eq_zero.mp hϖ0).resolve_right (Subtype.coe_ne_coe.mpr hs0)))
    have hpS_nmax:¬ pS.IsMaximal:=fun hmax=>by
     let Q:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart r) pS,r,pS,hmax,rfl⟩
     have:IsLocalRing Q.1:=ProjModel.ClosedPt.instIsLocalRing Q
     have hQ_le_D':Q.1≤D'.1:=by
      rintro x ⟨a,s,hs,rfl⟩
      have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
      rw[div_eq_mul_inv];exact D'.1.mul_mem (hAr_D' a.2) (inv_mem_of_isUnit_subalgebra (hAr_D' s.2) hsu)
     have hdomQD':ProjModel.IsDominatedBy Q.1 D'.1:=by
      refine⟨hQ_le_D',fun x hx=> ?_⟩
      obtain⟨a,s,ha,hs,hxeq⟩:=(mem_maximalIdeal_locSubalgebra_iff (S.affineChart r) pS x).mp hx
      have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
      have hsinv:s.1⁻¹∈D'.1:=inv_mem_of_isUnit_subalgebra (hAr_D' s.2) hsu
      have hprod:(⟨x.1,hQ_le_D' x.2⟩:D'.1)=⟨a.1,hAr_D' a.2⟩*⟨s.1⁻¹,hsinv⟩:=
       Subtype.ext (by change x.1=a.1*s.1⁻¹;rw[hxeq,div_eq_mul_inv])
      rw[hprod];exact(maximalIdeal D'.1).mul_mem_right _ ha
     have hQ_notE:¬ Q.onDiv E:=fun hQE=>by
      obtain⟨hm,hβ_mQ⟩:=ratio_mem_maximalIdeal_on_E cm hQE (cm.hprod_ne0 β hβ)
      have hβ_mD':=hdomQD'.2 _ hβ_mQ
      have hinvD':cm.S'.coords 0/cm.S'.coords β∈D'.1:=hAβ_le (cm.S'.ratio_mem_affineChart 0 β)
      exact(IsLocalRing.mem_maximalIdeal _).mp hβ_mD'
       (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvD'⟩,Subtype.ext (by
        change (cm.S'.coords β/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords β)=1
        field_simp [cm.S'.coords_ne_zero β,cm.S'.coords_ne_zero 0])⟩)
     have hQ_S':cm.S'.IsClosedPtRing Q.1:=(closedPt_dichotomy cm).2 Q hQ_notE
     let Q':cm.S'.ClosedPt:=⟨Q.1,hQ_S'⟩
     have:IsLocalRing Q'.1:=ProjModel.ClosedPt.instIsLocalRing Q'















     have hC_D':∀c:C,algebraMap C K c∈dvrValuationSubring D'.1:=fun c=>D'.1.algebraMap_mem c
     let V_D':Subalgebra C K:={ (dvrValuationSubring D'.1).toSubring with algebraMap_mem':=hC_D' }
     have:IsLocalRing V_D':=by change IsLocalRing (dvrValuationSubring D'.1);infer_instance
     have hV_eq:V_D'=D'.1:=Subalgebra.ext fun _=>Iff.rfl
     obtain⟨jQ,mQ,hmQ,hQ'_O⟩:=Q'.2
     obtain⟨jD,pD,hpD,_,hpD_nmax,hD'_O⟩:=D'.2
     have:mQ.IsPrime:=hmQ.isPrime
     have:pD.IsPrime:=hpD
     have:IsLocalRing (locSubalgebra (cm.S'.affineChart jQ) mQ):=locSubalgebra_isLocalRing _ mQ
     have:IsLocalRing (locSubalgebra (cm.S'.affineChart jD) pD):=locSubalgebra_isLocalRing _ pD
     have hdom1:ProjModel.IsDominatedBy (locSubalgebra (cm.S'.affineChart jQ) mQ) V_D':=
      ⟨by rw[←hQ'_O,hV_eq];exact hdomQD'.1,
      fun x hx=>by
       have hx':(⟨x.1,hQ'_O.symm ▸ x.2⟩:Q'.1)∈maximalIdeal Q'.1:=by
        rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
        intro hu;exact hx (hu.map (Subalgebra.equivOfEq _ _ hQ'_O).toRingHom)
       have hmem:=hdomQD'.2 _ hx'
       rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hmem ⊢
       intro hu;exact hmem (hu.map (Subalgebra.equivOfEq _ _ hV_eq).toRingHom)⟩
     have hdom2:ProjModel.IsDominatedBy (locSubalgebra (cm.S'.affineChart jD) pD) V_D':=
      ⟨by rw[←hD'_O,hV_eq],
      fun x hx=>by
       rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
       intro hu;exact hx (hu.map (Subalgebra.equivOfEq _ _ (hV_eq.trans hD'_O)).toRingHom)⟩
     have hEq_QD:Q'.1=D'.1:=by
      rw[hQ'_O,hD'_O];exact cm.S'.center_unique_of_dominated V_D' jQ jD mQ pD hdom1 hdom2

     have:Algebra.FiniteType C (cm.S'.affineChart jD):=cm.S'.affineChart_finiteType jD
     apply hpD_nmax
     rw[ProjModel.isMaximal_iff_residueField_surjective (cm.S'.affineChart jD) pD]
     let e1:Q'.1 ≃ₐ[C] locSubalgebra (cm.S'.affineChart jD) pD:=Subalgebra.equivOfEq _ _ (hEq_QD.trans hD'_O)
     let eRes:ResidueField Q'.1 ≃+* ResidueField (locSubalgebra (cm.S'.affineChart jD) pD):=
      IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv
     intro y
     have hex_c:∃c:C,algebraMap C (ResidueField Q'.1) c=eRes.symm y:=by
      obtain⟨x,hx⟩:=Ideal.Quotient.mk_surjective (eRes.symm y)
      refine⟨Q'.ev x, ?_⟩
      rw[←hx]
      exact(Ideal.Quotient.eq.mpr (Q'.sub_ev_mem_maximalIdeal x)).symm
     obtain⟨c,hc⟩:=hex_c
     refine⟨c, ?_⟩
     have h1:eRes (algebraMap C (ResidueField Q'.1) c)=y:=by
      rw[hc,eRes.apply_symm_apply]
     have h2:eRes (algebraMap C (ResidueField Q'.1) c) =
       algebraMap C (ResidueField (locSubalgebra (cm.S'.affineChart jD) pD)) c:=by
      change IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv (IsLocalRing.residue Q'.1 (algebraMap C Q'.1 c))=_
      rw[IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue _ (e1 (algebraMap C Q'.1 c))=_
      rw[e1.commutes];rfl
     exact h2.symm.trans h1
    let D:S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart r) pS,r,pS,hpS_prime,hpS_ne_bot,hpS_nmax,rfl⟩
    have:IsLocalRing D.1:=ProjModel.PrimeDiv.instIsLocalRing D
    have hD_le_D':D.1≤D'.1:=by
     rintro x ⟨a,s,hs,rfl⟩
     have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
     rw[div_eq_mul_inv];exact D'.1.mul_mem (hAr_D' a.2) (inv_mem_of_isUnit_subalgebra (hAr_D' s.2) hsu)
    have hdomDD':ProjModel.IsDominatedBy D.1 D'.1:=by
     refine⟨hD_le_D',fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hxeq⟩:=(mem_maximalIdeal_locSubalgebra_iff (S.affineChart r) pS x).mp hx
     have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hsinv:s.1⁻¹∈D'.1:=inv_mem_of_isUnit_subalgebra (hAr_D' s.2) hsu
     have hprod:(⟨x.1,hD_le_D' x.2⟩:D'.1)=⟨a.1,hAr_D' a.2⟩*⟨s.1⁻¹,hsinv⟩:=
      Subtype.ext (by change x.1=a.1*s.1⁻¹;rw[hxeq,div_eq_mul_inv])
     rw[hprod];exact(maximalIdeal D'.1).mul_mem_right _ ha
    have:IsDiscreteValuationRing D.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D
    have:IsFractionRing D.1 K:=ProjModel.PrimeDiv.instIsFractionRing D
    have hEq_DD':D.1=D'.1:=eq_of_dvr_le_dvr_local hdomDD'
    have hneE:O≠E.1:=fun hEq=>by
     have hinv:cm.S'.coords 0/cm.S'.coords β∈E.1:=hEq ▸ hAβ_le (cm.S'.ratio_mem_affineChart 0 β)
     have hnn:=(ordVal_nonneg_iff S E (div_ne_zero (cm.S'.coords_ne_zero 0) (cm.S'.coords_ne_zero β))).mpr hinv
     rw[ordVal_div S E (cm.S'.coords_ne_zero 0) (cm.S'.coords_ne_zero β),cm.data.h0_ordE] at hnn
     have:=cm.data.h_i_ordE β (cm.hprod_ne0 β hβ);omega
    exact⟨by change S.toProjModel.IsPrimeDivRing D'.1;rw[←hEq_DD'];exact D.2,hneE⟩

   obtain⟨α,p,hp,hp_bot,hp_nmax,hD'_O⟩:=D'.2
   have:p.IsPrime:=hp
   by_cases hα0:α=0
   · subst hα0

     by_cases hex_γ:∃γ:Fin (cm.S'.numCoords+1),γ≠0 ∧
       (⟨cm.S'.coords γ/cm.S'.coords 0,cm.S'.ratio_mem_affineChart γ 0⟩:cm.S'.affineChart 0)∉p
     · obtain⟨γ,hγ0,hγ_notp⟩:=hex_γ
       have hglue:=cm.S'.locSubalgebra_affineChart_eq_of_mem 0 γ p hγ_notp
       have hAγ_le:cm.S'.affineChart γ≤D'.1:=hD'_O.symm ▸ hglue.1
       let pγ:Ideal (cm.S'.affineChart γ):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hAγ_le).toRingHom
       have hpγ_prime:pγ.IsPrime:=Ideal.IsPrime.comap _
       have hD'_locγ:D'.1=locSubalgebra (cm.S'.affineChart γ) pγ:=(D'.eq_locSubalgebra_of_le γ hAγ_le).2.2.2
       have hex_β:∃β∈cm.prodIdx,
         (⟨cm.S'.coords β/cm.S'.coords γ,cm.S'.ratio_mem_affineChart β γ⟩:cm.S'.affineChart γ)∉pγ:=by
        by_contra hall;push Not at hall
        have htop_le:(⊤ : Ideal (cm.S'.affineChart γ))≤pγ:=by
         rw[←prodIdx_span_eq_top cm hγ0,Ideal.span_le]
         rintro _ ⟨β,hβ,rfl⟩;exact hall β hβ
        exact hpγ_prime.ne_top (top_unique htop_le)
       obtain⟨β,hβ,hβ_notp⟩:=hex_β
       have hglue2:=cm.S'.locSubalgebra_affineChart_eq_of_mem γ β pγ hβ_notp
       exact hfrom_prod β hβ (hD'_locγ.symm ▸ hglue2.1)
     · push Not at hex_γ
       exfalso
       let m0:Ideal (cm.S'.affineChart 0):=
        Ideal.span { z:cm.S'.affineChart 0 | ∃(γ:Fin (cm.S'.numCoords+1)),γ≠0∧z.1=cm.S'.coords γ/cm.S'.coords 0 }
       have hm0_le_p:m0≤p:=by
        rw[Ideal.span_le];rintro z ⟨γ,hγ0,hz⟩
        exact(show z=⟨cm.S'.coords γ/cm.S'.coords 0,cm.S'.ratio_mem_affineChart γ 0⟩ from Subtype.ext hz) ▸ hex_γ γ hγ0
       have hm0_max:m0.IsMaximal:=by
        have hquot_C:∀z:cm.S'.affineChart 0, ∃c:C,z-algebraMap C _ c∈m0:=fun z=>by
         refine Algebra.adjoin_induction (p:=fun w hw=> ∃c:C,(⟨w,hw⟩:cm.S'.affineChart 0)-algebraMap C _ c∈m0) ?_ ?_ ?_ ?_ z.2
         · rintro _ ⟨γ,rfl⟩
           by_cases hγ0:γ=0
           · subst hγ0;refine⟨1, ?_⟩
             have h0eq:(⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.affineChart 0) -
               algebraMap C (cm.S'.affineChart 0) 1=0:=
              Subtype.ext (by simp[div_self (cm.S'.coords_ne_zero 0)])
             change (⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.affineChart 0) -
              algebraMap C (cm.S'.affineChart 0) 1∈m0
             rw[h0eq];exact m0.zero_mem
           · exact⟨0,by rw[map_zero,sub_zero];exact Ideal.subset_span ⟨γ,hγ0,rfl⟩⟩
         · intro c;exact⟨c,by rw[show(⟨algebraMap C K c,_⟩:cm.S'.affineChart 0)=algebraMap C _ c from rfl,sub_self];exact m0.zero_mem⟩
         · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
           refine⟨ca+cb, ?_⟩
           have heq:(⟨a+b,(cm.S'.affineChart 0).add_mem ha hb⟩:cm.S'.affineChart 0)-algebraMap C _ (ca+cb) =
             (⟨a,ha⟩-algebraMap C _ ca)+(⟨b,hb⟩-algebraMap C _ cb):=Subtype.ext (by simp[map_add];ring)
           rw[heq];exact m0.add_mem hca hcb
         · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
           refine⟨ca*cb, ?_⟩
           have heq:(⟨a*b,(cm.S'.affineChart 0).mul_mem ha hb⟩:cm.S'.affineChart 0)-algebraMap C _ (ca*cb) =
             ⟨a,ha⟩*(⟨b,hb⟩-algebraMap C _ cb)+algebraMap C _ cb*(⟨a,ha⟩-algebraMap C _ ca):=
            Subtype.ext (by simp[map_mul];ring)
           rw[heq];exact m0.add_mem (m0.mul_mem_left _ hcb) (m0.mul_mem_left _ hca)
        have hm0_ne_top:m0≠ ⊤ := fun htop=>hp.ne_top (top_unique (htop ▸ hm0_le_p))
        rw[Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        refine⟨⟨0,1,fun h01=>hm0_ne_top (Ideal.eq_top_of_isUnit_mem m0
          (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h01.symm)) isUnit_one)⟩,
         fun a b=>mul_comm a b,fun {x} hx0=> ?_⟩
        obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective x
        obtain⟨c,hc⟩:=hquot_C z
        have hzx:Ideal.Quotient.mk m0 z=Ideal.Quotient.mk m0 (algebraMap C _ c):=Ideal.Quotient.eq.mpr hc
        have hc0:c≠0:=fun h0=>hx0 (by rw[hzx,h0,map_zero,map_zero])
        refine⟨Ideal.Quotient.mk m0 (algebraMap C _ c⁻¹), ?_⟩
        rw[hzx, ←map_mul, ←map_mul,mul_inv_cancel₀ hc0,map_one,map_one]
       exact hp_nmax (hm0_max.eq_of_le hp.ne_top hm0_le_p ▸ hm0_max)
   ·
    have hex_β:∃β∈cm.prodIdx,
      (⟨cm.S'.coords β/cm.S'.coords α,cm.S'.ratio_mem_affineChart β α⟩:cm.S'.affineChart α)∉p:=by
     by_contra hall;push Not at hall
     have htop_le:(⊤ : Ideal (cm.S'.affineChart α))≤p:=by
      rw[←prodIdx_span_eq_top cm hα0,Ideal.span_le]
      rintro _ ⟨β,hβ,rfl⟩;exact hall β hβ
     exact hp.ne_top (top_unique htop_le)
    obtain⟨β,hβ,hβ_notp⟩:=hex_β
    have hglue:=cm.S'.locSubalgebra_affineChart_eq_of_mem α β p hβ_notp
    exact hfrom_prod β hβ (hD'_O.symm ▸ hglue.1)
 ·
  rintro ⟨hO,hneE⟩
  let D:S.toProjModel.PrimeDiv:=⟨O,hO⟩
  have:IsLocalRing D.1:=ProjModel.PrimeDiv.instIsLocalRing D
  have hD_neE:D≠E:=fun hEq=>hneE (congr_arg Subtype.val hEq)
  obtain⟨β,hβ,hAβ_le⟩:=cm.hprod_div D hD_neE
  obtain⟨r,hAr_le⟩:=cm.hprod_chart β hβ
  have hAr_D:S.affineChart r≤D.1:=le_trans hAr_le hAβ_le
  let p':Ideal (cm.S'.affineChart β):=(maximalIdeal D.1).comap (Subalgebra.inclusion hAβ_le).toRingHom
  have hp'_prime:p'.IsPrime:=Ideal.IsPrime.comap _
  have hD_loc_r:=(D.eq_locSubalgebra_of_le r hAr_D).2.2.2
  have hD_loc_β:D.1=locSubalgebra (cm.S'.affineChart β) p':=by
   apply le_antisymm
   · rw[hD_loc_r]
     rintro x ⟨a,s,hs,rfl⟩
     exact⟨⟨a.1,hAr_le a.2⟩,⟨s.1,hAr_le s.2⟩,hs,rfl⟩
   · rintro x ⟨a,s,hs,rfl⟩
     have hsu:IsUnit (⟨s.1,hAβ_le s.2⟩:D.1):=IsLocalRing.notMem_maximalIdeal.mp hs
     rw[div_eq_mul_inv];exact D.1.mul_mem (hAβ_le a.2) (inv_mem_of_isUnit_subalgebra (hAβ_le s.2) hsu)
  have hp'_ne_bot:p'≠ ⊥ := fun hbot=>by
   have:IsDiscreteValuationRing D.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D
   obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
   have:IsFractionRing (cm.S'.affineChart β) K:=cm.S'.affineChart_isFractionRing β
   obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors (cm.S'.affineChart β)) ϖ.1
   have ha_p':a∈p':=by
    change (⟨a.1,hAβ_le a.2⟩:D.1)∈maximalIdeal D.1
    have hprod:(⟨a.1,hAβ_le a.2⟩:D.1)=ϖ*⟨s.1.1,hAβ_le s.1.2⟩:=Subtype.ext has.symm
    rw[hprod];exact(maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
   rw[hbot,Ideal.mem_bot] at ha_p'
   exact hϖ.ne_zero (Subtype.ext ((mul_eq_zero.mp (has.trans (congr_arg Subtype.val ha_p'))).resolve_right
    (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero s.2))))
  have hp'_nmax:¬ p'.IsMaximal:=fun hmax=>by
   have:Algebra.FiniteType C (cm.S'.affineChart β):=cm.S'.affineChart_finiteType β
   have:IsLocalRing (locSubalgebra (cm.S'.affineChart β) p'):=locSubalgebra_isLocalRing _ p'
   have hsurj:=(ProjModel.isMaximal_iff_residueField_surjective (cm.S'.affineChart β) p').mp hmax
   have:Algebra.FiniteType C (S.affineChart r):=S.affineChart_finiteType r
   have hp_r:=D.eq_locSubalgebra_of_le r hAr_D
   have hp_r_prime:((maximalIdeal D.1).comap (Subalgebra.inclusion hAr_D).toRingHom).IsPrime:=hp_r.1
   have:IsLocalRing (locSubalgebra (S.affineChart r) ((maximalIdeal D.1).comap (Subalgebra.inclusion hAr_D).toRingHom)):=
    locSubalgebra_isLocalRing _ _
   apply hp_r.2.2.1
   rw[ProjModel.isMaximal_iff_residueField_surjective (S.affineChart r) _]
   let e1:locSubalgebra (cm.S'.affineChart β) p' ≃ₐ[C]
     locSubalgebra (S.affineChart r) ((maximalIdeal D.1).comap (Subalgebra.inclusion hAr_D).toRingHom):=
    Subalgebra.equivOfEq _ _ (hD_loc_β.symm.trans hD_loc_r)
   let eRes:=IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv
   intro y
   obtain⟨c,hc⟩:=hsurj (eRes.symm y)
   refine⟨c, ?_⟩
   have h1:eRes (algebraMap C (ResidueField (locSubalgebra (cm.S'.affineChart β) p')) c)=y:=by
    rw[hc,eRes.apply_symm_apply]
   have h2:eRes (algebraMap C (ResidueField (locSubalgebra (cm.S'.affineChart β) p')) c) =
     algebraMap C _ c:=by
    change IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv (IsLocalRing.residue _ (algebraMap C _ c))=_
    rw[IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue _ (e1 (algebraMap C _ c))=_
    rw[e1.commutes];rfl
   exact h2.symm.trans h1
  exact⟨β,p',hp'_prime,hp'_ne_bot,hp'_nmax,hD_loc_β⟩
private lemma differentDiv_contractedSurface_eq
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E)
  (D':(contractedSurface cm).toProjModel.PrimeDiv):
  differentDiv (contractedSurface cm) D' =
   differentDiv S ⟨D'.1,((primeDiv_iff_ne_E cm D'.1).mp D'.2).1⟩:=by
 let S':=contractedSurface cm
 let D:S.toProjModel.PrimeDiv:=⟨D'.1,((primeDiv_iff_ne_E cm D'.1).mp D'.2).1⟩
 have hD_neE:D≠E:=fun hEq=>((primeDiv_iff_ne_E cm D'.1).mp D'.2).2 (congr_arg Subtype.val hEq)
 obtain⟨Q,hQD,hQ_notE⟩:=exists_closedPt_onDiv_not_onDiv S hD_neE
 have hQ_S':S'.toProjModel.IsClosedPtRing Q.1:=(closedPt_dichotomy cm).2 Q hQ_notE
 let Q':S'.toProjModel.ClosedPt:=⟨Q.1,hQ_S'⟩
 have hQ'D':Q'.onDiv D':=hQD
 obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=Q.1)
 have hcan':canonicalDiv S' D'= -S'.ordVal D' (jac (C:=C) u.1 v.1):=
  canonicalDiv_eq_neg_ordVal_jac S' hQ'D' hmax
 have hcan:canonicalDiv S D= -S.ordVal D (jac (C:=C) u.1 v.1):=
  canonicalDiv_eq_neg_ordVal_jac S hQD hmax

 have hord_eq:∀f:K,S'.ordVal D' f=S.ordVal D f:=fun f=>rfl
 change differentDiv S' D'=differentDiv S D
 rw[differentDiv_apply,differentDiv_apply,hcan',hcan,poleDivX_apply,poleDivX_apply,
  poleDivZ_apply,poleDivZ_apply,hord_eq,hord_eq,hord_eq]
private lemma noBasePt_contractedSurface
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  (cm:ContractionModel S E){f:K}(hf0:f≠0)
  (hno:NoBasePt S f)
  (hinter0:inter S (poleDiv S f) (Finsupp.single E 1)=0):
  NoBasePt (contractedSurface cm) f:=by
 let ctx:=mkBlowupNormContext cm.data
 intro P'
 rcases (closedPt_dichotomy cm).1 P' with hEq | ⟨Q,_,hEq⟩
 · rw[hEq]

   have hmem_of_E:∀{g:K},g≠0→0≤S.ordVal E g →
     inter S (poleDiv S g) (Finsupp.single E 1)=0→ g∈ctx.O_QE:=fun {g} hg0 hgE hg0_int=>by
    refine mem_contracted_pt_of_poleDiv_inter_zero ctx fun D' hD'E ⟨P,hPD',hPE⟩=> ?_
    have hpgE:poleDiv S g E=0:=by rw[poleDiv_apply S g E];omega
    have hexp:inter S (poleDiv S g) (Finsupp.single E 1) =
      ∑D''∈(poleDiv S g).support,poleDiv S g D''*inter S (Finsupp.single D'' 1) (Finsupp.single E 1):=by
     conv_lhs=>arg 1;rw[←Finsupp.sum_single (poleDiv S g)]
     rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
     refine Finset.sum_congr rfl fun D'' _=> ?_
     rw[show Finsupp.single D'' (poleDiv S g D'')=poleDiv S g D''•Finsupp.single D'' (1:ℤ) from by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,LinearMap.smul_apply,smul_eq_mul]
    have hterm_nn:∀D''∈(poleDiv S g).support,
      0≤poleDiv S g D''*inter S (Finsupp.single D'' 1) (Finsupp.single E 1):=fun D'' hD''=>by
     have hne:D''≠E:=fun hEq=>(Finsupp.mem_support_iff.mp hD'') (hEq ▸ hpgE)
     rw[inter_single_single S D'' E,one_mul,one_mul,primeInter_of_ne S hne,poleDiv_apply S g D'']
     exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    by_contra hlt;push Not at hlt
    have hD'_mem:D'∈(poleDiv S g).support:=
     Finsupp.mem_support_iff.mpr (by rw[poleDiv_apply S g D'];omega)
    have hD'_inter_pos:1≤ inter S (Finsupp.single D' 1) (Finsupp.single E 1):=by
     rw[inter_single_single S D' E,one_mul,one_mul,primeInter_of_ne S hD'E]
     have hloc:=(localInter_pos_iff S P hD'E).mpr ⟨hPD',hPE⟩
     have hle_sum:localInter S P D' E≤primeInterDistinct S D' E:=by
      unfold primeInterDistinct;rw[dite_eq_right hD'E]
      exact Finset.single_le_sum (f:=fun Q=>localInter S Q D' E) (fun _ _=>Nat.zero_le _)
       ((finite_common_closedPt S hD'E).mem_toFinset.mpr ⟨hPD',hPE⟩)
     exact_mod_cast le_trans hloc hle_sum
    have hterm_pos:1≤poleDiv S g D'*inter S (Finsupp.single D' 1) (Finsupp.single E 1):=
     one_le_mul_of_one_le_of_one_le (by rw[poleDiv_apply S g D'];omega) hD'_inter_pos
    have hsum_ge:=Finset.single_le_sum hterm_nn hD'_mem
    linarith
   by_cases hEf:0≤S.ordVal E f
   · exact Or.inl (hmem_of_E hf0 hEf hinter0)
   · right
     have hEf_inv:0≤S.ordVal E f⁻¹:=by rw[ordVal_inv];omega
     have hlin_inv:poleDiv S f⁻¹=poleDiv S f+S.principalDiv f:=by
      ext D'
      rw[Finsupp.add_apply,poleDiv_apply S f⁻¹ D',poleDiv_apply S f D',
       S.principalDiv_apply hf0,ordVal_inv]
      omega
     have hinter_inv:inter S (poleDiv S f⁻¹) (Finsupp.single E 1)=0:=by
      rw[hlin_inv,map_add,LinearMap.add_apply,hinter0,inter_principalDiv_left S f,add_zero]
     exact hmem_of_E (inv_ne_zero hf0) hEf_inv hinter_inv
 · rw[hEq];exact hno Q
def differentMeasure
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (S:SmoothProjSurface C K):ℕ:=
 ∑D∈(differentDiv S).support,(differentDiv S D).toNat
theorem exists_castelnuovo_contraction_step
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (hnoZ:NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C)))
  (E:S.toProjModel.PrimeDiv)
  (hneg:inter S (differentDiv S) (Finsupp.single E 1)<0):
  ∃S':SmoothProjSurface C K,
   NoBasePt S' (algebraMap (K0Field C) K (K0Field.X0 C)) ∧
   NoBasePt S' (algebraMap (K0Field C) K (K0Field.z0 C)) ∧
   differentMeasure S'<differentMeasure S:=by
 obtain⟨hRE_pos,hE2,hKE,hAE,hBE,hE_smooth⟩:=minus_one_curve_of_different_inter_neg S E hneg

 let L:=IsLocalRing.ResidueField E.1
 obtain⟨ψ,hfin_L,hsep_L⟩:=SmoothAdjunction7000.exists_separating_curve_basis S E
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>(ψ.commutes c).symm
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
   algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C (CurveRR7000.InftyRing C) c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
   ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_L
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_L
 have hg0:CurveRR7000.genus C L=0:=by
  have hadj:=SmoothAdjunction7000.smooth_adjunction_eq_two_genus_sub_two S E hE_smooth
  rw[map_add,LinearMap.add_apply,hKE,hE2] at hadj
  change (-1:ℤ) + -1=2*(CurveRR7000.genus C L:ℤ)-2 at hadj
  omega
 obtain⟨cm⟩:=exists_contractionModel S E hE_smooth hE2 hg0
 let S':=contractedSurface cm
 have hXk0:algebraMap (K0Field C) K (K0Field.X0 C)≠0:=
  (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
 have hzk0:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=
  (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
 have hnoX':NoBasePt S' (algebraMap (K0Field C) K (K0Field.X0 C)):=
  noBasePt_contractedSurface cm hXk0 hnoX (by rw[poleDiv_X0_eq S];exact hAE)
 have hnoZ':NoBasePt S' (algebraMap (K0Field C) K (K0Field.z0 C)):=
  noBasePt_contractedSurface cm hzk0 hnoZ (by rw[poleDiv_z0_eq S];exact hBE)

 have hmeas_lt:differentMeasure S'<differentMeasure S:=by
  let emb:S'.toProjModel.PrimeDiv→ S.toProjModel.PrimeDiv:=
   fun D'=>⟨D'.1,((primeDiv_iff_ne_E cm D'.1).mp D'.2).1⟩
  have hemb_inj:Function.Injective emb:=fun _ _ h=>
   Subtype.ext (congr_arg (fun D:S.toProjModel.PrimeDiv=>D.1) h)
  have hsum_eq:differentMeasure S' =
    ∑D∈((differentDiv S).support).erase E,(differentDiv S D).toNat:=by
   unfold differentMeasure
   refine Finset.sum_bij (fun D' _=>emb D') ?_ (fun _ _ _ _ h=>hemb_inj h) ?_ ?_
   · intro D' hD'
     have hneE:emb D'≠E:=fun hEq=>((primeDiv_iff_ne_E cm D'.1).mp D'.2).2 (congr_arg Subtype.val hEq)
     refine Finset.mem_erase.mpr ⟨hneE,Finsupp.mem_support_iff.mpr ?_⟩
     rw[←differentDiv_contractedSurface_eq cm D']
     exact Finsupp.mem_support_iff.mp hD'
   · intro D hD
     obtain⟨hneE,hD_supp⟩:=Finset.mem_erase.mp hD
     have hD_S':S'.toProjModel.IsPrimeDivRing D.1:=
      (primeDiv_iff_ne_E cm D.1).mpr ⟨D.2,fun hEq=>hneE (Subtype.ext hEq)⟩
     let D':S'.toProjModel.PrimeDiv:=⟨D.1,hD_S'⟩
     refine⟨D',Finsupp.mem_support_iff.mpr ?_,Subtype.ext rfl⟩
     rw[differentDiv_contractedSurface_eq cm D']
     exact Finsupp.mem_support_iff.mp hD_supp
   · intro D' _;rw[differentDiv_contractedSurface_eq cm D']
  have hE_supp:E∈(differentDiv S).support:=Finsupp.mem_support_iff.mpr (by omega)
  have hsplit:differentMeasure S =
    (differentDiv S E).toNat + ∑D∈((differentDiv S).support).erase E,(differentDiv S D).toNat:=by
   unfold differentMeasure
   exact(Finset.add_sum_erase _ _ hE_supp).symm
  have hE_nat:1≤(differentDiv S E).toNat:=by omega
  omega
 exact⟨S',hnoX',hnoZ',hmeas_lt⟩
end GlobalContraction
section MinimalResolution
theorem exists_minimal_tame_jung_resolution
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C):
  ∃S:SmoothProjSurface C K,
   let A:=poleDivX S
   let B:=poleDivZ S
   let R:=differentDiv S
   (0≤R) ∧
   (∀D:S.toProjModel.PrimeDiv,0≤ inter S R (Finsupp.single D 1)) ∧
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
 have hind:∀(n:ℕ) (S:SmoothProjSurface C K),
   differentMeasure S≤n →
   NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)) →
   NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C)) →
   ∃S_min:SmoothProjSurface C K,
    NoBasePt S_min (algebraMap (K0Field C) K (K0Field.X0 C)) ∧
    NoBasePt S_min (algebraMap (K0Field C) K (K0Field.z0 C)) ∧
    (∀D:S_min.toProjModel.PrimeDiv,0≤ inter S_min (differentDiv S_min) (Finsupp.single D 1)):=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   intro S hle hnoX hnoZ
   by_cases hnef:∀D:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single D 1)
   · exact⟨S,hnoX,hnoZ,hnef⟩
   · push Not at hnef
     obtain⟨E,hneg⟩:=hnef
     obtain⟨S',hnoX',hnoZ',hlt⟩:=exists_castelnuovo_contraction_step S hnoX hnoZ E hneg
     exact ih (differentMeasure S') (lt_of_lt_of_le hlt hle) S' le_rfl hnoX' hnoZ'
 obtain⟨S₀,_,_,_,_,_,_,_,_,hnoX₀,hnoZ₀⟩:=TameJung7000.exists_tame_jung_resolution (C:=C) (K:=K) htame
 obtain⟨S,hnoX,hnoZ,hnef⟩:=hind (differentMeasure S₀) S₀ le_rfl hnoX₀ hnoZ₀
 have hXk_nc:algebraMap (K0Field C) K (K0Field.X0 C)∉Set.range (algebraMap C K):=Xk_notMem_range
 have hzk_nc:algebraMap (K0Field C) K (K0Field.z0 C)∉Set.range (algebraMap C K):=zk_notMem_range
 have hXk0:algebraMap (K0Field C) K (K0Field.X0 C)≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
 have hzk0:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=fun h0=>hzk_nc ⟨0,by rw[map_zero,h0]⟩
 refine⟨S,differentDiv_nonneg S,hnef, ?_, ?_,inter_poleDivX_poleDivZ S hnoX, ?_, ?_,
  inter_differentDiv_poleDivX S htame hnoX,inter_differentDiv_poleDivZ S htame hnoZ,hnoX,hnoZ⟩
 · rw[←poleDiv_X0_eq S];exact inter_poleDiv_self_eq_zero S hXk0 hnoX
 · rw[←poleDiv_z0_eq S];exact inter_poleDiv_self_eq_zero S hzk0 hnoZ
 · intro D;rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S hXk_nc D
 · intro D;rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S hzk_nc D
end MinimalResolution
end
end Castelnuovo7000
