-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart055
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace ltV
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open IsLocalRing k4t gfm gfn gfq
open gfo lpK lrO lsg
section SmoothContractedPt
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable{S:k6J C K}{E:S.toProjModel.gfg}
variable{S':ProjModel C K}{H':S.Div}{D:lsh S E S' H'}
private lemma ltY(ctx:lse S E S' H' D)
  (M':Ideal ctx.lsl) [hM'_max:M'.IsMaximal]
  (huM':(⟨D.u,ctx.ltM⟩:ctx.lsl)∈M')
  (hvM':(⟨D.v,ctx.ltT⟩:ctx.lsl)∈M'):
  ∃φ:ctx.lsl →+* C,
   (∀z:ctx.lsl,z-algebraMap C ctx.lsl (φ z)∈M') ∧
   (∀c:C,φ (algebraMap C ctx.lsl c)=c) ∧
   RingHom.ker φ=M':=by
 choose φ hφ using ctx.ltB M' huM' hvM'
 have hscalar_zero:∀c:C,algebraMap C ctx.lsl c∈M'→c=0:=by
  intro c hc
  by_contra hc0
  exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hc ((IsUnit.mk0 c hc0).map (algebraMap C ctx.lsl)))
 have huniq:∀(z:ctx.lsl) (c:C),z-algebraMap C ctx.lsl c∈M'→φ z=c:=by
  intro z c hc
  have hdiff:algebraMap C ctx.lsl (φ z-c)∈M':=by
   rw[map_sub]
   have heq:algebraMap C ctx.lsl (φ z)-algebraMap C ctx.lsl c =
     (z-algebraMap C ctx.lsl c)-(z-algebraMap C ctx.lsl (φ z)):=by ring
   rw[heq];exact M'.sub_mem hc (hφ z)
  exact sub_eq_zero.mp (hscalar_zero _ hdiff)
 let φ_hom:ctx.lsl →+* C:=
  { toFun:=φ
    map_one':=huniq 1 1 (by rw[map_one,sub_self];exact M'.zero_mem)
    map_mul':=fun x y=>by
     apply huniq (x*y) (φ x*φ y)
     have heq:x*y-algebraMap C ctx.lsl (φ x*φ y) =
       (x-algebraMap C ctx.lsl (φ x))*y +
       algebraMap C ctx.lsl (φ x)*(y-algebraMap C ctx.lsl (φ y)):=by
      rw[map_mul];ring
     rw[heq];exact M'.add_mem (M'.mul_mem_right _ (hφ x)) (M'.mul_mem_left _ (hφ y))
    map_zero':=huniq 0 0 (by rw[map_zero,sub_self];exact M'.zero_mem)
    map_add':=fun x y=>by
     apply huniq (x+y) (φ x+φ y)
     have heq:x+y-algebraMap C ctx.lsl (φ x+φ y) =
       (x-algebraMap C ctx.lsl (φ x))+(y-algebraMap C ctx.lsl (φ y)):=by
      rw[map_add];ring
     rw[heq];exact M'.add_mem (hφ x) (hφ y) }
 refine⟨φ_hom,hφ,fun c=>huniq _ c (by rw[sub_self];exact M'.zero_mem), ?_⟩
 ext z
 simp only[RingHom.mem_ker]
 constructor
 · intro hz;change φ z=0 at hz;simpa[hz] using hφ z
 · intro hz;exact huniq z 0 (by simpa using hz)
private lemma ltZ(ctx:lse S E S' H' D)
  (M':Ideal ctx.lsl) [hM'_max:M'.IsMaximal]
  (φ:ctx.lsl →+* C)(hφ_ker:RingHom.ker φ=M')
  (hφ_alg:∀c:C,φ (algebraMap C ctx.lsl c)=c):
  ∃ψ:ctx.bd.V0 →+* ctx.bd.Kt,
   (∀c:ctx.bd.Kt,ψ ⟨c.1,ctx.bd.lr0 c.2⟩=c) ∧
   (∀a:ctx.lrM,
    ψ ⟨a.1,ctx.bd.lrZ a.2⟩=algebraMap C ctx.bd.Kt (φ ⟨a.1,ctx.lsz a.2⟩)):=by
 have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.lcL
 have:ctx.m0.IsPrime:=ctx.ltn.isPrime
 have:IsLocalRing ctx.lrM:=ctx.lsx ▸ k7G ctx.A0 ctx.m0
 let mV0:Ideal ctx.bd.V0:=maximalIdeal ctx.bd.V0
 have hmV0_eq:mV0=Ideal.span ({⟨D.u,ctx.bd.k8s⟩}:Set ctx.bd.V0):=ctx.bd.lr6
 choose ψ hψ using ctx.bd.lr7
 have hKt_zero:∀c:ctx.bd.Kt,(⟨c.1,ctx.bd.lr0 c.2⟩:ctx.bd.V0)∈mV0→c=0:=by
  intro c hc
  by_contra hc0
  have hu:IsUnit (⟨c.1,ctx.bd.lr0 c.2⟩:ctx.bd.V0):=
   isUnit_iff_exists_inv.mpr ⟨⟨(c⁻¹).1,ctx.bd.lr0 (c⁻¹).2⟩,
    Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hc0))⟩
  exact(maximalIdeal.isMaximal ctx.bd.V0).ne_top (Ideal.eq_top_of_isUnit_mem mV0 hc hu)
 have huniq:∀(a:ctx.bd.V0) (c:ctx.bd.Kt),
   a-⟨c.1,ctx.bd.lr0 c.2⟩∈mV0→ψ a=c:=by
  intro a c hc
  have hdiff:(⟨(ψ a-c).1,ctx.bd.lr0 (ψ a-c).2⟩:ctx.bd.V0)∈mV0:=by
   have heq:(⟨(ψ a-c).1,ctx.bd.lr0 (ψ a-c).2⟩:ctx.bd.V0) =
     (a-⟨c.1,ctx.bd.lr0 c.2⟩)-(a-⟨(ψ a).1,ctx.bd.lr0 (ψ a).2⟩):=by
    apply Subtype.ext;change (ψ a).1-c.1=(a.1-c.1)-(a.1-(ψ a).1);ring
   rw[heq];exact mV0.sub_mem hc (hmV0_eq.symm ▸ hψ a)
  exact sub_eq_zero.mp (hKt_zero _ hdiff)
 let ψ_hom:ctx.bd.V0 →+* ctx.bd.Kt:=
  { toFun:=ψ
    map_one':=huniq 1 1 (by
     have h:(1:ctx.bd.V0)-⟨(1:ctx.bd.Kt).1,ctx.bd.lr0 (1:ctx.bd.Kt).2⟩=0:=
      Subtype.ext (sub_self 1)
     rw[h];exact mV0.zero_mem)
    map_mul':=fun x y=>by
     apply huniq (x*y) (ψ x*ψ y)
     have heq:x*y-⟨(ψ x*ψ y).1,ctx.bd.lr0 (ψ x*ψ y).2⟩ =
       (x-⟨(ψ x).1,ctx.bd.lr0 (ψ x).2⟩)*y +
       ⟨(ψ x).1,ctx.bd.lr0 (ψ x).2⟩*(y-⟨(ψ y).1,ctx.bd.lr0 (ψ y).2⟩):=by
      apply Subtype.ext
      change x.1*y.1-(ψ x).1*(ψ y).1=(x.1-(ψ x).1)*y.1+(ψ x).1*(y.1-(ψ y).1)
      ring
     rw[heq]
     exact mV0.add_mem (mV0.mul_mem_right _ (hmV0_eq.symm ▸ hψ x))
      (mV0.mul_mem_left _ (hmV0_eq.symm ▸ hψ y))
    map_zero':=huniq 0 0 (by
     have h:(0:ctx.bd.V0)-⟨(0:ctx.bd.Kt).1,ctx.bd.lr0 (0:ctx.bd.Kt).2⟩=0:=
      Subtype.ext (sub_self 0)
     rw[h];exact mV0.zero_mem)
    map_add':=fun x y=>by
     apply huniq (x+y) (ψ x+ψ y)
     have heq:x+y-⟨(ψ x+ψ y).1,ctx.bd.lr0 (ψ x+ψ y).2⟩ =
       (x-⟨(ψ x).1,ctx.bd.lr0 (ψ x).2⟩)+(y-⟨(ψ y).1,ctx.bd.lr0 (ψ y).2⟩):=by
      apply Subtype.ext
      change x.1+y.1-((ψ x).1+(ψ y).1)=(x.1-(ψ x).1)+(y.1-(ψ y).1)
      ring
     rw[heq]
     exact mV0.add_mem (hmV0_eq.symm ▸ hψ x) (hmV0_eq.symm ▸ hψ y) }
 have huV0_mem:(⟨D.u,ctx.bd.k8s⟩:ctx.bd.V0)∈mV0:=hmV0_eq.symm ▸ Ideal.subset_span rfl
 have hvV0_mem:(⟨D.v,ctx.bd.lrZ ctx.ltQ⟩:ctx.bd.V0)∈mV0:=by
  have ht_Kt:D.t∈ctx.bd.Kt:=ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
  have hveq:(⟨D.v,ctx.bd.lrZ ctx.ltQ⟩:ctx.bd.V0) =
    ⟨D.t,ctx.bd.lr0 ht_Kt⟩*⟨D.u,ctx.bd.k8s⟩:=
   Subtype.ext (div_mul_cancel₀ D.v D.ltN).symm
  rw[hveq];exact mV0.mul_mem_left _ huV0_mem
 have hm0_le_mV0:∀r:ctx.A0,r∈ctx.m0 →
   (⟨r.1,ctx.bd.lrZ (ctx.lsx ▸ k7z ctx.A0 ctx.m0 r.2)⟩:ctx.bd.V0)∈mV0:=by
  intro r hr
  rw[ctx.ltm,Ideal.mem_span_pair] at hr
  obtain⟨p0,q0,hpq0⟩:=hr
  have heq:(⟨r.1,ctx.bd.lrZ (ctx.lsx ▸ k7z ctx.A0 ctx.m0 r.2)⟩:ctx.bd.V0) =
    ⟨p0.1,ctx.bd.lrZ (ctx.lsx ▸ k7z ctx.A0 ctx.m0 p0.2)⟩*⟨D.u,ctx.bd.k8s⟩ +
    ⟨q0.1,ctx.bd.lrZ (ctx.lsx ▸ k7z ctx.A0 ctx.m0 q0.2)⟩ *
     ⟨D.v,ctx.bd.lrZ ctx.ltQ⟩:=
   Subtype.ext (congr_arg Subtype.val hpq0).symm
  rw[heq];exact mV0.add_mem (mV0.mul_mem_left _ huV0_mem) (mV0.mul_mem_left _ hvV0_mem)
 have hmAloc_le_mV0:∀a:ctx.lrM,a∈maximalIdeal ctx.lrM →
   (⟨a.1,ctx.bd.lrZ a.2⟩:ctx.bd.V0)∈mV0:=by
  intro a ha
  obtain⟨r,s,hs_not,ha_eq⟩:=show a.1∈k7A ctx.A0 ctx.m0 from ctx.lsx ▸ a.2
  have hr_m0:r∈ctx.m0:=by
   by_contra hr_not
   exact(IsLocalRing.mem_maximalIdeal a).mp ha (isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/r.1,ctx.lsx ▸ ⟨s,r,hr_not,rfl⟩⟩,Subtype.ext (by
     have hr0:r.1≠0:=fun h0=>hr_not (by rw[show r=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     change a.1*(s.1/r.1)=1;rw[ha_eq];field_simp [hr0,hs0])⟩)
  have hprod:(⟨a.1,ctx.bd.lrZ a.2⟩:ctx.bd.V0) =
    ⟨r.1,ctx.bd.lrZ (ctx.lsx ▸ k7z ctx.A0 ctx.m0 r.2)⟩ *
    ⟨s.1⁻¹,ctx.bd.lrZ (ctx.lsx ▸ ⟨1,s,hs_not,by simp[one_div]⟩)⟩:=Subtype.ext (by
   change a.1=r.1*s.1⁻¹;rw[ha_eq,div_eq_mul_inv])
  rw[hprod];exact mV0.mul_mem_right _ (hm0_le_mV0 r hr_m0)
 refine⟨ψ_hom,fun c=>huniq _ c (by
  have h:(⟨c.1,ctx.bd.lr0 c.2⟩:ctx.bd.V0)-⟨c.1,ctx.bd.lr0 c.2⟩=0:=sub_self _
  rw[h];exact mV0.zero_mem),fun a=> ?_⟩
 let c:C:=φ ⟨a.1,ctx.lsz a.2⟩
 have hsub_M':(⟨a.1,ctx.lsz a.2⟩:ctx.lsl)-algebraMap C ctx.lsl c∈M':=by
  rw[←hφ_ker,RingHom.mem_ker,map_sub,hφ_alg c,sub_self]
 have hsub_mAloc:a-algebraMap C ctx.lrM c∈maximalIdeal ctx.lrM:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  have huR:IsUnit ((Subalgebra.inclusion ctx.lsz) (a-algebraMap C ctx.lrM c)):=
   hu.map (Subalgebra.inclusion ctx.lsz).toRingHom
  have heq:(Subalgebra.inclusion ctx.lsz) (a-algebraMap C ctx.lrM c) =
    ⟨a.1,ctx.lsz a.2⟩-algebraMap C ctx.lsl c:=Subtype.ext rfl
  rw[heq] at huR
  exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hsub_M' huR)
 exact huniq ⟨a.1,ctx.bd.lrZ a.2⟩ (algebraMap C ctx.bd.Kt c) (hmAloc_le_mV0 _ hsub_mAloc)
theorem lt7 (ctx : lse S E S' H' D)
    (M' : Ideal ctx.lsl) [hM'_max : M'.IsMaximal]
    (hqE_le : ctx.qE ≤ M'.comap (Subalgebra.inclusion ctx.lsZ).toRingHom) :
    M' = ctx.M1 := by
  have huR_M' : (⟨D.u, ctx.ltM⟩ : ctx.lsl) ∈ M' := by
    have hu_qE : (⟨D.u, ctx.lsw (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v}))⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.lto ▸ ((k67 E.1 D.ltN).mp (by rw [show k6Q E.1 D.u = 1 from D.ltz]; omega)).2
    exact hqE_le hu_qE
  have hvR_M' : (⟨D.v, ctx.ltT⟩ : ctx.lsl) ∈ M' := by
    have hv_qE : (⟨D.v, ctx.lsw (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v)))⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.lto ▸ ((k67 E.1 D.ltU).mp (by rw [show k6Q E.1 D.v = 1 from D.ltA]; omega)).2
    exact hqE_le hv_qE
  obtain ⟨φ, _, hφ_alg, hφ_ker⟩ := ltY ctx M' huR_M' hvR_M'
  obtain ⟨ψ, _, hψ_Aloc⟩ := ltZ ctx M' φ hφ_ker hφ_alg
  have hcoord_uniq : ∀ (c₁ c₂ : Fin ctx.r → ctx.bd.V0),
      (∑ i, (c₁ i).1 * (ctx.b i).1 = ∑ i, (c₂ i).1 * (ctx.b i).1) → ∀ i, c₁ i = c₂ i := by
    intro c₁ c₂ heq i
    have hzero : ∑ j, ((⟨(c₁ j).1 - (c₂ j).1, ctx.bd.K0.sub_mem (ctx.bd.lr2 (c₁ j).2)
        (ctx.bd.lr2 (c₂ j).2)⟩ : ctx.bd.K0).1) * (ctx.b j).1 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    have hi := ctx.ltk _ hzero i
    exact Subtype.ext (sub_eq_zero.mp (congr_arg Subtype.val hi))
  let coordC0 : ctx.C0 → Fin ctx.r → ctx.bd.V0 := fun x => ((ctx.lsI x.1).mp x.2).choose
  have hcoordC0 : ∀ x : ctx.C0, x.1 = ∑ i, (coordC0 x i).1 * (ctx.b i).1 :=
    fun x => ((ctx.lsI x.1).mp x.2).choose_spec
  let eval_fn : ctx.C0 → ctx.bd.Kt :=
    fun x => ∑ i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))
  have heval_eq : ∀ (x : ctx.C0) (c : Fin ctx.r → ctx.bd.V0),
      x.1 = ∑ i, (c i).1 * (ctx.b i).1 →
      eval_fn x = ∑ i, ψ (c i) * algebraMap C ctx.bd.Kt (φ (ctx.b i)) := by
    intro x c hc
    dsimp only [eval_fn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord_uniq (coordC0 x) c ((hcoordC0 x).symm.trans hc) i]
  have heval_Rnorm : ∀ x : ctx.lsl,
      eval_fn ⟨x.1, ctx.ls4 x.2⟩ = algebraMap C ctx.bd.Kt (φ x) := by
    intro x
    obtain ⟨c, hc⟩ := ctx.lar x
    rw [heval_eq ⟨x.1, ctx.ls4 x.2⟩ (fun i => ⟨(c i).1, ctx.bd.lrZ (c i).2⟩) hc]
    have hx_sum : x = ∑ i, ⟨(c i).1, ctx.lsz (c i).2⟩ * ctx.b i := by
      apply Subtype.ext; change x.1 = (Subalgebra.val ctx.lsl) (∑ i, _)
      rw [map_sum]; exact hc
    rw [hx_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hψ_Aloc (c i), map_mul, map_mul]
  let phiC0 : ctx.C0 →+* ctx.bd.Kt :=
    { toFun := eval_fn
      map_one' := by
        have h1 := heval_Rnorm (1 : ctx.lsl)
        simpa [map_one] using h1
      map_zero' := by
        rw [heval_eq 0 0 (by simp)]
        simp
      map_add' := fun x y => by
        rw [heval_eq (x + y) (coordC0 x + coordC0 y) (by
          change x.1 + y.1 = ∑ i, ((coordC0 x i).1 + (coordC0 y i).1) * (ctx.b i).1
          rw [hcoordC0 x, hcoordC0 y, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring)]
        dsimp only [eval_fn]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, add_mul]
      map_mul' := fun x y => by
        choose m hm using fun i j : Fin ctx.r => ctx.lar (ctx.b i * ctx.b j)
        have hmul_c : (x * y).1 = ∑ k,
            (∑ i, ∑ j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.lrZ (m i j k).2⟩ : ctx.bd.V0).1 *
              (ctx.b k).1 := by
          change x.1 * y.1 = _
          rw [hcoordC0 x, hcoordC0 y]
          calc (∑ i, (coordC0 x i).1 * (ctx.b i).1) * (∑ j, (coordC0 y j).1 * (ctx.b j).1)
              = ∑ i, ∑ j, (coordC0 x i).1 * (coordC0 y j).1 * (ctx.b i * ctx.b j).1 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                  change (coordC0 x i).1 * (ctx.b i).1 * ((coordC0 y j).1 * (ctx.b j).1) =
                    (coordC0 x i).1 * (coordC0 y j).1 * ((ctx.b i).1 * (ctx.b j).1); ring
            _ = ∑ i, ∑ j, ∑ k, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1 * (ctx.b k).1 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hm i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k, (∑ i, ∑ j, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1) * (ctx.b k).1 := by
                conv_lhs => enter [2, i]; rw [Finset.sum_comm]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
            _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1; symm
                change (Subalgebra.val ctx.bd.V0) (∑ i, _) = _
                rw [map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_sum]; rfl
        rw [heval_eq (x * y) _ hmul_c]
        have hm_phi : ∀ i j : Fin ctx.r,
            algebraMap C ctx.bd.Kt (φ (ctx.b i)) * algebraMap C ctx.bd.Kt (φ (ctx.b j)) =
            ∑ k, ψ ⟨(m i j k).1, ctx.bd.lrZ (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)) := by
          intro i j
          have hb_eq : ctx.b i * ctx.b j = ∑ k, ⟨(m i j k).1, ctx.lsz (m i j k).2⟩ * ctx.b k := by
            apply Subtype.ext; change (ctx.b i * ctx.b j).1 = (Subalgebra.val ctx.lsl) (∑ k, _)
            rw [map_sum]; exact hm i j
          rw [← map_mul, ← map_mul, hb_eq, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hψ_Aloc (m i j k), map_mul, map_mul]
        dsimp only [eval_fn]
        calc ∑ k, ψ (∑ i, ∑ j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.lrZ (m i j k).2⟩) *
              algebraMap C ctx.bd.Kt (φ (ctx.b k))
            = ∑ k, ∑ i, ∑ j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                ψ ⟨(m i j k).1, ctx.bd.lrZ (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by simp only [map_mul]
          _ = ∑ i, ∑ j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                (∑ k, ψ ⟨(m i j k).1, ctx.bd.lrZ (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i, ∑ j, (ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
                (ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← hm_phi i j]; ring
          _ = (∑ i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
              (∑ j, ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum] }
  let N' : Ideal ctx.C0 := RingHom.ker phiC0
  have hN'_prime : N'.IsPrime := RingHom.ker_isPrime phiC0
  have hN'_inter : N'.comap (Subalgebra.inclusion ctx.ls4).toRingHom = M' := by
    ext x
    change phiC0 ⟨x.1, ctx.ls4 x.2⟩ = 0 ↔ x ∈ M'
    change eval_fn ⟨x.1, ctx.ls4 x.2⟩ = 0 ↔ x ∈ M'
    rw [heval_Rnorm x, map_eq_zero_iff _ (algebraMap C ctx.bd.Kt).injective, ← hφ_ker]
    rfl
  let : Algebra ctx.C0 ctx.B0 := (Subalgebra.inclusion ctx.lsJ).toRingHom.toAlgebra
  have hC0_B0_int : Algebra.IsIntegral ctx.C0 ctx.B0 := Algebra.isIntegral_def.mpr fun x => by
    obtain ⟨p, hp_mon, hp_ev⟩ := (ctx.lsD x.1).mp x.2
    refine ⟨p.map (Subalgebra.inclusion ctx.ls9).toRingHom, hp_mon.map _, Subtype.ext ?_⟩
    change (Subalgebra.val ctx.B0).toRingHom
      (Polynomial.eval₂ (Subalgebra.inclusion ctx.lsJ).toRingHom x
        (p.map (Subalgebra.inclusion ctx.ls9).toRingHom)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact hp_ev
  have hbot_le : (⊥ : Ideal ctx.B0).under ctx.C0 ≤ N' := by
    intro x hx
    have hx0 : (⟨x.1, ctx.lsJ x.2⟩ : ctx.B0) = 0 := Ideal.mem_bot.mp hx
    have hx0' : x = 0 := Subtype.ext (congr_arg (fun z : ctx.B0 => z.1) hx0)
    rw [hx0']; exact N'.zero_mem
  obtain ⟨w', _, hw'_prime, hw'_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral N' (⊥ : Ideal ctx.B0) hbot_le
  have hw'_ne_bot : w' ≠ ⊥ := by
    intro hbot
    have hu_N' : (⟨D.u, ctx.ls4 ctx.ltM⟩ : ctx.C0) ∈ N' := by
      have : (⟨D.u, ctx.ltM⟩ : ctx.lsl) ∈ N'.comap (Subalgebra.inclusion ctx.ls4).toRingHom :=
        hN'_inter.symm ▸ huR_M'
      exact this
    have hu_w' : (⟨D.u, ctx.lsJ (ctx.ls4 ctx.ltM)⟩ : ctx.B0) ∈ w' := by
      have : (⟨D.u, ctx.ls4 ctx.ltM⟩ : ctx.C0) ∈ w'.under ctx.C0 := hw'_over.symm ▸ hu_N'
      exact this
    rw [hbot, Ideal.mem_bot] at hu_w'
    exact D.ltN (congr_arg Subtype.val hu_w')
  have hqE_le_w' : ctx.qE ≤ w'.comap (Subalgebra.inclusion ctx.lsX).toRingHom := by
    intro x hx
    have hxM' : (⟨x.1, ctx.lsZ x.2⟩ : ctx.lsl) ∈ M' := hqE_le hx
    have hxN' : (⟨x.1, ctx.ls4 (ctx.lsZ x.2)⟩ : ctx.C0) ∈ N' := by
      rw [← hN'_inter] at hxM'; exact hxM'
    have hx_under : (⟨x.1, ctx.ls4 (ctx.lsZ x.2)⟩ : ctx.C0) ∈ w'.under ctx.C0 :=
      hw'_over.symm ▸ hxN'
    exact hx_under
  have hw'_eq_wE : w' = ctx.wE := ctx.ltO w' hw'_ne_bot hqE_le_w'
  ext x
  have h1 : x ∈ M' ↔ (⟨x.1, ctx.ls4 x.2⟩ : ctx.C0) ∈ N' := by
    rw [← hN'_inter]; rfl
  have h2 : (⟨x.1, ctx.ls4 x.2⟩ : ctx.C0) ∈ N' ↔
      (⟨x.1, ctx.lsJ (ctx.ls4 x.2)⟩ : ctx.B0) ∈ w' := by
    rw [← hw'_over]; rfl
  rw [h1, h2, hw'_eq_wE, ctx.ltq, ctx.lsN]
  rfl
theorem ltW(ctx:lse S E S' H' D):ctx.lsj=ctx.R1:=by
 have:ctx.qE.IsPrime:=ctx.ltp.isPrime
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 have:ctx.m0.IsPrime:=ctx.ltn.isPrime
 have hlocOQE:IsLocalRing ctx.lsj:=ctx.lsR ▸ k7G ctx.R0 ctx.qE
 have hlocR1:IsLocalRing ctx.R1:=ctx.ls0
 have hlocAloc:IsLocalRing ctx.lrM:=ctx.lsx ▸ k7G ctx.A0 ctx.m0
 let S_loc:Subalgebra C K:=
  { carrier:={x:K | ∃(a:ctx.lsl)(t:ctx.R0),t∉ctx.qE∧x=a.1/t.1}
    zero_mem':=⟨0,1,fun h1=>ctx.ltp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    one_mem':=⟨1,1,fun h1=>ctx.ltp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    add_mem':=by
     rintro _ _ ⟨a1,t1,ht1,rfl⟩ ⟨a2,t2,ht2,rfl⟩
     have ht10:t1.1≠0:=fun h0=>ht1 (by rw[show t1=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     have ht20:t2.1≠0:=fun h0=>ht2 (by rw[show t2=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     refine⟨a1*⟨t2.1,ctx.lsZ t2.2⟩+a2*⟨t1.1,ctx.lsZ t1.2⟩,
      t1*t2,ctx.ltp.isPrime.mul_notMem ht1 ht2, ?_⟩
     simp only[Subalgebra.coe_add,Subalgebra.coe_mul];field_simp [ht10,ht20]
    mul_mem':=by
     rintro _ _ ⟨a1,t1,ht1,rfl⟩ ⟨a2,t2,ht2,rfl⟩
     exact⟨a1*a2,t1*t2,ctx.ltp.isPrime.mul_notMem ht1 ht2,by simp only[Subalgebra.coe_mul];ring⟩
    algebraMap_mem':=fun c=>⟨algebraMap C ctx.lsl c,1,
     fun h1=>ctx.ltp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩ }
 have hOQE_le_Sloc:ctx.lsj≤S_loc:=by
  rintro x hx
  obtain⟨a,t,ht,rfl⟩:=show x∈k7A ctx.R0 ctx.qE from ctx.lsR ▸ hx
  exact⟨⟨a.1,ctx.lsZ a.2⟩,t,ht,rfl⟩
 have hRnorm_le_Sloc:ctx.lsl≤S_loc:=fun x hx=>
  ⟨⟨x,hx⟩,1,fun h1=>ctx.ltp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
 have hSloc_le_R1:S_loc≤ctx.R1:=by
  rintro x ⟨a,t,ht,rfl⟩
  have ht_notM1:(⟨t.1,ctx.lsZ t.2⟩:ctx.lsl)∉ctx.M1:=fun hm=>
   ht (by rw[ctx.lto];rw[ctx.lsN] at hm;exact hm)
  exact ctx.hR1 ▸ ⟨a,⟨t.1,ctx.lsZ t.2⟩,ht_notM1,rfl⟩
 let:Algebra ctx.lsj S_loc:=(Subalgebra.inclusion hOQE_le_Sloc).toRingHom.toAlgebra
 have hSloc_span:∀x:S_loc, ∃c:Fin ctx.r→ctx.lsj,
   x= ∑i,c i•(⟨(ctx.b i).1,hRnorm_le_Sloc (ctx.b i).2⟩:S_loc):=by
  rintro ⟨x,a,t,ht,rfl⟩
  obtain⟨ca,hca⟩:=ctx.lar a
  refine⟨fun i=>⟨(ca i).1/t.1,by
   rw[div_eq_mul_inv]
   exact ctx.lsj.mul_mem (ctx.lsy (ca i).2)
    (show t.1⁻¹∈ctx.lsj from ctx.lsR ▸ ⟨1,t,ht,by simp[one_div]⟩)⟩, ?_⟩
  apply Subtype.ext
  change a.1/t.1=(Subalgebra.val S_loc) (∑i,_)
  rw[map_sum,hca,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _=>by
   change (ca i).1*(ctx.b i).1*t.1⁻¹=((ca i).1/t.1)*(ctx.b i).1;ring
 have hSloc_fin:Module.Finite ctx.lsj S_loc:=
  ⟨⟨Finset.univ.image (fun i:Fin ctx.r=>
   (⟨(ctx.b i).1,hRnorm_le_Sloc (ctx.b i).2⟩:S_loc)),by
    rw[eq_top_iff];intro x _
    obtain⟨c,rfl⟩:=hSloc_span x
    exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
     (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩⟩
 have hSloc_int_OQE:(Subalgebra.inclusion hOQE_le_Sloc).toRingHom.IsIntegral:=
  fun x=>Algebra.IsIntegral.isIntegral (R:=ctx.lsj) x
 have hR1_le_Sloc:ctx.R1≤S_loc:=by
  intro x hx
  obtain⟨a,s,hs_notM1,rfl⟩:=show x∈k7A ctx.lsl ctx.M1 from ctx.hR1 ▸ hx
  have hs_unit:IsUnit (⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc):=by
   by_contra hnu
   have hne_top:Ideal.span ({(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc)}:Set S_loc)≠ ⊤ :=
    fun htop=>hnu (Ideal.span_singleton_eq_top.mp htop)
   obtain⟨Q,hQ_max,hle_Q⟩:=Ideal.exists_le_maximal _ hne_top
   have hs_Q:(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc)∈Q:=hle_Q (Ideal.subset_span rfl)
   let M':Ideal ctx.lsl:=Q.comap (Subalgebra.inclusion hRnorm_le_Sloc).toRingHom
   have hM'_prime:M'.IsPrime:=Ideal.IsPrime.comap _
   have hQ_OQE_max:(Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom).IsMaximal:=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hSloc_int_OQE Q
   have hQ_OQE_eq:Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom=maximalIdeal ctx.lsj:=
    IsLocalRing.eq_maximalIdeal hQ_OQE_max
   have hM'_Aloc:M'.comap (Subalgebra.inclusion ctx.lsz).toRingHom=maximalIdeal ctx.lrM:=by
    apply le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
    intro r hr
    have hr_mOQE:(⟨r.1,ctx.lsy r.2⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hinvE:r.1⁻¹∈E.1:=by
      have hr0:r.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨r.1,ctx.lsy r.2⟩:ctx.lsj).1=(0:ctx.lsj).1 from h0) ▸ hu)
      obtain⟨w,hw⟩:=hu
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=r.1:=congr_arg Subtype.val hw
      have hwinv:(w⁻¹:ctx.lsjˣ).1.1=r.1⁻¹:=by
       apply mul_left_cancel₀ hr0;rw[mul_inv_cancel₀ hr0, ←h2];exact h1
      rw[←hwinv];exact ctx.lsS (w⁻¹:ctx.lsjˣ).1.2
     have hr_mE:(⟨r.1,ctx.lsS (ctx.lsy r.2)⟩:E.1)∈maximalIdeal E.1:=by
      obtain⟨ra,rs,hrs_not,hr_eq⟩:=show r.1∈k7A ctx.A0 ctx.m0 from ctx.lsx ▸ r.2
      have hra_m0:ra∈ctx.m0:=by
       by_contra hra_not
       exact(IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
        ⟨⟨rs.1/ra.1,ctx.lsx ▸ ⟨rs,ra,hra_not,rfl⟩⟩,Subtype.ext (by
         have hra0:ra.1≠0:=fun h0=>hra_not (by rw[show ra=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
         have hrs0:rs.1≠0:=fun h0=>hrs_not (by rw[show rs=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
         change r.1*(rs.1/ra.1)=1;rw[hr_eq];field_simp [hra0,hrs0])⟩)
      have hra_mE:(⟨ra.1,ctx.lsY (ctx.lsw ra.2)⟩:E.1)∈maximalIdeal E.1:=by
       rw[ctx.ltm,Ideal.mem_span_pair] at hra_m0
       obtain⟨p0,q0,hpq0⟩:=hra_m0
       have hu_mE:(⟨D.u,D.ltK⟩:E.1)∈maximalIdeal E.1:=
        ((k67 E.1 D.ltN).mp (by rw[show k6Q E.1 D.u=1 from D.ltz];omega)).2
       have hv_mE:(⟨D.v,D.ltR⟩:E.1)∈maximalIdeal E.1:=
        ((k67 E.1 D.ltU).mp (by rw[show k6Q E.1 D.v=1 from D.ltA];omega)).2
       have heq:(⟨ra.1,ctx.lsY (ctx.lsw ra.2)⟩:E.1) =
         ⟨p0.1,ctx.lsY (ctx.lsw p0.2)⟩*⟨D.u,D.ltK⟩ +
         ⟨q0.1,ctx.lsY (ctx.lsw q0.2)⟩*⟨D.v,D.ltR⟩:=
        Subtype.ext (congr_arg Subtype.val hpq0).symm
       rw[heq];exact(maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
        ((maximalIdeal E.1).mul_mem_left _ hv_mE)
      have hrs_inv:rs.1⁻¹∈E.1:=ctx.lsS (ctx.lsy (ctx.lsx ▸ ⟨1,rs,hrs_not,by simp[one_div]⟩))
      have hprod:(⟨r.1,ctx.lsS (ctx.lsy r.2)⟩:E.1) =
        ⟨ra.1,ctx.lsY (ctx.lsw ra.2)⟩*⟨rs.1⁻¹,hrs_inv⟩:=
       Subtype.ext (by change r.1=ra.1*rs.1⁻¹;rw[hr_eq,div_eq_mul_inv])
      rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ hra_mE
     have hr0:r.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨r.1,ctx.lsy r.2⟩:ctx.lsj).1=(0:ctx.lsj).1 from h0) ▸ hu)
     have h1_mE:(1:E.1)∈maximalIdeal E.1:=by
      have hprod:(1:E.1)=⟨r.1,ctx.lsS (ctx.lsy r.2)⟩*⟨r.1⁻¹,hinvE⟩:=
       Subtype.ext (mul_inv_cancel₀ hr0).symm
      rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ hr_mE
     exact(maximalIdeal.isMaximal E.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mE isUnit_one)
    rw[←hQ_OQE_eq] at hr_mOQE;exact hr_mOQE
   have hAloc_Rnorm_int:(Subalgebra.inclusion ctx.lsz).toRingHom.IsIntegral:=fun y=>by
    obtain⟨p,hp_mon,hp_ev⟩:=(ctx.ls3 y.1).mp y.2
    refine⟨p,hp_mon,Subtype.ext ?_⟩
    change (Subalgebra.val ctx.lsl).toRingHom
     (Polynomial.eval₂ (Subalgebra.inclusion ctx.lsz).toRingHom y p)=0
    rw[Polynomial.hom_eval₂];exact hp_ev
   have hM'_max:M'.IsMaximal:=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hAloc_Rnorm_int M'
     (hM'_Aloc ▸ maximalIdeal.isMaximal ctx.lrM)
   have hqE_le_M':ctx.qE≤M'.comap (Subalgebra.inclusion ctx.lsZ).toRingHom:=by
    intro r hr
    have hr_mOQE:(⟨r.1,ctx.lsR ▸ k7z ctx.R0 ctx.qE r.2⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hu':IsUnit (⟨r.1,k7z ctx.R0 ctx.qE r.2⟩:k7A ctx.R0 ctx.qE):=
      hu.map (Subalgebra.equivOfEq _ _ ctx.lsR).toRingHom
     exact(k7L ctx.R0 ctx.qE r).mp hr hu'
    rw[←hQ_OQE_eq] at hr_mOQE;exact hr_mOQE
   have hM'_eq:M'=ctx.M1:=lt7 ctx M' hqE_le_M'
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
 let:Algebra ctx.lsj ctx.R1:=(Subalgebra.inclusion ctx.lsT).toRingHom.toAlgebra
 have hR1_fg:(⊤ : Submodule ctx.lsj ctx.R1).FG:=by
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
 let N:Submodule ctx.lsj ctx.R1:=Submodule.span ctx.lsj {(1:ctx.R1)}
 have htop_le:(⊤ : Submodule ctx.lsj ctx.R1)≤N⊔(maximalIdeal ctx.lsj)•(⊤ : Submodule ctx.lsj ctx.R1):=by
  intro x _
  obtain⟨_,hres⟩:=ctx.lsk
  obtain⟨c,hc⟩:=hres x
  rw[Ideal.mem_span_pair] at hc
  obtain⟨p,q,hpq⟩:=hc
  have hu_mOQE:(⟨D.u,ctx.lsy ctx.ltJ⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have huR1:IsUnit (⟨D.u,ctx.ltL⟩:ctx.R1):=hu.map (Subalgebra.inclusion ctx.lsT).toRingHom
   have hu_mR1:(⟨D.u,ctx.ltL⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
    rw[ctx.lsk.1];exact Ideal.subset_span (Set.mem_insert _ _)
   exact(IsLocalRing.mem_maximalIdeal _).mp hu_mR1 huR1
  have hv_mOQE:(⟨D.v,ctx.lsy ctx.ltQ⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hv
   have hvR1:IsUnit (⟨D.v,ctx.ltS⟩:ctx.R1):=hv.map (Subalgebra.inclusion ctx.lsT).toRingHom
   have hv_mR1:(⟨D.v,ctx.ltS⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
    rw[ctx.lsk.1];exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   exact(IsLocalRing.mem_maximalIdeal _).mp hv_mR1 hvR1
  have hx_eq:x=(algebraMap C ctx.lsj c•(1:ctx.R1)) +
    ((⟨D.u,ctx.lsy ctx.ltJ⟩:ctx.lsj)•p +
     (⟨D.v,ctx.lsy ctx.ltQ⟩:ctx.lsj)•q):=by
   apply Subtype.ext
   have h1:p.1*D.u+q.1*D.v=x.1-algebraMap C K c:=congr_arg Subtype.val hpq
   change x.1=algebraMap C K c*1+(D.u*p.1+D.v*q.1)
   linear_combination -h1
  rw[hx_eq]
  refine Submodule.add_mem_sup
   (Submodule.smul_mem N _ (Submodule.subset_span rfl))
   (Submodule.add_mem _ (Submodule.smul_mem_smul hu_mOQE Submodule.mem_top)
    (Submodule.smul_mem_smul hv_mOQE Submodule.mem_top))
 have hIjac:maximalIdeal ctx.lsj≤Ring.jacobson ctx.lsj:=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R:=ctx.lsj)).ge
 have htop_le_N:(⊤ : Submodule ctx.lsj ctx.R1)≤N:=
  Submodule.le_of_le_smul_of_le_jacobson hR1_fg hIjac htop_le
 apply le_antisymm ctx.lsT
 intro x hx
 have hxN:(⟨x,hx⟩:ctx.R1)∈N:=htop_le_N Submodule.mem_top
 rw[Submodule.mem_span_singleton] at hxN
 obtain⟨r,hr⟩:=hxN
 have hval:r.1=x:=by
  have h1:(r•(1:ctx.R1)).1=x:=congr_arg Subtype.val hr
  change r.1*1=x at h1
  simpa using h1
 exact hval ▸ r.2
lemma ltX(ctx:lse S E S' H' D)
  {P:S.toProjModel.k6E}(hPE:P.k7O E):
  ctx.lsj≤P.1:=by
 have:ctx.qE.IsPrime:=ctx.ltp.isPrime
 have hR0_le_P:ctx.R0≤P.1:=by
  rw[ctx.hR0];change Algebra.adjoin C _≤P.1;rw[Algebra.adjoin_le_iff]
  rintro _ ⟨α,rfl⟩
  obtain⟨u0,hu0⟩:=D.ltd P hPE
  have hs0_ne0:S'.coords 0/lqr S P H'≠0:=
   div_ne_zero (S'.k6P 0) (lqs S P H')
  have hu0_inv:(u0⁻¹:P.1ˣ).1.1=(S'.coords 0/lqr S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val u0.mul_inv
   have h2:u0.1.1=S'.coords 0/lqr S P H':=congr_arg Subtype.val hu0
   apply mul_left_cancel₀ hs0_ne0;rw[mul_inv_cancel₀ hs0_ne0, ←h2];exact h1
  have heq:S'.coords α/S'.coords 0=(S'.coords α/lqr S P H')*(u0⁻¹:P.1ˣ).1.1:=by
   rw[hu0_inv];field_simp [lqs S P H',S'.k6P 0]
  dsimp only;rw[heq]
  exact P.1.mul_mem (lrT S P H' (D.lr4 α)) (u0⁻¹:P.1ˣ).1.2
 have hmP_qE:(maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom=ctx.qE:=by
  have hle:ctx.qE≤(maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom:=by
   intro x hx
   rw[ctx.lto] at hx
   change (⟨x.1,hR0_le_P x.2⟩:P.1)∈maximalIdeal P.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have huE:IsUnit (⟨x.1,ctx.lsY x.2⟩:E.1):=hu.map (Subalgebra.inclusion hPE).toRingHom
   exact(IsLocalRing.mem_maximalIdeal _).mp hx huE
  exact(ctx.ltp.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm
 rw[ctx.lsR]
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
theorem lt0(_ctx:lse S E S' H' D):
  ∃C_u:S.toProjModel.gfg,
   C_u≠E∧D.P_u.k7O C_u ∧
   S.k7P C_u D.u=1∧S.k7P C_u D.v=0 ∧
   ∀D':S.toProjModel.gfg,D'≠E→D'≠C_u →
    (∃P:S.toProjModel.k6E,P.k7O D'∧P.k7O E) →
    S.k7P D' D.u=0:=by
 have ha_rel:∀(P:S.toProjModel.k6E) (hPE:P.k7O E),
   let a_P:P.1:=⟨S'.coords 1/(lqr S P H'*(kZy S P E).1),D.ltg P hPE⟩
   a_P≠0∧S.k7P E a_P.1=0 ∧
    ∀D':S.toProjModel.gfg,D'≠E→ P.k7O D'→ S.k7P D' D.u=S.k7P D' a_P.1:=by
  intro P hPE a_P
  have ha0:a_P≠0:=fun h0=>
   div_ne_zero (S'.k6P 1)
    (mul_ne_zero (lqs S P H') (Subtype.coe_ne_coe.mpr (k8x S P E)))
    (congr_arg Subtype.val h0)
  have hord_aE:S.k7P E a_P.1=0:=by
   have h1:=D.lsu
   have hlocH:=lqz S P H' E hPE
   have hlocE:=k8G S P E hPE
   change S.k7P E (S'.coords 1/(lqr S P H'*(kZy S P E).1))=0
   rw[lci S E (S'.k6P 1)
    (mul_ne_zero (lqs S P H') (Subtype.coe_ne_coe.mpr (k8x S P E))),
    lco S E (lqs S P H') (Subtype.coe_ne_coe.mpr (k8x S P E)),
    hlocH,hlocE,h1];omega
  refine⟨ha0,hord_aE,fun D' hD'E hPD'=> ?_⟩
  obtain⟨u0,hu0⟩:=D.ltd P hPE
  have hu0_ord:S.k7P D' (S'.coords 0/lqr S P H')=0:=by
   have huD:IsUnit (⟨u0.1.1,hPD' u0.1.2⟩:D'.1):=u0.isUnit.map (Subalgebra.inclusion hPD').toRingHom
   have hval:S'.coords 0/lqr S P H'=u0.1.1:=(congr_arg Subtype.val hu0).symm
   rw[hval]
   exact(k61 D'.1 (Subtype.coe_ne_coe.mpr u0.ne_zero)).mpr ⟨hPD' u0.1.2,huD⟩
  have hlocE_ord:S.k7P D' (kZy S P E).1=0:=k8F S P hPD' hD'E.symm
  have hdu_eq:D.u=a_P.1*(kZy S P E).1/(S'.coords 0/lqr S P H'):=by
   change S'.coords 1/S'.coords 0 =
    (S'.coords 1/(lqr S P H'*(kZy S P E).1))*(kZy S P E).1 /
     (S'.coords 0/lqr S P H')
   field_simp [S'.k6P 0,lqs S P H',k8A S P E]
  rw[hdu_eq,lci S D'
   (mul_ne_zero (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (k8x S P E)))
   (div_ne_zero (S'.k6P 0) (lqs S P H')),
   lco S D' (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (k8x S P E)),
   hlocE_ord,hu0_ord,add_zero,sub_zero]
 let aPu:D.P_u.1:=⟨S'.coords 1/(lqr S D.P_u H'*(kZy S D.P_u E).1),D.ltg D.P_u D.lsU⟩
 obtain⟨haPu0,haPu_ordE,haPu_D⟩:=ha_rel D.P_u D.lsU
 let T:Finset S.toProjModel.gfg:=
  ((S.k7R (Subtype.coe_ne_coe.mpr haPu0)).toFinset).filter fun D'=>D.P_u.k7O D'
 have hsum1: ∑D'∈T,S.k7P D' aPu.1*(laJ S D.P_u D' E:ℤ)=1:=by
  have h1:=gfq.laK S D.P_u E D.lsU haPu0 haPu_ordE T
   (fun D' hPD' hord=>Finset.mem_filter.mpr
    ⟨(S.k7R (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hord,hPD'⟩)
  rw[D.ltf] at h1
  exact h1.symm
 have hterm_nn:∀D'∈T,0≤S.k7P D' aPu.1*(laJ S D.P_u D' E:ℤ):=fun D' hD'=>by
  have hPD':D.P_u.k7O D':=(Finset.mem_filter.mp hD').2
  have hord_nn:0≤S.k7P D' aPu.1:=
   (k64 D'.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hPD' aPu.2)
  exact mul_nonneg hord_nn (Nat.cast_nonneg _)
 have hex_pos:∃C_u∈T,0<S.k7P C_u aPu.1*(laJ S D.P_u C_u E:ℤ):=by
  by_contra hall;push Not at hall
  have h0: ∑D'∈T,S.k7P D' aPu.1*(laJ S D.P_u D' E:ℤ)=0:=
   Finset.sum_eq_zero fun D' hD'=>le_antisymm (hall D' hD') (hterm_nn D' hD')
  omega
 obtain⟨C_u,hCu_T,hCu_pos⟩:=hex_pos
 have hCu_Pu:D.P_u.k7O C_u:=(Finset.mem_filter.mp hCu_T).2
 have hCu_ne_E:C_u≠E:=fun hEq=>by
  rw[hEq,haPu_ordE,zero_mul] at hCu_pos;omega
 have hCu_term_le1:S.k7P C_u aPu.1*(laJ S D.P_u C_u E:ℤ)≤1:=by
  rw[←hsum1]
  exact Finset.single_le_sum hterm_nn hCu_T
 have hCu_term_eq1:S.k7P C_u aPu.1*(laJ S D.P_u C_u E:ℤ)=1:=by omega
 have hCu_ord_pos:0<S.k7P C_u aPu.1:=by
  have h1:0≤S.k7P C_u aPu.1:=
   (k64 C_u.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hCu_Pu aPu.2)
  by_contra hle;have h0:S.k7P C_u aPu.1=0:=by omega
  rw[h0,zero_mul] at hCu_term_eq1;omega
 have hCu_inter_pos:0<laJ S D.P_u C_u E:=
  (laR S D.P_u hCu_ne_E).mpr ⟨hCu_Pu,D.lsU⟩
 have hCu_ord_a:S.k7P C_u aPu.1=1:=by nlinarith
 have hCu_ord_u:S.k7P C_u D.u=1:=by rw[haPu_D C_u hCu_ne_E hCu_Pu,hCu_ord_a]
 have hCu_ord_v:S.k7P C_u D.v=0:=by
  have hunit2:=D.lth
  have hunit0:=D.ltd D.P_u D.lsU
  obtain⟨w2,hw2⟩:=hunit2
  obtain⟨w0,hw0⟩:=hunit0
  have hw2_ord:S.k7P C_u (S'.coords 2/(lqr S D.P_u H'*(kZy S D.P_u E).1))=0:=by
   have huD:IsUnit (⟨w2.1.1,hCu_Pu w2.1.2⟩:C_u.1):=w2.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
   have hval:S'.coords 2/(lqr S D.P_u H'*(kZy S D.P_u E).1)=w2.1.1:=
    (congr_arg Subtype.val hw2).symm
   rw[hval]
   exact(k61 C_u.1 (Subtype.coe_ne_coe.mpr w2.ne_zero)).mpr ⟨hCu_Pu w2.1.2,huD⟩
  have hw0_ord:S.k7P C_u (S'.coords 0/lqr S D.P_u H')=0:=by
   have huD:IsUnit (⟨w0.1.1,hCu_Pu w0.1.2⟩:C_u.1):=w0.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
   have hval:S'.coords 0/lqr S D.P_u H'=w0.1.1:=(congr_arg Subtype.val hw0).symm
   rw[hval]
   exact(k61 C_u.1 (Subtype.coe_ne_coe.mpr w0.ne_zero)).mpr ⟨hCu_Pu w0.1.2,huD⟩
  have hlocE_ord:S.k7P C_u (kZy S D.P_u E).1=0:=k8F S D.P_u hCu_Pu hCu_ne_E.symm
  have hdv_eq:D.v=(S'.coords 2/(lqr S D.P_u H'*(kZy S D.P_u E).1)) *
    (kZy S D.P_u E).1/(S'.coords 0/lqr S D.P_u H'):=by
   change S'.coords 2/S'.coords 0=_
   field_simp [S'.k6P 0,lqs S D.P_u H',
    k8A S D.P_u E]
  rw[hdv_eq,lci S C_u
   (mul_ne_zero (div_ne_zero (S'.k6P 2)
     (mul_ne_zero (lqs S D.P_u H') (Subtype.coe_ne_coe.mpr (k8x S D.P_u E))))
    (Subtype.coe_ne_coe.mpr (k8x S D.P_u E)))
   (div_ne_zero (S'.k6P 0) (lqs S D.P_u H')),
   lco S C_u (div_ne_zero (S'.k6P 2)
     (mul_ne_zero (lqs S D.P_u H') (Subtype.coe_ne_coe.mpr (k8x S D.P_u E))))
    (Subtype.coe_ne_coe.mpr (k8x S D.P_u E)),
   hw2_ord,hlocE_ord,hw0_ord,add_zero,sub_zero]
 refine⟨C_u,hCu_ne_E,hCu_Pu,hCu_ord_u,hCu_ord_v,fun D' hD'E hD'Cu ⟨P,hPD',hPE⟩=> ?_⟩
 by_cases hPu:P=D.P_u
 · subst hPu
   rw[haPu_D D' hD'E hPD']
   by_cases hD'T:D'∈T
   · have hsum_rest:S.k7P D' aPu.1*(laJ S D.P_u D' E:ℤ) +
       S.k7P C_u aPu.1*(laJ S D.P_u C_u E:ℤ)≤1:=by
      rw[←hsum1]
      have hpair:({D',C_u}:Finset S.toProjModel.gfg)⊆T:=by
       intro X hX;rcases Finset.mem_insert.mp hX with rfl | hX
       · exact hD'T
       · rw[Finset.mem_singleton.mp hX];exact hCu_T
      have hle:=Finset.sum_le_sum_of_subset_of_nonneg hpair (fun X hXT _=>hterm_nn X hXT)
      rw[Finset.sum_pair hD'Cu] at hle;exact hle
     have hD'_nn:0≤S.k7P D' aPu.1*(laJ S D.P_u D' E:ℤ):=hterm_nn D' hD'T
     have hD'_zero:S.k7P D' aPu.1*(laJ S D.P_u D' E:ℤ)=0:=by omega
     have hposI:(0:ℤ)<(laJ S D.P_u D' E:ℤ):=
      Nat.cast_pos.mpr ((laR S D.P_u hD'E).mpr ⟨hPD',D.lsU⟩)
     exact(mul_eq_zero.mp hD'_zero).resolve_right (ne_of_gt hposI)
   · by_contra hne0
     exact hD'T (Finset.mem_filter.mpr ⟨(S.k7R (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hne0,hPD'⟩)
 · obtain⟨haP0,_,haP_D⟩:=ha_rel P hPE
   rw[haP_D D' hD'E hPD']
   obtain⟨w,hw⟩:=D.lte P hPE hPu
   have huD:IsUnit (⟨w.1.1,hPD' w.1.2⟩:D'.1):=w.isUnit.map (Subalgebra.inclusion hPD').toRingHom
   have hval:S'.coords 1/(lqr S P H'*(kZy S P E).1)=w.1.1:=
    (congr_arg Subtype.val hw).symm
   change S.k7P D' (S'.coords 1/(lqr S P H'*(kZy S P E).1))=0
   rw[hval]
   exact(k61 D'.1 (Subtype.coe_ne_coe.mpr w.ne_zero)).mpr ⟨hPD' w.1.2,huD⟩
lemma lt2(ctx:lse S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  have:IsLocalRing ctx.R1:=ctx.ls0
  p< maximalIdeal ctx.R1:=by
 intro hlocR1
 obtain⟨C_u,_,hPu_Cu,hord_u,hord_v,_⟩:=lt0 ctx
 have hR1_le_Cu:ctx.R1≤C_u.1:=
  le_trans (le_trans (ltW ctx).symm.le (ltX ctx D.lsU)) hPu_Cu
 let p_u:Ideal ctx.R1:=(maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
 have hpu_prime:p_u.IsPrime:=Ideal.IsPrime.comap _
 have hpu_ne_bot:p_u≠ ⊥ := fun hbot=>by
  have hu_pu:(⟨D.u,ctx.ltL⟩:ctx.R1)∈p_u:=
   ((k67 C_u.1 D.ltN).mp (by rw[show k6Q C_u.1 D.u=1 from hord_u];omega)).2
  rw[hbot,Ideal.mem_bot] at hu_pu
  exact D.ltN (congr_arg Subtype.val hu_pu)
 have hv_not_pu:(⟨D.v,ctx.ltS⟩:ctx.R1)∉p_u:=by
  intro hv_pu
  have hpos:0<k6Q C_u.1 D.v:=
   (k67 C_u.1 D.ltU).mpr ⟨hR1_le_Cu ctx.ltS,hv_pu⟩
  change 0<S.k7P C_u D.v at hpos;omega
 have hv_max:(⟨D.v,ctx.ltS⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
  rw[ctx.lsk.1];exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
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
private lemma lt1(ctx:lse S E S' H' D):
  IsIntegrallyClosed ctx.R1:=by
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 have:IsIntegrallyClosed ctx.lsl:=ctx.ls2
 let L1:Subalgebra C K:=k7A ctx.lsl ctx.M1
 let:Algebra ctx.lsl L1:=(Subalgebra.inclusion (k7z ctx.lsl ctx.M1)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime L1 ctx.M1:=k7H ctx.lsl ctx.M1
 have hL1_ic:IsIntegrallyClosed L1:=
  isIntegrallyClosed_of_isLocalization (R:=ctx.lsl) (S:=L1)
   ctx.M1.primeCompl ctx.M1.primeCompl_le_nonZeroDivisors
 exact ctx.hR1.symm ▸ hL1_ic
private lemma lt5(ctx:lse S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  IsDiscreteValuationRing (k7A ctx.R1 p) ∧
   IsFractionRing (k7A ctx.R1 p) K:=by
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 have:IsNoetherianRing ctx.lsl:=ctx.ls6
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ k7I ctx.lsl ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=lt1 ctx
 have hR1_frac:IsFractionRing ctx.R1 K:=by
  have:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.k6M 0
  have:ctx.qE.IsPrime:=ctx.ltp.isPrime
  have:IsFractionRing ctx.lsj K:=ctx.lsR ▸ k7F ctx.R0 ctx.qE
  exact(ltW ctx) ▸ this
 let O_p:Subalgebra C K:=k7A ctx.R1 p
 have hOp_local:IsLocalRing O_p:=k7G ctx.R1 p
 have hOp_noeth:IsNoetherianRing O_p:=k7I ctx.R1 p
 have hOp_frac:IsFractionRing O_p K:=k7F ctx.R1 p
 let:Algebra ctx.R1 O_p:=(Subalgebra.inclusion (k7z ctx.R1 p)).toRingHom.toAlgebra
 have hOp_isLoc:IsLocalization.AtPrime O_p p:=k7H ctx.R1 p
 have hOp_ic:IsIntegrallyClosed O_p:=
  isIntegrallyClosed_of_isLocalization (R:=ctx.R1) (S:=O_p) p.primeCompl p.primeCompl_le_nonZeroDivisors
 have hp_ne_bot:p≠ ⊥ := fun hbot=>by
  rw[hbot,Ideal.height_eq_zero_iff.mpr ⟨⟨Ideal.isPrime_bot,le_rfl⟩,fun _ _ _=>bot_le⟩] at hp_ht
  exact zero_ne_one hp_ht
 have hmax_ne_bot:maximalIdeal O_p≠ ⊥ := fun hbot=>by
  obtain⟨a,ha_p,ha0⟩:∃a∈p,a≠0:=by
   by_contra h;push Not at h
   exact hp_ne_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  have ha_max:(⟨a.1,k7z ctx.R1 p a.2⟩:O_p)∈maximalIdeal O_p:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   exact(k7L ctx.R1 p a).mp ha_p
  rw[hbot,Ideal.mem_bot] at ha_max
  exact ha0 (Subtype.ext (congr_arg (fun z:O_p=>z.1) ha_max))
 have hnot_field:¬ IsField O_p:=fun hf=>
  hmax_ne_bot (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
 have huniq_prime:∃! q:Ideal O_p,q≠ ⊥ ∧ q.IsPrime:=by
  refine⟨maximalIdeal O_p,⟨hmax_ne_bot,(maximalIdeal.isMaximal O_p).isPrime⟩, ?_⟩
  rintro q ⟨hq_ne_bot,hq_prime⟩
  let q':Ideal ctx.R1:=q.comap (Subalgebra.inclusion (k7z ctx.R1 p)).toRingHom
  have hq'_prime:q'.IsPrime:=Ideal.IsPrime.comap _
  have hq'_le_p:q'≤p:=fun x hx=>by
   by_contra hx_not
   have hu:IsUnit (⟨x.1,k7z ctx.R1 p x.2⟩:O_p):=
    not_not.mp ((k7L ctx.R1 p x).not.mp hx_not)
   exact hq_prime.ne_top (Ideal.eq_top_of_isUnit_mem q hx hu)
  have hq'_ne_bot:q'≠ ⊥ := fun hbot=>by
   obtain⟨y,hy_q,hy0⟩:∃y∈q,y≠0:=by
    by_contra h;push Not at h
    exact hq_ne_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
   obtain⟨a,s,hs,hy_eq⟩:=y.2
   have ha_q':a∈q':=by
    have hprod:(⟨a.1,k7z ctx.R1 p a.2⟩:O_p) =
      y*⟨s.1,k7z ctx.R1 p s.2⟩:=Subtype.ext (by
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
     change a.1=y.1*s.1;rw[hy_eq,div_mul_cancel₀ _ hs0])
    change (⟨a.1,k7z ctx.R1 p a.2⟩:O_p)∈q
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
  obtain⟨a,s,ha_p,hs_not,hy_eq⟩:=(k7K ctx.R1 p y).mp hy
  have ha_q:(⟨a.1,k7z ctx.R1 p a.2⟩:O_p)∈q:=by
   change a∈q';rw[hq'_eq_p];exact ha_p
  have hs_inv:(⟨s.1⁻¹,⟨1,s,hs_not,by simp[one_div]⟩⟩:O_p) *
    ⟨a.1,k7z ctx.R1 p a.2⟩=y:=Subtype.ext (by
   change s.1⁻¹*a.1=y.1;rw[hy_eq,div_eq_inv_mul])
  rw[←hs_inv];exact q.mul_mem_left _ ha_q
 exact⟨((IsDiscreteValuationRing.TFAE O_p hnot_field).out 4 1).mp
  (show IsIntegrallyClosed O_p∧ ∃! q:Ideal O_p,q≠ ⊥ ∧ q.IsPrime from ⟨hOp_ic,huniq_prime⟩),hOp_frac⟩
theorem lt3(ctx:lse S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  ∃D_p:S.toProjModel.gfg,
   D_p≠E ∧
   k7A ctx.R1 p=D_p.1 ∧
   ∃P:S.toProjModel.k6E,P.k7O D_p∧P.k7O E:=by
 have:ctx.qE.IsPrime:=ctx.ltp.isPrime
 have hlocR1:IsLocalRing ctx.R1:=ctx.ls0
 have hlocOQE:IsLocalRing ctx.lsj:=ctx.lsR ▸ k7G ctx.R0 ctx.qE
 have hp_lt_max:p< maximalIdeal ctx.R1:=lt2 ctx p hp_ht
 let O_p:Subalgebra C K:=k7A ctx.R1 p
 have hOp_local:IsLocalRing O_p:=k7G ctx.R1 p
 obtain⟨hOp_dvr,hOp_frac⟩:=lt5 ctx p hp_ht
 have hR0_le_OQE:ctx.R0≤ctx.lsj:=ctx.lsR ▸ k7z ctx.R0 ctx.qE
 have hR0_le_R1:ctx.R0≤ctx.R1:=le_trans hR0_le_OQE ctx.lsT
 have hR0_le_Op:ctx.R0≤O_p:=le_trans hR0_le_R1 (k7z ctx.R1 p)
 let p0:Ideal ctx.R0:=(maximalIdeal O_p).comap (Subalgebra.inclusion hR0_le_Op).toRingHom
 have hp0_prime:p0.IsPrime:=Ideal.IsPrime.comap _
 have hp0_not_max:¬ p0.IsMaximal:=by
  have hp0_le_qE:p0≤ctx.qE:=by
   intro x hx
   have hx_p:(⟨x.1,hR0_le_R1 x.2⟩:ctx.R1)∈p:=
    (k7L ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp hx)
   have hx_mR1:(⟨x.1,hR0_le_R1 x.2⟩:ctx.R1)∈maximalIdeal ctx.R1:=hp_lt_max.le hx_p
   have hx_mOQE:(⟨x.1,hR0_le_OQE x.2⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    exact(IsLocalRing.mem_maximalIdeal _).mp hx_mR1 (hu.map (Subalgebra.inclusion ctx.lsT).toRingHom)
   exact(k7L ctx.R0 ctx.qE x).mpr
    (fun hu=>(IsLocalRing.mem_maximalIdeal _).mp hx_mOQE
     (hu.map (Subalgebra.equivOfEq _ _ ctx.lsR.symm).toRingHom))
  intro hmax
  have hp0_eq_qE:p0=ctx.qE:=hmax.eq_of_le ctx.ltp.ne_top hp0_le_qE
  apply hp_lt_max.not_ge
  intro y hy
  have hyOQE:y.1∈k7A ctx.R0 ctx.qE:=ctx.lsR ▸ ((ltW ctx).symm ▸ y.2)
  obtain⟨a,s,hs_not,hy_eq⟩:=hyOQE
  have ha_qE:a∈ctx.qE:=by
   by_contra ha_not
   have hy_unit:IsUnit y:=isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/a.1,(ltW ctx) ▸ (ctx.lsR ▸ ⟨s,a,ha_not,rfl⟩)⟩,Subtype.ext (by
     have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     change y.1*(s.1/a.1)=1;rw[hy_eq];field_simp [ha0,hs0])⟩
   exact(IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
  have ha_p:(⟨a.1,hR0_le_R1 a.2⟩:ctx.R1)∈p:=by
   have ha_p0:a∈p0:=hp0_eq_qE.symm ▸ ha_qE
   exact(k7L ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp ha_p0)
  have hprod:y=⟨s.1⁻¹,(ltW ctx) ▸ (ctx.lsR ▸ ⟨1,s,hs_not,by simp[one_div]⟩)⟩ *
    ⟨a.1,hR0_le_R1 a.2⟩:=Subtype.ext (by change y.1=s.1⁻¹*a.1;rw[hy_eq,div_eq_inv_mul])
  rw[hprod];exact p.mul_mem_left _ ha_p
 have hDp_ex:∃D_p:S.toProjModel.gfg,O_p=D_p.1:=by
  rcases S.toProjModel.k7j O_p with ⟨P,hdomP⟩ | ⟨D_p,hdomD⟩
  · exfalso
    have hchart_ex:∃α:Fin (S'.k7N+1),S'.k6K α≤P.1:=by
     by_cases hPE:P.k7O E
     · exact⟨0,ctx.hR0 ▸ le_trans hR0_le_OQE (ltX ctx hPE)⟩
     · obtain⟨α,_,huα⟩:=D.lta P hPE
       obtain⟨uα,huα_eq⟩:=huα
       refine⟨α, ?_⟩
       change Algebra.adjoin C _≤P.1;rw[Algebra.adjoin_le_iff]
       rintro _ ⟨β,rfl⟩
       have hsα0:S'.coords α/lqr S P H'≠0:=
        div_ne_zero (S'.k6P α) (lqs S P H')
       have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/lqr S P H')⁻¹:=by
        have h1:=congr_arg Subtype.val uα.mul_inv
        have h2:uα.1.1=S'.coords α/lqr S P H':=congr_arg Subtype.val huα_eq
        apply mul_left_cancel₀ hsα0;rw[mul_inv_cancel₀ hsα0, ←h2];exact h1
       have heq:S'.coords β/S'.coords α=(S'.coords β/lqr S P H')*(uα⁻¹:P.1ˣ).1.1:=by
        rw[huα_inv];field_simp [lqs S P H',S'.k6P α]
       dsimp only;rw[heq]
       exact P.1.mul_mem (lrT S P H' (D.lr4 β)) (uα⁻¹:P.1ˣ).1.2
    obtain⟨α,hAα_le_P⟩:=hchart_ex
    have hAα_le_Op:S'.k6K α≤O_p:=le_trans hAα_le_P hdomP.1
    let mPα:Ideal (S'.k6K α):=(maximalIdeal P.1).comap (Subalgebra.inclusion hAα_le_P).toRingHom
    have hmPα_max:mPα.IsMaximal:=by
     let evα:S'.k6K α →+* C:=P.ev.toRingHom.comp (Subalgebra.inclusion hAα_le_P).toRingHom
     have hker:RingHom.ker evα=mPα:=by
      ext x;exact P.k7c ⟨x.1,hAα_le_P x.2⟩
     have hsurj:Function.Surjective evα:=fun c=>⟨algebraMap C _ c,by
      change P.ev (algebraMap C P.1 c)=c;exact P.k7b c⟩
     rw[←hker];exact RingHom.ker_isMaximal_of_surjective evα hsurj
    let pα:Ideal (S'.k6K α):=(maximalIdeal O_p).comap (Subalgebra.inclusion hAα_le_Op).toRingHom
    have hpα_prime:pα.IsPrime:=Ideal.IsPrime.comap _
    have hpα_eq_mPα:pα=mPα:=
     (hmPα_max.eq_of_le hpα_prime.ne_top fun x hx=>hdomP.2 ⟨x.1,hAα_le_P x.2⟩ hx).symm
    have hpα_max:pα.IsMaximal:=hpα_eq_mPα ▸ hmPα_max
    have hA0_le_Op:S'.k6K 0≤O_p:=ctx.hR0 ▸ hR0_le_Op
    let p0':Ideal (S'.k6K 0):=(maximalIdeal O_p).comap (Subalgebra.inclusion hA0_le_Op).toRingHom
    have hp0'_prime:p0'.IsPrime:=Ideal.IsPrime.comap _
    have hnot_p0':(⟨S'.coords α/S'.coords 0,S'.k7X α 0⟩:S'.k6K 0)∉p0':=by
     intro hmem
     have h1_mOp:(1:O_p)∈maximalIdeal O_p:=by
      have hprod:(1:O_p) =
        ⟨S'.coords α/S'.coords 0,hA0_le_Op (S'.k7X α 0)⟩ *
        ⟨S'.coords 0/S'.coords α,hAα_le_Op (S'.k7X 0 α)⟩:=Subtype.ext (by
       change (1:K)=(S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)
       field_simp [S'.k6P α,S'.k6P 0])
      rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ hmem
     exact(maximalIdeal.isMaximal O_p).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mOp isUnit_one)
    obtain⟨hle',_,heq_loc⟩:=S'.k7C 0 α p0' hnot_p0'
    have hp0'_loc_le_Op:k7A (S'.k6K 0) p0'≤O_p:=by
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
    have:IsLocalRing (k7A (S'.k6K 0) p0'):=k7G _ p0'
    have:IsLocalRing (k7A (S'.k6K α) pα):=k7G _ pα
    have hdom0:ProjModel.k6G (k7A (S'.k6K 0) p0') O_p:=by
     refine⟨hp0'_loc_le_Op,fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hx_eq⟩:=(k7K _ p0' x).mp hx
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
    have hdomα:ProjModel.k6G (k7A (S'.k6K α) pα) O_p:=by
     have hleα:k7A (S'.k6K α) pα≤O_p:=by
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
     obtain⟨a,s,ha,hs,hx_eq⟩:=(k7K _ pα x).mp hx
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
    have hloc_eq:k7A (S'.k6K 0) p0'=k7A (S'.k6K α) pα:=
     S'.k6O O_p 0 α p0' pα hdom0 hdomα
    have:Algebra.FiniteType C (S'.k6K 0):=S'.k6L 0
    have:Algebra.FiniteType C (S'.k6K α):=S'.k6L α
    have hsurjα:=(ProjModel.k7v (S'.k6K α) pα).mp hpα_max
    have hp0'_max:p0'.IsMaximal:=by
     rw[ProjModel.k7v (S'.k6K 0) p0']
     let eO:=Subalgebra.equivOfEq _ _ hloc_eq
     let eRes:=IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
     intro y
     obtain⟨c,hc⟩:=hsurjα (eRes y)
     refine⟨c,eRes.injective ?_⟩
     rw[←hc]
     exact k7Z eO c
    have hp0_max:p0.IsMaximal:=by
     let eR0:=Subalgebra.equivOfEq _ _ ctx.hR0
     have heq_p:p0=p0'.comap eR0.toRingHom:=by ext x;rfl
     rw[heq_p]
     exact Ideal.comap_isMaximal_of_surjective eR0.toRingHom eR0.surjective
    exact hp0_not_max hp0_max
  · exact⟨D_p,(lsq hdomD).symm⟩
 obtain⟨D_p,hOp_eq_Dp⟩:=hDp_ex
 have hDp_ne_E:D_p≠E:=by
  intro hEq
  have hOp_eq_E:O_p=E.1:=hOp_eq_Dp.trans (congr_arg Subtype.val hEq)
  apply hp_lt_max.not_ge
  intro y hy
  have hy_mE:(⟨y.1,ctx.ls1 y.2⟩:E.1)∈maximalIdeal E.1:=by
   have hy_uv:y∈Ideal.span ({⟨D.u,ctx.ltL⟩,⟨D.v,ctx.ltS⟩}:Set ctx.R1):=
    ctx.lsk.1 ▸ hy
   rw[Ideal.mem_span_pair] at hy_uv
   obtain⟨a,b,hab⟩:=hy_uv
   have hu_mE:(⟨D.u,D.ltK⟩:E.1)∈maximalIdeal E.1:=
    ((k67 E.1 D.ltN).mp (by rw[show k6Q E.1 D.u=1 from D.ltz];omega)).2
   have hv_mE:(⟨D.v,D.ltR⟩:E.1)∈maximalIdeal E.1:=
    ((k67 E.1 D.ltU).mp (by rw[show k6Q E.1 D.v=1 from D.ltA];omega)).2
   have heq:(⟨y.1,ctx.ls1 y.2⟩:E.1) =
     ⟨a.1,ctx.ls1 a.2⟩*⟨D.u,D.ltK⟩+⟨b.1,ctx.ls1 b.2⟩*⟨D.v,D.ltR⟩:=
    Subtype.ext (congr_arg Subtype.val hab).symm
   rw[heq];exact(maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
    ((maximalIdeal E.1).mul_mem_left _ hv_mE)
  exact(k7L ctx.R1 p y).mpr fun hu=>
   (IsLocalRing.mem_maximalIdeal _).mp hy_mE (hu.map (Subalgebra.equivOfEq _ _ hOp_eq_E).toRingHom)
 have hOQE_le_Dp:ctx.lsj≤D_p.1:=
  hOp_eq_Dp ▸ le_trans ctx.lsT (k7z ctx.R1 p)
 let f:ctx.lsj →+* ResidueField D_p.1:=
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
      have hlt0:k6Q D_p.1 x<0:=by
       by_contra hge;exact hxD ((k64 D_p.1 hx).mp (by omega))
      have hpos:0<k6Q D_p.1 x⁻¹:=by rw[k62];omega
      obtain⟨hxinvD,hxinv_m⟩:=(k67 D_p.1 (inv_ne_zero hx)).mp hpos
      exact⟨hxinvD,by rw[(IsLocalRing.residue_eq_zero_iff _).mpr hxinv_m];exact V_L.zero_mem⟩
 have hC_W:∀c:C,algebraMap C K c∈W_comp:=fun c=>
  ⟨D_p.1.algebraMap_mem c,hV_L (algebraMap C ctx.lsj c)⟩
 have hW_le_Dp:∀x:K,x∈W_comp→x∈D_p.1:=fun _ hx=>hx.1
 have hW_ne_Dp:¬ (∀x:K,x∈D_p.1→x∈W_comp):=by
  intro hall
  obtain⟨z,hz_max,hz_notp⟩:∃z:ctx.R1,z∈maximalIdeal ctx.R1∧z∉p:=by
   by_contra h;push Not at h
   exact hp_lt_max.not_ge fun z hz=>by
    by_contra hz_not;exact hz_not (h z hz)
  have hz_OQE:z.1∈ctx.lsj:=(ltW ctx).symm ▸ z.2
  have hz_mOQE:(⟨z.1,hz_OQE⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   exact(IsLocalRing.mem_maximalIdeal z).mp hz_max (hu.map (Subalgebra.inclusion ctx.lsT).toRingHom)
  have hfz_mVL:(⟨f ⟨z.1,hz_OQE⟩,hV_L ⟨z.1,hz_OQE⟩⟩:V_L)∈maximalIdeal V_L:=
   (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
    (IsLocalRing.mem_maximalIdeal _).mp hz_mOQE (hloc_L.map_nonunit _ hu)
  have hz_uDp:IsUnit (⟨z.1,hOQE_le_Dp hz_OQE⟩:D_p.1):=by
   have hz_uOp:IsUnit (⟨z.1,k7z ctx.R1 p z.2⟩:O_p):=
    not_not.mp ((k7L ctx.R1 p z).not.mp hz_notp)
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
  S.toProjModel.k7k W_comp hC_W
 have hq_ne_bot:q≠ ⊥ := hq_ne_bot_fn hW_ne_top
 have hq_max:q.IsMaximal:=by
  by_contra hnot_max
  let D':S.toProjModel.gfg:=⟨k7A (S.k6K j) q,j,q,hq_prime,hq_ne_bot,hnot_max,rfl⟩
  have:IsDiscreteValuationRing D'.1:=k6J.gfg.instIsDiscreteValuationRing S D'
  have:IsLocalRing D'.1:=inferInstance
  have:IsFractionRing D'.1 K:=ProjModel.gfg.instIsFractionRing D'
  have hD'_le_Dp:D'.1≤D_p.1:=fun x hx=>hW_le_Dp x (hdomW.1 hx)
  have hD'_eq_Dp:D'.1=D_p.1:=by
   have hdom':ProjModel.k6G D'.1 D_p.1:=by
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
    have hx_pos:0<k6Q D'.1 x.1:=(k67 D'.1 hx0).mpr ⟨x.2,hx⟩
    obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D_p.1
    have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
    let n:ℕ:=(-k6Q D'.1 ϖ.1⁻¹).toNat
    have hmul_D':x.1^n*ϖ.1⁻¹∈D'.1:=by
     have hord_nn:0≤k6Q D'.1 (x.1^n*ϖ.1⁻¹):=by
      rw[k63 D'.1 (pow_ne_zero n hx0) (inv_ne_zero hϖ0)]
      have hpow:k6Q D'.1 (x.1^n)=(n:ℤ)*k6Q D'.1 x.1:=by
       induction n with
       | zero=>simp[k66]
       | succ k ih=>rw[pow_succ,k63 D'.1 (pow_ne_zero k hx0) hx0,ih];push_cast;ring
      have hn_ge: -k6Q D'.1 ϖ.1⁻¹≤(n:ℤ):=Int.self_le_toNat _
      have hn_nn:(0:ℤ)≤(n:ℤ):=Int.natCast_nonneg n
      rw[hpow];nlinarith
     exact(k64 D'.1 (mul_ne_zero (pow_ne_zero n hx0) (inv_ne_zero hϖ0))).mp hord_nn
    have hϖinv_Dp:ϖ.1⁻¹∈D_p.1:=by
     have heq:ϖ.1⁻¹=(x.1⁻¹)^n*(x.1^n*ϖ.1⁻¹):=by
      rw[inv_pow, ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n hx0),one_mul]
     rw[heq];exact D_p.1.mul_mem (D_p.1.pow_mem hxinv_Dp n) (hD'_le_Dp hmul_D')
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hϖinv_Dp⟩,Subtype.ext (mul_inv_cancel₀ hϖ0)⟩)
   exact lsq hdom'
  exact hW_ne_Dp fun x hx=>hdomW.1 (show x∈D'.1 from hD'_eq_Dp.symm ▸ hx)
 let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) q,j,q,hq_max,rfl⟩
 have hPDp:P.k7O D_p:=fun x hx=>hW_le_Dp x (hdomW.1 hx)
 have hPE:P.k7O E:=by
  by_contra hnotE
  obtain⟨α,hα0,huα⟩:=D.lta P hnotE
  obtain⟨uα,huα_eq⟩:=huα
  have hsα0:S'.coords α/lqr S P H'≠0:=
   div_ne_zero (S'.k6P α) (lqs S P H')
  have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/lqr S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val uα.mul_inv
   have h2:uα.1.1=S'.coords α/lqr S P H':=congr_arg Subtype.val huα_eq
   apply mul_left_cancel₀ hsα0;rw[mul_inv_cancel₀ hsα0, ←h2];exact h1
  have hinv_P:S'.coords 0/S'.coords α∈P.1:=by
   have heq:S'.coords 0/S'.coords α=(S'.coords 0/lqr S P H')*(uα⁻¹:P.1ˣ).1.1:=by
    rw[huα_inv];field_simp [lqs S P H',S'.k6P α]
   rw[heq]
   exact P.1.mul_mem (lrT S P H' (D.lr4 0)) (uα⁻¹:P.1ˣ).1.2
  have hinv_W:S'.coords 0/S'.coords α∈W_comp:=hdomW.1 hinv_P
  have hratio_qE:(⟨S'.coords α/S'.coords 0,ctx.hR0 ▸ S'.k7X α 0⟩:ctx.R0)∈ctx.qE:=by
   have hpos:0<S.k7P E (S'.coords α/S'.coords 0):=by
    rw[lci S E (S'.k6P α) (S'.k6P 0),D.lst]
    have:=D.ltc α hα0;omega
   exact ctx.lto ▸ ((k67 E.1 (div_ne_zero (S'.k6P α) (S'.k6P 0))).mp hpos).2
  have hratio_mOQE:(⟨S'.coords α/S'.coords 0,
    hR0_le_OQE (ctx.hR0 ▸ S'.k7X α 0)⟩:ctx.lsj)∈maximalIdeal ctx.lsj:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   exact(k7L ctx.R0 ctx.qE _).mp hratio_qE
    (hu.map (Subalgebra.equivOfEq _ _ ctx.lsR).toRingHom)
  have hratio_mVL:(⟨f ⟨S'.coords α/S'.coords 0,hR0_le_OQE (ctx.hR0 ▸ S'.k7X α 0)⟩,
    hV_L _⟩:V_L)∈maximalIdeal V_L:=
   (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
    (IsLocalRing.mem_maximalIdeal _).mp hratio_mOQE (hloc_L.map_nonunit _ hu)
  have hprod_VL:(⟨f ⟨S'.coords α/S'.coords 0,hR0_le_OQE (ctx.hR0 ▸ S'.k7X α 0)⟩,
    hV_L _⟩:V_L)*⟨IsLocalRing.residue D_p.1 ⟨S'.coords 0/S'.coords α,hinv_W.1⟩,hinv_W.2⟩=1:=by
   apply Subtype.ext
   change IsLocalRing.residue D_p.1 ⟨S'.coords α/S'.coords 0,_⟩ *
    IsLocalRing.residue D_p.1 ⟨S'.coords 0/S'.coords α,hinv_W.1⟩=1
   rw[←map_mul]
   have h1:(⟨S'.coords α/S'.coords 0,hOQE_le_Dp (hR0_le_OQE (ctx.hR0 ▸ S'.k7X α 0))⟩:D_p.1) *
     ⟨S'.coords 0/S'.coords α,hinv_W.1⟩=1:=Subtype.ext (by
    change (S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)=1
    field_simp [S'.k6P α,S'.k6P 0])
   rw[h1,map_one]
  exact(IsLocalRing.mem_maximalIdeal _).mp hratio_mVL (isUnit_iff_exists_inv.mpr ⟨_,hprod_VL⟩)
 exact⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩
theorem lt4(ctx:lse S E S' H' D):
  k4s ctx.lsj:=by
 have hOQE_eq:ctx.lsj=ctx.R1:=ltW ctx
 suffices hR1_sm:k4s ctx.R1 from
  k4s.of_ringEquiv (Subalgebra.equivOfEq _ _ hOQE_eq.symm).toRingEquiv
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 have:IsNoetherianRing ctx.lsl:=ctx.ls6
 have:IsIntegrallyClosed ctx.lsl:=ctx.ls2
 have hR1_local:IsLocalRing ctx.R1:=ctx.ls0
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ k7I ctx.lsl ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=lt1 ctx
 obtain⟨C_u,hCu_ne_E,hPu_Cu,hord_u,hord_v,hord_other⟩:=lt0 ctx
 have hR1_le_Cu:ctx.R1≤C_u.1:=
  le_trans (le_trans hOQE_eq.symm.le (ltX ctx D.lsU)) hPu_Cu
 let u1:ctx.R1:=⟨D.u,ctx.ltL⟩
 let v1:ctx.R1:=⟨D.v,ctx.ltS⟩
 have hu1_ne0:u1≠0:=fun h0=>D.ltN (congr_arg Subtype.val h0)
 let p_u:Ideal ctx.R1:=(maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
 have hpu_prime:p_u.IsPrime:=Ideal.IsPrime.comap _
 have hspan_u_eq:Ideal.span ({u1}:Set ctx.R1)=p_u:=by
  apply le_antisymm
  · rw[Ideal.span_singleton_le_iff_mem]
    exact((k67 C_u.1 D.ltN).mp (by rw[show k6Q C_u.1 D.u=1 from hord_u];omega)).2
  · intro x hx_pu
    refine k4t.k4M hu1_ne0 ?_
    intro p hp_prime hp_ht
    obtain⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩:=
     lt3 ctx p hp_ht
    have hdiv_Dp:x.1/D.u∈D_p.1:=by
     by_cases hx0:x.1=0
     · rw[hx0,zero_div];exact D_p.1.zero_mem
     · refine(k64 D_p.1 (div_ne_zero hx0 D.ltN)).mp ?_
       rw[k6Z D_p.1 hx0 D.ltN]
       by_cases hEq:D_p=C_u
       · rw[hEq]
         have hx_pos:0<k6Q C_u.1 x.1:=(k67 C_u.1 hx0).mpr ⟨hR1_le_Cu x.2,hx_pu⟩
         rw[show k6Q C_u.1 D.u=1 from hord_u];omega
       · have hu_zero:k6Q D_p.1 D.u=0:=hord_other D_p hDp_ne_E hEq ⟨P,hPDp,hPE⟩
         have hx_nn:0≤k6Q D_p.1 x.1:=
          (k64 D_p.1 hx0).mpr (hOp_eq_Dp ▸ k7z ctx.R1 p x.2)
         omega
    obtain⟨a,s,hs_not,hdiv_eq⟩:=show x.1/D.u∈k7A ctx.R1 p from hOp_eq_Dp.symm ▸ hdiv_Dp
    refine⟨s,hs_not,Ideal.mem_span_singleton.mpr ⟨a,Subtype.ext ?_⟩⟩
    have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
    change s.1*x.1=D.u*a.1
    have h1:=congr_arg (· * (D.u*s.1)) hdiv_eq
    field_simp [D.ltN,hs0] at h1
    linear_combination h1
 have hspan_u_prime:(Ideal.span ({u1}:Set ctx.R1)).IsPrime:=hspan_u_eq ▸ hpu_prime
 let Q:=ctx.R1 ⧸ Ideal.span ({u1}:Set ctx.R1)
 have hQ_dom:IsDomain Q:=(Ideal.Quotient.isDomain_iff_prime _).mpr hspan_u_prime
 have hQ_noeth:IsNoetherianRing Q:=isNoetherianRing_of_surjective ctx.R1 Q _ Ideal.Quotient.mk_surjective
 have hQ_local:IsLocalRing Q:=IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
 have hv_not_u:v1∉Ideal.span ({u1}:Set ctx.R1):=by
  rw[hspan_u_eq]
  intro hv_pu
  have hpos:0<k6Q C_u.1 D.v:=(k67 C_u.1 D.ltU).mpr ⟨hR1_le_Cu ctx.ltS,hv_pu⟩
  change 0<S.k7P C_u D.v at hpos;omega
 have hmaxQ:maximalIdeal Q=Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)) v1}:Set Q):=by
  have h1:=IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)))
   Ideal.Quotient.mk_surjective
  rw[←h1,ctx.lsk.1,Ideal.map_span]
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
 exact⟨⟨u1,v1,hu1_ne0,ctx.lsk.1,hQ_dom,hQ_dvr⟩⟩
theorem lt6(ctx:lse S E S' H' D)
  {f:K}
  (hf:∀D':S.toProjModel.gfg,D'≠E →
   (∃P:S.toProjModel.k6E,P.k7O D'∧P.k7O E)→0≤S.k7P D' f):
  f∈ctx.lsj:=by
 rw[ltW ctx]
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 have:ctx.qE.IsPrime:=ctx.ltp.isPrime
 have:IsNoetherianRing ctx.lsl:=ctx.ls6
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ k7I ctx.lsl ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=lt1 ctx
 have hR1_frac:IsFractionRing ctx.R1 K:=by
  have:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.k6M 0
  have:IsFractionRing ctx.lsj K:=ctx.lsR ▸ k7F ctx.R0 ctx.qE
  exact(ltW ctx) ▸ this
 obtain⟨⟨x,y⟩,hxy⟩:=IsLocalization.surj (nonZeroDivisors ctx.R1) f
 have hy0:y.1≠0:=nonZeroDivisors.ne_zero y.2
 have hy10:y.1.1≠0:=Subtype.coe_ne_coe.mpr hy0
 have hf_eq:f=x.1/y.1.1:=eq_div_of_mul_eq hy10 hxy
 have hx_dvd:x∈Ideal.span ({y.1}:Set ctx.R1):=by
  refine k4t.k4M hy0 ?_
  intro p hp_prime hp_ht
  obtain⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩:=
   lt3 ctx p hp_ht
  have hf_Dp:f∈D_p.1:=by
   by_cases hf0:f=0
   · rw[hf0];exact D_p.1.zero_mem
   · exact(k64 D_p.1 hf0).mp (hf D_p hDp_ne_E ⟨P,hPDp,hPE⟩)
  obtain⟨a,s,hs_not,hfas⟩:=show f∈k7A ctx.R1 p from hOp_eq_Dp.symm ▸ hf_Dp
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
end ltV
