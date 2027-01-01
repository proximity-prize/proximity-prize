import ProximityPrize.SubmissionLower.Sky049
import ProximityPrize.SubmissionLower.North050
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.Sky013
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPinLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{g:Decoders}{s:K}{c:Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem constants_aux(p:ℕ)[CharP BaseField p][ExpChar BaseField p](bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad:=by
 let:Infinite BaseField:=Infinite.of_injective (algebraMap (Polynomial L) BaseField)
  (IsFractionRing.injective _ _)
 let f:BaseField→Ω:=fun b=>j (b^p)
 have hi:Function.Injective f:=(j).injective.comp (frobenius_inj BaseField p)
 obtain⟨b,hb⟩:=Infinite.exists_notMem_finset (bad.preimage f hi.injOn)
 exact⟨b^p,by rw[dX_pow,CharP.cast_eq_zero BaseField p,zero_mul,zero_mul],
  fun h=>hb (mem_preimage.mpr h)⟩
theorem constants(bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad:=constants_aux p7000 bad
private theorem lifted_generic(g:Decoders)(s z:K)(u:BaseField)(b:Ω)(n:ℕ):
  let y:Fin 5→Ω:=fun i=>j (coords (liftPoly (g z)) (algebraMap K L (z-s)) n i)
  lifted g s z u b= ![y 0,y 1,y 2,j u,b]:=rfl
theorem lifted_point(g:Decoders)(s z:K)(u:BaseField)(b:Ω):
  lifted g s z u b= ![point g s z 0,point g s z 1,point g s z 2,j u,b]:=
  lifted_generic g s z u b p7000
theorem pin_above(hp:Parent P false)(q:PlaneLaw P F i)
  (hx:planeX F<p7000)(hb:1≤planeB F)(hg:Geo.Packet g s t h)
  (ht:Tuning c h)(hs:Γ⊆t)(hz:On g s P Γ)(bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad∧ ∃Λ:Finset K,Λ⊆Γ ∧
   Γ.card≤Λ.card+546500*(planeX F)^2 ∧
   ∀z∈Λ, ∃b:Ω,lifted g s z u b∈zeroLocus Ω P:=by
 let ok:K→ Prop:=fun z=>aeval (point g s z) (fromJet (topS F))≠0
 let Λ:=Γ.filter ok
 let holes:=Λ.biUnion fun z=>(topPoly F (point g s z)).roots.toFinset
 obtain⟨u,hu,ha⟩:=constants (bad ∪ holes)
 refine⟨u,hu,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx'⟩:=topS_clean q
   have hc:=static_plane_count hg ht
    (show Γ.filter (fun z=> ¬ok z)⊆t from (filter_subset ..).trans hs)
    hn hw (fixed_jet _) (hx'.trans_lt hx) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ.filter fun z=> ¬ok z).card≤546500*(planeX F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨h',hm⟩:=mem_filter.mp h
 simp only[lifted_point]
 refine q.free_choice hp hb (hz z h') ?_
 intro he
 have ht':=(Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g s z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{g:Decoders}{s:K}{c:Dual.Phase}{D:System}{M:ℚ}
local notation "B₁" => frame 1 1
/- IrisPinCurve -/
section
theorem pair_match(hx:Agrees x g s Γ){z:K}(hz:z∈Γ)(f:PairRing):
  aeval (point g s z) (fromPair f)=aeval (x z) (fromPair f):=by
 have he:x z ∘ pairVar=point g s z ∘ pairVar:=by
  ext i
  fin_cases i
  · exact congrFun (hx z hz) 0
  exact congrFun (hx z hz) 1
 rw[fromPair,aeval_rename,aeval_rename,he]
theorem one_price(hp:P.IsPrime)(hd:dim P=1)(hD:Good D)(ha:Ample D):
  1≤ mixed P [D]:=by
 have hh:0<deg P D:=deg_positive hp.ne_top hD ha
 rw[deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
 have hcast:(0:ℤ)<symbol P [D]:=by exact_mod_cast hh
 unfold mixed
 exact_mod_cast (show(1:ℤ)≤ symbol P [D] by omega)
theorem curve_bound(hp:P.IsPrime)(hd:dim P=1)(hD:Good D)(ha:Ample D)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hx:Agrees x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hm:mixed P [B₁]≤M)(hM:M<p7000):
  (Γ.card:ℚ)≤(546500*M)*mixed P [B₁]+mixed P [D]:=by
 have h₀:=one_price hp hd hD ha
 have h₁:=mixed_nonneg (proper1 (frame_good 1 1)) hd.le
 by_cases hu:Nonconstant P 0
 · obtain⟨f,hf,he,hl⟩:=pair_equation hp hd (Or.inl hu)
   have h₂:planeX (fromPair f)<p7000:=Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
   have hh:=static_plane_count hg ht hs hf (pair_excludes f 2 le_rfl)
    ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ h₂ (fun z h=>by
     rw[pair_match hx h];exact hz z h _ he)
   apply hh.trans
   rw[mul_assoc 546500 M,sq]
   exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
    ((by norm_num:(0:ℚ)≤1).trans h₀)
 obtain⟨a,hv⟩:=not_forall_not.mp hu
 have he (z) (h:z∈Γ):point g s z 0=a:=by
  have hh:=hz z h _ hv
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
  exact(show x z 0=point g s z 0 from congrFun (hx z h) 0).symm.trans hh
 obtain⟨r,B,V,Y₀,b,q,_⟩:=hg
 have hc:Γ.card≤1:=Finset.card_le_one.mpr fun z h y hy=>
  q.inj (hs h) (hs hy) (embed_injective ((he z h).trans (he y hy).symm))
 exact(show(Γ.card:ℚ)≤1 by exact_mod_cast hc).trans
  (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end
section
variable{L:List (Ideal R)}{A:System}{u:Ω}
/- IrisPinCuts -/
section
theorem exceptional(hp:Parent P false)(hF:F∉P)(hL:Divisor P F 2 L)
  (hA:Good A)(hf:F∈A)(hD:Good D)(ha:Ample D)(hM:M<p7000)
  (hm:mixed P [A,S,B₁]≤M)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C u∉J)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hx:Agrees x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hu:∀z∈Γ,x z 3=u)(he:∀z∈Γ,aeval (x z) F=0):
  (Γ.card:ℚ)≤546500*M^2+mixed P [A,S,D]:=by
 have hl:=(proper1 (frame_good 1 1)).cons S_good
 have hr:=(proper1 hD).cons S_good
 have hn:=(mixed_nonneg (hl.cons hA) hp.size.le).trans hm
 have hb:0≤546500*M:=mul_nonneg (by norm_num) hn
 refine le_trans ?_ (add_le_add (show 546500*M*mixed P [A,S,B₁]≤546500*M^2 by
  rw[sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
 apply slice_list hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
 intro J hj hJ hd hm' Λ hs' hz'
 obtain⟨K',hk'⟩:=proper_cut (n:=1) hJ (hk J hj hJ) hd
 have hv (z) (h:z∈Λ):aeval (x z) (MvPolynomial.X 3-C u)=0:=by
  rw[map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
 apply slice_list hJ hd (hk J hj hJ) hk' S_good (slicing_mem u)
  (proper1 (frame_good 1 1)) rfl (proper1 hD) rfl hb hm' hz' hv
 intro W _ hw hd' hh Λ' hΛ' he'
 exact curve_bound hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
  (fun _ h=>hx _ (hs' (hΛ' h))) he' hh hM
end
section
variable{d:ℕ}{H:Raw}
/- IrisPinWeights -/
section
def testBox(F:R):=slab (planeX F) (planeY F) (planeA F) (planeB F)
def screen(F:R):=tile slots (planeX F) (planeY F) (pins F) 2
theorem test_good(F:R):Good (testBox F):=slab_good ..
theorem screen_good(F:R):Good (screen F):=box_good ..
theorem screen_ample(q:PlaneLaw P F d)(hy:1≤planeY F)(hb:1≤planeB F):
  Ample (screen F):=by
 have hx:=hy.trans q.xy
 have hh:∀i,0<2*pins F i:=by
  intro i
  fin_cases i
  · change 0<2*(planeA F+1)
    omega
  change 0<2*planeB F
  omega
 exact ample_coords (box_one slots) (box_X slots hh (by omega) (by omega))
theorem test_le(q:PlaneLaw P F d):testBox F≤ screen F:=by
 have he:=slab_budget q.xy (le_refl _) (planeA F) (planeB F)
 apply he.trans
 rw[screen,tile_box,budget,←mul_assoc]
 apply mul_le_mul' _ _
 · apply mul_le_mul' (frame_order (by omega) (by omega))
   exact pow_le_pow_right' (Submodule.one_le.mpr S_good.1) (show planeA F≤2*pins F 0 by change _≤2*(planeA F+1);omega)
 exact pow_le_pow_right' (Submodule.one_le.mpr T_good.1) (show planeB F≤2*pins F 1 by change _≤2*planeB F;omega)
theorem test_weight(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(hd:d=1):
  mixed P [testBox F,S,B₁]=2*planeX F*(planeB F:ℚ):=by
 have hh:mixed P [S,B₁,S]=0:=pair_seed hp (frame_good ..)
 have hu:mixed P [testBox F,S,B₁]=mixed P [testBox F,B₁,S]:=
  (rotate3 hp.size.le (test_good F) S_good (frame_good ..)).trans
   (three_swap hp.size S_good (frame_good ..) (test_good F) |>.trans
    (rotate3 hp.size.le (test_good F) (frame_good ..) S_good).symm)
 rw[hu,testBox,slab_mixed ((proper1 S_good).cons (frame_good 1 1)) hp.size.le q.xy,
  (plane_widths hp.prime hp.size hv).1,q.first,hh,
  rotate3 hp.size.le T_good (frame_good 1 1) S_good,q.total,hd,Nat.cast_one]
 ring
end
/- IrisPinPartial -/
section
theorem test_partial(q:PlaneLaw P F d)(l:Lift F H)(i:Fin 5):
  includeRaw (pderiv i H)∈testBox F:=by
 refine Fits.occurs ?_
 intro m hm
 have hu:=l.fits q.free _ (support_partial hm)
 simp only[Finsupp.add_apply] at hu
 omega
theorem test_slope(q:PlaneLaw P F d)(l:Lift F H):
  includeRaw (Flow.slope H)∈testBox F:=by
 rw[Flow.slope,two_mul,map_add]
 exact(testBox F).add_mem (test_partial q l 1) (test_partial q l 1)
theorem pure_last(q:PlaneLaw P F d)(v:InGraph P F H)
  (hb:0<planeB F)(hl:planeB F<p7000):includeRaw (pderiv 4 H)∉P:=by
 obtain⟨a,ha,he⟩:=v.lift.proportional v.proportional
 have h₁:degreeOf 4 (includeRaw H)=planeB F:=by
  rw[he,degreeOf_mul_eq (by simpa using ha) q.prime.ne_zero,degreeOf_C,zero_add];rfl
 have h₀:pderiv 4 (includeRaw H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nat_ne hb hl)
 have hw:degreeOf 2 (pderiv 4 (includeRaw H))=0:=
  Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans ((raw_var 2 H).trans v.graph.free).le)
 rw[show includeRaw (pderiv 4 H)=pderiv 4 (includeRaw H) by rw[includeRaw,pderiv_map]]
 intro h
 have ht:=(var_dvd 4 ((q.test _ hw).mp h) h₀).trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at ht
 exact(Nat.sub_lt hb (by decide:0<1)).not_ge ht
theorem graph_one(hp:Parent P false)(q:PlaneLaw P F d)
  (v:InGraph P F H)(hy:0<planeY F):d=1:=
 q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy) v.graph.law v.graph.live
end
section
variable{r:BaseField}{b:K→Ω}{Q:R}
local notation "j" => algebraMap BaseField Ω
/- IrisPinRates -/
section
theorem agrees(g:Decoders)(s:K)(r:BaseField)(b:K→Ω)(Γ:Finset K):
  Agrees (fun z=>lifted g s z r (b z)) g s Γ:=by
 intro z hz
 simp only[lifted_point]
 ext i;fin_cases i<;>rfl
theorem main_rate(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:0<planeY F)(hb:0<planeB F)(hr:dX r=0)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hz:∀z∈Γ,lifted g s z r (b z)∈zeroLocus Ω P)
  (h₀:∀z∈Γ,read (lifted g s z r (b z)) (pderiv 4 H)≠0)
  (h₁:∀z∈Γ,read (lifted g s z r (b z)) (Flow.slope H)≠0):
  (Γ.card:ℚ)≤65611^2*mixed P [S,screen F,screen F]:=by
 have ha (i:Fin 2):0<pins F i:=by
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 apply slice_main hp (screen_good F) (c:=j r) (fun _ _=>rfl) hz
 intro J hJ hd
 exact(graph_speed q v.lift hy).mass (fun i=> .inl (ha i)) hJ hd hg ht.high hs
  ((agrees g s r b Γ).inj hg hs) (fun z h i hi=>lift_sample v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem exception_rate(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)(hy:0<planeY F)(hb:0<planeB F)
  (hM:2*planeX F*(planeB F:ℚ)<p7000)
  (hQ:Q∉P)(hL:Divisor P Q 2 L)(hf:Q∈testBox F)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C (j r)∉J)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hz:∀z∈Γ,lifted g s z r (b z)∈zeroLocus Ω P)
  (he:∀z∈Γ,aeval (lifted g s z r (b z)) Q=0):
  (Γ.card:ℚ)≤546500*(2*planeX F*(planeB F:ℚ))^2+mixed P [S,screen F,screen F]:=by
 have hD:=screen_good F
 apply(exceptional hp hQ hL (test_good F) hf hD (screen_ample q hy hb) hM
  (test_weight hp hv q (graph_one hp q v hy)).le hk hg ht hs (agrees g s r b Γ) hz
  (fun _ _=>rfl) he).trans
 rw[three_swap hp.size S_good hD hD]
 exact add_le_add le_rfl (mixed_mono ((proper1 hD).cons S_good) hp.size.le (test_good F) hD (test_le q))
end
/- IrisPinPartition -/
section
def pinPrice(F:R)(P:Ideal R):=
 (65611^2+2)*mixed P [S,screen F,screen F]+2*546500*(2*planeX F*(planeB F:ℚ))^2
theorem slice_price(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)(hy:0<planeY F)(hb:0<planeB F)
  (hM:2*planeX F*(planeB F:ℚ)<p7000)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤pinPrice F P+546500*(planeX F:ℚ)^2:=by
 have hx:=hy.trans_le q.xy
 have h':2*planeX F*planeB F<p7000:=by exact_mod_cast hM
 have hl:=(Nat.le_mul_of_pos_left (planeB F) (show 0<2*planeX F by omega)).trans_lt h'
 have hl':=(Nat.le_mul_of_pos_right _ hb).trans_lt h'
 have hQ:=pure_last q v hb hl
 obtain⟨L₁,hL₁⟩:=proper_cut (n:=2) hp.prime hQ hp.size
 obtain⟨L₂,hL₂⟩:=proper_cut (n:=2) hp.prime v.graph.live hp.size
 obtain⟨bad,hbad⟩:=choose_slice (L₁++L₂)
 obtain⟨u,hu,hu',Λ,hl₀,hc,hζ⟩:=pin_above hp q (by omega) hb hg ht hs hz bad
 choose! b hb' using hζ
 let p z:=read (lifted g s z u (b z)) (pderiv 4 H)=0
 let e z:=read (lifted g s z u (b z)) (Flow.slope H)=0
 let Λ':=Λ.filter fun z=> ¬p z
 let E₁:=Λ.filter p
 let E₂:=Λ'.filter e
 let U:=Λ'.filter fun z=> ¬e z
 have ha:E₁⊆Λ:=filter_subset _ _
 have hk:Λ'⊆Λ:=filter_subset _ _
 have ha':E₂⊆Λ':=filter_subset _ _
 have he:U⊆Λ':=filter_subset _ _
 have hs':=hl₀.trans hs
 have hh₁:=exception_rate hp hv q v hy hb hM hQ hL₁ (test_partial q v.lift 4)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_left L₂ hj))
  hg ht (ha.trans hs') (b:=b) (fun z h=>hb' z (ha h)) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hh₂:=exception_rate hp hv q v hy hb hM v.graph.live hL₂ (test_slope q v.lift)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_right L₁ hj))
  hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h=>hb' z (hk (ha' h))) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hm:=main_rate hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
  (fun z h=>hb' z (hk (he h))) (fun _ h=>(mem_filter.mp (he h)).2) (fun _ h=>(mem_filter.mp h).2)
 have h₁:(Λ.card:ℚ)=E₁.card+(Λ'.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not p).symm
 have h₂:(Λ'.card:ℚ)=E₂.card+(U.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not e).symm
 have h₃:(Γ.card:ℚ)≤Λ.card+546500*(planeX F:ℚ)^2:=by exact_mod_cast hc
 unfold pinPrice
 linarith only[h₁,h₂,h₃,hh₁,hh₂,hm]
end
end
end
end
end
end Iris71.Geo.Pin
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisPinClear -/
section
theorem Host.small_front(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤val 6000000*z.H):Outcome c A₀ P z:=by
 refine⟨.base,.inl rfl,.small (.front rfl ?_) (q.refresh .base).plain⟩
 intro x _
 exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q.charged.height)
theorem Host.small_back(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤val 3030000*z.J):Outcome c A₀ P z:=
 ⟨.base,.inl rfl,.small (.back rfl hu) (q.refresh .base).plain⟩
theorem Host.zero_charge(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤0):Outcome c A₀ P z:=
 q.small_front (hu.trans (mul_nonneg (val_nn _) q.charged.height))
theorem Host.middle_B(q:Host c E P false z g s t Γ h I D sh cv)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:1≤planeY F):
  (planeB F:ℚ)≤15907:=by
 by_cases hb:18≤planeB F
 · have hl:=q.grades.front (p.front hy (.inl ⟨hy.trans p.xy,hb⟩))
   have hu:=plane_base q.parent hv p
   rw[q.linkedI] at hu
   norm_num[Plane.a,θ,Dual.B] at hu
   linarith only[hu,hl,q.charged.degree]
 exact_mod_cast (show planeB F≤15907 by omega)
namespace Pin
theorem G_cap_tight(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5):degreeG P≤297/100:=by
 have h₁:=q.invariant_price hp.prime hp.size hp.seeds
  ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
 have hd:=graph_one hp q v hy.ge
 have hx':(planeX F:ℚ)≤5:=by exact_mod_cast hx
 rw[q.exactG hp.size]
 norm_num[Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
 linarith only[h₁,hx']
theorem G_cap(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5):degreeG P≤3:=
 (G_cap_tight hp q v hy hx).trans (by norm_num)
theorem pin_cap(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5)(hb:(planeB F:ℚ)≤15907):
  pinPrice F P≤4200000000000*degreeI P:=by
 have hG:=G_cap_tight hp q v hy hx
 have h₁:=plane_base hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
 have hn:depthN P=1:=by rw[depth_value q,graph_one hp q v hy.ge,hy];norm_num
 have hm:depthM P≤71/10:=by
  have he:=graph_fee hp.size
  rw[hn] at he
  norm_num[Plane.fee,θ] at he
  linarith only[he,hG]
 have ht:(planeX F:ℚ)≤5:=by exact_mod_cast hx
 have h₂:=pair_diagonal hp q.xy (pins F)
 rw[hy,hn,show pins F 1=planeB F from rfl] at h₂
 have hi:=changeI hp
 have hX:=changeX_nn hp.size
 have hY:=changeY_nn hp.size
 have hbX:=changeX_bound hp hv q
 have hw:=mul_le_mul_of_nonneg_right ht hX
 have hmB:=mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (planeB F))
 have hxB:=mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₃:(2*planeX F*(planeB F:ℚ))^2≤100*(15907*planeB F):=by
  have hu:2*planeX F*(planeB F:ℚ)≤10*planeB F:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact_mod_cast (show 2*planeX F≤10 by omega)
  linarith only[pow_le_pow_left₀ (by positivity) hu 2,
   mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (planeB F))]
 unfold pinPrice screen
 rw[hy]
 norm_num[Plane.a,Link.c,θ] at h₁ h₂ hi
 linarith only[h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end Pin
end
/- IrisPinHost -/
section
theorem Host.low_graph(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(hx:planeX F≤5)(hy:planeY F=1)
  (hb:1≤planeB F)(v:InGraph P F H):Outcome c A₀ P z:=by
 have hu:=q.middle_B hv p hy.ge
 have hx':(planeX F:ℚ)≤5:=by exact_mod_cast hx
 have hl:2*planeX F*(planeB F:ℚ)<p7000:=by
  exact(mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
   (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num[p7000])
 have hh:=Pin.slice_price q.parent hv p v hy.ge hb hl q.packet q.tuning q.sample q.labels
 have hm:=Pin.pin_cap q.parent hv p v hy hx hu
 rw[q.linkedI] at hm
 have h₁:=(plane_caps q.parent.size p).1
 rw[q.linkedG] at h₁
 have h₂:=pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
 have h₃:=(le_add_of_nonneg_right (sq_nonneg _)).trans (debit_le q.charged)
 unfold Flow.curveLoss at h₃
 apply q.small_front
 norm_num[Dual.B] at hm
 norm_num[val,unit,Certificate.rat]
 unfold Census.scale at hd
 linarith only[q.charged.height,q.charged.degree,hd,hm,h₂,h₃,hh,sq_nonneg (planeX F:ℚ)]
theorem Host.active_graph(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(hy:1≤planeY F)(hb:1≤planeB F)(v:InGraph P F H):
  Outcome c A₀ P z:=by
 by_cases hx:planeX F≤5∧planeY F=1
 · exact q.low_graph hd hv p hx.1 hx.2 hb v
 exact q.graph_high hd hv p hb hy (p.full (by omega)) v
end
end Iris71.Geo
end
end
/- IrisRadialAPI -/
section
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def layers(g:Decoders)(w:K)(t:Finset K)(h A B i:ℕ):System:=
 sections slots ![A-1,B-1] (marks5 g w t) (loadWeights (47294+h) (3*h)) (i+1)
def SupplyPrice:Prop:=
 ∀{g:Decoders} {w:K} {t:Finset K} {h A B:ℕ},
 Packet g w t h→980≤h→h≤5433→0<A→ A<p7000→0<B→B<p7000 →
 ((57937429/100000000:ℚ)-95705696/(1000000*h) -
  (12956932/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (horizon h),(Module.finrank Ω (layers g w t h A B i):ℚ)
def radius(h d m:ℕ):ℚ:=(9920+h)*d/((129/1000)*p7000*m:ℚ)
def cost(x:ℚ):ℚ:=max (89/10) (4/(1-x)^2+(4001/1000)/(1-x))
def ValuePrice:Prop:=
 ∀{g:Decoders} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Packet g w t h→980≤h→h≤5433→Γ⊆t →
 0< m→ radius h d m<1→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈thick ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (radius h d m)*d*e+(e+(d:ℚ))*m
end Iris71.Geo.Radial
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
/- IrisScalarFold -/
section
variable{F:R}{n:ℕ}
def scalarSlots:Fin 2→Fin 5:= ![3,0]
theorem scalar_inj:Function.Injective scalarSlots:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
theorem scalar_pre(hw:degreeOf 2 F=0)(hy:planeY F=0)(hb:planeB F=0):
  ∃f:MvPolynomial (Fin 2) Ω,rename scalarSlots f=F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ scalar_inj
 intro i hi
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨1,rfl⟩
 · exact(hn hy).elim
 · exact(hn hw).elim
 · exact⟨0,rfl⟩
 · exact(hn hb).elim
theorem scalar_fold(hf:F≠0)(hw:degreeOf 2 F=0)(hy:planeY F=0)
  (ha:planeA F<n):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0∧degreeOf 0 f≤planeA F+n*planeB F ∧
   degreeOf 1 f≤planeX F∧ ∀y:Fin 5→Ω,y 4=y 3^n→aeval y F=0 →
    f∈thick ![y 3,y 0] 1:=by
 obtain⟨f,he⟩:=scalar_pre
  (Nat.eq_zero_of_le_zero ((put_degree (by decide:(2:Fin 5)<3) F n).trans hw.le))
  (Nat.eq_zero_of_le_zero ((put_degree (by decide:(1:Fin 5)<3) F n).trans hy.le))
  (put_free F n)
 refine⟨f,fun hh=>put_ne hf ha (he.symm.trans (by rw[hh,map_zero])),?_,?_,?_⟩
 · rw[←degreeOf_rename_of_injective scalar_inj,he]
   exact put_height _ _
 · rw[←degreeOf_rename_of_injective scalar_inj,he]
   apply le_trans (put_degree (by decide:scalarSlots 1<3) F n)
   apply degreeOf_le_iff.mpr
   intro m hm
   exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (show m 0+m 1+m 2≤planeX F from Finset.le_sup (f:=jetF slots) hm)
 intro y hv hz
 have hm:(MvPolynomial.X 3:R)^n-MvPolynomial.X 4∈RingHom.ker (aeval y):=by
  rw[RingHom.mem_ker,map_sub,map_pow,aeval_X,aeval_X,hv,sub_self]
 have hu:=(put_mem hm F).mpr hz
 rw[RingHom.mem_ker,←he,aeval_rename] at hu
 have hδ:y ∘ scalarSlots= ![y 3,y 0]:=by
  funext i;fin_cases i<;>rfl
 rw[thick_one,←hδ]
 exact hu
end
/- IrisScalarCost -/
section
variable{F:R}{n h d m e:ℕ}{x y:ℚ}{g:Decoders}{s:K}{Γ t:Finset K}
theorem cost_mono(h:x≤y)(hy:y<1):cost x≤cost y:=by
 have h₁:=sub_le_sub_left h (1:ℚ)
 apply max_le_max le_rfl
 exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
  (pow_pos (sub_pos.mpr hy) _) (pow_le_pow_left₀ (sub_nonneg.mpr hy.le) h₁ 2))
  (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy) h₁)
theorem radius_le(hh:h≤5433)(hd:d≤n*m)(hm:0< m):
  radius h d m≤radius 5433 n 1:=by
 have h₁:(9920+h:ℚ)≤9920+5433:=by exact_mod_cast Nat.add_le_add_left hh 9920
 have h₂:(d:ℚ)≤n*m:=by exact_mod_cast hd
 have hp:(0:ℚ)<p7000:=by norm_num[p7000]
 have h₃:(9920+h:ℚ)*d≤(9920+5433)*(n*m:ℚ):=
  mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
 have hm':(0:ℚ)< m:=by exact_mod_cast hm
 unfold radius
 norm_num[p7000]
 field_simp
 linarith only[h₃]
theorem cost_short(hh:h≤5433)(hd:d≤451*m)(hm:0< m):
  radius h d m<1∧cost (radius h d m)≤10:=by
 have hx:=radius_le hh hd hm
 have hy:radius 5433 451 1<1:=by norm_num[radius,p7000]
 exact⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num[cost,radius,p7000])⟩
theorem cost_long(hh:h≤5433)(hd:d≤1500*m)(hm:0< m):
  radius h d m<1∧cost (radius h d m)≤14:=by
 have hx:=radius_le hh hd hm
 have hy:radius 5433 1500 1<1:=by norm_num[radius,p7000]
 exact⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num[cost,radius,p7000])⟩
theorem value_one(r:ValuePrice)(p:Packet g s t h)(hl:980≤h)
  (hh:h≤5433)(ht:Γ⊆t)
  (hr:radius h d 1<1∧cost (radius h d 1)≤x)
  (hf:F≠0)(hw:degreeOf 2 F=0)(hy:planeY F=0)
  (ha:planeA F<p7000)(hd:planeX F≤d)
  (he:planeA F+p7000*planeB F≤e)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤(x*d+1)*e+d:=by
 obtain⟨f,hf',h₁,h₂,h₃⟩:=scalar_fold hf hw hy ha
 have hc:=r p hl hh ht zero_lt_one hr.1 hf' (h₁.trans he) (h₂.trans hd)
  (fun z hΓ=>h₃ (point g s z) (seeds_eq g s z) (hz z hΓ))
 have hu:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 norm_num at hc
 linarith only[hu,hc]
end
end Iris71.Geo.Radial
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisScalarSupport -/
section
theorem debit_linear(hz:Charged c z):
  100000000*(z.G+z.H+z.J)≤debit z:=by
 have h₀:=Census.p_pos
 have hi:=hz.I_nn
 have hj:=hz.R_nn
 have ha:=Dual.slope.ap
 unfold debit
 exact le_add_of_nonneg_left (by positivity)
theorem Host.scalar_support(q:Host c E P axis z g s t Γ h I D sh cv)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  (planeX F:ℚ)≤4*z.G∧(planeA F:ℚ)≤300*z.J∧(planeB F:ℚ)≤23*z.H:=by
 have h₁:=plane_base q.parent hv p
 have h₂:=(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F))
    (show(1:ℚ)≤d by exact_mod_cast p.pos))
  (show 0≤2*θ-θ^2 by norm_num[θ])).trans
   (p.lowerJ q.parent.prime q.parent.size hv)
 have h₃:=(plane_caps q.parent.size p).1
 have hg:0≤degreeG P:=by simpa using (le_div_iff₀ θ_pos).mp ((Nat.cast_nonneg _).trans h₃)
 have hi:0≤degreeI P:=
  (mul_nonneg (mul_nonneg (by norm_num) Dual.slope.ap.le) (Nat.cast_nonneg _)).trans h₁
 have hj:0≤degreeJ P:=
  (mul_nonneg (by norm_num[θ]) (Nat.cast_nonneg _)).trans h₂
 have h₄:degreeG P≤z.G:=(le_mul_of_one_le_left hg he).trans_eq q.degree.symm
 have h₅:degreeG P/2+degreeI P/(4*Dual.B)≤z.H:=
  (le_mul_of_one_le_left (by have:=Dual.B_pos;positivity) he).trans_eq q.height.symm
 have h₆:degreeG P/2+degreeJ P/(4*Dual.A)≤z.J:=
  (le_mul_of_one_le_left (by have:=Dual.A_pos;positivity) he).trans_eq q.reverse.symm
 norm_num[Dual.A,Dual.B,θ,Plane.a] at h₁ h₂ h₃ h₅ h₆
 exact⟨by linarith only[h₃,h₄,hg],by linarith only[h₂,h₆,hg,hj],
  by linarith only[h₁,h₅,hg,hi]⟩
theorem Host.scalar_limit(q:Host c E P axis z g s t Γ h I D sh cv)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):planeA F<p7000:=by
 have h₁:=(q.scalar_support he hv p).2.1
 have h₂:=q.grades.J
 exact_mod_cast ((h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_lt
  (show(300:ℚ)*1500<p7000 by norm_num[p7000]))
end
/- IrisScalarPrice -/
section
theorem Host.scalar_width(q:Host c E P axis z g s t Γ h I D sh cv)
  (p:PlaneLaw P F d){r:ℚ}(he:r≤ multiplier axis E)(hr:0≤r)
  (hx:11≤planeX F):r*(planeX F:ℚ)≤1259:=by
 have h₁:=(plane_caps q.parent.size p).1
 have h₂:=(q.grades.full (p.full (.inr (.inr hx)))).1
 rw[q.degree] at h₂
 have h₃:=(le_div_iff₀ θ_pos).mp h₁
 have h₄:=(mul_le_mul he h₃ (by have:=θ_pos;positivity) (hr.trans he)).trans h₂
 norm_num[θ] at h₄
 linarith only[h₄]
theorem Host.scalar_short(q:Host c E P axis z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:planeY F=0)
  (hx:planeX F≤90)(r:Radial.ValuePrice):Outcome c A₀ P z:=by
 obtain⟨hh,ha,hb⟩:=q.scalar_support he hv p
 have hu:=Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
  (Radial.cost_short q.tuning.high (show planeX F≤451*1 by omega) zero_lt_one)
  p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl le_rfl
  (fun _ hm=>q.labels _ hm _ p.mem)
 have h₁:10*(planeX F:ℚ)+1≤901:=by exact_mod_cast (show 10*planeX F+1≤901 by omega)
 have h₂:=mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F+p7000*planeB F))
 apply q.small_front
 norm_num[Census.scale] at hd
 norm_num[p7000] at hu h₂
 norm_num[val,unit,Certificate.rat]
 linarith only[q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,hb,h₂,
  debit_linear q.charged]
theorem Host.scalar_single(q:Host c E P axis z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:planeY F=0)
  (hb:planeB F=0)(r:Radial.ValuePrice):Outcome c A₀ P z:=by
 obtain⟨hh,ha,_⟩:=q.scalar_support he hv p
 have hx:planeX F≤1500:=by
  by_cases hl:11≤planeX F
  · have hu:=q.scalar_width p he zero_le_one hl
    rw[one_mul] at hu
    exact_mod_cast hu.trans (show(1259:ℚ)≤1500 by norm_num)
  omega
 have hu:=Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
  (Radial.cost_long q.tuning.high (show planeX F≤1500*1 by omega) zero_lt_one)
  p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl
   (show planeA F+p7000*planeB F≤planeA F by rw[hb,mul_zero,add_zero])
  (fun _ hm=>q.labels _ hm _ p.mem)
 have h₁:14*(planeX F:ℚ)+1≤21001:=by
  exact_mod_cast (show 14*planeX F+1≤21001 by omega)
 have h₂:=mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F))
 apply q.zero_charge
 norm_num[Census.scale] at hd
 linarith only[q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,h₂,
  debit_linear q.charged]
theorem Host.scalar_axis(q:Host c E P true z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)(he:14≤E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:planeY F=0)
  (r:Radial.ValuePrice):Outcome c A₀ P z:=by
 apply q.scalar_short hd (by change 1≤E;linarith only[he]) hv p hy _ r
 by_cases hl:11≤planeX F
 · have hu:=q.scalar_width p (r:=14) he (by norm_num) hl
   exact_mod_cast (show(planeX F:ℚ)≤90 by linarith only[hu])
 omega
end
end Iris71.Geo
namespace Iris71.Geo.Slope
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{F Q:R}{n h d m e:ℕ}{g:Decoders}{s:K}{Γ t:Finset K}
/- IrisSlopeLinear -/
section
def det(F Q:R):=(pderiv 1 F)*Q-F*pderiv 1 Q
theorem det_ne(hf:Prime F)(hy:planeY F=1)(hq:¬ F∣Q):
  det F Q≠0:=by
 have hn:pderiv 1 F≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by change (planeY F:Ω)≠0;rw[hy];simp)
 intro he
 have hh:=(hf.dvd_or_dvd (show F∣pderiv 1 F*Q by
  rw[sub_eq_zero.mp he];exact dvd_mul_right ..)).resolve_right hq
 have h:degreeOf 1 F≤degreeOf 1 F-1:=
  (var_dvd 1 hh hn).trans (degreeOf_pderiv_le_sub_one _ _)
 change degreeOf 1 F=1 at hy
 omega
theorem linear_slope(hy:planeY F≤1):degreeOf 1 (pderiv 1 F)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_eq_zero_of_le hy).le)
theorem det_free(hy:planeY F≤1)(hq:planeY Q≤1):
  planeY (det F Q)=0:=by
 have h₁ (f:R) (h:degreeOf 1 f=0):pderiv 1 f=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 have he:pderiv 1 (det F Q)=0:=by
  rw[det,map_sub,pderiv_mul,pderiv_mul,h₁ _ (linear_slope hy),h₁ _ (linear_slope hq)]
  simp
 have h₂:degreeOf 1 (det F Q)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degreeOf_mul_le ..).trans ?_))
  · rw[linear_slope hy,zero_add];exact hq
  rw[linear_slope hq,add_zero];exact hy
 by_contra hn
 change degreeOf 1 (det F Q)≠0 at hn
 exact pderiv_ne_zero_of_natCast_ne_zero _ _ (by
  rw[show degreeOf 1 (det F Q)=1 by omega];simp) he
theorem det_degree(i:Fin 5):
  degreeOf i (det F Q)≤degreeOf i F+degreeOf i Q:=
 (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
  (Nat.add_le_add_right (deriv_degree ..) _)) ((degreeOf_mul_le ..).trans
  (Nat.add_le_add_left (deriv_degree ..) _)))
theorem slope_width:
  planeX (pderiv 1 F)≤planeX F-1:=by
 apply Finset.sup_le
 intro a ha
 rw[mem_support_iff,coeff_pderiv] at ha
 have hh:=Finset.le_sup (f:=jetF slots) (mem_support_iff.mpr (left_ne_zero_of_mul ha))
 rw[jetF_add] at hh
 have hi:jetF slots (Finsupp.single 1 1)=1:=by
  change Finsupp.single 1 1 (0:Fin 5)+Finsupp.single 1 1 (1:Fin 5) +
   Finsupp.single 1 1 (2:Fin 5)=1
  simp
 rw[hi] at hh
 exact Nat.le_sub_one_of_lt hh
theorem det_width{x:ℕ}
  (hf:planeX F≤x)(hg:planeX Q≤x):
  planeX (det F Q)≤2*x-1:=by
 have h₁ {A:R} (hb:planeX A≤x):planeX (pderiv 1 A)≤x-1:=
  slope_width.trans (Nat.sub_le_sub_right hb _)
 apply Finset.sup_le
 intro m hm
 rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h|h
 · exact(Finset.le_sup (f:=jetF slots) h).trans
    ((wt_product (jetF_add slots) (h₁ hf) hg).trans (by omega))
 exact(Finset.le_sup (f:=jetF slots) h).trans
  ((wt_product (jetF_add slots) hf (h₁ hg)).trans (by omega))
end
/- IrisSlopePrice -/
section
variable{P:Ideal R}{c:Dual.Phase}{H:Raw}{x a b:ℕ}
theorem pair(r:Radial.ValuePrice)(p:Packet g s t h)(hh:Tuning c h)(ht:Γ⊆t)
  (q:PlaneLaw P F d)(hy:planeY F=1)(hw:degreeOf 2 Q=0)
  (hv:planeY Q≤1)(hq:¬ F∣Q)
  (hx:planeX F≤x)(hu:planeX Q≤x)(hk:x≤226)
  (ha:planeA F+planeA Q≤a)(hb:planeB F+planeB Q≤b)(hl:a<p7000)
  (hf:On g s P Γ)(hz:∀z∈Γ,aeval (point g s z) Q=0):
  (Γ.card:ℚ)≤(10*((2*x-1:ℕ):ℚ)+1)*(a+(p7000:ℚ)*b)+((2*x-1:ℕ):ℚ):=by
 have hA:planeA (det F Q)≤a:=(det_degree 3).trans ha
 have hB:planeB (det F Q)≤b:=(det_degree 4).trans hb
 have hW:degreeOf 2 (det F Q)=0:=
  Nat.eq_zero_of_le_zero ((det_degree 2).trans (by rw[q.free,hw]))
 have hY:=det_free hy.le hv
 have hX:=det_width hx hu
 have hn:=det_ne q.prime hy hq
 have he:=Nat.add_le_add hA (Nat.mul_le_mul_left p7000 hB)
 have hh':=Radial.value_one r p hh.low hh.high ht
  (Radial.cost_short hh.high (show 2*x-1≤451*1 by omega) zero_lt_one)
  hn hW hY (hA.trans_lt hl) hX he (fun z hΓ=>by
   rw[det,map_sub,map_mul,map_mul,hz z hΓ,hf z hΓ _ q.mem,mul_zero,zero_mul,sub_self])
 push_cast at hh'
 exact hh'
theorem lost(r:Radial.ValuePrice)(p:Packet g s t h)(hh:Tuning c h)(ht:Γ⊆t)
  (q:PlaneLaw P F d)(hy:planeY F=1)(hx:planeX F≤6)
  (ha:planeA F≤450000)(hb:planeB F≤30)
  (hf:On g s P Γ)(l:Lift F H)(h₀:¬ F∣includeRaw H):
  Γ.card≤15000000000000:=by
 have hi (i:Fin 5):degreeOf i (includeRaw H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:planeX (includeRaw H)≤planeX F:=Finset.sup_mono l.small
 have hp:=pair r p hh ht q hy (Nat.eq_zero_of_le_zero ((hi 2).trans q.free.le))
  ((hi 1).trans hy.le) h₀ hx (hu.trans hx) (by decide)
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans (show 450000+450000≤900000 by decide))
  ((Nat.add_le_add hb ((hi 4).trans hb)).trans (show 30+30≤60 by decide)) (by decide)
  hf (fun z hz=>by rw[raw_eval,l.zeros _ _ _ (hf z hz _ q.mem),map_zero])
 exact_mod_cast hp.trans (show(10*((2*6-1:ℕ):ℚ)+1)*(900000+(p7000:ℚ)*60)+
  ((2*6-1:ℕ):ℚ)≤15000000000000 by norm_num[p7000])
end
end Iris71.Geo.Slope
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGaussSlot -/
noncomputable section
namespace Iris71.Gauss
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Polynomial Finset
open scoped Polynomial Classical
section
variable{K:Type} [Field K]{V:ValuationSubring K}
variable{a b u w:K}{f g:K[X]}{i j k m n:ℕ}
section
def Within(V:ValuationSubring K)(f:K[X]):= ∀n,f.coeff n∈V
structure Normal(V:ValuationSubring K) (u a:K):Prop where
 nonzero:a≠0
 scale:a∈V
 slot:a*u∈V
 primitive:a=1∨a*u=1
theorem normal_exists(V:ValuationSubring K)(u:K):∃a,Normal V u a:=by
 by_cases h:u∈V
 · exact⟨1,one_ne_zero,V.one_mem,by simpa using h,.inl rfl⟩
 have e:u≠0:=fun he=>h (he.symm ▸ V.zero_mem)
 have h':=(V.mem_or_inv_mem u).resolve_left h
 exact⟨u⁻¹,inv_ne_zero e,h',by rw[inv_mul_cancel₀ e];exact V.one_mem,
  .inr (inv_mul_cancel₀ e)⟩
theorem Normal.divide(h:Normal V u a)(hb:b∈V)(hb':b*u∈V):b/a∈V:=by
 rcases h.primitive with h'|h'
 · rwa[h',div_one]
 rw[div_eq_iff h.nonzero |>.mpr (show b=b*u*a by rw[mul_assoc,mul_comm u,h',mul_one])]
 exact hb'
def linear(u a:K):=C a*Polynomial.X-C (a*u)
theorem linear_eq(u a:K):linear u a=C a*(Polynomial.X-C u):=by
 rw[linear,mul_sub,←C_mul]
theorem linear_coeff(u a:K)(f:K[X])(n:ℕ):
  (linear u a*f).coeff (n+1)=a*f.coeff n-a*u*f.coeff (n+1):=by
 rw[linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul]
theorem linear_zero(u a:K)(f:K[X]):
  (linear u a*f).coeff 0= -(a*u*f.coeff 0):=by
 rw[linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,zero_sub]
theorem Normal.cancel(h:Normal V u a)(hf:Within V (linear u a*f)):
  Within V f:=by
 intro n
 rcases h.primitive with h'|h'
 · have hn:n≤n+f.natDegree+1:=by omega
   refine Nat.decreasingInduction (motive:=fun k _=>f.coeff k∈V) ?_ ?_ hn
   · intro k _ ih
     have he:=hf (k+1)
     rw[linear_coeff,h',one_mul] at he
     have hi:1*u∈V:=h' ▸ h.slot
     simpa only[sub_add_cancel] using add_mem he (mul_mem hi ih)
   · rw[coeff_eq_zero_of_natDegree_lt (by omega)];exact V.zero_mem
 induction n with
 | zero=>
  have he:=hf 0
  rw[linear_zero,h',one_mul] at he
  simpa using neg_mem he
 | succ k ih=>
  have he:=hf (k+1)
  rw[linear_coeff,h',one_mul] at he
  simpa only[sub_sub_cancel] using sub_mem (mul_mem h.scale ih) he
theorem Normal.cancel_pow(h:Normal V u a)(hf:Within V (linear u a^j*f)):
  Within V f:=by
 induction j with
 | zero=>simpa using hf
 | succ j ih=>
  rw[pow_succ',mul_assoc] at hf
  exact ih (h.cancel hf)
end
/- IrisGaussTrim -/
section
theorem Normal.evaluate(h:Normal V u a)(hf:Within V f)(hn:f.natDegree≤n):
  a^n*f.eval u∈V:=by
 rw[eval_eq_sum_range,mul_sum]
 apply sum_mem
 intro i hi
 have hi':i≤n:=(Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn
 rw[show a^n*(f.coeff i*u^i)=a^(n-i)*f.coeff i*(a*u)^i from by
  rw[mul_pow]
  conv=>lhs;rw[←Nat.sub_add_cancel hi',pow_add]
  ring]
 exact mul_mem (mul_mem (pow_mem h.scale _) (hf _)) (pow_mem h.slot _)
theorem Normal.trim(h:Normal V u a)
  (hf:Within V ((Polynomial.X-C u)^j*g))(hn:g.natDegree≤j+n)
  (hb:b∈V)(hb':b*u∈V):b^n*g.eval u∈V:=by
 have ha:=h.nonzero
 let q:=C (a⁻¹^j)*g
 have hq:Within V q:=by
  apply h.cancel_pow (j:=j)
  rw[linear_eq,mul_pow,←C_pow,show q=_ from rfl]
  rw[show C (a^j)*(Polynomial.X-C u)^j*(C (a⁻¹^j)*g) =
    C (a^j*a⁻¹^j)*((Polynomial.X-C u)^j*g) by rw[map_mul];ring,
   ←mul_pow,mul_inv_cancel₀ ha,one_pow,map_one,one_mul]
  exact hf
 have h₀:q.natDegree≤j+n:=by
  unfold q
  simpa only[natDegree_C,zero_add] using (natDegree_mul_le (p:=C (a⁻¹^j)) (q:=g)).trans
   (add_le_add (le_refl _) hn)
 have hh:=mul_mem (pow_mem (h.divide hb hb') n) (h.evaluate hq h₀)
 rw[show q.eval u=_ from eval_mul,eval_C] at hh
 convert hh using 1
 rw[pow_add,div_pow,inv_pow]
 field_simp
theorem trim(hf:Within V ((Polynomial.X-C u)^j*g))
  (hn:g.natDegree≤j+n)(hb:b∈V)(hb':b*u∈V):
  b^n*g.eval u∈V:=by
 obtain⟨a,h⟩:=normal_exists V u
 exact h.trim hf hn hb hb'
end
/- IrisGaussDilate -/
section
def shrink(a:K):K[X] →ₐ[K] K[X]:=aeval (C a⁻¹*Polynomial.X)
theorem shrink_X(a:K):shrink a Polynomial.X=C a⁻¹*Polynomial.X:=by
 rw[shrink,aeval_X]
theorem shrink_C(a b:K):shrink a (C b)=C b:=
 (shrink a).commutes _
theorem shrink_coeff(a:K)(f:K[X])(i:ℕ):
  (shrink a f).coeff i=f.coeff i*a⁻¹^i:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,coeff_add,hf,hg,coeff_add,add_mul]
 | monomial n b=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,shrink_X,shrink_C,mul_pow,←C_pow,
   ←mul_assoc,←C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
   coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply]
  split
  · rename_i h;rw[h]
  simp
theorem shrink_natDegree(a:K)(f:K[X]):(shrink a f).natDegree≤f.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[shrink_coeff,coeff_eq_zero_of_natDegree_lt hn,zero_mul]
theorem shrink_eval(ha:a≠0)(f:K[X])(u:K):
  (shrink a f).eval (a*u)=f.eval u:=by
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le (shrink_natDegree a f)),eval_eq_sum_range]
 apply sum_congr rfl
 intro i hi
 rw[shrink_coeff,mul_assoc,←mul_pow,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem shrink_linear(ha:a≠0)(u:K):
  shrink a (Polynomial.X-C u)=C a⁻¹*(Polynomial.X-C (a*u)):=by
 rw[map_sub,shrink_X,shrink_C,mul_sub,←C_mul,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem shrink_trim(ha:a≠0)(hf:Within V (C w*shrink a ((Polynomial.X-C u)^j*g)))
  (hn:g.natDegree≤j+n)(hb:b∈V)(hb':b*(a*u)∈V):
  b^n*(w*a⁻¹^j*g.eval u)∈V:=by
 let r:=C (w*a⁻¹^j)*shrink a g
 have hr:r.natDegree≤j+n:=
  (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
 have he:Within V ((Polynomial.X-C (a*u))^j*r):=by
  rw[map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
  unfold r
  rw[map_mul C w (a⁻¹^j),show(Polynomial.X-C (a*u))^j*
   (C w*C (a⁻¹^j)*shrink a g)=C w *
   (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
  exact hf
 have hx:=trim he hr hb hb'
 unfold r at hx
 rwa[eval_mul,eval_C,shrink_eval ha] at hx
end
/- IrisGaussLocal -/
section
def Multiple(V:ValuationSubring K)(t x:K):= ∃c∈V,x=t*c
def Near(V:ValuationSubring K)(t x y:K):=Multiple V t (x-y)
def Live(V:ValuationSubring K)(x:K):=x∉V.nonunits
variable{t x y z:K}
theorem Multiple.zero(V:ValuationSubring K)(t:K):
  Multiple V t 0:=⟨0,V.zero_mem,(mul_zero t).symm⟩
theorem Multiple.base(V:ValuationSubring K)(t:K):
  Multiple V t t:=⟨1,V.one_mem,(mul_one t).symm⟩
theorem Multiple.sum(h:Multiple V t x)(h':Multiple V t y):
  Multiple V t (x+y):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a+b,add_mem ha hb,(mul_add _ _ _).symm⟩
theorem Multiple.minus(h:Multiple V t x)(h':Multiple V t y):
  Multiple V t (x-y):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a-b,sub_mem ha hb,(mul_sub _ _ _).symm⟩
theorem Multiple.right(h:Multiple V t x)(hy:y∈V):
  Multiple V t (x*y):=by
 obtain⟨a,ha,rfl⟩:=h
 exact⟨a*y,mul_mem ha hy,mul_assoc _ _ _⟩
theorem Multiple.left(h:Multiple V t x)(hy:y∈V):
  Multiple V t (y*x):=by rw[mul_comm];exact h.right hy
theorem Multiple.times(h:Multiple V t x)(h':Multiple V y z):
  Multiple V (t*y) (x*z):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a*b,mul_mem ha hb,by ring⟩
theorem Multiple.bound(h:Multiple V t x)(ht:t∈V):x∈V:=by
 obtain⟨c,hc,rfl⟩:=h
 exact mul_mem ht hc
theorem Multiple.vanish(h:Multiple V t x)(ht:t∈V.nonunits):x∈V.nonunits:=by
 obtain⟨c,hc,rfl⟩:=h
 rw[V.mem_nonunits_iff,map_mul]
 exact(mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr hc)).trans_lt ht
theorem Live.inv(h:Live V x):x⁻¹∈V:=by
 by_contra hh
 exact h (V.mem_nonunits_iff_or.mpr (.inr hh))
theorem Live.ne(h:Live V x):x≠0:=fun hx=>h (hx.symm ▸ V.nonunits.zero_mem)
theorem Live.mul(h:Live V x)(h':Live V y):Live V (x*y):=by
 intro hh
 rcases V.mem_nonunits_iff_or.mp hh with h₀|h₀
 · exact mul_ne_zero h.ne h'.ne h₀
 rw[mul_inv] at h₀
 exact h₀ (mul_mem h.inv h'.inv)
theorem Live.one(V:ValuationSubring K):Live V 1:=by
 rw[Live,V.mem_nonunits_iff,map_one]
 exact lt_irrefl _
theorem Live.pow(h:Live V x)(n:ℕ):Live V (x^n):=by
 induction n with
 | zero=>rw[pow_zero];exact .one _
 | succ n ih=>rw[pow_succ];exact ih.mul h
theorem Live.of_mul(h:Live V (x*y))(hy:y∈V):Live V x:=
 fun hx=>h (((Multiple.base _ x).right hy).vanish hx)
theorem Live.cancel(h:Live V x)(hy:Multiple V t (x*y)):Multiple V t y:=by
 simpa only[←mul_assoc,inv_mul_cancel₀ h.ne,one_mul] using hy.left h.inv
theorem Live.sub(h:Live V x)(hy:y∈V.nonunits):Live V (x-y):=by
 intro h'
 apply h
 simpa using add_mem h' hy
theorem Near.live(h:Near V t x y)(ht:t∈V.nonunits)(hy:Live V y):Live V x:=by
 intro hx
 apply hy
 have hh:=Multiple.vanish h ht
 simpa only[sub_sub_cancel] using sub_mem hx hh
end
section
variable{t x y z:K}
/- IrisGaussSimple -/
section
theorem Within.value(hf:Within V f)(hx:x∈V):f.eval x∈V:=by
 rw[eval_eq_sum_range]
 exact sum_mem fun n _=>mul_mem (hf _) (pow_mem hx _)
theorem Within.diff(hf:Within V f):Within V (derivative f):=by
 intro i
 rw[coeff_derivative]
 exact mul_mem (hf _) (add_mem (natCast_mem _ _) V.one_mem)
theorem Normal.simple(h:Normal V u a)
  (hf:Within V (linear u a*f))(hx:x∈V)
  (he:Multiple V t ((linear u a*f).eval x))
  (hu:Live V ((derivative (linear u a*f)).eval x))
  (hn:(linear u a).eval x∈V.nonunits):
  Near V t u x:=by
 have hf':=h.cancel hf
 rw[derivative_mul,eval_add,eval_mul,eval_mul] at hu
 have h₁:=hu.sub (((Multiple.base _ _).right (hf'.diff.value hx)).vanish hn)
 rw[add_sub_cancel_right,linear_eq,derivative_C_mul,derivative_X_sub_C,mul_one,eval_C] at h₁
 rw[eval_mul,linear_eq,eval_mul,eval_C,eval_sub,eval_X,eval_C,
  mul_right_comm] at he
 have hh:=h₁.cancel he
 have hz:=(Multiple.zero V t).minus hh
 rw[zero_sub,neg_sub] at hz
 exact hz
open Finset
variable{ι:Type}{s:Finset ι}{p q:ι→K}
theorem product_cancel(h:∀i∈s,Normal V (p i) (q i))
  (hf:Within V ((∏i∈s,linear (p i) (q i))*f)):Within V f:=by
 induction s using Finset.induction_on with
 | empty=>simpa using hf
 | insert i s hi ih=>
  rw[prod_insert hi,mul_assoc] at hf
  exact ih (fun j hj=>h j (mem_insert_of_mem hj))
   ((h i (mem_insert_self ..)).cancel hf)
theorem Live.prod(h:∀i∈s,Live V (p i)):Live V (∏i∈s,p i):=by
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty];exact .one _
 | insert i s hi ih=>
  rw[prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih (fun j hj=>h j (mem_insert_of_mem hj)))
end
section
variable{ι:Type}{s:Finset ι}{p q:ι→K}
/- IrisGaussBranch -/
section
theorem Within.mul(hf:Within V f)(hg:Within V g):Within V (f*g):=by
 intro n
 rw[coeff_mul]
 exact sum_mem fun _ _=>mul_mem (hf _) (hg _)
theorem Within.linear(h:Normal V u a):Within V (linear u a):=by
 intro n
 cases n with
 | zero=>
  rw[←mul_one (Iris71.Gauss.linear u a),linear_zero,show(1:K[X]).coeff 0=1 by simp,mul_one]
  exact neg_mem h.slot
 | succ n=>
  rw[←mul_one (Iris71.Gauss.linear u a),linear_coeff,show(1:K[X]).coeff (n+1)=0 by simp[coeff_one],mul_zero,sub_zero]
  apply mul_mem h.scale
  simp only[coeff_one]
  split<;>first | exact V.zero_mem | exact V.one_mem
theorem Within.product(h:∀i∈s,Within V (Iris71.Gauss.linear (p i) (q i))):
  Within V (∏i∈s,Iris71.Gauss.linear (p i) (q i)):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty]
  intro n
  simp only[coeff_one]
  split<;>first | exact V.zero_mem | exact V.one_mem
 | insert i s hi ih=>
  rw[prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem simple_root(h:∀i∈s,Normal V (p i) (q i))
  (hf:Within V f)(hc:f=(∏i∈s,Iris71.Gauss.linear (p i) (q i))*C b)
  (hx:x∈V)(ht:t∈V.nonunits)
  (he:Multiple V t (f.eval x))(hu:Live V ((derivative f).eval x)):
  ∃i∈s,Near V t (p i) x:=by
 obtain rfl:=hc
 have hm:=Within.product (fun i hi=>Within.linear (h i hi))
 have hb:Live V b:=by
  have hu':=hu
  rw[derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C,mul_comm] at hu'
  exact hu'.of_mul (hm.diff.value hx)
 have hi:∃i∈s,(linear (p i) (q i)).eval x∈V.nonunits:=by
  by_contra! hn
  rw[eval_mul,eval_C,eval_prod] at he
  exact((Live.prod hn).mul hb) (he.vanish ht)
 obtain⟨i,hi,hi'⟩:=hi
 rw[←mul_prod_erase s (fun i=>linear (p i) (q i)) hi,mul_assoc] at hf he hu
 exact⟨i,hi,(h i hi).simple hf hx he hu hi'⟩
end
section
variable{c:K}{H:ι→K}
/- IrisGaussProject -/
section
theorem product_normal(h:∀i∈s,Normal V (p i) (q i))
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i))):
  f=(∏i∈s,linear (p i) (q i))*C (b / ∏i∈s,q i):=by
 have hq:(∏i∈s,q i)≠0:=prod_ne_zero_iff.mpr (fun i hi=>(h i hi).nonzero)
 simp only[linear_eq,prod_mul_distrib,←map_prod]
 rw[mul_right_comm,←C_mul,mul_div_cancel₀ _ hq]
 exact hf
theorem Normal.scalar(h:∀i∈s,Normal V (p i) (q i))
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))(hw:Within V f):
  b/(∏i∈s,q i)∈V:=by
 rw[product_normal h hf] at hw
 simpa using product_cancel h hw 0
theorem normalized_total(h:∀i∈s,Normal V (p i) (q i)):
  b^m*(∏i∈s,H i) =
   (b / ∏i∈s,q i)^m*(∏i∈s,q i^m*H i):=by
 have hq:(∏i∈s,q i)≠0:=prod_ne_zero_iff.mpr (fun i hi=>(h i hi).nonzero)
 rw[prod_mul_distrib,prod_pow,←mul_assoc,←mul_pow,div_mul_cancel₀ _ hq]
theorem norm_integral(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hh:∀i∈s, ∀a,Normal V (p i) a→a^m*H i∈V):
  b^m*(∏i∈s,H i)∈V:=by
 choose q hq using fun i=>normal_exists V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 rw[normalized_total h]
 exact mul_mem (pow_mem (Normal.scalar h hf hw) _)
  (prod_mem fun i hi=>hh i hi _ (h i hi))
theorem norm_order(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hh:∀i∈s, ∀a,Normal V (p i) a→a^m*H i∈V)
  (hx:x∈V)(ht:t∈V.nonunits)
  (he:Multiple V t (f.eval x))(hu:Live V ((derivative f).eval x))
  (h₀:∀i∈s,Near V t (p i) x→Multiple V (t^n) (H i)):
  Multiple V (t^n) (b^m*(∏i∈s,H i)):=by
 choose q hq using fun i=>normal_exists V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 obtain⟨i,hi,hp⟩:=simple_root h hw (product_normal h hf) hx ht he hu
 rw[normalized_total h,←mul_prod_erase s (fun i=>q i^m*H i) hi]
 exact((((h₀ i hi hp).left (pow_mem (h i hi).scale _)).right
  (prod_mem fun j hj=>hh j (mem_of_mem_erase hj) _ (hq j))).left
  (pow_mem (Normal.scalar h hf hw) _))
end
/- IrisGaussScale -/
section
theorem line_scale(ha:a≠0)(hn:s.card≤n)
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i))):
  C (c*a^n)*shrink a f =
   C (c*a^(n-s.card)*b) * ∏i∈s,(Polynomial.X-C (a*p i)):=by
 rw[hf,map_mul (shrink a),shrink_C,_root_.map_prod]
 simp only[shrink_linear ha,prod_mul_distrib,prod_const]
 rw[←C_pow,←mul_assoc,←mul_assoc,←C_mul,←C_mul]
 congr 2
 rw[inv_pow,←div_eq_mul_inv]
 apply(div_eq_iff (pow_ne_zero _ ha)).mpr
 conv=>lhs;rw[←Nat.sub_add_cancel hn,pow_add]
 ring
theorem norm_bound(ha:a≠0)(hn:s.card≤n)
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V (C (c*a^n)*shrink a f))
  (hh:∀i∈s, ∀q,Normal V (a*p i) q→w*q^m*H i∈V):
  (c*a^(n-s.card))^m*w^s.card*(b^m * ∏i∈s,H i)∈V:=by
 have h₁:=norm_integral (m:=m) (H:=fun i=>w*H i)
  (line_scale ha hn hf) hw (fun i hi q hq=>by
   rw[←mul_assoc,mul_comm _ w];exact hh i hi q hq)
 rw[prod_mul_distrib,prod_const] at h₁
 convert h₁ using 1
 rw[mul_pow (c*_)]
 ring
end
end
end
end
end
/- IrisGaussIntegral -/
section
variable{A K L:Type} [CommRing A][Field K][Field L][Algebra A L]
variable[Algebra A K][Algebra K L][IsScalarTower A K L]
theorem integral_test{x:L}(h:∀V:ValuationSubring L,(∀a:A,algebraMap A L a∈V) →
  x∈V):IsIntegral A x:=by
 let S:=(⊥ : Subalgebra A L)
 have hx:x∈ ⨅ V:{V:ValuationSubring L // (S.toSubring:Set L)⊆V.toSubring},
   V.1.toSubring:=by
  apply Subring.mem_iInf.mpr
  intro V
  exact h V.1 (fun a=>V.2 (S.algebraMap_mem a))
 rw[iInf_valuationSubring_superset,Subring.closure_eq] at hx
 have hx':IsIntegral S x:=(mem_integralClosure_iff S L).mp hx
 exact isIntegral_trans _ hx'
theorem fraction_test[IsFractionRing A K][IsIntegrallyClosed A]
  {x:K}(h:∀V:ValuationSubring L,(∀a:A,algebraMap A L a∈V) →
   algebraMap K L x∈V):∃a,algebraMap A K a=x:=
 IsIntegrallyClosed.algebraMap_eq_of_integral
  ((isIntegral_algebraMap_iff (B:=L)).mp (integral_test h))
end
end
section
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable{σ k:Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable{f:MvPolynomial σ k}{g:Polynomial (MvPolynomial σ k)}{i m n:ℕ}
/- IrisGaussTag -/
section
variable{w:(σ →₀ ℕ)→ℕ}{d:σ →₀ ℕ}
def tag(w:(σ →₀ ℕ)→ℕ)(f:R₀):R₁:=
 ∑d∈f.support,Polynomial.C (monomial d (f.coeff d))*Polynomial.X^(w d)
theorem slot_sum{ι:Type}(s:Finset ι)(p:ι→R₁)(n:ℕ):
  (∑i∈s,p i).coeff n= ∑i∈s,(p i).coeff n:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>rw[sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem read_tag(w:(σ →₀ ℕ)→ℕ)(f:R₀)(hd:d∈f.support):
  ((tag w f).coeff (w d)).coeff d=f.coeff d:=by
 rw[tag,slot_sum,coeff_sum,sum_eq_single_of_mem d hd]
 · rw[Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
 intro x _ hx
 rw[Polynomial.coeff_C_mul_X_pow]
 split
 · rw[coeff_monomial,ite_eq_right hx]
 rfl
theorem tag_ne(hf:f≠0)(w:(σ →₀ ℕ)→ℕ):tag w f≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hf
 intro h
 apply mem_support_iff.mp hd
 rw[←read_tag w _ hd,h,Polynomial.coeff_zero];rfl
theorem tag_lower(hh:Polynomial.X^m*g=tag w f):
  ∀d∈f.support,m≤w d:=by
 intro d hd
 by_contra hn
 apply mem_support_iff.mp hd
 rw[←read_tag w _ hd,←hh,Polynomial.coeff_X_pow_mul',ite_eq_right hn];rfl
abbrev anchor(σ k:Type) [Field k]:MvPolynomial σ k →ₐ[k]
  FractionRing (Polynomial (MvPolynomial σ k)):=
 IsScalarTower.toAlgHom k (MvPolynomial σ k) _
abbrev slot(σ k:Type) [Field k]:FractionRing (Polynomial (MvPolynomial σ k)):=
 algebraMap (Polynomial (MvPolynomial σ k)) _ Polynomial.X
theorem anchor_value(f:R₀):
  anchor σ k f=algebraMap R₁ K₁ (Polynomial.C f):=
 IsScalarTower.algebraMap_apply R₀ R₁ K₁ f
theorem slot_ne(σ k:Type)[Field k]:slot σ k≠0:=
 (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
theorem tag_image(w:(σ →₀ ℕ)→ℕ)(f:R₀):
  algebraMap R₁ K₁ (tag w f) =
   ∑d∈f.support,anchor σ k (monomial d (f.coeff d))*(slot σ k)^(w d):=by
 simp only[tag,map_sum,map_mul,map_pow,anchor_value,slot]
end
/- IrisGaussTouch -/
section
abbrev singleton(j:σ) (n:ℕ):σ →₀ ℕ:=Finsupp.single j n
def paint(w:(σ →₀ ℕ) →+ ℕ)(s:K₁):R₀ →ₐ[k] K₁:=
 aeval (fun j=>anchor σ k (MvPolynomial.X j)*s^(w (singleton j 1)))
variable{w:(σ →₀ ℕ) →+ ℕ}
theorem paint_mono(w:(σ →₀ ℕ) →+ ℕ)(s:K₁)(d:σ →₀ ℕ)(c:k):
  paint w s (monomial d c)=anchor σ k (monomial d c)*s^(w d):=by
 induction d using Finsupp.induction with
 | zero=>
  rw[map_zero,pow_zero,mul_one,monomial_zero']
  exact((paint w s).commutes c).trans ((anchor σ k).commutes c).symm
 | single_add j n d _ _ ih=>
  have he:w (Finsupp.single j n)=w (singleton j 1)*n:=by
   have hl:Finsupp.single j n=n•singleton j 1:=by
    ext x;by_cases h:x=j
    · subst x;simp[singleton]
    simp[singleton,h]
   rw[hl,map_nsmul,smul_eq_mul,mul_comm]
  rw[add_comm (Finsupp.single j n),monomial_add_single,map_add,he,
   map_mul,map_pow,ih,map_mul,map_pow,paint,aeval_X,pow_add,pow_mul,mul_pow]
  ring
theorem paint_eq(f:R₀)(w:(σ →₀ ℕ) →+ ℕ):
  paint w (slot σ k) f=algebraMap R₁ K₁ (tag w f):=by
 rw[tag_image]
 conv=>lhs;rw[as_sum f,map_sum]
 exact sum_congr rfl (fun i _=>paint_mono ..)
theorem paint_reverse(h:∀d∈f.support,w d≤n):
  slot σ k^n*paint w (slot σ k)⁻¹ f =
   algebraMap R₁ K₁ (tag (fun d=>n-w d) f):=by
 rw[tag_image]
 conv=>lhs;rw[as_sum f,map_sum,mul_sum]
 apply sum_congr rfl
 intro d hd
 rw[paint_mono,mul_left_comm,inv_pow,←pow_sub₀ (slot σ k) (slot_ne σ k) (h d hd)]
theorem paint_injective(w:(σ →₀ ℕ) →+ ℕ):
  Function.Injective (paint w (slot σ k)):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 by_contra h
 rw[paint_eq] at hf
 exact((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (tag_ne h w)) hf
theorem paint_reverse_injective(w:(σ →₀ ℕ) →+ ℕ):
  Function.Injective (paint w (slot σ k)⁻¹):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 by_contra h
 have hs:=paint_reverse (f:=f) (w:=w) (n:=f.support.sup w)
  (fun _ hd=>le_sup hd)
 rw[hf,mul_zero] at hs
 exact((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (tag_ne h _)) hs.symm
end
/- IrisGaussCharts -/
section
def mark(i:σ):(σ →₀ ℕ) →+ ℕ where
 toFun d:=d i
 map_zero':=rfl
 map_add' _ _:=rfl
def infinity(k:Type)[Field k](i:σ):MvPolynomial σ k →ₐ[k] FractionRing (Polynomial (MvPolynomial σ k)):=
 paint (mark i) (slot σ k)⁻¹
def germ(x:σ→k):R₀ →ₐ[k] K₁:=
 (paint Finsupp.degree (slot σ k)).comp (around x)
theorem infinity_X(i j:σ):
  infinity k i (MvPolynomial.X j) =
   anchor σ k (MvPolynomial.X j)*(if i=j then (slot σ k)⁻¹ else 1):=by
 rw[infinity,paint,aeval_X]
 simp[mark,singleton,Finsupp.single_apply,eq_comm]
theorem germ_X(x:σ→k)(i:σ):
  germ x (MvPolynomial.X i)=algebraMap k K₁ (x i)+anchor σ k (MvPolynomial.X i)*slot σ k:=by
 simp[germ,around,paint,singleton,add_comm]
theorem infinity_injective(k:Type)[Field k](i:σ):
  Function.Injective (infinity k i):=paint_reverse_injective _
theorem germ_injective(x:σ→k):Function.Injective (germ x):=
 (paint_injective Finsupp.degree).comp (around_injective x)
theorem germ_lower{x:σ→k}(h:algebraMap R₁ K₁ g=germ x f/slot σ k^n):
  f∈thick x n:=by
 have he:Polynomial.X^n*g=tag Finsupp.degree (around x f):=by
  apply IsFractionRing.injective R₁ K₁
  rw[map_mul,map_pow,h,←paint_eq]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (slot_ne σ k))
 change around x f∈idealOfVars σ k^n
 exact(mem_pow_idealOfVars_iff ..).mpr (tag_lower he)
theorem infinity_upper{i:σ}(h:algebraMap R₁ K₁ g=slot σ k^n*infinity k i f):
  degreeOf i f≤n:=by
 let m:=degreeOf i f+n
 have hu:∀d∈f.support,mark i d≤ m:=fun _ hd=>
  (degreeOf_le_iff.mp le_rfl _ hd).trans (Nat.le_add_right ..)
 have he:Polynomial.X^(degreeOf i f)*g=tag (fun d=>m-mark i d) f:=by
  apply IsFractionRing.injective R₁ K₁
  rw[map_mul,map_pow,h,←paint_reverse hu,←mul_assoc]
  exact congrArg (· * infinity k i f) (pow_add (slot σ k) _ _).symm
 apply degreeOf_le_iff.mpr
 intro d hd
 have hh:degreeOf i f≤degreeOf i f+n-d i:=tag_lower he d hd
 have h₁:=degreeOf_le_iff.mp (le_refl (degreeOf i f)) d hd
 omega
end
/- IrisGaussLift -/
section
theorem descend_aux(k A K B:Type)[Field B][IsAlgClosed B][Field k][CommRing A][Field K][Algebra K B][IsIntegrallyClosed A]
  [Algebra k A][Algebra k K][Algebra A K][IsFractionRing A K][IsScalarTower k A K]
  (x:K)(h:∀(L:Type)[Field L][Algebra k L][IsAlgClosed L]
   (φ:K →ₐ[k] L)(V:ValuationSubring L),(∀a:A,φ (algebraMap A K a)∈V) →
    φ x∈V):∃a,algebraMap A K a=x:=by
 let L:=B
 let:Algebra A L:=((algebraMap K L).comp (algebraMap A K)).toAlgebra
 let:IsScalarTower A K L:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
 let:Algebra k L:=((algebraMap K L).comp (algebraMap k K)).toAlgebra
 let:IsScalarTower k K L:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
 apply fraction_test (L:=L)
 exact h L (IsScalarTower.toAlgHom k K L)
theorem descend(k A K:Type)[Field k][CommRing A][Field K][IsIntegrallyClosed A]
  [Algebra k A][Algebra k K][Algebra A K][IsFractionRing A K][IsScalarTower k A K]
  (x:K)(h:∀(L:Type)[Field L][Algebra k L][IsAlgClosed L]
   (φ:K →ₐ[k] L)(V:ValuationSubring L),(∀a:A,φ (algebraMap A K a)∈V) →
    φ x∈V):∃a,algebraMap A K a=x:=by
 exact descend_aux k A K (AlgebraicClosure K) x h
abbrev Ground(σ k:Type) [Field k]:=FractionRing (MvPolynomial σ k)
abbrev unitMap(σ k:Type) [Field k]:=
 IsScalarTower.toAlgHom k (MvPolynomial σ k) (Ground σ k)
theorem unit_value(f:R₀):unitMap σ k f=algebraMap R₀ (Ground σ k) f:=rfl
theorem transfer{L:Type} [Field L][Algebra k L](φ:K₁ →ₐ[k] L)
  {ψ:R₀ →ₐ[k] K₁}(hψ:Function.Injective ψ):
  ∃χ:Ground σ k →ₐ[k] L, ∀f:R₀,χ (unitMap σ k f)=φ (ψ f):=by
 let w:Ground σ k →ₐ[k] K₁:=IsFractionRing.liftAlgHom hψ
 refine⟨φ.comp w,fun f=> ?_⟩
 rw[AlgHom.comp_apply,unit_value]
 unfold w
 rw[IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
 rfl
theorem within_base{L:Type} [Field L][Algebra k L]{φ:K₁ →ₐ[k] L}
  {V:ValuationSubring L}(h:∀a:R₁,φ (algebraMap R₁ K₁ a)∈V):
  (∀c:k,algebraMap k L c∈V)∧φ (slot σ k)∈V ∧
   (∀f:R₀,φ (anchor σ k f)∈V):=by
 refine⟨fun c=> ?_,h _,fun f=> ?_⟩
 · rw[←φ.commutes,IsScalarTower.algebraMap_apply k R₁ K₁]
   exact h _
 rw[anchor_value]
 exact h _
end
section
variable{L:Type} [Field L][Algebra k L]{V:ValuationSubring L}
variable[Fintype σ]{x:Ground σ k}{d:σ→ℕ}
/- IrisGaussMeasure -/
section
def coord(χ:Ground σ k →ₐ[k] L)(i:σ):=χ (unitMap σ k (MvPolynomial.X i))
def Bound(x:Ground σ k)(d:σ→ℕ):Prop:=
 ∀(L:Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ:Ground σ k →ₐ[k] L)
  (V:ValuationSubring L),(∀c:k,algebraMap k L c∈V) →
  ∀a:σ→ L,(∀i,a i≠0)→(∀i,a i∈V)→(∀i,a i*coord χ i∈V) →
   (∏i,a i^(d i))*χ x∈V
def Order(x:Ground σ k)(z:σ→k)(m:ℕ):Prop:=
 ∀(L:Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ:Ground σ k →ₐ[k] L)
  (V:ValuationSubring L),(∀c:k,algebraMap k L c∈V) →
  ∀t∈V.nonunits,(∀i,Near V t (coord χ i) (algebraMap k L (z i))) →
   Multiple V (t^m) (χ x)
theorem Bound.polynomial(h:Bound x d):∃f,unitMap σ k f=x:=by
 apply descend k R₀ (Ground σ k)
 intro L _ _ _ χ V hv
 have hc (c:k):algebraMap k L c∈V:=by
  rw[←χ.commutes,IsScalarTower.algebraMap_apply k R₀ (Ground σ k)]
  exact hv _
 have hm:=h L χ V hc (fun _=>1) (fun _=>one_ne_zero) (fun _=>V.one_mem)
  (fun i=>by rw[one_mul];exact hv _)
 simpa using hm
theorem Bound.degree(h:Bound x d)(hf:unitMap σ k f=x)(i:σ):
  degreeOf i f≤d i:=by
 suffices ∃g:R₁,algebraMap R₁ K₁ g=slot σ k^(d i)*infinity k i f by
  obtain⟨g,hg⟩:=this
  exact infinity_upper hg
 apply descend k R₁ K₁
 intro L _ _ _ φ V hv
 obtain⟨hc,ht,ha⟩:=within_base hv
 obtain⟨χ,hχ⟩:=transfer φ (infinity_injective k i)
 let t:=φ (slot σ k)
 have ht':t≠0:=(map_ne_zero_iff _ φ.injective).mpr (slot_ne σ k)
 let a:σ→ L:=fun j=>if i=j then t else 1
 have h₁:∀j,a j≠0:=fun j=>by unfold a;split<;>first | exact ht' | exact one_ne_zero
 have h₂:∀j,a j∈V:=fun j=>by
  unfold a;split
  · exact ht
  exact V.one_mem
 have h₃ (j:σ):a j*coord χ j∈V:=by
  rw[coord,hχ,infinity_X,map_mul]
  unfold a
  by_cases hj:i=j
  · rw[ite_eq_left hj,ite_eq_left hj,map_inv₀,mul_left_comm,mul_inv_cancel₀ ht',mul_one]
    exact ha _
  rw[ite_eq_right hj,ite_eq_right hj,map_one,one_mul,mul_one]
  exact ha _
 have h₄:(∏j,a j^d j)=t^(d i):=by
  rw[prod_eq_single i]
  · simp[a]
  · intro j _ hj
    simp[a,Ne.symm hj]
  simp
 have hh:=h L χ V hc a h₁ h₂ h₃
 rw[h₄,←hf,hχ] at hh
 rw[map_mul,map_pow]
 exact hh
end
/- IrisGaussOrder -/
section
theorem Order.thick{z:σ→k}(h:Order x z m)(hf:unitMap σ k f=x):
  f∈Koala73.Geometry.thick z m:=by
 suffices ∃g:R₁,algebraMap R₁ K₁ g=germ z f/slot σ k^m by
  obtain⟨g,hg⟩:=this
  exact germ_lower hg
 apply descend k R₁ K₁
 intro L _ _ _ φ V hv
 obtain⟨hc,ht,ha⟩:=within_base hv
 obtain⟨χ,hχ⟩:=transfer φ (germ_injective z)
 let t:=φ (slot σ k)
 have ht':t≠0:=(map_ne_zero_iff _ φ.injective).mpr (slot_ne σ k)
 rw[map_div₀,map_pow]
 by_cases he:t∈V.nonunits
 · have h₁ (j:σ):Near V t (coord χ j) (algebraMap k L (z j)):=by
    rw[Near,coord,hχ,germ_X,map_add,map_mul,φ.commutes,add_sub_cancel_left]
    exact(Multiple.base _ _).left (ha _)
   obtain⟨a,ha',h₂⟩:=h L χ V hc t he h₁
   rw[←hf,hχ] at h₂
   rw[h₂,mul_div_cancel_left₀ _ (pow_ne_zero m ht')]
   exact ha'
 have hx:φ (germ z f)∈V:=by
  rw[germ,AlgHom.comp_apply,paint_eq]
  exact hv _
 rw[div_eq_mul_inv,←inv_pow]
 exact mul_mem hx (pow_mem (Live.inv he) _)
theorem Bound.eliminate(h:Bound x d)(hx:x≠0):
  ∃f:R₀,f≠0∧(∀i,degreeOf i f≤d i) ∧
   ∀z m,Order x z m→f∈thick z m:=by
 obtain⟨f,hf⟩:=h.polynomial
 exact⟨f,fun h₀=>hx (by rw[←hf,h₀,map_zero]),h.degree hf,
  fun _ _ hu=>hu.thick hf⟩
end
end
end
section
open Polynomial Finset
open scoped Polynomial Classical
/- IrisGaussNorm -/
section
variable{F K L:Type} [Field F][Field K][Field L]
variable{f g:K[X]}{x:AdjoinRoot f}{n:ℕ}
omit [Field L] in
theorem list_packet{s:Multiset L}(h:s.card=n):
  ∃p:Fin n→ L,s= ↑(List.ofFn p):=by
 subst n
 induction s using Quotient.inductionOn with | _ l
 exact⟨l.get,by rw[List.ofFn_get];rfl⟩
omit [Field L] in
theorem prod_list{R:Type} [CommMonoid R](p:Fin n→ L)(g:L→R):
  (Multiset.map g ↑(List.ofFn p)).prod= ∏i,g (p i):=by
 rw[Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
 rfl
def representative(f:K[X])(x:AdjoinRoot f):K[X]:=
 (AdjoinRoot.mk_surjective x).choose
theorem mk_rep(x:AdjoinRoot f):AdjoinRoot.mk f (representative f x)=x:=
 (AdjoinRoot.mk_surjective x).choose_spec
def normOf(f:K[X])(x:AdjoinRoot f):=
 f.resultant (representative f x)/f.leadingCoeff^(representative f x).natDegree
theorem normOf_ne(hf:Irreducible f)(hx:x≠0):normOf f x≠0:=by
 have hg:¬ f∣representative f x:=fun h=>hx ((mk_rep _).symm.trans
  (AdjoinRoot.mk_eq_zero.mpr h))
 exact div_ne_zero (resultant_ne_zero _ _ ((hf.isCoprime_or_dvd _).resolve_right hg))
  (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))
variable[Algebra F K][Algebra F L][IsAlgClosed L]
theorem normOf_factor(hf:f≠0)(χ:K →ₐ[F] L):
  ∃τ:Fin f.natDegree→(AdjoinRoot f →ₐ[F] L),
   (∀i c,τ i (AdjoinRoot.of f c)=χ c) ∧
   f.map χ.toRingHom=C (χ f.leadingCoeff) *
    ∏i,(Polynomial.X-C (τ i (AdjoinRoot.root f))) ∧
   ∀x:AdjoinRoot f,χ (normOf f x)= ∏i,τ i x:=by
 let u:=χ.toRingHom
 have hi:Function.Injective u:=χ.injective
 have hs:=IsAlgClosed.splits (f.map u)
 have hl:=hs.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective hi _)
 obtain⟨p,hp⟩:=list_packet hl
 have he (i:Fin f.natDegree):eval₂ u (p i) f=0:=by
  rw[eval₂_eq_eval_map]
  apply(mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf)).mp
  rw[hp,Multiset.mem_coe]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩
 let τ (i:Fin f.natDegree):=AdjoinRoot.liftAlgHom f χ (p i) (he i)
 refine⟨τ,fun i c=>AdjoinRoot.liftAlgHom_of ..,?_,?_⟩
 · have hh:=hs.eq_prod_roots
   rw[leadingCoeff_map_of_injective hi,hp,prod_list] at hh
   simp only[τ,AdjoinRoot.liftAlgHom_root]
   exact hh
 intro x
 let g:=representative f x
 have h₁:u (f.resultant g)=u f.leadingCoeff^g.natDegree *
   ∏i,(g.map u).eval (p i):=by
  have hq:=resultant_eq_prod_eval (f.map u) (g.map u) g.natDegree natDegree_map_le hs
  rw[natDegree_map_eq_of_injective hi f,resultant_map_map,hp,prod_list,
   leadingCoeff_map_of_injective hi] at hq
  exact hq
 change u (f.resultant g/f.leadingCoeff^g.natDegree)=_
 rw[map_div₀,h₁,map_pow,mul_div_cancel_left₀ _
  (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr (leadingCoeff_ne_zero.mpr hf)))]
 apply prod_congr rfl
 intro i hi
 conv=>rhs;rw[←mk_rep x]
 exact(AdjoinRoot.liftAlgHom_mk f χ (p i) (he i) g).trans
  (eval₂_eq_eval_map u) |>.symm
end
section
variable{k L:Type} [Field k][Field L][Algebra k L]
local notation "R₀" => MvPolynomial (Fin 3) k
local notation "K₀" => Ground (Fin 3) k
variable{f:Polynomial (Ground (Fin 3) k)}{r:AdjoinRoot f}
variable{x y a b D A B m n:ℕ}
/- IrisGaussBounds -/
section
def cost(α:Fin 3→ L)(a b x:ℕ):=α 1^a*α 2^b*α 0^x
structure Scale(χ:K₀ →ₐ[k] L) (V:ValuationSubring L) (α:Fin 3→ L):Prop where
 base:∀c:k,algebraMap k L c∈V
 nonzero:∀i,α i≠0
 member:∀i,α i∈V
 position:∀i,α i*coord χ i∈V
def PlaneCap(f:Polynomial K₀)(a b x:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(α:Fin 3→ L),Scale χ V α →
  Within V (C (cost α a b x)*shrink (α 0) (f.map χ.toRingHom))
def RootCap(f:Polynomial K₀)(r:AdjoinRoot f)(A B D m:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(α:Fin 3→ L),Scale χ V α →
  ∀τ:AdjoinRoot f →ₐ[k] L,(∀c,τ (AdjoinRoot.of f c)=χ c) →
  ∀q,Normal V (α 0*τ (AdjoinRoot.root f)) q→cost α A B D*q^m*τ r∈V
def sweep(f:Polynomial K₀)(r:AdjoinRoot f)(m:ℕ):=
 f.leadingCoeff^m*normOf f r
theorem sweep_ne(m:ℕ)(hf:Irreducible f)(hr:r≠0):
  sweep f r m≠0:=
 mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero)) (normOf_ne hf hr)
def widths(x y a b D m A B:ℕ):Fin 3→ℕ:=
 ![y*D+(x-y)*m,y*A+a*m,y*B+b*m]
theorem widths_cost(α:Fin 3→ L):
  (∏i,α i^(widths x y a b D m A B i)) =
   cost α a b (x-y)^m*cost α A B D^y:=by
 simp[Fin.prod_univ_three,widths,cost,pow_add,mul_pow]
 simp only[←pow_mul]
 ring
theorem sweep_bound(hf:f≠0)(hy:f.natDegree=y)(hx:y≤x)
  (hp:PlaneCap f a b x)(hr:RootCap f r A B D m):
  Bound (sweep f r m) (widths x y a b D m A B):=by
 intro L _ _ _ χ V hc α h₁ h₂ h₃
 have h:Scale χ V α:=⟨hc,h₁,h₂,h₃⟩
 obtain⟨τ,ht,he,hn⟩:=normOf_factor hf χ
 have hy': #(univ:Finset (Fin f.natDegree))=y:=by simp[hy]
 have hh:=norm_bound (a:=α 0) (h₁ 0) (hy'.le.trans hx)
  (m:=m) (w:=cost α A B D) (H:=fun i=>τ i r)
  (c:=α 1^a*α 2^b) he (hp L χ V α h)
  (fun i _ q hq=>hr L χ V α h _ (ht i) q hq)
 rw[hy'] at hh
 rw[widths_cost,sweep,map_mul,map_pow,hn]
 exact hh
end
/- IrisGaussVisit -/
section
variable{z:Fin 3→k}{χ:K₀ →ₐ[k] L}{V:ValuationSubring L}{t:L}
structure Chart(χ:K₀ →ₐ[k] L) (V:ValuationSubring L) (t:L) (z:Fin 3→k):
  Prop where
 base:∀c:k,algebraMap k L c∈V
 positive:t∈V.nonunits
 near:∀i,Near V t (coord χ i) (algebraMap k L (z i))
theorem Near.bound{x y:L}(hx:Near V t x y)(ht:t∈V.nonunits)(hy:y∈V):
  x∈V:=by
 simpa only[sub_add_cancel] using add_mem (Multiple.bound hx (V.nonunits_le ht)) hy
theorem shrink_one(g:L[X]):shrink 1 g=g:=by
 ext n
 simp only[shrink_coeff,inv_one,one_pow,mul_one]
theorem cost_one(a b x:ℕ):cost (1:Fin 3→ L) a b x=1:=by simp[cost]
def Visit(f:K₀[X])(r:AdjoinRoot f)(z:Fin 3→k)(u:k)(n:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(t:L),Chart χ V t z →
  Multiple V t ((f.map χ.toRingHom).eval (algebraMap k L u)) ∧
  Live V ((derivative (f.map χ.toRingHom)).eval (algebraMap k L u)) ∧
  ∀τ:AdjoinRoot f →ₐ[k] L,(∀c,τ (AdjoinRoot.of f c)=χ c) →
   Near V t (τ (AdjoinRoot.root f)) (algebraMap k L u)→Multiple V (t^n) (τ r)
theorem sweep_order{u:k}(hf:f≠0)(hp:PlaneCap f a b x)
  (hr:RootCap f r A B D m)(hv:Visit f r z u n):
  Order (sweep f r m) z n:=by
 intro L _ _ _ χ V hc t ht hz
 have h:Chart χ V t z:=⟨hc,ht,hz⟩
 obtain⟨τ,hτ,he,hn⟩:=normOf_factor hf χ
 have hs:Scale χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.near i).bound ht (hc _)
 have hw:=hp L χ V 1 hs
 rw[cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hw
 have h₁ (i:Fin f.natDegree) (_:i∈univ) (q:L)
   (hq:Normal V (τ i (AdjoinRoot.root f)) q):
   q^m*τ i r∈V:=by
  have hh:=hr L χ V 1 hs _ (hτ i) q
   (by rw[Pi.one_apply,one_mul];exact hq)
  rwa[cost_one,one_mul] at hh
 obtain⟨h₀,hu,h₂⟩:=hv L χ V t h
 rw[sweep,map_mul,map_pow,hn]
 exact norm_order he hw h₁ (hc u) ht h₀ hu (fun i _=>h₂ _ (hτ i))
end
end
end
end Iris71.Gauss
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
section
open Atlas71 Atlas71.Multi Gauss
open MvPolynomial (degreeOf)
open scoped Polynomial Classical
section
variable{k:Type} [Field k]
abbrev Pair(k:Type) [Field k]:=MvPolynomial (Fin 2) k
def insertV(k:Type)[Field k]:Polynomial k →ₐ[k] Pair k:=
 Polynomial.aeval (MvPolynomial.X 0)
def takeV(k:Type)[Field k]:Pair k →ₐ[k] Polynomial k:=
 MvPolynomial.aeval ![Polynomial.X,0]
theorem take_insert(f:Polynomial k):takeV k (insertV k f)=f:=by
 have e:(takeV k).comp (insertV k)=AlgHom.id k _:=by
  ext
  simp only[AlgHom.comp_apply,AlgHom.id_apply,insertV,Polynomial.aeval_X,
   takeV,MvPolynomial.aeval_X];rfl
 exact DFunLike.congr_fun e f
theorem insert_take{F:Pair k}(hw:degreeOf 1 F=0):insertV k (takeV k F)=F:=by
 let g:=(insertV k).comp (takeV k)
 let i:=AlgHom.id k (Pair k)
 apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(g.commutes c).trans (i.commutes c).symm
 intro j hj _
 change insertV k (takeV k (MvPolynomial.X j))=MvPolynomial.X j
 rw[takeV,MvPolynomial.aeval_X]
 fin_cases j
 · exact Polynomial.aeval_X (R:=k) _
 exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem insert_degree(f:Polynomial k):degreeOf 0 (insertV k f)=f.natDegree:=by
 have e:MvPolynomial.finSuccEquiv k 1 (insertV k f) =
   f.map (MvPolynomial.C (σ:=Fin 1)):=by
  induction f using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,hp,hq,Polynomial.map_add]
  | monomial n a=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insertV,
    Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
    AlgEquiv.commutes,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
   rfl
 rw[←MvPolynomial.natDegree_finSuccEquiv,e,
  Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
theorem take_prime{F:Pair k}(hw:degreeOf 1 F=0)
  (hp:Prime F):Prime (takeV k F):=by
 constructor
 · intro hh
   exact hp.ne_zero ((insert_take hw).symm.trans (by rw[hh,map_zero]))
 constructor
 · intro hh
   exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertV k))
 intro a b hab
 have ht:=map_dvd (insertV k) hab
 rw[map_mul,insert_take hw] at ht
 rcases hp.dvd_or_dvd ht with h|h
 · left
   have he:=map_dvd (takeV k) h
   rwa[take_insert] at he
 right
 have he:=map_dvd (takeV k) h
 rwa[take_insert] at he
end
def fieldSlots:(Fin 2 ⊕ Fin 3) ≃ Fin 5:=
 (finSumFinEquiv.trans (Equiv.swap 0 2)).trans (Equiv.swap 1 2)
abbrev Scalar:=Ground (Fin 3) Ω
def plane:R →ₐ[Ω] Polynomial Scalar:=
 ((takeV Scalar).restrictScalars Ω).comp (generic fieldSlots Ω)
variable{F G:R}
theorem field_degree(i:Fin 2)(F:R):
  degreeOf i (generic fieldSlots Ω F)=degreeOf (fieldSlots (.inl i)) F:=by
 rw[MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup]
 exact wt_generic fieldSlots (fun m=>m i) F
theorem field_free(h:degreeOf 2 F=0):
  degreeOf 1 (generic fieldSlots Ω F)=0:=by rw[field_degree];exact h
theorem plane_degree(h:degreeOf 2 F=0):(plane F).natDegree=planeY F:=by
 change (takeV Scalar (generic fieldSlots Ω F)).natDegree=_
 rw[←insert_degree,insert_take (field_free h),field_degree]
 rfl
theorem plane_proper(hw:degreeOf 2 F=0)(hy:0<planeY F):
  Ideal.span {generic fieldSlots Ω F}≠ ⊤ := by
 intro hh
 have hu:=(Ideal.span_singleton_eq_top.mp hh).map (takeV Scalar)
 exact(Nat.ne_of_gt hy) ((plane_degree hw).symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
theorem plane_prime(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F):
  Prime (plane F):=by
 have ht:=(incident_prime fieldSlots hp (plane_proper hw hy)
  (Ideal.mem_span_singleton_self _)).1
 have hn:=(map_ne_zero_iff _ (generic_injective fieldSlots Ω)).mpr hp.ne_zero
 exact take_prime (field_free hw) ((Ideal.span_singleton_prime hn).mp ht)
theorem plane_dvd(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (hg:degreeOf 2 G=0)(he:plane F∣plane G):F∣G:=by
 apply incident_dvd fieldSlots hp (plane_proper hw hy) (Ideal.mem_span_singleton_self _)
 have hh:=map_dvd (insertV Scalar) he
 change insertV Scalar (takeV Scalar (generic fieldSlots Ω F))∣insertV Scalar (takeV Scalar (generic fieldSlots Ω G)) at hh
 rwa[insert_take (field_free hw),insert_take (field_free hg)] at hh
end
/- IrisRadialUnpack -/
section
open MvPolynomial Finset Gauss
open scoped Classical
variable{i:Fin 5}{F:R}{n:ℕ}{d:Fin 5 →₀ ℕ}
def unpack(i:Fin 5):R →ₐ[Ω] Polynomial R:=
 aeval (fun j=>if j=i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem unpack_free(hw:degreeOf i F=0):unpack i F=Polynomial.C F:=by
 apply MvPolynomial.hom_congr_vars (f₁:=(unpack i).toRingHom)
  (f₂:=(Polynomial.C:R →+* Polynomial R)) (p₁:=F) _ _ rfl
 · ext c:1
   exact(unpack i).commutes c
 intro j hj _
 have h:j≠i:=by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
 change unpack i (MvPolynomial.X j)=Polynomial.C (MvPolynomial.X j)
 rw[unpack,aeval_X,ite_eq_right h]
theorem unpack_at(i:Fin 5)(F:R):
  (unpack i F).eval (MvPolynomial.X i)=F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[unpack_free (degreeOf_C _ _),Polynomial.eval_C]
 | add f g hf hg=>rw[map_add,Polynomial.eval_add,hf,hg]
 | mul_X f j hf=>
  rw[map_mul,Polynomial.eval_mul,hf,unpack,aeval_X]
  split
  · subst j;rw[Polynomial.eval_X]
  rw[Polynomial.eval_C]
theorem unpack_mono(i:Fin 5)(d:Fin 5 →₀ ℕ)(c:Ω):
  unpack i (monomial d c) =
   Polynomial.C (monomial (d.erase i) c)*Polynomial.X^(d i):=by
 by_cases h:c=0
 · rw[h,map_zero,map_zero,map_zero,map_zero,zero_mul]
 have he:d=d.erase i+Finsupp.single i (d i):=by
  ext j;by_cases hj:j=i
  · subst j;simp
  simp[Finsupp.erase_ne hj,hj]
 have hw:degreeOf i (monomial (d.erase i) c)=0:=by
  rw[degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
 conv_lhs=>rw[he,monomial_add_single,map_mul,unpack_free hw,map_pow,unpack,aeval_X,ite_eq_left rfl]
theorem unpack_support(h:d∈((unpack i F).coeff n).support):
  ∃e∈F.support,e i=n∧d=e.erase i:=by
 by_contra! hc
 apply mem_support_iff.mp h
 conv_lhs=>rw[as_sum F,map_sum,slot_sum,coeff_sum]
 refine sum_eq_zero (fun e he=> ?_)
 rw[unpack_mono,Polynomial.coeff_C_mul_X_pow]
 split
 next h=>
  rw[coeff_monomial,ite_eq_right]
  exact(hc e he h.symm).symm
 rfl
theorem unpack_clean(i:Fin 5)(F:R)(n:ℕ):
  degreeOf i ((unpack i F).coeff n)=0:=by
 rw[degreeOf_eq_sup]
 apply Nat.eq_zero_of_le_zero
 apply Finset.sup_le
 intro d hd
 obtain⟨e,_,_,rfl⟩:=unpack_support hd
 exact Finsupp.erase_same.le
theorem unpack_degree(i:Fin 5)(F:R):(unpack i F).natDegree≤degreeOf i F:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 by_contra hc
 obtain⟨d,hd⟩:=support_nonempty.mpr hc
 obtain⟨e,he,rfl,_⟩:=unpack_support hd
 exact hn.not_ge (monomial_le_degreeOf i he)
end
/- IrisRadialQuotient -/
section
open Atlas71.Multi Gauss
open MvPolynomial (aeval degreeOf)
open scoped Classical Polynomial
variable{F G:R}
abbrev Root(F:R):=AdjoinRoot (plane F)
def residue(F:R):R →+* Root F:=
 (AdjoinRoot.mk (plane F)).comp plane.toRingHom
def vertical(F:R):R →+* Polynomial (Root F):=
 (Polynomial.mapRingHom (residue F)).comp (unpack 2).toRingHom
theorem residue_dvd(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (hg:degreeOf 2 G=0)(he:residue F G=0):F∣G:=
 plane_dvd hp hw hy hg (AdjoinRoot.mk_eq_zero.mp he)
theorem vertical_free(F:R)(hw:degreeOf 2 G=0):
  vertical F G=Polynomial.C (residue F G):=by
 change (unpack 2 G).map _=_
 rw[unpack_free hw,Polynomial.map_C]
theorem vertical_coeff(F G:R)(i:ℕ):
  (vertical F G).coeff i=residue F ((unpack 2 G).coeff i):=by
 change ((unpack 2 G).map _).coeff i=_
 rw[Polynomial.coeff_map]
theorem vertical_dvd(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (he:vertical F G=0):F∣G:=by
 have hd:Polynomial.C F∣unpack 2 G:=by
  apply(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply residue_dvd hp hw hy (unpack_clean ..)
  rw[←vertical_coeff,he,Polynomial.coeff_zero]
 have hv:=Polynomial.eval_dvd (x:=MvPolynomial.X 2) hd
 rwa[Polynomial.eval_C,unpack_at] at hv
def initial(i:Fin 3):Scalar:=unitMap (Fin 3) Ω (MvPolynomial.X i)
theorem plane_main(i:Fin 2):plane (MvPolynomial.X (fieldSlots (.inl i))) =
  (![Polynomial.X,0]:Fin 2→ Polynomial Scalar) i:=by
 change takeV Scalar (generic fieldSlots Ω (MvPolynomial.X (fieldSlots (.inl i))))=_
 rw[generic_left,takeV,MvPolynomial.aeval_X]
theorem plane_aux(i:Fin 3):plane (MvPolynomial.X (fieldSlots (.inr i))) =
  Polynomial.C (initial i):=by
 change takeV Scalar (generic fieldSlots Ω (seedPoly fieldSlots Ω i))=_
 rw[generic_right,AlgHom.commutes];rfl
theorem plane_X(i:Fin 5):plane (MvPolynomial.X i) =
  ![Polynomial.C (initial 0),Polynomial.X,0,Polynomial.C (initial 1),Polynomial.C (initial 2)] i:=by
 fin_cases i
 · exact plane_aux 0
 · exact plane_main 0
 · exact plane_main 1
 · exact plane_aux 1
 exact plane_aux 2
variable{L:Type} [Field L][Algebra Ω L]
def row(χ:Scalar →ₐ[Ω] L)(u w:L):Fin 5→ L:=
 ![Gauss.coord χ 0,u,w,Gauss.coord χ 1,Gauss.coord χ 2]
theorem plane_eval(χ:Scalar →ₐ[Ω] L)(u:L)(G:R):
  ((plane G).map χ.toRingHom).eval u=aeval (row χ u 0) G:=by
 induction G using MvPolynomial.induction_on with
 | C c=>
  rw[MvPolynomial.aeval_C]
  change ((plane (algebraMap Ω R c)).map _).eval _=_
  rw[plane.commutes]
  change ((Polynomial.C (algebraMap Ω Scalar c)).map _).eval _=_
  rw[Polynomial.map_C,Polynomial.eval_C];exact χ.commutes c
 | add f g hf hg=>rw[map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg,map_add]
 | mul_X f i hf=>
  rw[map_mul,Polynomial.map_mul,Polynomial.eval_mul,hf,map_mul,MvPolynomial.aeval_X,plane_X]
  fin_cases i<;>simp[row,initial,Gauss.coord]
theorem residue_eval(χ:Scalar →ₐ[Ω] L)(τ:Root F →ₐ[Ω] L)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)(G:R):
  τ (residue F G)=aeval (row χ (τ (AdjoinRoot.root (plane F))) 0) G:=by
 rw[←plane_eval]
 change τ (AdjoinRoot.mk (plane F) (plane G))=_
 generalize plane G=f
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
   Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  congr 1;exact ht c
end
/- IrisRadialScale -/
section
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable{F:R}{d w a b i:ℕ}
def Dims(F:R)(d w a b:ℕ):Prop:=
 ∀e∈F.support,e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a∧e 4≤b
theorem dims_plane(hw:degreeOf 2 F=0):
  Dims F (planeX F) (planeY F) (planeA F) (planeB F):=by
 intro e he
 have h:e 2=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le e he)
 refine⟨Finset.le_sup (f:=jetF slots) he,?_,monomial_le_degreeOf 3 he,monomial_le_degreeOf 4 he⟩
 rw[h,mul_zero,add_zero]
 exact monomial_le_degreeOf 1 he
theorem dims_raw{H:Flow.Raw}(hf:Flow.Fits H d w a b):
  Dims (Flow.includeRaw H) d w a b:=by
 intro e he
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hf e (by rwa[Flow.raw_support] at he)
 exact⟨by omega,by omega,h₄,h₅⟩
theorem Dims.bound(h:Dims F d w a b):degreeOf 2 F≤w/2:=by
 rw[degreeOf_le_iff]
 intro e he
 have:=(h e he).2.1
 omega
theorem Dims.unpackV(h:Dims F d w a b):
  Dims ((unpack 1 F).coeff i) (d-i) (w-i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=unpack_support he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠1),
  Finsupp.erase_ne (by decide:(2:Fin 5)≠1),Finsupp.erase_ne (by decide:(3:Fin 5)≠1),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠1)]
 exact⟨by omega,by omega,h₃,h₄⟩
theorem Dims.unpackW(h:Dims F d w a b):
  Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=unpack_support he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(1:Fin 5)≠2),Finsupp.erase_ne (by decide:(3:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠2)]
 exact⟨by omega,by omega,h₃,h₄⟩
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{α:Fin 3→ L}{q v:L}
theorem Dims.scale(h:Dims F d w a b)(hc:Scale χ V α)
  (hq:q∈V)(hv:q*(α 0*v)∈V):
  Gauss.cost α a b d*q^w*aeval (row χ v 0) F∈V:=by
 rw[as_sum F,map_sum,Finset.mul_sum]
 apply V.sum_mem
 intro e he
 obtain⟨h₀,h₁,h₂,h₃⟩:=h e he
 obtain⟨d',hd⟩:=Nat.exists_eq_add_of_le (by omega:e 0+e 1≤d)
 obtain⟨w',hw⟩:=Nat.exists_eq_add_of_le (by omega:e 1≤w)
 obtain⟨a',ha⟩:=Nat.exists_eq_add_of_le h₂
 obtain⟨b',hb⟩:=Nat.exists_eq_add_of_le h₃
 have hh:algebraMap Ω L (F.coeff e) *
   ((α 0*Gauss.coord χ 0)^e 0*(q*(α 0*v))^e 1*(0:L)^e 2 *
    (α 1*Gauss.coord χ 1)^e 3*(α 2*Gauss.coord χ 2)^e 4) *
   (α 0^d'*q^w'*α 1^a'*α 2^b')∈V:=by
  exact mul_mem (mul_mem (hc.base _) (mul_mem (mul_mem (mul_mem
   (mul_mem (pow_mem (hc.position 0) _) (pow_mem hv _)) (pow_mem V.zero_mem _))
   (pow_mem (hc.position 1) _)) (pow_mem (hc.position 2) _)))
   (mul_mem (mul_mem (mul_mem (pow_mem (hc.member _) _) (pow_mem hq _))
    (pow_mem (hc.member _) _)) (pow_mem (hc.member _) _))
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_five]
 change Gauss.cost α a b d*q^w*(algebraMap Ω L (F.coeff e) *
  (Gauss.coord χ 0^e 0*v^e 1*(0:L)^e 2*Gauss.coord χ 1^e 3*Gauss.coord χ 2^e 4))∈V
 convert hh using 1
 simp only[Gauss.cost,hd,hw,ha,hb,pow_add,mul_pow]
 ring
end
section
open Atlas71.Multi Gauss
/- IrisRadialCaps -/
section
open MvPolynomial (aeval degreeOf)
open Polynomial (C)
open scoped Classical
variable{F Q:R}{d w a b i:ℕ}
variable{L:Type} [Field L]
theorem rescale_cost{α:Fin 3→ L}{q:L}(hα:α 0≠0)(hq:q≠0)
  (hi:i≤d)(hj:2*i≤w):
  Gauss.cost α a b d*q^w*(α 0*q^2)⁻¹^i =
   Gauss.cost α a b (d-i)*q^(w-2*i):=by
 simp only[Gauss.cost,pow_sub₀ _ hα hi,pow_sub₀ _ hq hj,
  pow_mul,mul_inv,mul_pow,inv_pow]
 ring
variable[Algebra Ω L]{χ:Scalar →ₐ[Ω] L}{V:ValuationSubring L}
variable{α:Fin 3→ L}{q:L}{τ:Root F →ₐ[Ω] L}
theorem plane_unpack(χ:Scalar →ₐ[Ω] L)(F:R):(plane F).map χ.toRingHom =
  (unpack 1 F).map (aeval (row χ 0 0)).toRingHom:=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[unpack_free (MvPolynomial.degreeOf_C _ _),Polynomial.map_C]
  change (plane (algebraMap Ω R c)).map _=C (aeval _ (algebraMap Ω R c))
  rw[plane.commutes,AlgHom.commutes]
  change (C (algebraMap Ω Scalar c)).map _=_
  rw[Polynomial.map_C];exact congrArg C (χ.commutes c)
 | add f g hf hg=>rw[map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,plane_X,
   unpack,MvPolynomial.aeval_X]
  congr 1
  fin_cases i<;>simp[row,initial,Gauss.coord]
theorem plane_cap(hw:degreeOf 2 F=0):
  PlaneCap (plane F) (planeA F) (planeB F) (planeX F):=by
 intro L _ _ χ V α hc i
 rw[Polynomial.coeff_C_mul,shrink_coeff,plane_unpack,Polynomial.coeff_map]
 by_cases hi:i≤planeX F
 · have h:=((dims_plane hw).unpackV (i:=i)).scale hc V.one_mem
    (v:=0) (by rw[mul_zero,mul_zero];exact V.zero_mem)
   rw[one_pow,mul_one,Gauss.cost,pow_sub₀ _ (hc.nonzero 0) hi] at h
   rw[Gauss.cost,inv_pow]
   change _*(aeval (row χ 0 0) _*_)∈V
   rw[mul_comm (aeval (row χ 0 0) _),←mul_assoc,mul_assoc (_*_) (α 0^_)]
   exact h
 have hh:degreeOf 1 F≤planeX F:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(dims_plane hw e he).1
  omega
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt
  (((unpack_degree 1 F).trans hh).trans_lt (lt_of_not_ge hi)),map_zero,zero_mul,mul_zero]
 exact V.zero_mem
theorem Dims.atRoot(h:Dims Q d w a b)(hc:Scale χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  Gauss.cost α a b d*q^w*τ (residue F Q)∈V:=by
 rw[residue_eval χ τ ht]
 exact h.scale hc hq.scale hq.slot
theorem Dims.scale_vertical(h:Dims Q d w a b)(hc:Scale χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  Within V (C (Gauss.cost α a b d*q^w) *
   shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)):=by
 intro i
 rw[Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
 by_cases he:(unpack 2 Q).coeff i=0
 · rw[he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
 obtain⟨e,he'⟩:=MvPolynomial.support_nonempty.mpr he
 obtain⟨g,hg,hgi,_⟩:=unpack_support he'
 obtain⟨h₀,h₁,_⟩:=h g hg
 rw[mul_comm (τ.toRingHom _),←mul_assoc,
  rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
 exact(h.unpackW (i:=i)).atRoot hc ht hq
end
/- IrisRadialTrim -/
section
open Polynomial (C)
open scoped Classical
variable{F Q D N:R}{d w A B x y a b j r:ℕ}
variable{L:Type} [Field L]
theorem scale_shift{α:Fin 3→ L}{q z u:L}
  (hx:0<x)(hy:0<y)(a b:ℕ):
  (Gauss.cost α a b (x-1)*q^(y-1)*z)*((α 0*q^2)*u) =
  Gauss.cost α a b x*q^(y+1)*(z*u):=by
 have h₀:α 0^x=α 0^(x-1)*α 0:=by rw[←pow_succ,Nat.sub_add_cancel hx]
 have h₁:q^(y+1)=q^(y-1)*q^2:=by rw[←pow_add,show y-1+2=y+1 by omega]
 rw[Gauss.cost,Gauss.cost,h₀,h₁]
 ring
theorem scale_balance(α:Fin 3→ L)(q z u:L)(A B d w a b x y r:ℕ):
  (Gauss.cost α a b x*q^y*z)^r*(Gauss.cost α A B d*q^w*u) =
  Gauss.cost α (A+a*r) (B+b*r) (d+x*r)*q^(w+y*r)*(z^r*u):=by
 simp only[Gauss.cost,pow_add,pow_mul,mul_pow]
 ring
structure Balance(F N D:R) (x y a b:ℕ) (G:Root F):Prop where
 positive:0<y
 ordered:y≤x
 top:Dims N x (y+1) a b
 bottom:Dims D (x-1) (y-1) a b
 equation:residue F D*G= -residue F N
variable{G:Root F}{Q':Polynomial (Root F)}
theorem Balance.cap(p:Balance F N D x y a b G)(h:Dims Q d w A B)
  (hf:vertical F Q=(Polynomial.X-C G)^j*Q')(hi:j≤d)(hj:2*j≤w)
  (hn:Q'.natDegree≤j+r):
  RootCap (plane F) (residue F D^r*Q'.eval G)
   (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r):=by
 intro L _ _ χ V α hc τ ht q hq
 have hb:=p.bottom.atRoot hc ht hq
 have hb':(Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
   ((α 0*q^2)*τ G)∈V:=by
  rw[scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
   map_neg,mul_neg]
  exact neg_mem (p.top.atRoot hc ht hq)
 have he:=h.scale_vertical hc ht hq
 rw[hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
  Polynomial.map_X,Polynomial.map_C] at he
 have hu:=shrink_trim (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
  he (Polynomial.natDegree_map_le.trans hn) hb hb'
 rw[rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
  Polynomial.eval_map_apply,scale_balance] at hu
 rw[map_mul,map_pow]
 exact hu
end
end
end Iris71.Geo.Radial
/- IrisRadialNear -/
section
namespace Iris71.Gauss
open Koala73.Geometry MvPolynomial
open scoped Classical
variable{σ k L:Type} [Field k][Field L][Algebra k L]
variable{V:ValuationSubring L}{a b c d t:L}
theorem Near.add(ha:Near V t a b)(hc:Near V t c d):Near V t (a+c) (b+d):=by
 unfold Near
 rw[add_sub_add_comm]
 exact Multiple.sum ha hc
theorem Near.mul(ha:Near V t a b)(hc:Near V t c d)(hb:b∈V)(h:c∈V):
  Near V t (a*c) (b*d):=by
 unfold Near
 rw[show a*c-b*d=(a-b)*c+b*(c-d) by ring]
 exact(Multiple.right ha h).sum (Multiple.left hc hb)
theorem live_base(h:∀c:k,algebraMap k L c∈V){x:k}(hx:x≠0):
  Live V (algebraMap k L x):=by
 intro he
 rcases V.mem_nonunits_iff_or.mp he with he|he
 · exact hx ((map_eq_zero_iff _ (algebraMap k L).injective).mp he)
 exact he (by rw[←map_inv₀];exact h _)
structure Approx(V:ValuationSubring L) (t:L) (x:σ→ L) (z:σ→k):Prop where
 base:∀c:k,algebraMap k L c∈V
 positive:t∈V.nonunits
 near:∀i,Near V t (x i) (algebraMap k L (z i))
variable{x:σ→ L}{z:σ→k}{F:MvPolynomial σ k}{n:ℕ}
theorem Approx.eval(h:Approx V t x z)(F:MvPolynomial σ k):
  Near V t (aeval x F) (algebraMap k L (aeval z F)):=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[aeval_C,aeval_C,Algebra.algebraMap_self_apply,Near,sub_self]
  exact Multiple.zero _ _
 | add f g hf hg=>rw[map_add,map_add,map_add];exact hf.add hg
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,aeval_X,aeval_X]
  exact hf.mul (h.near i) (h.base _) ((h.near i).bound h.positive (h.base _))
theorem Approx.live(h:Approx V t x z)(hf:aeval z F≠0):Live V (aeval x F):=
 (h.eval F).live h.positive (live_base h.base hf)
theorem Approx.low(h:Approx V t x z)(hf:aeval z F=0):Multiple V t (aeval x F):=by
 have h':=h.eval F
 rwa[Near,hf,map_zero,sub_zero] at h'
theorem Approx.order(h:Approx V t x z)(hf:F∈thick z n):
  Multiple V (t^n) (aeval x F):=by
 induction n generalizing F with
 | zero=>
  rw[pow_zero]
  exact⟨_,(h.eval F).bound h.positive (h.base _),(one_mul _).symm⟩
 | succ n ih=>
  rw[thick_eq_pow,pow_succ,←thick_eq_pow] at hf
  rw[pow_succ]
  refine Submodule.mul_induction_on (C:=fun f=>Multiple V (t^n*t) (aeval x f)) hf
   (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
  · rw[map_mul];exact(ih ha).times (h.low (thick_one.mp hb))
  rw[map_add];exact ha.sum hb
end Iris71.Gauss
end
/- IrisRadialBranch -/
section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable{F Q:R}{z:Fin 5→Ω}
theorem plane_deriv(F:R):plane (pderiv 1 F)=(plane F).derivative:=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[pderiv_C,map_zero]
  change 0=(plane (algebraMap Ω R c)).derivative
  rw[plane.commutes]
  exact Polynomial.derivative_C.symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
   map_mul,Polynomial.derivative_mul]
  have hh:plane (pderiv 1 (MvPolynomial.X i))=(plane (MvPolynomial.X i)).derivative:=by
   fin_cases i<;>simp[pderiv_X,plane_X]
  rw[hh];ring
theorem deriv_free(hw:degreeOf 2 F=0)(i:Fin 5):degreeOf 2 (pderiv i F)=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro e he
 have h:=degreeOf_le_iff.mp hw.le _ (support_partial he)
 simp only[Finsupp.add_apply] at h
 omega
def basePoint(z:Fin 5→Ω):Fin 3→Ω:= ![z 0,z 3,z 4]
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{t u w w':L}
theorem row_free(χ:Scalar →ₐ[Ω] L)(u w w':L)(hw:degreeOf 2 F=0):
  aeval (row χ u w) F=aeval (row χ u w') F:=by
 let f:=aeval (R:=Ω) (row χ u w)
 let g:=aeval (R:=Ω) (row χ u w')
 apply MvPolynomial.hom_congr_vars (f₁:=f.toRingHom) (f₂:=g.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(f.commutes c).trans (g.commutes c).symm
 intro i hi _
 change aeval (R:=Ω) (row χ u w) (MvPolynomial.X i) =
  aeval (R:=Ω) (row χ u w') (MvPolynomial.X i)
 rw[aeval_X,aeval_X]
 fin_cases i<;>first | rfl | exact(mem_vars_iff_degreeOf_ne_zero.mp hi hw).elim
theorem approx_row(h:Chart χ V t (basePoint z))
  (hu:Near V t u (algebraMap Ω L (z 1)))(hw:Near V t w (algebraMap Ω L (z 2))):
  Approx V t (row χ u w) z:=by
 refine⟨h.base,h.positive,?_⟩
 intro i
 fin_cases i
 · exact h.near 0
 · exact hu
 · exact hw
 · exact h.near 1
 exact h.near 2
theorem plane_visit(hw:degreeOf 2 F=0)(hz:aeval z F=0)
  (hd:aeval z (pderiv 1 F)≠0)(h:Chart χ V t (basePoint z)):
  Multiple V t ((Polynomial.map χ.toRingHom (plane F)).eval (algebraMap Ω L (z 1))) ∧
  Live V ((Polynomial.map χ.toRingHom (plane F)).derivative.eval (algebraMap Ω L (z 1))):=by
 have hp:=approx_row (u:=algebraMap Ω L (z 1)) (w:=algebraMap Ω L (z 2)) h
  (by rw[Near,sub_self];exact .zero _ _) (by rw[Near,sub_self];exact .zero _ _)
 rw[plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) hw,Polynomial.derivative_map,←plane_deriv,
  plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) (deriv_free hw 1)]
 exact⟨hp.low hz,hp.live hd⟩
end Iris71.Geo.Radial
end
namespace Iris71.Gauss
/- IrisRadialShift -/
section
open Polynomial Finset
open scoped Classical Polynomial
variable{R S:Type} [CommRing R][CommRing S]{D N:R}
variable{P:Polynomial R}{k:ℕ}
def shift(k:ℕ)(D N:R)(P:Polynomial R):=
 ∑i∈range (k+1),C (P.coeff i*D^(k-i))*(Polynomial.X-C N)^i
theorem shift_comp(D N:R)(h:P.natDegree≤k):
  (shift k D N P).comp (C D*Polynomial.X+C N)=C (D^k)*P:=by
 rw[shift,Polynomial.sum_comp]
 conv_rhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw[mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
  mul_pow,←C_pow,←mul_assoc,←C_mul,mul_assoc,←pow_add,
  Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm (P.coeff i),
  map_mul,mul_assoc]
theorem shift_eval(D N u:R)(h:P.natDegree≤k):
  (shift k D N P).eval (D*u+N)=D^k*P.eval u:=by
 have hh:=congrArg (Polynomial.eval u) (shift_comp D N h)
 rwa[eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_mul,eval_C] at hh
theorem shift_map(f:R →+* S)(D N:R)(k:ℕ)(P:Polynomial R):
  (shift k D N P).map f=shift k (f D) (f N) (P.map f):=by
 simp only[shift,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_sub,Polynomial.map_X,coeff_map,_root_.map_mul,_root_.map_pow]
variable{K:Type} [Field K]{b u d:K}{f g:Polynomial K}{j:ℕ}
theorem shift_factor(hd:d≠0)(hu:d*u= -b)(hf:f=(Polynomial.X-C u)^j*g)
  (hk:f.natDegree≤k):
  shift k d b f =
   Polynomial.X^j*(C (d^k*d⁻¹^j)*g.comp (C d⁻¹*Polynomial.X+C u)):=by
 let t:Polynomial K:=C d⁻¹*Polynomial.X+C u
 have ht:(C d*Polynomial.X+C b).comp t=Polynomial.X:=by
  rw[add_comp,mul_comp,C_comp,X_comp,C_comp]
  unfold t
  rw[mul_add,←mul_assoc,←C_mul,mul_inv_cancel₀ hd,map_one,one_mul,←C_mul,
   hu,map_neg,add_assoc,neg_add_cancel,add_zero]
 have hs:=congrArg (fun P:Polynomial K=>P.comp t) (shift_comp d b hk)
 simp only[comp_assoc,ht,comp_X] at hs
 rw[hs,hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
 unfold t
 rw[add_sub_cancel_right,mul_pow,←C_pow,map_mul]
 ring
end
/- IrisRadialDerive -/
section
open Finset
open scoped Classical
variable{k A L:Type} [CommRing k][CommRing A][CommRing L][Algebra k A]
variable{δ:Derivation k A A}{F J a:A}{j i:ℕ}{φ:A →+* L}
def repeatD(δ:Derivation k A A):ℕ→(A →ₗ[k] A)
 | 0=>LinearMap.id
 | j+1=>(repeatD δ j).comp δ.toLinearMap
theorem repeatD_succ(δ:Derivation k A A)(j:ℕ)(a:A):
  repeatD δ (j+1) a=repeatD δ j (δ a):=by rfl
theorem repeatD_dvd(h:δ F=0)(ha:F∣a)(j:ℕ):F∣repeatD δ j a:=by
 induction j generalizing a with
 | zero=>exact ha
 | succ j ih=>
  rw[repeatD_succ]
  apply ih
  obtain⟨b,rfl⟩:=ha
  rw[Derivation.leibniz,h,smul_eq_mul,smul_zero,add_zero]
  exact dvd_mul_right _ _
theorem repeatD_equal(δ:Derivation k A A)(h:φ J=0)(a:A)(j:ℕ):
  φ (repeatD δ j (a*J^j))=φ a*(j.factorial:L)*(φ (δ J))^j:=by
 induction j generalizing a with
 | zero=>simp[repeatD]
 | succ j ih=>
  have e:δ (a*J^(j+1))=(a*((j+1:ℕ):A)*δ J+J*δ a)*J^j:=by
   rw[Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,nsmul_eq_mul,pow_succ]
   ring
  rw[repeatD_succ,e,ih,map_add,map_mul,map_mul,map_mul,map_natCast,h,zero_mul,
   add_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring
theorem repeatD_high(δ:Derivation k A A)(h:φ J=0)(a:A)(hl:j< i):
  φ (repeatD δ j (a*J^i))=0:=by
 rw[show a*J^i=a*J^(i-j)*J^j by rw[mul_assoc,←pow_add,Nat.sub_add_cancel hl.le],
  repeatD_equal δ h,map_mul,map_pow,h,zero_pow (by omega:i-j≠0),mul_zero,zero_mul,zero_mul]
theorem repeatD_shift(h:φ J=0)(hf:φ F=0)(hd:δ F=0)
  {P:Polynomial A}(hl:∀i<j,F∣P.coeff i):
  φ (repeatD δ j (P.eval J))=φ (P.coeff j)*(j.factorial:L)*(φ (δ J))^j:=by
 rw[Polynomial.eval_eq_sum_range' (by omega:P.natDegree<P.natDegree+j+1),
  map_sum,map_sum,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
 · exact repeatD_equal δ h _ _
 intro i _ hi
 rcases lt_or_gt_of_ne hi with hm|hm
 · have hh:=map_dvd φ (repeatD_dvd hd (dvd_mul_of_dvd_left (hl i hm) (J^i)) j)
   rwa[hf,zero_dvd_iff] at hh
 exact repeatD_high δ h _ hm
end
end Iris71.Gauss
namespace Iris71.Geo.Radial
section
open Gauss MvPolynomial
open scoped Classical
/- IrisRadialTangent -/
section
variable{D N F Q J:R}{k i j:ℕ}
theorem shift_lead{K:Type} [Field K]{b u d:K}
  {f g:Polynomial K}(hd:d≠0)(hu:d*u= -b)
  (hf:f=(Polynomial.X-Polynomial.C u)^j*g)
  (hk:f.natDegree≤k)(hj:j≤k):
  (∀i<j,(shift k d b f).coeff i=0) ∧
  (shift k d b f).coeff j=d^(k-j)*g.eval u:=by
 rw[shift_factor hd hu hf hk]
 constructor
 · intro i hi
   rw[Polynomial.coeff_X_pow_mul',ite_eq_right hi.not_ge]
 rw[Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
  Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_zero,
  zero_add,Polynomial.eval_C,inv_pow,←pow_sub₀ _ hd hj]
def eraseW:R →+* R:=(Polynomial.evalRingHom 0).comp (unpack 2).toRingHom
theorem eraseW_free(hw:degreeOf 2 F=0):eraseW F=F:=by
 change (unpack 2 F).eval 0=_
 rw[unpack_free hw,Polynomial.eval_C]
theorem erased(F:R):degreeOf 2 (eraseW F)=0:=by
 change degreeOf 2 ((unpack 2 F).eval 0)=0
 rw[←Polynomial.coeff_zero_eq_eval_zero,unpack_clean]
theorem shift_free(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)
  (k:ℕ)(Q:R)(i:ℕ):degreeOf 2 ((shift k D N (unpack 2 Q)).coeff i)=0:=by
 have hm:(unpack 2 Q).map eraseW=unpack 2 Q:=by
  ext j
  rw[Polynomial.coeff_map,eraseW_free (unpack_clean ..)]
 have he:=erased ((shift k D N (unpack 2 Q)).coeff i)
 rwa[←Polynomial.coeff_map,shift_map,hm,eraseW_free hd,eraseW_free hn] at he
def tangent(F:R):Derivation Ω R R:=
 pderiv 3 F•pderiv 4-pderiv 4 F•pderiv 3
theorem tangent_apply(F Q:R):
  tangent F Q=pderiv 3 F*pderiv 4 Q-pderiv 4 F*pderiv 3 Q:=by
 simp only[tangent,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
theorem tangent_self(F:R):tangent F F=0:=by rw[tangent_apply,mul_comm,sub_self]
def graphPoint(F:R)(u:Root F):R →+* Root F:=
 (Polynomial.evalRingHom u).comp (vertical F)
theorem graph_free(u:Root F)(hw:degreeOf 2 Q=0):graphPoint F u Q=residue F Q:=by
 change (vertical F Q).eval u=_
 rw[vertical_free _ hw,Polynomial.eval_C]
theorem graph_self(u:Root F)(hw:degreeOf 2 F=0):graphPoint F u F=0:=by
 rw[graph_free _ hw]
 exact AdjoinRoot.mk_self
theorem graph_vanish{u:Root F}(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)
  (hu:residue F D*u= -residue F N)(he:J=D*MvPolynomial.X 2+N):
  graphPoint F u J=0:=by
 have hw:graphPoint F u (MvPolynomial.X 2)=u:=by
  change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval u=_
  rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
 rw[he,map_add,map_mul,graph_free _ hd,graph_free _ hn,hw,hu,neg_add_cancel]
end
/- IrisRadialLeading -/
section
variable{D N F Q J:R}{k i j:ℕ}{G:Root F}{Q':Polynomial (Root F)}
structure Law(F J N D:R) (G:Root F):Prop where
 prime:Prime F
 free:degreeOf 2 F=0
 shift:J=D*MvPolynomial.X 2+N
 top_free:degreeOf 2 N=0
 bottom_free:degreeOf 2 D=0
 bottom_ne:residue F D≠0
 balance:Balance F N D (planeX F) (planeY F) (planeA F) (planeB F) G
theorem Law.irred(p:Law F J N D G):Irreducible (plane F):=
 (plane_prime p.prime p.free p.balance.positive).irreducible
theorem Law.at_zero(p:Law F J N D G):graphPoint F G J=0:=
 graph_vanish p.bottom_free p.top_free p.balance.equation p.shift
theorem Law.leading(p:Law F J N D G)(hk:degreeOf 2 Q≤k)
  (hf:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')(hj:j≤k):
  graphPoint F G (repeatD (tangent F) j (D^k*Q)) =
  residue F D^(k-j)*Q'.eval G*(j.factorial:Root F)*(graphPoint F G (tangent F J))^j:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 let P:=Gauss.shift k D N (unpack 2 Q)
 have hn:=(unpack_degree 2 Q).trans hk
 have hv:(vertical F Q).natDegree≤k:=Polynomial.natDegree_map_le.trans hn
 have hh:=shift_lead p.bottom_ne p.balance.equation hf hv hj
 have he (i:ℕ):residue F (P.coeff i) =
   (Gauss.shift k (residue F D) (residue F N) (vertical F Q)).coeff i:=by
  rw[←Polynomial.coeff_map]
  unfold P
  rw[shift_map];rfl
 have hl (i:ℕ) (hi:i<j):F∣P.coeff i:=by
  apply residue_dvd p.prime p.free p.balance.positive (shift_free p.bottom_free p.top_free ..)
  rw[he,hh.1 i hi]
 have hp:P.eval J=D^k*Q:=by
  rw[p.shift,shift_eval _ _ _ hn,unpack_at]
 rw[←hp,repeatD_shift p.at_zero (graph_self _ p.free) (tangent_self F) hl,
  graph_free _ (shift_free p.bottom_free p.top_free ..),he,hh.2]
end
/- IrisRadialLift -/
section
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
structure Regular(F J D:R) (z:Fin 5→Ω):Prop where
 first:aeval z F=0
 second:aeval z J=0
 active:aeval z D≠0
 slope:aeval z (pderiv 1 F)≠0
 det:aeval z (tangent F J)≠0
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{t:L}{τ:Root F →ₐ[Ω] L}
theorem graph_X(G:Root F):graphPoint F G (MvPolynomial.X 2)=G:=by
 change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval G=_
 rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
theorem graph_eval(G:Root F)(ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)(Q:R):
  τ (graphPoint F G Q)=aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) Q:=by
 have he (f:R) (hw:degreeOf 2 f=0):
   τ (graphPoint F G f)=aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) f:=by
  rw[graph_free _ hw,residue_eval χ τ ht,row_free _ _ _ _ hw]
 induction Q using MvPolynomial.induction_on with
 | C c=>exact he _ (degreeOf_C ..)
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,hf]
  by_cases hi:i=2
  · subst i;rw[graph_X,aeval_X];rfl
  rw[he _ (degreeOf_X_of_ne (Ne.symm hi))]
theorem Law.branch(p:Law F J N D G)(hz:Regular F J D z)(h:Chart χ V t (basePoint z))
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hn:Near V t (τ (AdjoinRoot.root (plane F))) (algebraMap Ω L (z 1))):
  Approx V t (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) z:=by
 let u:=τ (AdjoinRoot.root (plane F))
 let w:=algebraMap Ω L (z 2)
 have h':Approx V t (row χ u w) z:=approx_row h hn
  (by rw[show w=algebraMap Ω L (z 2) from rfl,Near,sub_self];exact .zero _ _)
 have hj:=h'.low hz.second
 have he:aeval (row χ u (τ G)) J=0:=(graph_eval G ht J).symm.trans
  (by rw[p.at_zero,map_zero])
 rw[p.shift,map_add,map_mul,aeval_X] at hj he
 rw[row_free _ _ _ w p.bottom_free,row_free _ _ _ w p.top_free] at he
 change aeval (row χ u w) D*τ G+aeval (row χ u w) N=0 at he
 change Multiple V t (aeval (row χ u w) D*w+aeval (row χ u w) N) at hj
 apply approx_row h hn
 apply(h'.live hz.active).cancel
 rw[mul_sub,eq_neg_of_add_eq_zero_left he,show -(aeval (row χ u w) N) -
  aeval (row χ u w) D*w=0-(aeval (row χ u w) D*w+aeval (row χ u w) N) by ring]
 exact(Multiple.zero _ _).minus hj
end
end
/- IrisRadialVisit -/
section
open Gauss MvPolynomial Koala73.Geometry
open scoped Classical
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
variable{Q':Polynomial (Root F)}{j k m:ℕ}
theorem Law.visit(p:Law F J N D G)(hz:Regular F J D z)
  (hk:degreeOf 2 Q≤k)(hf:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')
  (hj:j≤k)(hfact:(j.factorial:Ω)≠0)
  (hw:repeatD (tangent F) j (D^k*Q)∈thick z m)(r:ℕ):
  Visit (plane F) (residue F D^r*Q'.eval G) (basePoint z) (z 1) m:=by
 intro L _ _ χ V t h
 obtain⟨h₁,h₂⟩:=plane_visit p.free hz.first hz.slope h
 refine⟨h₁,h₂,?_⟩
 intro τ ht hn
 have hb:=p.branch hz h ht hn
 have hc:=hb.order hw
 have hd:=hb.live hz.active
 have hd':=(hb.eval D).bound hb.positive (hb.base _)
 have hj':=hb.live hz.det
 rw[←graph_eval G ht,p.leading hk hf hj,map_mul,map_mul,map_mul,map_pow,map_pow,
  map_natCast] at hc
 rw[←graph_eval G ht,graph_free _ p.bottom_free] at hd hd'
 rw[←graph_eval G ht] at hj'
 have hl:Live V (j.factorial:L):=by
  rw[←map_natCast (algebraMap Ω L)];exact live_base h.base hfact
 rw[map_mul,map_pow]
 apply Multiple.left _ (pow_mem hd' _)
 apply((hd.pow (k-j)).mul (hl.mul (hj'.pow j))).cancel
 convert hc using 1
 ring
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
/- IrisRadialLoad -/
section
variable{D F Q J:R}{z:Fin 5→Ω}
variable{i j k m u s n:ℕ}
local notation "ordW" => WOrd (loadWeights u s) z
theorem Regular.lowest(hz:Regular F J D z)(hf:F≠0)(u s:ℕ):
  Atlas71.Multi.lowest (loadWeights u s) (around z F)≤ s:=by
 by_contra! hh
 have h:WOrd (loadWeights u s) z F (s+1):=(WOrd.iff_lowest hf).mpr hh
 have he (a:Fin 5) (ha:loadWeights u s a=s):aeval z (pderiv a F)=0:=
  (h.partial a).vanish (by rw[ha];omega)
 apply hz.det
 rw[tangent_apply,map_sub,map_mul,map_mul,he 3 rfl,he 4 rfl,zero_mul,zero_mul,sub_zero]
theorem Regular.remove(hz:Regular F J D z)(hf:F≠0)(h:ordW (F*Q) n):
  ordW Q (n-s):=by
 by_cases hq:Q=0
 · subst Q;exact WOrd.zero _ _ _
 rw[WOrd.iff_lowest (mul_ne_zero hf hq),map_mul,
  Atlas71.Multi.lowest_mul _ ((map_ne_zero_iff _ (around_injective z)).mpr hf)
   ((map_ne_zero_iff _ (around_injective z)).mpr hq)] at h
 rw[WOrd.iff_lowest hq]
 have:=hz.lowest hf u s
 omega
theorem Regular.remove_pow(hz:Regular F J D z)(hf:F≠0)(h:ordW (F^i*Q) n):
  ordW Q (n-s*i):=by
 induction i generalizing n with
 | zero=>simpa using h
 | succ i ih=>
  rw[pow_succ',mul_assoc] at h
  exact(ih (hz.remove hf h)).lower (by rw[Nat.mul_succ];omega)
theorem order_left(A:R)(h:ordW Q n):ordW (A*Q) n:=
 (WOrd.mul (f:=A) (t:=0) (fun _ _=>Nat.zero_le _) h).lower (by omega)
theorem order_tangent(F:R)(h:ordW Q n):ordW (tangent F Q) (n-s):=by
 rw[tangent_apply,sub_eq_add_neg,←neg_mul]
 exact(order_left _ (h.partial 4)).add (order_left _ (h.partial 3))
theorem order_repeat(F:R)(h:ordW Q n)(j:ℕ):
  ordW (repeatD (tangent F) j Q) (n-s*j):=by
 induction j generalizing n Q with
 | zero=>simpa[repeatD] using h
 | succ j ih=>
  rw[repeatD_succ]
  exact(ih (order_tangent F h)).lower (by rw[Nat.mul_succ];omega)
theorem load_degree(hu:s≤u)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (loadWeights u s) d≤u*Finsupp.degree d:=by
 rw[weight_formula]
 have hh:Finsupp.degree d=headSize d+tailSize d:=by
  simp[Finsupp.degree_eq_sum,Fin.sum_univ_five,headSize,tailSize,add_assoc]
 rw[hh,mul_add]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
theorem load_order(hu:s≤u)(h:ordW Q n)(hm:u*(m-1)<n):
  Q∈thick z m:=by
 rw[in_thick]
 intro d hd
 by_contra he
 have hl:=(h d (mem_support_iff.mpr he)).trans (load_degree hu d)
 exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ (by omega)))
theorem Regular.order(hz:Regular F J D z)(hf:F≠0)(hu:s≤u)
  (h:ordW (F^i*Q) n)(hm:s*(i+j)+u*(m-1)<n)(k:ℕ):
  repeatD (tangent F) j (D^k*Q)∈thick z m:=by
 apply load_order hu (order_repeat F (order_left _ (hz.remove_pow hf h)) j)
 rw[Nat.mul_add] at hm
 omega
end
/- IrisRadialSweep -/
section
variable{D N F Q J:R}{G:Root F}
variable{i j k m n s u A B d w:ℕ}
def amount(w j:ℕ):=w/2-2*j
def limits(x y a b d w A B j:ℕ):=
 widths x y a b (d-j+(x-1)*amount w j) (w-2*j+(y-1)*amount w j)
  (A+a*amount w j) (B+b*amount w j)
theorem factorial_ne(hj:j<p7000):(j.factorial:Ω)≠0:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  exact mul_ne_zero (Flow.nat_ne (Nat.succ_pos _) hj) (ih (Nat.lt_of_succ_lt hj))
theorem normal_coeff{K:Type} [Field K]{f:Polynomial K}{v:K}(hn:f≠0)
  (hk:f.natDegree≤k)(hj:f.rootMultiplicity v=j):
  ∃g:Polynomial K,f=(Polynomial.X-Polynomial.C v)^j*g ∧
   g.eval v≠0∧j+g.natDegree≤k:=by
 subst j
 obtain⟨g,hg,hn'⟩:=f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn v
 refine⟨g,hg,fun h=>hn' (Polynomial.dvd_iff_isRoot.mpr h),?_⟩
 have he:=hn
 rw[hg] at he
 conv at hk=>lhs;rw[hg,Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
  Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 exact hk
theorem Law.sweep(p:Law F J N D G)(h:Dims Q d w A B)(hn:¬F∣Q)
  (hsmall:w/2<p7000)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤limits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j l) ∧
   ∀z,Regular F J D z→ WOrd (loadWeights u s) z (F^i*Q) n →
    f∈thick (basePoint z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hv:vertical F Q≠0:=fun h=>hn (vertical_dvd p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=normal_coeff hv hk hj
 have hr:=p.balance.cap h hq (by omega) (by omega)
  (show q.natDegree≤j+amount w j by unfold amount;omega)
 have hc:=sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ p.irred
  (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
  (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end
end
/- IrisRadialCollapse -/
section
open MvPolynomial Koala73.Geometry Flow
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
variable{p m:ℕ}{f:MvPolynomial (Fin 3) Ω}{z:Fin 5→Ω}
def baseSlots:Fin 3→Fin 5:= ![0,3,4]
theorem base_inj:Function.Injective baseSlots:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
def collapse(p:ℕ):V₃ →ₐ[Ω] V₂:=
 aeval ![MvPolynomial.X 1,MvPolynomial.X 0,MvPolynomial.X 0^p]
theorem collapse_commute(p:ℕ)(f:V₃):
  rename scalarSlots (collapse p f)=put Ω p (rename baseSlots f):=by
 have he:(rename (R:=Ω) scalarSlots).comp (collapse p) =
   (put Ω p).comp (rename baseSlots):=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.comp_apply,collapse,aeval_X,rename_X,put_X]
  fin_cases i<;>simp[baseSlots,scalarSlots]
 exact DFunLike.congr_fun he f
theorem collapse_bounds(hf:f≠0)(ha:degreeOf 1 f<p):
  collapse p f≠0∧degreeOf 0 (collapse p f)≤degreeOf 1 f+p*degreeOf 2 f ∧
   degreeOf 1 (collapse p f)≤degreeOf 0 f:=by
 have h₀:=degreeOf_rename_of_injective (p:=f) base_inj 0
 have h₁:=degreeOf_rename_of_injective (p:=f) base_inj 1
 have h₂:=degreeOf_rename_of_injective (p:=f) base_inj 2
 have hn:=(map_ne_zero_iff _ (rename_injective _ base_inj)).mpr hf
 refine⟨?_,?_,?_⟩
 · intro hh
   exact put_ne hn (h₁.trans_lt ha) ((collapse_commute p f).symm.trans (by rw[hh,map_zero]))
 · rw[←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₁,←h₂]
   exact put_height _ _
 rw[←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₀]
 exact put_degree (by decide:scalarSlots 1<3) _ _
theorem collapse_eval(h:z 4=z 3^p)(f:V₃):
  aeval ![z 3,z 0] (collapse p f)=aeval (basePoint z) f:=by
 have he:(aeval (R:=Ω) ![z 3,z 0]).comp (collapse p)=aeval (basePoint z):=by
  ext i:1
  rw[AlgHom.comp_apply,collapse,aeval_X,aeval_X]
  fin_cases i<;>simp[basePoint,h]
 exact DFunLike.congr_fun he f
theorem collapse_order(h:z 4=z 3^p)(hf:f∈thick (basePoint z) m):
  collapse p f∈thick ![z 3,z 0] m:=by
 have h₁:(thick (basePoint z) 1).map (collapse p)≤thick ![z 3,z 0] 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro g hg
  rw[Ideal.mem_comap,thick_one,collapse_eval h]
  exact thick_one.mp hg
 have h₂:(thick (basePoint z) m).map (collapse p)≤thick ![z 3,z 0] m:=by
  rw[thick_eq_pow,thick_eq_pow ![z 3,z 0],Ideal.map_pow]
  exact Ideal.pow_right_mono (n:=m) h₁
 exact h₂ (Ideal.mem_map_of_mem _ hf)
end
end Iris71.Geo.Radial
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{V:ValuationSubring K}
/- IrisGaussCompar -/
section
variable{a u x y t:K}{g:Polynomial K}{m i:ℕ}
variable{ι:Type}{s:Finset ι}{p q:ι→K}
theorem Near.pow(h:Near V t u x)(hu:u∈V)(hx:x∈V)(i:ℕ):
  Near V t (u^i) (x^i):=by
 induction i with
 | zero=>rw[pow_zero,pow_zero,Near,sub_self];exact .zero _ _
 | succ i ih=>
  rw[pow_succ,pow_succ]
  exact ih.mul h (pow_mem hx _) hu
theorem Near.scale(h:Near V t u x)(ha:a∈V):Near V t (a*u) (a*x):=by
 rw[Near,←mul_sub]
 exact Multiple.left h ha
theorem Near.total(h:∀i∈s,Near V t (p i) (q i)):
  Near V t (∑i∈s,p i) (∑i∈s,q i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty,Near,sub_self];exact .zero _ _
 | insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem Near.product(h:∀i∈s,Near V t (p i) (q i))(hp:∀i∈s,p i∈V)
  (hq:∀i∈s,q i∈V):
  Near V t (∏i∈s,p i) (∏i∈s,q i):=by
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,Near,sub_self];exact .zero _ _
 | insert i s hi ih=>
  rw[prod_insert hi,prod_insert hi]
  have hh:=ih (fun j hj=>h j (mem_insert_of_mem hj))
   (fun j hj=>hp j (mem_insert_of_mem hj)) (fun j hj=>hq j (mem_insert_of_mem hj))
  exact(h i (mem_insert_self ..)).mul hh (hq i (mem_insert_self ..))
   (prod_mem fun j hj=>hp j (mem_insert_of_mem hj))
theorem Normal.compare(h:Normal V u a)(hx:x∈V)(hg:Within V g)
  (hm:g.natDegree≤ m):
  Near V ((linear u a).eval x) (a^m*g.eval u) (a^m*g.eval x):=by
 have hn:Near V ((linear u a).eval x) (a*u) (a*x):=by
  refine⟨-1,neg_mem V.one_mem,?_⟩
  rw[linear,eval_sub,eval_mul,eval_C,eval_X,eval_C];ring
 rw[eval_eq_sum_range (p:=g) u,eval_eq_sum_range (p:=g) x,mul_sum,mul_sum]
 apply Near.total
 intro i hi
 have hl:i≤ m:=(Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hm
 have he (v:K):a^m*(g.coeff i*v^i)=a^(m-i)*g.coeff i*(a*v)^i:=by
  rw[mul_pow]
  conv_lhs=>rw[←Nat.sub_add_cancel hl,pow_add]
  ring
 rw[he,he]
 exact(hn.pow h.slot (mul_mem h.scale hx) i).scale (mul_mem (pow_mem h.scale _) (hg i))
theorem Normal.congruent(h:Normal V u a)(hx:x∈V)(hg:Within V g)
  (hm:g.natDegree≤ m)(he:Multiple V t (g.eval x)):
  ∃c∈V,Near V t (a^m*g.eval u) ((linear u a).eval x*c):=by
 obtain⟨c,hc,hc'⟩:=h.compare hx hg hm
 refine⟨c,hc,?_⟩
 rw[Near,←hc',sub_sub_cancel]
 exact he.left (pow_mem h.scale _)
end
/- IrisGaussMeet -/
section
variable{b x t:K}{f g:Polynomial K}{m:ℕ}
variable{ι:Type}{s:Finset ι}{p:ι→K}
theorem norm_meet(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hg:Within V g)(hd:g.natDegree≤ m)(hm:0< m)
  (hx:x∈V)(he:Multiple V t (f.eval x))(he':Multiple V t (g.eval x)):
  Multiple V t (b^m*(∏i∈s,g.eval (p i))):=by
 choose q hq using fun i=>normal_exists V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 choose c hc hn using fun i=>(hq i).congruent hx hg hd he'
 have hp:=Near.product (s:=s) (fun i _=>hn i)
  (fun i _=>(hq i).evaluate hg hd)
  (fun i _=>mul_mem ((Within.linear (hq i)).value hx) (hc i))
 let r:=b / ∏i∈s,q i
 have hr:r∈V:=Normal.scalar h hf hw
 rw[normalized_total (H:=fun i=>g.eval (p i)) h]
 have hl:=hp.scale (pow_mem hr m)
 rw[Near,prod_mul_distrib (f:=fun i=>(linear (p i) (q i)).eval x)] at hl
 rw[product_normal h hf,eval_mul,eval_prod,eval_C] at he
 have he₁:=(he.right (pow_mem hr (m-1))).right (prod_mem (fun i (_:i∈s)=>hc i))
 have e:r^m*((∏i∈s,(linear (p i) (q i)).eval x) * ∏i∈s,c i) =
   (∏i∈s,(linear (p i) (q i)).eval x)*r*r^(m-1) * ∏i∈s,c i:=by
  rw[show r^m=r^(m-1)*r by rw[←pow_succ,Nat.sub_add_cancel hm]]
  ring
 rw[e] at hl
 simpa only[r,sub_add_cancel] using hl.sum he₁
end
end Iris71.Gauss
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialMeet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
section
open MvPolynomial Koala73.Geometry Gauss
open scoped Classical
variable{F E:R}{z:Fin 5→Ω}{m d a b:ℕ}
theorem meet_order(hf:F≠0)(hw:degreeOf 2 F=0)(he:degreeOf 2 E=0)
  (hz:aeval z F=0)(hz':aeval z E=0)
  (hm:0< m)(hE:planeY E≤ m)(hy:0<planeY F):
  Order (sweep (plane F) (residue F E) m) (basePoint z) 1:=by
 intro L _ _ _ χ V hc t ht hn
 have h:Chart χ V t (basePoint z):=⟨hc,ht,hn⟩
 have hs:Scale χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.near i).bound ht (hc _)
 let u:=algebraMap Ω L (z 1)
 let w:=algebraMap Ω L (z 2)
 have hp:Approx V t (row χ u w) z:=approx_row h
  (by rw[show u=_ from rfl];exact(show Near V t u u by rw[Near,sub_self];exact .zero _ _))
  (show Near V t w w by rw[Near,sub_self];exact .zero _ _)
 have hw₀ (Q:R) (hq:degreeOf 2 Q=0):Within V ((plane Q).map χ.toRingHom):=by
  have hh:=plane_cap hq L χ V 1 hs
  rwa[cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hh
 have hm₀ (Q:R) (hq:degreeOf 2 Q=0) (hu:aeval z Q=0):
   Multiple V t (((plane Q).map χ.toRingHom).eval u):=by
  rw[plane_eval,row_free _ _ _ w hq];exact hp.low hu
 have hnz:plane F≠0:=by
  intro he'
  rw[←plane_degree hw,he',Polynomial.natDegree_zero] at hy
  exact Nat.lt_irrefl 0 hy
 obtain⟨τ,hτ,h₁,h₂⟩:=normOf_factor hnz χ
 have h₃ (i:Fin (plane F).natDegree):τ i (residue F E) =
   ((plane E).map χ.toRingHom).eval (τ i (AdjoinRoot.root (plane F))):=
  (residue_eval χ _ (hτ i) E).trans (plane_eval ..).symm
 rw[sweep,map_mul,map_pow,h₂,pow_one]
 simp only[h₃]
 exact norm_meet h₁ (hw₀ F hw) (hw₀ E he) (Polynomial.natDegree_map_le.trans
  ((plane_degree he).le.trans hE)) hm (hc _) (hm₀ F hw hz) (hm₀ E he hz')
theorem meet_polynomial(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (hx:planeY F≤planeX F)(he:degreeOf 2 E=0)(hn:¬F∣E)
  (h:Dims E d m a b)(hm:0< m):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤widths (planeX F) (planeY F) (planeA F) (planeB F) d m a b l) ∧
   ∀z,aeval z F=0→aeval z E=0→f∈thick (basePoint z) 1:=by
 have hi:=(plane_prime hp hw hy).irreducible
 have hr:residue F E≠0:=fun h=>hn (residue_dvd hp hw hy he h)
 have hu:RootCap (plane F) (residue F E) a b d m:=
  fun _ _ _ _ _ _ hc _ ht _ hq=>h.atRoot hc ht hq
 have hc:=sweep_bound hi.ne_zero (plane_degree hw) hx (plane_cap hw) hu
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ hi hr)
 refine⟨f,hf,hd,fun _ hz hz'=>ho _ _ (meet_order hp.ne_zero hw he hz hz' hm ?_ hy)⟩
 exact degreeOf_le_iff.mpr fun e he=>(Nat.le_add_right _ _).trans (h e he).2.1
end
section
open MvPolynomial Flow Ruling
open scoped Classical
/- IrisRadialDet -/
section
variable{P:Ideal R}{F g b:R}{H:Raw}
theorem tangent_swap(h:tangent b g∈P):tangent g b∈P:=by
 rw[tangent_apply] at h ⊢
 rw[mul_comm (pderiv 3 g),mul_comm (pderiv 4 g),←neg_sub]
 exact P.neg_mem h
theorem stable(p:InGraph P F H)(hg:g∈P)(hf:tangent b F∈P)
  (hj:tangent b (includeRaw (move H))∈P):tangent b g∈P:=by
 obtain⟨n,A,B,he⟩:=p.graph.eliminate hg
 have h₀:tangent b (includeRaw H)∈P:=by
  obtain⟨c,_,hc⟩:=p.lift.proportional p.proportional
  rw[hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
   show tangent b (C c)=0 by rw[tangent_apply,pderiv_C,pderiv_C,mul_zero,mul_zero,sub_zero],
   mul_zero,add_zero]
  exact P.mul_mem_left _ hf
 have hm:tangent b (g*includeRaw (Flow.slope H^n))∈P:=by
  rw[he,map_add,Derivation.leibniz,Derivation.leibniz]
  simp only[smul_eq_mul]
  exact P.add_mem (P.add_mem (P.mul_mem_left _ hj) (P.mul_mem_right _ p.graph.law))
   (P.add_mem (P.mul_mem_left _ h₀) (P.mul_mem_right _ p.graph.main))
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_pow] at hm
 have h₁:=(P.add_mem_iff_right (P.mul_mem_right _ hg)).mp hm
 exact(p.graph.prime.mem_or_mem h₁).resolve_left fun h=>
  p.graph.live (p.graph.prime.mem_of_pow_mem n h)
theorem axis_det(h:TwoLight P)(p:InGraph P F H):
  tangent F (includeRaw (move H))∉P:=by
 intro he
 obtain⟨g,hg,b,hb,hne⟩:=h
 apply hne
 rw[←tangent_apply]
 apply stable p hb
 · apply tangent_swap
   exact stable p hg (by rw[tangent_self];exact P.zero_mem) he
 apply tangent_swap
 exact stable p hg (tangent_swap he) (by rw[tangent_self];exact P.zero_mem)
end
/- IrisRadialLaw -/
section
variable{P:Ideal R}{F J N D:R}{H:Raw}{d:ℕ}{z:Fin 5→Ω}
def topH(H:Raw):=includeRaw (drift H)
def botH(H:Raw):=includeRaw (Flow.slope H)
def jetH(H:Raw):=includeRaw (move H)
theorem graph_shift(H:Raw):jetH H=botH H*MvPolynomial.X 2+topH H:=by
 rw[jetH,move,map_add,map_mul,show includeRaw (MvPolynomial.X 2)=MvPolynomial.X 2 from map_X ..,
  add_comm,mul_comm];rfl
theorem graph_bottom(p:InGraph P F H)(hw:degreeOf 2 F=0):
  Dims (botH H) (planeX F-1) (planeY F-1) (planeA F) (planeB F):=by
 have h:=dims_raw (p.lift.fits hw).vertical
 intro e he
 rw[botH,Flow.slope,two_mul,map_add] at he
 exact h e ((Finset.mem_union.mp (support_add he)).elim id id)
theorem active_slope(p:InGraph P F H)(h:aeval z (botH H)≠0):
  aeval z (pderiv 1 F)≠0:=by
 obtain⟨c,_,hc⟩:=p.lift.proportional p.proportional
 have he:botH H=2*pderiv 1 (includeRaw H):=by
  rw[botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
 intro hz
 apply h
 rw[he,hc,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,map_mul,hz,mul_zero,mul_zero]
theorem make_law(q:PlaneLaw P F d)(p:InGraph P F H)(hy:0<planeY F):
  ∃G,Law F (jetH H) (topH H) (botH H) G:=by
 let _:Fact (Irreducible (plane F)):=⟨(plane_prime q.prime q.free hy).irreducible⟩
 have h:=p.lift.fits q.free
 have ht:degreeOf 2 (topH H)=0:=(raw_var ..).trans h.drift.free
 have hb:degreeOf 2 (botH H)=0:=by
  rw[botH,Flow.slope,two_mul,map_add]
  exact freeW_add ((raw_var ..).trans h.vertical.free) ((raw_var ..).trans h.vertical.free)
 have hn:residue F (botH H)≠0:=fun he=>p.graph.live ((q.test _ hb).mpr
  (residue_dvd q.prime q.free hy hb he))
 refine⟨-residue F (topH H)/residue F (botH H),
  q.prime,q.free,graph_shift H,ht,hb,hn,hy,q.xy,?_,graph_bottom p q.free,?_⟩
 · intro e he
   obtain⟨h₁,h₂,h₃⟩:=dims_raw h.drift e he
   exact⟨h₁,h₂.trans (min_le_right ..),h₃⟩
 rw[mul_comm,div_mul_cancel₀ _ hn]
end
end
/- IrisRadialShape -/
section
open MvPolynomial Atlas71.Multi
open scoped Classical
variable{D N J F Q:R}{x y a b d w c e:ℕ}{G:Root F}
theorem Dims.relax(h:Dims F x y a b)(hx:x≤d)(hy:y≤w)
  (ha:a≤c)(hb:b≤e):Dims F d w c e:=by
 intro m hm
 obtain⟨h₁,h₂,h₃,h₄⟩:=h m hm
 exact⟨h₁.trans hx,h₂.trans hy,h₃.trans ha,h₄.trans hb⟩
theorem Dims.sub(h:Dims F x y a b)(g:Dims Q x y a b):Dims (F-Q) x y a b:=by
 intro m hm
 exact(Finset.mem_union.mp (support_sub _ _ _ hm)).elim (h m) (g m)
theorem Dims.mul(h:Dims F x y a b)(g:Dims Q d w c e):
  Dims (F*Q) (x+d) (y+w) (a+c) (b+e):=by
 intro m hm
 obtain⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hm)
 obtain⟨h₁,h₂,h₃,h₄⟩:=h i hi
 obtain⟨g₁,g₂,g₃,g₄⟩:=g j hj
 simp only[Finsupp.add_apply]
 omega
theorem Dims.partial(h:Dims F x y a b)(i:Fin 5):
  Dims (pderiv i F) x y a b:=by
 intro m hm
 have hh:=h _ (support_partial hm)
 simp only[Finsupp.add_apply] at hh
 omega
theorem Dims.det(h:Dims F x y a b)(g:Dims Q d w c e):
  Dims (tangent F Q) (x+d) (y+w) (a+c) (b+e):=by
 rw[tangent_apply]
 exact((h.partial 3).mul (g.partial 4)).sub ((h.partial 4).mul (g.partial 3))
theorem Dims.first(h:Dims F x y a b):degreeOf 3 F≤a:=
 degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.1
theorem Dims.second(h:Dims F x y a b):degreeOf 4 F≤b:=
 degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.2
theorem Law.seed(p:Law F J N D G)(h:tangent F J≠0):
  0<planeA F∧0<planeB F:=by
 have he (i:Fin 5) (hf:degreeOf i F=0) (h₁:degreeOf i D≤degreeOf i F)
   (h₂:degreeOf i N≤degreeOf i F)(hi:i≠2):
   pderiv i F=0∧pderiv i J=0:=by
  have hu (Q:R) (hQ:degreeOf i Q≤degreeOf i F):pderiv i Q=0:=
   pderiv_eq_zero_of_notMem_vars (fun hl=>mem_vars_iff_degreeOf_ne_zero.mp hl
    (Nat.eq_zero_of_le_zero (hQ.trans hf.le)))
  refine⟨hu _ le_rfl,?_⟩
  rw[p.shift,map_add,pderiv_mul,hu _ h₁,hu _ h₂,pderiv_X_of_ne (Ne.symm hi),
   zero_mul,mul_zero,add_zero,add_zero]
 rw[tangent_apply] at h
 constructor
 · by_contra! hz
   obtain⟨h₁,h₂⟩:=he 3 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.first
    p.balance.top.first (by decide)
   rw[h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
 by_contra! hz
 obtain⟨h₁,h₂⟩:=he 4 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.second
  p.balance.top.second (by decide)
 rw[h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
def exceptionEq(F N D:R):=D*tangent F N-N*tangent F D
theorem Law.exception_dims(p:Law F J N D G):
  Dims (exceptionEq F N D) (3*planeX F-1) (3*planeY F) (3*planeA F) (3*planeB F):=by
 have h:=dims_plane p.free
 have hy:=p.balance.positive
 have hx:=p.balance.ordered
 exact((p.balance.bottom.mul (h.det p.balance.top)).relax (by omega) (by omega)
  (by omega) (by omega)).sub ((p.balance.top.mul (h.det p.balance.bottom)).relax
    (by omega) (by omega) (by omega) (by omega))
end
/- IrisRadialBad -/
section
open MvPolynomial Flow Ruling Koala73.Geometry
open scoped Classical
variable{P:Ideal R}{D N J F Q:R}{G:Root F}{H:Raw}
variable{z:Fin 5→Ω}{d:ℕ}
theorem tangent_free(hw:degreeOf 2 F=0)(hq:degreeOf 2 Q=0):
  degreeOf 2 (tangent F Q)=0:=by
 rw[tangent_apply]
 exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
  (freeW_mul (deriv_free hw 3) (deriv_free hq 4)).le
  (freeW_mul (deriv_free hw 4) (deriv_free hq 3)).le))
theorem Law.exception_free(p:Law F J N D G):degreeOf 2 (exceptionEq F N D)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
  (freeW_mul p.bottom_free (tangent_free p.free p.top_free)).le
  (freeW_mul p.top_free (tangent_free p.free p.bottom_free)).le))
theorem Law.exception_eq(p:Law F J N D G):
  exceptionEq F N D=D*tangent F J-J*tangent F D:=by
 have ht:tangent F (MvPolynomial.X 2)=0:=by
  rw[tangent_apply,pderiv_X_of_ne (by decide:(2:Fin 5)≠4),
   pderiv_X_of_ne (by decide:(2:Fin 5)≠3),mul_zero,mul_zero,sub_zero]
 rw[p.shift,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,exceptionEq]
 ring
theorem exception_proper(q:PlaneLaw P F d)(p:InGraph P F H)(h:TwoLight P)
  (l:Law F (jetH H) (topH H) (botH H) G):
  ¬F∣exceptionEq F (topH H) (botH H):=by
 intro hd
 have hm:=(q.test _ l.exception_free).mpr hd
 rw[l.exception_eq] at hm
 have he:=P.add_mem hm (P.mul_mem_right (tangent F (botH H)) (show jetH H∈P from p.graph.law))
 rw[sub_add_cancel] at he
 exact axis_det h p ((p.graph.prime.mem_or_mem he).resolve_left p.graph.live)
theorem exception_zero(p:InGraph P F H)(l:Law F (jetH H) (topH H) (botH H) G)
  (hf:aeval z F=0)(hj:aeval z (jetH H)=0)
  (hz:¬Regular F (jetH H) (botH H) z):aeval z (exceptionEq F (topH H) (botH H))=0:=by
 rw[l.exception_eq,map_sub,map_mul,map_mul,hj,zero_mul,sub_zero]
 by_contra he
 exact hz ⟨hf,hj,left_ne_zero_of_mul he,active_slope p (left_ne_zero_of_mul he),
  right_ne_zero_of_mul he⟩
def badDegree(x y:ℕ):=y*(3*x-1)+(x-y)*(3*y)
def badHeight(y a b:ℕ):=6*y*(a+p7000*b)
theorem exception_bound(q:PlaneLaw P F d)(p:InGraph P F H)(h:TwoLight P)
  (l:Law F (jetH H) (topH H) (botH H) G)
  (ha:6*planeY F*planeA F<p7000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤badHeight (planeY F) (planeA F) (planeB F) ∧
   degreeOf 1 f≤badDegree (planeX F) (planeY F) ∧
   ∀z:Fin 5→Ω,z 4=z 3^p7000→aeval z F=0→aeval z (jetH H)=0 →
    ¬Regular F (jetH H) (botH H) z→f∈thick ![z 3,z 0] 1:=by
 obtain⟨f,hf,hd,ho⟩:=meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
  l.exception_free (exception_proper q p h l) l.exception_dims
  (Nat.mul_pos (by decide) l.balance.positive)
 have h₁:degreeOf 1 f≤6*planeY F*planeA F:=(hd 1).trans_eq (by
  simp only[Gauss.widths,Matrix.cons_val_one,Matrix.cons_val_zero];ring)
 have h₂:degreeOf 2 f≤6*planeY F*planeB F:=(hd 2).trans_eq (by
  simp[Gauss.widths];ring)
 obtain⟨hn,hh,hy⟩:=collapse_bounds hf (h₁.trans_lt ha)
 refine⟨_,hn,hh.trans ?_,hy.trans (hd 0),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by rw[badHeight];ring)
 intro z hz hx hj he
 exact collapse_order hz (ho z hx (exception_zero p l hx hj he))
end
end Iris71.Geo.Radial
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
section
variable{K ι τ σ κ:Type} [Field K]
variable{A A' D:Submodule K (ι→K)}{B B' E:Submodule K (τ→K)}
variable{n m k j:ℕ}
/- AtlasOuter71 -/
section
def along(K:Type)[Field K](p:σ→ι):(ι→K) →ₐ[K] (σ→K):=
 AlgHom.pi (fun z=>Pi.evalAlgHom K _ (p z))
def rect(A:Submodule K (ι→K))(B:Submodule K (τ→K)):Submodule K (ι×τ→K):=
 A.map (along K Prod.fst).toLinearMap*B.map (along K Prod.snd).toLinearMap
theorem rect_mono(ha:A≤A')(hb:B≤B'):rect A B≤rect A' B':=
 mul_le_mul' (Submodule.map_mono ha) (Submodule.map_mono hb)
theorem independent[Fintype σ][Fintype κ]{a:σ→ι→K}{b:κ→τ→K}
  (ha:LinearIndependent K a)(hb:LinearIndependent K b):
  LinearIndependent K (fun i:σ×κ=>fun x:ι×τ=>a i.1 x.1*b i.2 x.2):=by
 rw[Fintype.linearIndependent_iff]
 intro g h u
 rw[Fintype.sum_prod_type] at h
 refine Fintype.linearIndependent_iff.mp hb (fun j=>g (u.1,j)) ?_ u.2
 ext y
 have hh: ∑i,(∑j,g (i,j)*b j y)•a i=0:=by
  ext x
  have hy:=congrFun h (x,y)
  simpa only[Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
   Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hy
 simpa only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
  Fintype.linearIndependent_iff.mp ha _ hh u.1
theorem rect_span(a:σ→ι→K)(b:κ→τ→K):
  rect (Submodule.span K (Set.range a)) (Submodule.span K (Set.range b)) =
   Submodule.span K (Set.range (fun i:σ×κ=>fun x:ι×τ=>a i.1 x.1*b i.2 x.2)):=by
 rw[rect,Submodule.map_span,Submodule.map_span,Submodule.span_mul_span]
 congr 1
 ext f
 constructor
 · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
   exact⟨(i,j),rfl⟩
 · rintro ⟨⟨i,j⟩,rfl⟩
   exact⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
theorem own_basis(A:Submodule K (ι→K))[Module.Finite K A]:
  ∃a:Fin (finrank K A)→ι→K,LinearIndependent K a∧Submodule.span K (Set.range a)=A:=by
 let b:=finBasis K A
 refine⟨A.subtype ∘ b,b.linearIndependent.map' _ A.ker_subtype,?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,A.range_subtype]
theorem rect_rank(A:Submodule K (ι→K))(B:Submodule K (τ→K))
  [Module.Finite K A][Module.Finite K B]:finrank K (rect A B)=finrank K A*finrank K B:=by
 obtain⟨a,ha,h⟩:=own_basis A
 obtain⟨b,hb,h'⟩:=own_basis B
 have he:=rect_span a b
 rw[h,h'] at he
 rw[he,finrank_span_eq_card (independent ha hb),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
instance finite_rect (A:Submodule K (ι→K)) (B:Submodule K (τ→K))
  [Module.Finite K A][Module.Finite K B]:Module.Finite K (rect A B):=by
 unfold rect
 exact Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.mul Submodule.FG.of_finite)
theorem rect_slice{f:ι×τ→K}(h:f∈rect A B)(y:τ):
  (fun x=>f (x,y))∈A:=by
 apply Submodule.mul_induction_on (M:=A.map (along K (Prod.fst:ι×τ→ι)).toLinearMap)
  (N:=B.map (along K Prod.snd).toLinearMap) (C:=fun f=>(fun x=>f (x,y))∈A) h
 · intro x hx z hz
   obtain⟨a,ha,rfl⟩:=hx
   obtain⟨b,hb,rfl⟩:=hz
   change (fun x=>a x*b y)∈A
   simpa only[Pi.smul_def,smul_eq_mul,mul_comm] using A.smul_mem (b y) ha
 · intro x z hx hz;exact A.add_mem hx hz
theorem rect_disjoint(h:Disjoint A A'):Disjoint (rect A B) (rect A' B'):=by
 rw[Submodule.disjoint_def]
 intro f hf hg
 ext ⟨x,y⟩
 exact congrFun (Submodule.disjoint_def.mp h _ (rect_slice hf y) (rect_slice hg y)) x
theorem rect_left(A A':Submodule K (ι→K))(B:Submodule K (τ→K)):
  rect (A⊔A') B=rect A B⊔rect A' B:=by rw[rect,Submodule.map_sup,Submodule.sup_mul];rfl
theorem part(h:A≤A'):∃U,Disjoint A U∧A'=A⊔U:=by
 obtain⟨U,hU⟩:=Submodule.exists_isCompl A
 refine⟨U⊓A',hU.disjoint.mono_right inf_le_left,?_⟩
 rw[←sup_inf_assoc_of_le U h,hU.sup_eq_top,top_inf_eq]
theorem corner{T:Submodule K (ι×τ→K)}(h:A≤A')(h₁:rect A B≤T)
  (h₂:T≤rect A B'):
  rect A' B⊓T=rect A B:=by
 obtain⟨U,hu,rfl⟩:=part h
 have hh:=(rect_disjoint (B:=B') (B':=B) hu).mono_left h₂
 rw[rect_left,sup_inf_assoc_of_le _ h₁,inf_comm (rect U B),hh.eq_bot,sup_bot_eq]
theorem appended{T:Submodule K (ι×τ→K)}
  [Module.Finite K A][Module.Finite K A'][Module.Finite K B][Module.Finite K T]
  (h:A≤A')(h₁:rect A B≤T)(h₂:T≤rect A B'):
  (finrank K ↥(rect A' B⊔T):ℤ)=(finrank K A'-(finrank K A:ℤ))*finrank K B+finrank K T:=by
 have he:=Submodule.finrank_sup_add_finrank_inf_eq (rect A' B) T
 rw[corner h h₁ h₂,rect_rank,rect_rank] at he
 have hs:=congrArg (fun x:ℕ=>(x:ℤ)) he
 push_cast at hs
 rw[sub_mul]
 omega
end
/- AtlasSplice71 -/
section
abbrev Seq:=ℕ→ℤ
def tail(g:Seq):Seq:=fun n=>g (n+1)
def fuse(f g:Seq):Seq
 | 0=>f 0*g 0
 | n+1=>diff f n*g 0+fuse f (tail g) n
theorem fuse_const(c:ℤ)(g:Seq)(n:ℕ):fuse (fun _=>c) g n=c*g n:=by
 induction n generalizing g with
 | zero=>rw[fuse]
 | succ n ih=>rw[fuse,ih];simp[diff,tail]
theorem fuse_sub_left(f g u:Seq):
  fuse (fun i=>f i-g i) u=fun i=>fuse f u i-fuse g u i:=by
 ext n
 induction n generalizing u with
 | zero=>simp[fuse,sub_mul]
 | succ n ih=>rw[fuse,fuse,fuse,ih];unfold diff;ring
theorem fuse_sub_right(f g u:Seq):
  fuse u (fun i=>f i-g i)=fun i=>fuse u f i-fuse u g i:=by
 ext n
 induction n generalizing f g with
 | zero=>simp[fuse,mul_sub]
 | succ n ih=>
  rw[fuse,fuse,fuse,show tail (fun i=>f i-g i) =
   fun i=>tail f i-tail g i from rfl,ih];ring
theorem fuse_diff(f g:Seq):
  diff (fuse f g)=fun n=>fuse (diff f) g n+f 0*diff g n:=by
 ext n
 induction n generalizing g with
 | zero=>
  simp only[diff,fuse,tail]
  ring
 | succ n ih=>
  have he:fuse f (tail g) (n+1)-fuse f (tail g) n =
    fuse (diff f) (tail g) n+f 0*diff g (n+1):=ih (tail g)
  change fuse f g (n+1+1)-fuse f g (n+1)=_
  have aux (t:Seq) (k:ℕ):fuse t g (k+1)=diff t k*g 0+fuse t (tail g) k:=rfl
  rw[aux f,aux f,aux (diff f)]
  unfold diff at he ⊢
  linear_combination he
theorem diff_add(f g:Seq)(m:ℕ)(c:ℤ):
  diff^[m] (fun i=>f i+c*g i)=fun i=>diff^[m] f i+c*diff^[m] g i:=by
 induction m with
 | zero=>rfl
 | succ m ih=>
  simp only[Function.iterate_succ_apply',ih]
  ext i
  unfold diff;ring
theorem diff_more{g:Seq}{c:ℤ}(hg:diff^[m] g=fun _=>c)(k:ℕ):
  diff^[k+m] (diff g)=fun _=>0:=by
 rw[←Function.iterate_succ_apply, ←Nat.add_succ,Function.iterate_add_apply,
  Function.iterate_succ_apply',hg]
 have hz:diff (fun _=>c)=(fun _=>0):=by ext;simp[diff]
 simp only[hz]
 exact Function.iterate_fixed (show diff (fun _=>0)=(fun _=>0) from by ext;simp[diff]) _
theorem fuse_degree{f g:Seq}{a b:ℤ}(hf:diff^[n] f=fun _=>a)
  (hg:diff^[m] g=fun _=>b):
  diff^[n+m] (fuse f g)=fun _=>a*b:=by
 induction n generalizing f with
 | zero=>
  rw[Function.iterate_zero_apply] at hf
  rw[zero_add,hf,show fuse (fun _=>a) g=_ from funext (fuse_const a g)]
  have ht:=diff_add (fun _=>0) g m a
  rw[hg,Function.iterate_fixed (show diff (fun _=>0)=(fun _=>0)
   from by ext;simp[diff])] at ht
  simpa using ht
 | succ n ih=>
  rw[Function.iterate_succ_apply] at hf
  rw[Nat.succ_add,Function.iterate_succ_apply,fuse_diff,diff_add,ih hf,diff_more hg]
  simp
end
/- AtlasStair71 -/
section
variable{U:Submodule K (ι×τ→K)}
def left(τ:Type)(A:Submodule K (ι→K)):=
 A.map (along K (Prod.fst:ι×τ→ι)).toLinearMap
def right(ι:Type)(B:Submodule K (τ→K)):=
 B.map (along K (Prod.snd:ι×τ→τ)).toLinearMap
def stair(D:Submodule K (ι→K))(E:Submodule K (τ→K))
  (A:Submodule K (ι→K))(B:Submodule K (τ→K))(n:ℕ):=
 (left τ D⊔right ι E)^n*rect A B
theorem stair_right(D:Submodule K (ι→K))(E:Submodule K (τ→K))
  (A:Submodule K (ι→K))(B:Submodule K (τ→K))(n:ℕ):
  right ι E*stair D E A B n=stair D E A (E*B) n:=by
 rw[stair,mul_left_comm,stair,rect,rect,right,Submodule.map_mul,mul_left_comm _ (A.map _)]
theorem stair_low(n:ℕ):
  rect (D^n*A) B≤ stair D E A B n:=by
 rw[stair,rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
 exact mul_le_mul' (pow_le_pow_left' (show left τ D≤_ from le_sup_left) n) le_rfl
theorem stair_top(hD:Good D)(hE:Good E)(n:ℕ):
  stair D E A B n≤rect (D^n*A) (E^n*B):=by
 rw[stair,rect,rect,Submodule.map_mul,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,
  mul_mul_mul_comm]
 have h₁:(1:ι×τ→K)∈left τ D:=⟨1,hD.1,rfl⟩
 have h₂:(1:ι×τ→K)∈right ι E:=⟨1,hE.1,rfl⟩
 rw[←mul_pow]
 refine mul_le_mul' (pow_le_pow_left' ?_ n) le_rfl
 refine sup_le (fun x hx=> ?_) (fun x hx=> ?_)
 · simpa[left,right] using Submodule.mul_mem_mul hx h₂
 · simpa[left,right] using Submodule.mul_mem_mul h₁ hx
theorem join_succ{R:Type} [CommRing R][Algebra K R](C F:Submodule K R)(n:ℕ):
  (C⊔F)^(n+1)=C^(n+1)⊔F*(C⊔F)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  apply le_antisymm
  · rw[pow_succ',Submodule.sup_mul]
    apply sup_le _ le_sup_right
    rw[ih,Submodule.mul_sup,←pow_succ',mul_left_comm C F]
    exact sup_le_sup le_rfl (mul_le_mul' le_rfl (by
     rw[←ih,pow_succ']
     exact mul_le_mul' le_sup_left le_rfl))
  apply sup_le (pow_le_pow_left' le_sup_left _)
  rw[pow_succ' _ (n+1)]
  exact mul_le_mul' le_sup_right le_rfl
theorem stair_succ(n:ℕ):stair D E A B (n+1) =
  rect (D^(n+1)*A) B⊔stair D E A (E*B) n:=by
 rw[←stair_right,stair,join_succ,Submodule.sup_mul,mul_assoc (right ι E),stair]
 rw[rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
 rfl
theorem stair_good(hD:Good D)(hE:Good E)(ha:Good A)(hb:Good B)(n:ℕ):
  Good (stair D E A B n):=by
 have:=hD.2
 have:=hE.2
 have:=ha.2
 have:=hb.2
 have hu:Good (left τ D⊔right ι E):=
  ⟨Submodule.mem_sup_left ⟨1,hD.1,rfl⟩,by unfold left right;infer_instance⟩
 exact(hu.pow _).mul ⟨by
  simpa[rect,left,right] using Submodule.mul_mem_mul (show(1:ι×τ→K)∈left τ A from ⟨1,ha.1,rfl⟩)
   (show(1:ι×τ→K)∈right ι B from ⟨1,hb.1,rfl⟩),inferInstance⟩
def counts(D A:Submodule K (ι→K))(n:ℕ):ℤ:=finrank K ↥(D^n*A)
theorem stair_rank(hD:Good D)(hE:Good E)(ha:Good A)(hb:Good B)(n:ℕ):
  (finrank K (stair D E A B n):ℤ)=fuse (counts D A) (counts E B) n:=by
 induction n generalizing B with
 | zero=>
  have:=ha.2
  have:=hb.2
  rw[stair,fuse,counts,counts,pow_zero,pow_zero,pow_zero,one_mul,one_mul,one_mul,rect_rank,Nat.cast_mul]
 | succ n ih=>
  have h₁:D^n*A≤D^(n+1)*A:=by
   rw[pow_succ']
   exact mul_le_mul' (by simpa using mul_le_mul' (Submodule.one_le.mpr hD.1) (le_refl (D^n))) le_rfl
  have h₂:rect (D^n*A) B≤ stair D E A (E*B) n:=
   le_trans (rect_mono le_rfl (by simpa using mul_le_mul' (Submodule.one_le.mpr hE.1) (le_refl B))) (stair_low _)
  have hm:counts E (E*B)=tail (counts E B):=by
   ext i;rw[tail,counts,counts,pow_succ,mul_assoc]
  have:=((hD.pow n).mul ha).2
  have:=((hD.pow (n+1)).mul ha).2
  have:=hb.2
  have:=(stair_good hD hE ha (hE.mul hb) n).2
  rw[stair_succ,appended h₁ h₂ (stair_top hD hE n),ih (hE.mul hb),hm,fuse]
  have hz:counts E B 0=finrank K B:=by rw[counts,pow_zero,one_mul]
  rw[hz];rfl
end
end
section
open MvPolynomial
variable{K ι τ σ κ:Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable{A D:Submodule K (MvPolynomial ι K)}{B E:Submodule K (MvPolynomial τ K)}
variable{P:Ideal (MvPolynomial ι K)}{Q:Ideal (MvPolynomial τ K)}
variable{l:List (Submodule K (MvPolynomial ι K))}{r:List (Submodule K (MvPolynomial τ K))}
variable{n m k j:ℕ}
/- AtlasProductSet71 -/
section
abbrev pts(P:Ideal L):= ↥(zeroLocus K P)
def actual(P:Ideal L):L →ₐ[K] (pts P→K):=
 AlgHom.pi (fun x=>aeval x.val)
def paired(P:Ideal L)(Q:Ideal R):Z →ₐ[K] (pts P×pts Q→K):=
 AlgHom.pi (fun x=>aeval (Sum.elim x.1.val x.2.val))
def outer(P:Ideal L)(Q:Ideal R):=RingHom.ker (paired P Q)
variable(K ι τ) in
def lmap:L →ₐ[K] Z:=rename Sum.inl
variable(K ι τ) in
def rmap:R →ₐ[K] Z:=rename Sum.inr
def west(τ:Type)(A:Submodule K L):=carry (lmap K ι τ) A
def east(ι:Type)(B:Submodule K R):=carry (rmap K ι τ) B
def both(D:Submodule K L)(E:Submodule K R):=west τ D⊔east ι E
def dual(A:Submodule K L)(B:Submodule K R):=west τ A*east ι B
theorem paired_west(P:Ideal L)(Q:Ideal R)(f:L):
  paired P Q (lmap K ι τ f)=along K Prod.fst (actual P f):=by
 ext ⟨x,y⟩
 change aeval (Sum.elim x.val y.val) (rename Sum.inl f)=aeval x.val f
 rw[aeval_rename];rfl
theorem paired_east(P:Ideal L)(Q:Ideal R)(f:R):
  paired P Q (rmap K ι τ f)=along K Prod.snd (actual Q f):=by
 ext ⟨x,y⟩
 change aeval (Sum.elim x.val y.val) (rename Sum.inr f)=aeval y.val f
 rw[aeval_rename];rfl
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem actual_ker(hp:P.IsPrime):RingHom.ker (actual P)=P:=by
 ext f
 rw[RingHom.mem_ker]
 constructor
 · intro h
   rw[←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
   exact fun x hx=>congrFun h ⟨x,hx⟩
 intro h
 ext x
 exact x.property f h
theorem vanish(hp:P.IsPrime){f:L}:
  (∀x:pts P,aeval x.val f=0)↔f∈P:=by
 conv=>rhs;rw[←actual_ker hp]
 rw[RingHom.mem_ker]
 exact⟨fun h=>funext h,fun h x=>congrFun h x⟩
theorem find(hp:P.IsPrime){f:L}(hf:f∉P):
  ∃x:pts P,aeval x.val f≠0:=not_forall.mp (mt (vanish hp).mp hf)
end
/- AtlasOuterPrime71 -/
section
theorem slice_west(x:ι→K)(f:Z):
  ∃g:R, ∀y:τ→K,aeval y g=aeval (Sum.elim x y) f:=by
 refine⟨aeval (Sum.elim (C ∘ x) MvPolynomial.X) f,?_⟩
 intro y
 have he:(aeval y).comp (aeval (Sum.elim (C ∘ x) MvPolynomial.X))=aeval (Sum.elim x y):=by
  ext i
  cases i<;>simp
 exact DFunLike.congr_fun he f
theorem slice_east(y:τ→K)(f:Z):
  ∃g:L, ∀x:ι→K,aeval x g=aeval (Sum.elim x y) f:=by
 refine⟨aeval (Sum.elim MvPolynomial.X (C ∘ y)) f,?_⟩
 intro x
 have he:(aeval x).comp (aeval (Sum.elim MvPolynomial.X (C ∘ y)))=aeval (Sum.elim x y):=by
  ext i
  cases i<;>simp
 exact DFunLike.congr_fun he f
theorem outer_mem{f:Z}:f∈outer P Q↔
  ∀x:pts P, ∀y:pts Q,aeval (Sum.elim x.val y.val) f=0:=by
 rw[outer,RingHom.mem_ker]
 exact⟨fun h x y=>congrFun h (x,y),fun h=>funext (fun x=>h x.1 x.2)⟩
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem outer_prime(hp:P.IsPrime)(hq:Q.IsPrime):(outer P Q).IsPrime:=by
 constructor
 · intro he
   obtain⟨x,hx⟩:=find hp hp.one_notMem
   obtain⟨y,hy⟩:=find hq hq.one_notMem
   have ht:(1:Z)∈outer P Q:=by rw[he];trivial
   exact one_ne_zero (by simpa only[map_one] using (outer_mem.mp ht x y))
 intro f g h
 rw[outer_mem] at h ⊢
 rw[outer_mem]
 by_contra! hh
 obtain⟨⟨x,y,hf⟩,⟨x',y',hg⟩⟩:=hh
 obtain⟨q,h₁⟩:=slice_west x.val f
 obtain⟨r,h₂⟩:=slice_west x'.val g
 have hq₁:q∉Q:=fun ht=>hf ((h₁ y.val).symm.trans (y.property _ ht))
 have hq₂:r∉Q:=fun ht=>hg ((h₂ y'.val).symm.trans (y'.property _ ht))
 obtain⟨z,hz⟩:=find hq (fun h:q*r∈Q=>(hq.mem_or_mem h).elim hq₁ hq₂)
 rw[map_mul,h₁,h₂] at hz
 obtain⟨a,ha⟩:=slice_east z.val f
 obtain⟨b,hb⟩:=slice_east z.val g
 have ht:a*b∈P:=by
  rw[←vanish hp]
  intro t
  rw[map_mul,ha,hb,←map_mul]
  exact h t z
 rcases hp.mem_or_mem ht with h|h
 · exact left_ne_zero_of_mul hz ((ha x.val).symm.trans (x.property _ h))
 · exact right_ne_zero_of_mul hz ((hb x'.val).symm.trans (x'.property _ h))
end
/- AtlasOuterCol71 -/
section
section
variable{M N:Type} [CommRing M][CommRing N][Algebra K M][Algebra K N]
  {W:Submodule K M}
theorem valid_map(h:Good W)(φ:M →ₐ[K] N):Good (W.map φ.toLinearMap):=by
 have:=h.2
 exact⟨⟨1,h.1,map_one φ⟩,inferInstance⟩
theorem col_map(h:Good W)(φ:M →ₐ[K] N):
  col (RingHom.ker φ) W=finrank K (W.map φ.toLinearMap):=by
 have:=h.2
 have he:LinearMap.ker φ.toLinearMap=(RingHom.ker φ).restrictScalars K:=by ext;rfl
 have hi:=image_rank W φ.toLinearMap
 rw[he] at hi
 rw[col_eq];omega
end
theorem west_good(τ:Type)(ha:Good A):Good (west τ A):=valid_map ha _
theorem east_good(ι:Type)(hb:Good B):Good (east ι B):=valid_map hb _
theorem dual_good(ha:Good A)(hb:Good B):Good (dual A B):=
 (west_good τ ha).mul (east_good ι hb)
theorem both_good(hD:Good D)(hE:Good E):Good (both D E):=by
 have:=(west_good τ hD).2
 have:=(east_good ι hE).2
 exact⟨Submodule.mem_sup_left (west_good τ hD).1,by unfold both;infer_instance⟩
theorem map_west(P:Ideal L)(Q:Ideal R)(A:Submodule K L):
  (west τ A).map (paired P Q).toLinearMap =
   left (pts Q) (A.map (actual P).toLinearMap):=by
 rw[west,carry,left,←Submodule.map_comp,←Submodule.map_comp]
 exact congrArg (fun g=>A.map g) (LinearMap.ext (paired_west P Q))
theorem map_east(P:Ideal L)(Q:Ideal R)(B:Submodule K R):
  (east ι B).map (paired P Q).toLinearMap =
   right (pts P) (B.map (actual Q).toLinearMap):=by
 rw[east,carry,right,←Submodule.map_comp,←Submodule.map_comp]
 exact congrArg (fun g=>B.map g) (LinearMap.ext (paired_east P Q))
def columns(P:Ideal L)(D A:Submodule K L):Seq:=fun i=>col P (D^i*A)
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem actual_rank(hp:P.IsPrime)(hD:Good D)(ha:Good A):
  columns P D A=counts (D.map (actual P).toLinearMap) (A.map (actual P).toLinearMap):=by
 ext i
 rw[columns,counts,←Submodule.map_pow,←Submodule.map_mul,
  ←col_map ((hD.pow i).mul ha),actual_ker hp]
theorem outer_rank(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (ha:Good A)(hb:Good B):
  columns (outer P Q) (both D E) (dual A B)=fuse (columns P D A) (columns Q E B):=by
 ext i
 rw[actual_rank hp hD ha,actual_rank hq hE hb,←stair_rank
  (valid_map hD _) (valid_map hE _) (valid_map ha _) (valid_map hb _)]
 rw[columns,outer,col_map (((both_good hD hE).pow _).mul (dual_good ha hb)),
  Submodule.map_mul,Submodule.map_pow,both,dual,Submodule.map_mul,Submodule.map_sup,
  map_east,map_west,map_east,map_west]
 rfl
end
/- AtlasOuterChanges71 -/
section
def changes(P:Ideal L)(D A:Submodule K L)(l:List (Submodule K L)):Seq:=
 fun i=>moves l (col P) (D^i*A)
def separate(l:List (Submodule K L))(r:List (Submodule K R)):=
 l.map (west τ) ++ r.map (east ι)
theorem changes_cons(P:Ideal L)(D A F:Submodule K L)(l:List (Submodule K L)):
  changes P D A (F::l)=fun i=>changes P D (A*F) l i-changes P D A l i:=by
 ext i
 rw[changes,changes,changes,moves_cons,mul_assoc]
theorem changes_pow(P:Ideal L)(D A:Submodule K L)(l:List (Submodule K L))(n t:ℕ):
  diff^[n] (changes P D A l) t=changes P D A (List.replicate n D ++ l) t:=by
 induction n generalizing t with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih,List.replicate_succ,List.cons_append]
  unfold changes
  rw[moves_cons,pow_succ,mul_right_comm _ D A]
theorem west_mul(τ:Type)(A D:Submodule K L):
  west τ (A*D)=west τ A*west τ D:=Submodule.map_mul _ _ _
theorem east_mul(ι:Type)(B E:Submodule K R):
  east ι (B*E)=east ι B*east ι E:=Submodule.map_mul _ _ _
theorem dual_west(A D:Submodule K L)(B:Submodule K R):
  dual A B*west τ D=dual (A*D) B:=by rw[dual,dual,west_mul,mul_right_comm]
theorem dual_east(A:Submodule K L)(B E:Submodule K R):
  dual A B*east ι E=dual A (B*E):=by rw[dual,dual,east_mul,mul_assoc]
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem outer_changes(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (ha:Good A)(hb:Good B)(hl:ProperList l)(hr:ProperList r):
  changes (outer P Q) (both D E) (dual A B) (separate l r) =
   fuse (changes P D A l) (changes Q E B r):=by
 induction l generalizing A with
 | nil=>
  induction r generalizing B with
  | nil=>exact outer_rank hp hq hD hE ha hb
  | cons a r ih=>
   have hg:=hr _ (List.mem_cons_self ..)
   rw[show separate ([]:List (Submodule K L)) (a::r) =
    east ι a :: separate ([]:List (Submodule K L)) r from rfl,changes_cons,dual_east,
    ih (hb.mul hg) hr.tail,ih hb hr.tail,changes_cons Q,fuse_sub_right]
 | cons a l ih=>
  have hg:=hl _ (List.mem_cons_self ..)
  rw[show separate (a::l) r=west τ a :: separate l r from rfl,changes_cons,
   dual_west,ih (ha.mul hg) hl.tail,ih ha hl.tail,changes_cons P,fuse_sub_left]
end
/- AtlasAxisTrace71 -/
section
variable{α β:Type} [Fintype α][Fintype β]
variable{U:α→ Submodule K (MvPolynomial ι K)}{W:β→ Submodule K (MvPolynomial τ K)}
def sets(D:Submodule K L)(l:List (Submodule K L)):=canon (D::l)
theorem sets_valid[Finite ι](hD:Good D)(hl:ProperList l):Valid (sets D l):=
 canon_valid (hl.cons hD)
theorem sets_D(D:Submodule K L)(l:List (Submodule K L)):
  ∃i,sets D l i=D:=canon_mem (List.mem_cons_self ..)
theorem sets_l{A:Submodule K L}(D:Submodule K L)(ha:A∈l):
  ∃i,sets D l i=A:=canon_mem (List.mem_cons_of_mem D ha)
theorem axis_high[Finite ι][Infinite K](hD:Good D)(hl:ProperList l)
  (hd:dim P≤n+l.length):
  ∃t, ∀j≥t,diff^[n] (changes P D (product (sets D l)^j) l) =
   fun _=>symbol P (List.replicate n D ++ l):=by
 let u:=sets D l
 have hm:∀y∈List.replicate n D ++ l, ∃i,u i=y:=by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · rw[(List.mem_replicate.mp h).2]
    exact sets_D _ _
  exact sets_l _ h
 obtain⟨a,ha⟩:=(symbol_fixed (sets_valid hD hl) hm (I:=P) (by simpa)).uniform
 obtain⟨k,hk⟩:=sets_D D l
 refine⟨a,fun j hj=>funext fun i=> ?_⟩
 have hx:=ha (i•unitAt k+fun _=>j) (by intro r;exact hj.trans (Nat.le_add_left ..))
 rw[changes_pow,changes]
 rw[piece_add,←product_pow] at hx
 have ht:piece u (i•unitAt k)=D^i:=by
  rw[piece,prod_eq_single k]
  · simp[u,hk,unitAt]
  · intro r _ hr;simp[unitAt,hr]
  · simp
 change piece (sets D l) (i•unitAt k)=D^i at ht
 rwa[ht] at hx
def combine(U:α→ Submodule K L)(W:β→ Submodule K R):=
 Sum.elim (west τ ∘ U) (east ι ∘ W)
theorem map_prod_aux{M N:Type} [CommRing M][CommRing N][Algebra K M][Algebra K N]
  (φ:M →ₐ[K] N)(f:α→ Submodule K M)(s:Finset α):
  (∏i∈s,f i).map φ.toLinearMap= ∏i∈s,(f i).map φ.toLinearMap:=by
 induction s using Finset.induction_on with
 | empty=>simp[Submodule.map_one]
 | @insert i s hi ih=>rw[prod_insert hi,Submodule.map_mul,prod_insert hi,ih]
theorem combine_prod(U:α→ Submodule K L)(W:β→ Submodule K R):
  product (combine U W)=dual (product U) (product W):=by
 simp only[product,piece,pow_one,Fintype.prod_sum_type,combine,Sum.elim_inl,Sum.elim_inr,
  Function.comp_apply,dual,west,east,carry,map_prod_aux]
def linked(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R)):=
 extend (combine (sets D l) (sets E r)) (both D E)
theorem linked_valid[Finite ι][Finite τ](hD:Good D)(hE:Good E)
  (hl:ProperList l)(hr:ProperList r):Valid (linked D E l r):=by
 have hg:∀i,Good (linked D E l r i):=by
  rintro (_|(_|_))
  · exact both_good hD hE
  · exact west_good _ ((sets_valid hD hl).1 _)
  · exact east_good _ ((sets_valid hE hr).1 _)
 have hu:=fun i=>(hg i).1
 refine⟨hg,ample_coords (product_unit hu) ?_⟩
 rintro (i|i)
 · apply product_le hu (some (.inl none))
   exact⟨MvPolynomial.X i,show MvPolynomial.X i∈restrictTotalDegree ι K 1 from by simp[mem_restrictTotalDegree],
    rename_X _ _⟩
 · apply product_le hu (some (.inr none))
   exact⟨MvPolynomial.X i,show MvPolynomial.X i∈restrictTotalDegree τ K 1 from by simp[mem_restrictTotalDegree],
    rename_X _ _⟩
theorem linked_mem(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R))(n:ℕ):
  ∀y∈List.replicate n (both D E) ++ separate l r, ∃i,linked D E l r i=y:=by
 intro y hy
 rcases List.mem_append.mp hy with h|h
 · exact⟨none,(List.mem_replicate.mp h).2.symm⟩
 rcases List.mem_append.mp h with h|h
 · obtain⟨a,ha,rfl⟩:=List.mem_map.mp h
   obtain⟨i,hi⟩:=sets_l D ha
   exact⟨some (.inl i),congrArg (west τ) hi⟩
 obtain⟨a,ha,rfl⟩:=List.mem_map.mp h
 obtain⟨i,hi⟩:=sets_l E ha
 exact⟨some (.inr i),congrArg (east ι) hi⟩
end
/- AtlasOuterSymbol71 -/
section
theorem linked_pow(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R))(n:ℕ):
  product (linked D E l r)^n=(both D E)^n *
   dual (product (sets D l)^n) (product (sets E r)^n):=by
 have he:product (linked D E l r) =
   product (combine (sets D l) (sets E r))*both D E:=by
  rw[linked,product,piece_extend,pow_one];rfl
 rw[he,combine_prod,mul_pow,mul_comm,dual,dual,mul_pow]
 simp only[west,east,carry,Submodule.map_pow]
variable[Finite ι][Finite τ][IsAlgClosed K][Infinite K]
theorem outer_symbol(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (hl:ProperList l)(hr:ProperList r)(hP:dim P≤n+l.length)
  (hQ:dim Q≤ m+r.length)(hd:dim (outer P Q)≤n+m+l.length+r.length):
  symbol (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
   symbol P (List.replicate n D ++ l)*symbol Q (List.replicate m E ++ r):=by
 have ht:dim (outer P Q)≤(List.replicate (n+m) (both D E) ++ separate l r).length:=by
  simpa only[separate,List.length_append,List.length_replicate,List.length_map,add_assoc] using hd
 obtain⟨a,ha⟩:=(symbol_fixed (linked_valid hD hE hl hr)
  (linked_mem D E l r (n+m)) ht).uniform
 obtain⟨b,hb⟩:=axis_high hD hl hP
 obtain⟨c,hc⟩:=axis_high hE hr hQ
 let t:=a+b+c
 have he:=ha (fun _=>t) (fun _=>show a≤t from by unfold t;omega)
 rw[←product_pow,linked_pow] at he
 have hx:=fuse_degree (hb t (by unfold t;omega)) (hc t (by unfold t;omega))
 rw[←outer_changes hp hq hD hE ((sets_valid hD hl).product_good.pow t)
  ((sets_valid hE hr).product_good.pow t) hl hr] at hx
 have hi:=congrFun hx t
 rw[changes_pow,changes] at hi
 exact he.symm.trans hi
theorem outer_price(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (hl:ProperList l)(hr:ProperList r)(hP:dim P≤n+l.length)
  (hQ:dim Q≤ m+r.length)(hd:dim (outer P Q)≤n+m+l.length+r.length):
  mixed (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
   mixed P (List.replicate n D ++ l)*mixed Q (List.replicate m E ++ r):=by
 rw[mixed,outer_symbol hp hq hD hE hl hr hP hQ hd,Int.cast_mul];rfl
end
/- AtlasOuterDim71 -/
section
variable[Finite ι][Finite τ][IsAlgClosed K][Infinite K]
theorem price0(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (hP:dim P≤n)(hQ:dim Q≤ m)(hd:dim (outer P Q)≤n+m):
  mixed (outer P Q) (List.replicate (n+m) (both D E)) =
   mixed P (List.replicate n D)*mixed Q (List.replicate m E):=by
 have hh:=outer_price (l:=[]) (r:=[]) hp hq hD hE
  (by simp[ProperList]) (by simp[ProperList]) hP hQ hd
 simpa only[separate,List.map_nil,List.nil_append,List.append_nil] using hh
theorem outer_dim(hp:P.IsPrime)(hq:Q.IsPrime):
  dim (outer P Q)=dim P+dim Q:=by
 have ha:=standard_good ι K
 have hb:=standard_good τ K
 have hh:=both_good ha hb
 let D:=both (standard ι K) (standard τ K)
 have hm:Ample D:=by
  apply ample_coords hh.1
  rintro (i|i)
  · exact Submodule.mem_sup_left ⟨MvPolynomial.X i,by simp[standard,mem_restrictTotalDegree],rename_X _ _⟩
  · exact Submodule.mem_sup_right ⟨MvPolynomial.X i,by simp[standard,mem_restrictTotalDegree],rename_X _ _⟩
 rcases lt_trichotomy (dim (outer P Q)) (dim P+dim Q) with hl|he|hl
 · have ht:=price0 hp hq ha hb le_rfl le_rfl hl.le
   rw[mixed_drop (ProperList.replicate hh _) (by simpa using hl)] at ht
   exact((mul_pos (deg_positive hp.ne_top ha (standard_ample _ _))
    (deg_positive hq.ne_top hb (standard_ample _ _))).ne ht).elim
 · exact he
 let a:=dim (outer P Q)-dim Q
 have e:dim (outer P Q)=a+dim Q:=by unfold a;omega
 have ht:=deg_positive (outer_prime hp hq).ne_top hh hm
 rw[deg,e,price0 hp hq ha hb (by omega) le_rfl e.le,
  mixed_drop (ProperList.replicate ha _) (by simp;omega),zero_mul] at ht
 exact(lt_irrefl _ ht).elim
end
/- AtlasJoinPower71 -/
section
section
variable{M:Type} [CommRing M][Algebra K M]
 {U V W:Submodule K M}
theorem join_induct(h:∀i j:ℕ,i+j=n→U^i*V^j≤W):
  (U⊔V)^n≤W:=by
 induction n generalizing W with
 | zero=>simpa using h 0 0 rfl
 | succ n ih=>
  rw[join_succ]
  refine sup_le (by simpa using h (n+1) 0 rfl) ?_
  have hq:∀i j:ℕ,i+j=n→U^i*V^j ≤
    ⨆ k∈range (n+1),U^k*V^(n-k):=by
   intro i j e
   rw[show j=n-i by omega]
   exact le_iSup₂_of_le i (mem_range.mpr (by omega)) le_rfl
  refine le_trans (mul_le_mul' (le_refl V) (ih hq)) ?_
  rw[Submodule.mul_iSup]
  refine iSup_le fun i=> ?_
  rw[Submodule.mul_iSup]
  refine iSup_le fun hi=> ?_
  rw[mul_left_comm,←pow_succ']
  have:=mem_range.mp hi
  exact h _ _ (by omega)
theorem join_double(hu:U^n≤W)(hv:V^n≤W):
  (U⊔V)^(n+n)≤W*(U⊔V)^n:=by
 apply join_induct
 intro i j h
 rcases le_total n i with he|he
 · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le he
   rw[pow_add,mul_assoc]
   refine mul_le_mul' hu ?_
   rw[show n=k+j by omega]
   rw[pow_add]
   exact mul_le_mul' (pow_le_pow_left' le_sup_left _) (pow_le_pow_left' le_sup_right _)
 have hj:n≤j:=by omega
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
 rw[mul_comm,pow_add,mul_assoc]
 refine mul_le_mul' hv ?_
 rw[show n=k+i by omega,pow_add]
 exact mul_le_mul' (pow_le_pow_left' le_sup_right _) (pow_le_pow_left' le_sup_left _)
theorem pow_into(hu:Good U)(hv:Good V)(hw:Good W)(h:U^n≤W)(h':V^n≤W)
  (k:ℕ):(U⊔V)^(k*n)≤W^(k+1):=by
 induction k with
 | zero=>simpa using Submodule.one_le.mpr hw.1
 | succ k ih=>
  cases k with
  | zero=>
   rw[Nat.zero_add,one_mul,pow_succ W,pow_one]
   apply join_induct
   intro i j hij
   exact mul_le_mul' ((power_inc hu.1 (show i≤n by omega)).trans h)
    ((power_inc hv.1 (show j≤n by omega)).trans h')
  | succ k=>
   rw[show(k+1+1)*n=n+n+k*n by ring,pow_add]
   refine le_trans (mul_le_mul' (join_double h h') le_rfl) ?_
   rw[mul_assoc,←pow_add,show n+k*n=(k+1)*n by ring,pow_succ' W]
   exact mul_le_mul' le_rfl ih
end
variable[Finite ι][Infinite K]
theorem strip(hl:ProperList l)(hd:dim P≤l.length+1)
  (ha:Good A)(hb:Good D)(h:∀i:ℕ,A^(i*n)≤D^(i+1)):
  n*mixed P (A::l)≤ mixed P (D::l):=by
 by_contra! h₀
 obtain⟨i,hi⟩:=exists_nat_gt (mixed P (D::l)/(n*mixed P (A::l)-mixed P (D::l)))
 rw[div_lt_iff₀ (sub_pos.mpr h₀)] at hi
 have ht:=mixed_mono hl hd (ha.pow _) (hb.pow _) (h i)
 rw[mixed_pow hl hd ha,mixed_pow hl hd hb] at ht
 push_cast at ht
 linarith only[ht,hi]
theorem diff_price{x y:L}{U V:Submodule K L}
  (hl:ProperList l)(hd:dim P≤l.length+1)
  (ha:Good U)(hb:Good V)(hw:Good D)(hx:x∈U)(hy:y∈V)
  (h:U^n≤D)(h':V^n≤D):
  n*mixed P (varied K (x-y)::l)≤ mixed P (D::l):=by
 have hg:varied K (x-y)≤U⊔V:=by
  apply Submodule.span_le.mpr
  rintro _ (rfl|hr)
  · exact Submodule.mem_sup_left ha.1
  rw[Set.mem_singleton_iff] at hr
  rw[hr];exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
 exact strip hl hd (varied_good _) hw fun k=>
  (pow_le_pow_left' hg _).trans (pow_into ha hb hw h h' k)
end
/- AtlasThrough71 -/
section
open Iris71.Geo.Ruling
variable{f:MvPolynomial ι K}{x:ι→K}
variable{S:List (Ideal (MvPolynomial ι K))}{l₀:List (MvPolynomial ι K)}
variable[Finite ι][Infinite K]
theorem through(hp:P.IsPrime)(hd:dim P=n+1)(h:Divisor P f n S)
  (hx:x∈zeroLocus K P)(hz:aeval x f=0):
  ∃J∈S,x∈zeroLocus K J:=by
 have hh:=h.germs _ _ (probe_order (thick_one.mpr hz))
 by_contra! hn
 have he:(S.map ((probe x).mass n)).sum=0:=by
  apply List.sum_eq_zero
  intro t ht
  obtain⟨J,hj,rfl⟩:=List.mem_map.mp ht
  exact probe_away (hn J hj)
 rw[he,Nat.cast_one,one_mul] at hh
 exact not_le.mpr zero_lt_one ((probe_lower hp hd hx).trans hh)
structure Sliced(P:Ideal L) (n:ℕ) (l₀:List L) (S:List (Ideal L)):Prop where
 has:∀J∈S,J.IsPrime∧P≤J∧dim J=n∧ ∀f∈l₀,f∈J
 covers:∀x∈zeroLocus K P,(∀f∈l₀,aeval x f=0) →
  (∃J∈S,x∈zeroLocus K J) ∨
  ∃J:Ideal L,J.IsPrime∧P≤J∧n<dim J∧(∀f∈l₀,f∈J)∧x∈zeroLocus K J
 bound:∀r:List (Submodule K L),ProperList r→ r.length=n →
  (S.map (fun J=>mixed J r)).sum≤ mixed P (l₀.map (varied K) ++ r)
theorem proper_varied(l:List L):ProperList (l.map (varied K)):=by
 intro D h
 obtain⟨x,_,rfl⟩:=List.mem_map.mp h
 exact varied_good _
theorem proper_append{l r:List (Submodule K L)}(hl:ProperList l)(hr:ProperList r):
  ProperList (l++r):=fun _ h=>(List.mem_append.mp h).elim (hl _) (hr _)
theorem flat_sum{T:Type}(S:List T)(f:T→ List T)(g:T→ℚ):
  ((S.flatMap f).map g).sum=(S.map (fun i=>((f i).map g).sum)).sum:=by
 induction S with
 | nil=>rfl
 | cons a l ih=>simp only[List.flatMap_cons,List.map_append,List.sum_append,ih,
   List.map_cons,List.sum_cons]
end
end
end Atlas71.Multi.External
end
end
end
