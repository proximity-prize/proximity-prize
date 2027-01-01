import ProximityPrize.SubmissionLower.TicketCost18
import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.MixStart18
import ProximityPrize.SubmissionLower.Bentcrop6_15
import ProximityPrize.SubmissionLower.EntrySolid
import ProximityPrize.SubmissionLower.EntryOrbit
import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.BevelTangent
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Biv
def tokenMeter(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (TicketCost18.fastCost4 a w (m-e*j) ≤
   δ+TicketCost18.fastCost4 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem tokenMeter_eq : tokenMeter=meterTest:=by
 funext b u a w m e δ
 unfold tokenMeter meterTest
 simp only[TicketCost18.fastCost4_eq]
end Aster71.Biv
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.High18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
def Quote(rate b u a w n:ℕ):=
 rate*Tests.mv b u (originRate b u) a w<720*n
instance {rate b u a w n:ℕ}:Decidable (Quote rate b u a w n):=by
 unfold Quote
 infer_instance
theorem Quote.sound{rate b u a w n:ℕ}(h:Quote rate b u a w n):
  ((rate:ℚ)/720)*costM b u (originRate b u) a w<n:=by
 unfold Quote at h
 have h':(rate:ℚ)*(Tests.mv b u (originRate b u) a w:ℚ)<720*n:=by
  exact_mod_cast h
 rw[Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..)] at h'
 linarith only[h']
theorem Quote.basic{b u a w n:ℕ}(h:Quote (117879^2) b u a w n):mid_slice b u a w<n:=by
 have h':=h.sound
 norm_num[mid_slice] at h' ⊢
 exact h'
def Price(b u n a w m:ℕ):=
 let a':=a+(b-1)
 let w':=w+(u-3)
 Quote (117879^2) b u a' w' n ∨
  (a'≤7652∧(m+(b+u))*178295+(a'+w')*102332<2130706433 ∧
   Quote 7745500000 b u a' w' n)
instance {b u n a w m:ℕ}:Decidable (Price b u n a w m):=by
 unfold Price
 infer_instance
def stepTest(b u n i:ℕ)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178295-132145)+x.high≤x.depth*178295 ∧
  Price b u n x.total x.width x.depth) &&
  Biv.endTest 132145 i b u x.total x.width x.depth x.step x.toll &&
  Biv.endTest 132145 x.high b u x.total x.width x.depth x.step x.toll &&
  Biv.tokenMeter b u x.total x.width x.depth x.step x.toll
def schedule(b u n:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide ((b+u)*178295< i)
 | i,x::xs=>stepTest b u n i x && schedule b u n (x.high+1) xs
theorem schedule_sound{b u n i L:ℕ}{xs:List Biv.Step}(h:schedule b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178295):
  ∃a w m e δ,Meter b u a w m e δ∧Gain 132145 L b u a w m e δ∧Price b u n a w m:=by
 induction xs generalizing i with
 | nil=>rw[schedule,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · have hs:=h.1
    simp only[stepTest,Biv.tokenMeter_eq,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain⟨⟨⟨⟨hr,hp⟩,h₁⟩,h₂⟩,hm⟩:=hs
    exact⟨_,_,_,_,_,Biv.meter_sound hm,
     Biv.interpolate (Biv.end_sound h₁) (Biv.end_sound h₂) ⟨by decide,hr⟩ hi hx,hp⟩
  exact ih h.2 (by omega)
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
theorem mapped_frame{a w:ℕ}(h:F∈box k a w w):toE F∈flat.frame E a w:=by
 rw[flat_mem,base_degree,base_index]
 exact full_box.mp h
theorem solid_intersection{G P:MvPolynomial Coord E}{b u a w:ℕ}
  (h:Full fam jets P b u T)(g:MidConcrete k fam jets)(hP:PolyBox k 1100000000 P)
  (hG:G∈flat.frame E a w)(hdegree:a≤7652)(hs:ShortEq k G)
  (hn:¬ P∣G)(hv:∀z∈T,eval (jets z) G=0):
  (T.card:ℚ)≤(7745500000/720)*costM b u (originRate b u) a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 have hb:=hg.band h.toTypeCap h.active
 have hjet:=g.jets_at h.inside
 have hout:G∉Ideal.span {P}:=fun he=>hn (Ideal.mem_span_singleton.mp he)
 have hrate:=hb.mid_solid g.rates g.properties hjet hP le_rfl
  ⟨G,hout,(flat_mem.mp hG).1.trans hdegree,hs,hv⟩
 have scene:=hb.mid_scene g.rates (by decide) hjet (w₀:=fun _=>1)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact h.vanishes z hz))
  (by simpa using card_pos.mpr h.nonempty) (by norm_num) hrate
 rw[←cap_eq hg.toStandard] at hG
 have h':=(h.model hg.toRoom).portion_bound scene hout hG
 rw[filter_true_of_mem hv] at h'
 have heq:=renormalize hg.speed.pos B b u a w 7745500000
 rw[hg.mixed_eq] at heq
 linarith only[h',heq]
theorem tall_cost(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (fit:Fits fam 132145)(ht:(H.totalDegree+Raw.index H)*178295≤altitude 132145 H):
  (T.card:ℚ)≤ mid_slice H.totalDegree (Raw.index H) 303 132:=by
 obtain⟨F,hF,hdeg,hidx,hht,hacc,_⟩:=
  nfi2 E (grid ρ) (word ρ fam) IRSProfile.card_index (grid_inj ρ)
 obtain⟨G,hG,hn,m,hh,ha⟩:=remove_tall hA ht hF hht hacc
  (full_box.mpr ⟨hdeg,hidx⟩)
 refine h.mid_intersection g.toMidSetup (mapped_frame hG)
  (fun he=>hn ((local_dvd hA.prime hA.degree_pos).mp he)) ?_
 intro z hz
 have hz':=h.inside hz
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46150) hz' (fit z hz') (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
theorem quote_meter{a w m e δ n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132145)
  (ht:altitude 132145 H≤(H.totalDegree+Raw.index H)*178295)
  (hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain 132145 (altitude 132145 H) H.totalDegree (Raw.index H) a w m e δ)
  (hp:Price H.totalDegree (Raw.index H) n a w m):(T.card:ℚ)<n:=by
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick hA hμ IRSProfile.card_index hg
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.mem_frame.mpr ⟨(flat.mem_frame.mp hframe).1.pd 3,(flat.mem_frame.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (a+(H.totalDegree-1)) (w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.frame_mul (mapped_frame hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((local_dvd hA.prime hA.degree_pos).mp h₁)
  exact partial_out h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>read_zero.mpr ?_
  obtain⟨J,hc,hJ⟩:=chosen ρ fam hl
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hl))
   hJ hc hμ he (read_zero.mp (h.vanishes z hz)) (mt read_zero.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.mid_intersection g.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤ m*178295:=
  (altitude_mono (by decide:132080≤132145) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178295:=
  (altitude_mono (by decide:132080≤132145) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(m+(H.totalDegree+Raw.index H))*178295:=by
  rw[show G=F*pderiv 3 H from rfl,altitude_mul hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((partial_height 3 hpd 132080).trans hHlt))
 have hs:ShortEq k (toE G):=by
  refine⟨G,_,_,⟨altitude_iff.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=flat_mem.mp hG
  rw[base_degree,base_index] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(solid_intersection h g hH hG hdegree hs hnot hv).trans_lt hp.sound
/-- A schedule starting at i excludes every larger altitude, including
the tall range handled by the common form of degree 303 and index 132. -/
theorem upper{n i:ℕ}{xs:List Biv.Step}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132145)
  (hn:n≤T.card)(quote:Quote (117879^2) H.totalDegree (Raw.index H) 303 132 n)
  (hs:schedule H.totalDegree (Raw.index H) n i xs=true):altitude 132145 H< i:=by
 by_contra! hi
 apply(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178295≤altitude 132145 H
 · exact(tall_cost hA h g fit ht).trans_lt quote.basic
 have hl:=(lt_of_not_ge ht).le
 obtain⟨a,w,m,e,δ,hm,hg,hp⟩:=schedule_sound hs hi hl
 exact quote_meter hA h g hH fit hl hm hg hp
end Aster71.Contact.High18
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.High18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Aster71.Biv
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
theorem quotient_sum{δ:ι→ℕ}(h₁:∀i,finrank k ((physical k a w w d n).map
  (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ i)
  (h₂:(∑i,δ i)+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<columns a w w d n):
  ∃F∈physical k a w w d n,¬H∣F∧ ∀i,∃G,lineX (pin i)^(r₀ i) ∣
   tube (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈physical k a w w d n,(∀i,f i F=0)→F∈multiple H a w d n:=by
  intro F hF hh
  apply factor_physical hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
  (P:=T) f he
 rw[physical_dim] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
 exact sum_le_sum fun i _=>h₁ i
structure AffineBar where
 c:ℕ
 h:ℕ
 f:ℕ
 g:ℕ
def AffineBar.Pays(z:AffineBar)(L S:ℕ):=
 z.c*S+z.h≤z.f*L+z.g
theorem between{a b c d i j L:ℕ}(hi:i≤L)(hj:L≤j)
  (hx:a+b*i<c+d*i)(hy:a+b*j<c+d*j):a+b*L<c+d*L:=by
 rcases eq_or_lt_of_le hi with rfl | hi
 · exact hx
 rcases eq_or_lt_of_le hj with rfl | hj
 · exact hy
 by_contra! he
 have h₁:=Nat.mul_lt_mul_of_pos_left hx (Nat.sub_pos_of_lt hj)
 have h₂:=Nat.mul_lt_mul_of_pos_left hy (Nat.sub_pos_of_lt hi)
 have h₃:=Nat.mul_le_mul_left (j-i) he
 rw[show j-i=j-L+(L-i) by omega] at h₃
 have e₁:j-L+L=j:=Nat.sub_add_cancel hj.le
 have e₂:L-i+i=L:=Nat.sub_add_cancel hi.le
 have e₃:(j-L)*i+(L-i)*j=(j-L+(L-i))*L:=by
  have h₄:=congrArg (fun x=>(j-L)*x) e₂
  have h₅:=congrArg (fun x=>(L-i)*x) e₁
  nlinarith only[h₄,h₅]
 have h₄:=congrArg (fun x=>b*x) e₃
 have h₅:=congrArg (fun x=>d*x) e₃
 nlinarith only[h₁,h₂,h₃,h₄,h₅]
structure MeanRow where
 a:ℕ
 w:ℕ
 m:ℕ
 slope:ℕ
 base:ℕ
def MeanRow.endpoint(b u:ℕ)(z:AffineBar)(x:MeanRow)(L:ℕ):=
 let n:=x.m*178295
 let baseBox:=massFast (x.a-b) (x.w-u)
 decide (z.c*(262144*x.base+132145*degFast x.a x.w+n*baseBox)+x.slope*z.g +
   x.slope*z.f*L <
  z.c*(n*massFast x.a x.w+132145*degFast (x.a-b) (x.w-u)) +
   x.slope*z.h+z.c*baseBox*L)
def MeanRow.check(b u n i j:ℕ)(z:AffineBar)(x:MeanRow):Bool:=
 decide (0<z.c∧b≤x.a∧u≤x.w∧x.w≤x.a∧x.w-u≤x.a-b ∧
  132145*x.a≤x.m*178295∧132145*(x.a-b)+j≤x.m*178295 ∧
  Price b u n x.a x.w x.m) &&
 Biv.hot (x.a-b) (x.w-u) x.m &&
 Tests.check (fun v=>decide (Biv.TicketCost18.fastCost4 x.a x.w x.m ≤
  x.base+x.slope*v+Biv.TicketCost18.fastCost4 (x.a-b) (x.w-u) (x.m-v))) (b+u+1) &&
 x.endpoint b u z i && x.endpoint b u z j
variable{z:AffineBar}{x:MeanRow}
theorem MeanRow.surplus{S:ℕ}
  (ht:x.check b u n i j z=true)
  (hi:i≤L)(hj:L≤j)(hz:z.Pays L S):
  262144*x.base+x.slope*S+columns (x.a-b) (x.w-u) (x.w-u) 132145 (x.m*178295-L) <
   columns x.a x.w x.w 132145 (x.m*178295):=by
 simp only[check,endpoint,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨⟨hc,_,_,hw,hw',ha,ha',_⟩,_⟩,_⟩,hr⟩,hr'⟩:=ht
 have hmid:=between hi hj hr hr'
 have h₀:=linear_exact ha x.w
 have h₁:=linear_exact (a:=x.a-b) (n:=x.m*178295-L) (d:=132145)
  (by omega) (x.w-u)
 rw[mass_fast hw,deg_fast hw] at h₀
 rw[mass_fast hw',deg_fast hw'] at h₁
 have h₂:=congrArg (fun y=>z.c*(y+L*massFast (x.a-b) (x.w-u))) h₁
 rw[←Nat.add_mul,Nat.sub_add_cancel (by omega:L≤x.m*178295)] at h₂
 have h₃:=congrArg (fun y=>z.c*y) h₀
 have h₄:=Nat.mul_le_mul_left x.slope hz
 apply(Nat.mul_lt_mul_left hc).mp
 nlinarith only[h₂,h₃,h₄,hmid]
theorem MeanRow.pick{μ:ι→ℕ}
  (ht:x.check H.totalDegree (Raw.index H) n i j z=true)
  (hi:i≤altitude 132145 H)(hj:altitude 132145 H≤j)
  (hz:z.Pays (altitude 132145 H) (∑i,μ i))
  (hc:Fintype.card ι=262144)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H):
  ∃F∈physical k x.a x.w x.w 132145 (limitAt 132145 (altitude 132145 H) x.m 0),
   ¬H∣F∧congruent pin msg (fun i=>x.m-0*μ i) H F:=by
 apply quotient_sum (δ:=fun i=>x.base+x.slope*μ i) (r₀:=fun i=>x.m-0*μ i)
 · simp only[check,Biv.TicketCost18.fastCost4_eq,Bool.and_eq_true,decide_eq_true_eq] at ht
   obtain⟨⟨⟨⟨⟨_,hb,hu',hw,hw',_,_,_⟩,hhot⟩,hfee⟩,_⟩,_⟩:=ht
   obtain⟨t,hmt,ht⟩:=Biv.hot_sound hw' hhot
   intro y
   have hf:=of_decide_eq_true (Tests.checked hfee (Nat.lt_succ_of_le (hu y)))
   have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    hb hu' (hm y) ht (show x.m-0*μ y-μ y≤t by omega)
    (physical k x.a x.w x.w 132145 (limitAt 132145 (altitude 132145 H) x.m 0)) phys_le
   simp only[zero_mul,Nat.sub_zero] at hh ⊢
   rw[cost_fast hw,cost_fast hw'] at hh
   exact Nat.le_of_add_le_add_right (hh.trans hf)
 · simp only[limitAt,zero_mul,Nat.sub_zero,Finset.sum_add_distrib,Finset.sum_const,card_univ,hc,
    smul_eq_mul,←Finset.mul_sum]
   exact x.surplus ht hi hj hz
theorem quote_weight{μ:I→ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132145)
  (ht:altitude 132145 H≤(H.totalDegree+Raw.index H)*178295)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hx:x.check H.totalDegree (Raw.index H) n i j z=true)
  (hi:i≤altitude 132145 H)(hj:altitude 132145 H≤j)
  (hz:z.Pays (altitude 132145 H) (∑i,μ i)):(T.card:ℚ)<n:=by
 obtain⟨F,hF,hn,he⟩:=x.pick hx hi hj hz IRSProfile.card_index hμ
  (fun y=>contact_bound hA (hμ y).divides)
 have hp:Price H.totalDegree (Raw.index H) n x.a x.w x.m:=by
  simp only[MeanRow.check,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.1.1.1.1.2.2.2.2.2.2.2
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨v,hv⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hv).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.mem_frame.mpr ⟨(flat.mem_frame.mp hframe).1.pd 3,(flat.mem_frame.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (x.a+(H.totalDegree-1)) (x.w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.frame_mul (mapped_frame hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((local_dvd hA.prime hA.degree_pos).mp h₁)
  exact partial_out h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>read_zero.mpr ?_
  obtain⟨J,hc,hJ⟩:=chosen ρ fam hl
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hl))
   hJ hc hμ he (read_zero.mp (h.vanishes z hz)) (mt read_zero.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.mid_intersection g.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤x.m*178295:=
  (altitude_mono (by decide:132080≤132145) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178295:=
  (altitude_mono (by decide:132080≤132145) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(x.m+(H.totalDegree+Raw.index H))*178295:=by
  rw[show G=F*pderiv 3 H from rfl,altitude_mul hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((partial_height 3 hpd 132080).trans hHlt))
 have hs:ShortEq k (toE G):=by
  refine⟨G,_,_,⟨altitude_iff.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=flat_mem.mp hG
  rw[base_degree,base_index] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(solid_intersection h g hH hG hdegree hs hnot hv).trans_lt hp.sound
end Aster71.Contact.High18
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section Crop
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
section
open Aster71.Bevel
open scoped Classical Pointwise
variable{k:Type} [Field k]{A U Y₀ d n:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
def cropCount(A U Y₀:ℕ):=Bevel.valueCount A U U U (A+U-Y₀)
def cropDegree(A U Y₀:ℕ):=Bevel.valueDegree A U U U (A+U-Y₀)
def cropCost(A U Y₀ m:ℕ):=
 Biv.costFast A U m-Bevel.Flat.lineF A U (min Y₀ ((3*A+U-3*m)/5)) m
/-- The boundary columns may have zero height. The inequality survives truncation. -/
theorem crop_volume(ha:2*U≤A)(hy:2*Y₀≤U)(d n:ℕ):
  n*cropCount A U Y₀≤Bevel.volume A U U U (A+U-Y₀) d n+d*cropDegree A U Y₀:=by
 have h:Bevel.Flat.easy A U (A+U-(A+U-Y₀)) 0:=by
  unfold Bevel.Flat.easy
  omega
 have hf:=(Bevel.Flat.plain_of h).toFit
 have hm:Bevel.Model A U U U:= .plain (by omega) (by omega) le_rfl
 rw[cropCount,cropDegree,valueCount_eq hf hm,valueDegree_eq hf hm,
  Bevel.count,Bevel.degree,Bevel.volume,mul_sum,←sum_add_distrib]
 have he:n*(tiles A U U U (A+U-Y₀)).card =
   ∑_x∈tiles A U U U (A+U-Y₀),n:=by rw[sum_const,smul_eq_mul,mul_comm]
 rw[he]
 exact sum_le_sum fun _ _=>by omega
/-- Enlarge the local slope bound only when the closed line formula requires it. -/
theorem crop_fee(ha:2*U≤A)(hy:2*Y₀≤U)(α β:k)(m d n:ℕ):
  finrank k ((stock k A U U U (A+U-Y₀) d n).map (channel α β m))≤cropCost A U Y₀ m:=by
 let y:=min Y₀ ((3*A+U-3*m)/5)
 have hcut:A+U-Y₀≤A+U-y:=Nat.sub_le_sub_left (min_le_left ..) _
 by_cases hh:3*m≤3*A+U
 · have he:Bevel.Flat.easy A U y m:=by
    unfold Bevel.Flat.easy y
    omega
   have hle:stock k A U U U (A+U-Y₀) d n≤frame k A U U U (A+U-y):=by
    intro P hp
    obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=joint_box.mp (stock_le hp)
    exact joint_box.mpr ⟨h₀,h₁,h₂,h₃,h₄.trans hcut⟩
   have hc:=(Bevel.Flat.plain_of he).exact
   rw[full_bulk (by omega) le_rfl,Biv.cost_fast (by omega)] at hc
   have hx:cropCost A U Y₀ m=Bevel.bill A U U U (A+U-y) m:=by
    change Biv.costFast A U m-fastLine A U y m=_
    rw[hc,Nat.add_sub_cancel]
   rw[hx]
   exact(Submodule.finrank_mono (show _≤Bevel.area α β A U U U (A+U-y) m
    from Submodule.map_mono hle)).trans (area_bound ..)
 have he:y=0:=by unfold y;omega
 have hx:cropCost A U Y₀ m=cost A U U m:=by
  change Biv.costFast A U m-fastLine A U y m=_
  rw[Biv.cost_fast (by omega),he,fastLine_eq]
  simp[baseLine]
 rw[hx]
 exact(Submodule.finrank_mono (show _≤rangeAt α β A U U m
  from Submodule.map_mono (stock_full.trans phys_le))).trans (upper_dim ..)
theorem split_crop(ha:2*U≤A)(hy:2*Y₀≤U)
  (hs:(∑i,cropCost A U Y₀ (r₀ i))+d*cropDegree A U Y₀<n*cropCount A U Y₀):
  ∃F∈physical k A U U d n,F≠0∧ ∀i,lineX (pin i)^(r₀ i)∣tube (pin i) (msg i) F:=by
 by_contra! hx
 have ht:=simultaneous (P:=fun i=>Image (pin i) (r₀ i))
  (V:=stock k A U U U (A+U-Y₀) d n)
  (W:=(⊥ : Submodule k (Form k))) (fun i=>channel (pin i) (msg i) (r₀ i))
  (by
   intro F hF he
   rw[Submodule.mem_bot]
   by_contra hn
   obtain⟨i,hi⟩:=hx F (stock_full hF) hn
   exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
 rw[stock_dim,finrank_bot,add_zero] at ht
 have hm:=ht.trans (sum_le_sum (fun i _=>crop_fee ha hy (pin i) (msg i) (r₀ i) d n))
 exact hs.not_ge ((crop_volume ha hy d n).trans (Nat.add_le_add_right hm _))
end
variable{k:Type} [Field k][CharP k 2130706433]{A U Y₀ d:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable{a b e i j l m p q r u w M L δ r₁:ℕ}{H:Form k}
open Tests
private theorem slope_budget{l v a b c i z p q:ℕ}
  (hl:a≤l+v)(hr:b≤ i+c)
  (hs:p*l+q*i≤z):
  p*a+q*b≤z+p*v+q*c:=by
 have he:=Nat.add_le_add (Nat.mul_le_mul_left p hl) (Nat.mul_le_mul_left q hr)
 rw[Nat.mul_add,Nat.mul_add q] at he
 omega
structure SlopeMeter(b u a w m e A U Y₀ M r p q δ:ℕ):Prop where
 degree:b≤a
 width:u≤w
 enough:∃n,m≤n∧Balanced (a-b) (w-u) n
 two:2*U≤A
 narrow:2*Y₀≤U
 tariff:∀j≤b+u,p*shortCost a w (m-e*j)+q*cropCost A U Y₀ (M-r*j)
  ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)
def SlopeGain(d L b u a w m e A U Y₀ M r p q δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
   + q*(d*cropDegree A U Y₀)
  < p*columns a w w d n+q*((M*178295-r*L)*cropCount A U Y₀)
theorem SlopeMeter.cover{μ:ι→ℕ}
  (h:SlopeMeter H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ)
  (hu:∀i,μ i≤H.totalDegree+Raw.index H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:SlopeGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ):
  (∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬ H∣F∧congruent pin msg (fun i=>m-e*μ i) H F) ∨
  (∃F∈physical k A U U d (M*178295-r*altitude d H),F≠0 ∧
   ∀i,lineX (pin i)^(M-r*μ i)∣tube (pin i) (msg i) F):=by
 let n:=limitAt d (altitude d H) m e
 let rankCost (i:ι):=leftRank H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=cropCost A U Y₀ (M-r*μ i)
 have hb:p*(∑i,rankCost i)+q*(∑i,rightCost i)≤262144*δ:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i _=> ?_
  obtain⟨t,ht,hbal⟩:=h.enough
  have hr:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
   h.degree h.width (hp i) hbal (show m-e*μ i-μ i≤t by omega)
   (physical k a w w d n) phys_le
  have hl:=h.tariff _ (hu i)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  have hx:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
  rw[mul_add,add_right_comm] at hx
  exact Nat.le_of_add_le_add_right hx
 by_cases he:(∑i,rightCost i)+d*cropDegree A U Y₀ <
   (M*178295-r*altitude d H)*cropCount A U Y₀
 · exact Or.inr (split_crop (r₀:=fun i=>M-r*μ i) h.two h.narrow he)
 left
 apply split_pick (r₀:=fun i=>m-e*μ i)
 by_contra! hn
 exact hg.not_ge (slope_budget hn (le_of_not_gt he) hb)
open Biv
def slopeLeft(d L b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
  +p*(d*degBox a w)+q*(d*cropDegree A U Y₀)
  < p*(n*sizeBox a w)+q*((M*178295-r₁*L)*cropCount A U Y₀)
theorem slopeLeft.sound(hx:slopeLeft d L b u a w m e A U Y₀ M r₁ p q δ):
  SlopeGain d L b u a w m e A U Y₀ M r₁ p q δ:=by
 have hx':=hx.trans_le (Nat.add_le_add
  (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
  (le_refl _))
 rw[mul_add] at hx'
 unfold SlopeGain
 dsimp only
 omega
theorem slopeInterpolation(h₁:slopeLeft d i b u a w m e A U Y₀ M r₁ p q δ)
  (h₂:slopeLeft d l b u a w m e A U Y₀ M r₁ p q δ)(h₃:Biv.allowed d l m e)
  (hf:r₁*l≤M*178295)(hi:i≤j)(hl:j≤l):
  SlopeGain d j b u a w m e A U Y₀ M r₁ p q δ:=by
 obtain⟨r,s,hr,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed r s d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hy:=(OnLine.fixed r s _).sub (hg.scale r₁)
  ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
 have hc:=((((OnLine.fixed r s (262144*δ)).below.add
  ((he.columns (a-b) (w-u) d).mul p)).add
  (OnLine.fixed r s (p*(d*degBox a w))).below).add
  (OnLine.fixed r s (q*(d*cropDegree A U Y₀))).below)
 have hd:=((hx.right (sizeBox a w)).scale p).add ((hy.right (cropCount A U Y₀)).scale q)
 exact slopeLeft.sound (hc.strict hd hr h₁ h₂)
def slopeEnd(d L b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 let n:=limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧U≤A∧d*(w-u)≤n-L ∧
  262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
   +p*(d*degFast a w)+q*(d*cropDegree A U Y₀)
   < p*(n*massFast a w)+q*((M*178295-r₁*L)*cropCount A U Y₀))
theorem slopeEnd.sound(h₀:slopeEnd d L b u a w m e A U Y₀ M r₁ p q δ=true):
  slopeLeft d L b u a w m e A U Y₀ M r₁ p q δ:=by
 simp only[slopeEnd,decide_eq_true_eq] at h₀
 obtain⟨hd,ha,ht,hU,hw,he⟩:=h₀
 unfold slopeLeft
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha]
 exact he
def slopeMeterTest(b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧2*U≤A∧2*Y₀≤U) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (p*Biv.TicketCost18.fastCost4 a w (m-e*j)+q*cropCost A U Y₀ (M-r₁*j) ≤
   δ+p*Biv.TicketCost18.fastCost4 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem slopeMeterTest.sound(h:slopeMeterTest b u a w m e A U Y₀ M r₁ p q δ=true):
  SlopeMeter b u a w m e A U Y₀ M r₁ p q δ:=by
 simp only[slopeMeterTest,Biv.TicketCost18.fastCost4_eq,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht,hU,hY⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,hU,hY,fun j h=> ?_⟩
 unfold shortCost
 rw[cost_fast hw,cost_fast ht]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
structure SlopeStep where
 high:ℕ
 degree:ℕ
 width:ℕ
 depth:ℕ
 charge:ℕ
 cover:ℕ
 copies:ℕ
 first:ℕ
 second:ℕ
 bill:ℕ
 trim:ℕ
end Aster71.Contact.Window18
end
end Crop
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open High18
/-- Each triple records the degree, the index, and the strict hit threshold (+1). -/
abbrev Sides:=List (ℕ×ℕ×ℕ)
def Price(B U b u n a w m:ℕ):=
 let a':=a+(B-1)
 let w':=w+(U-3)
 Quote (117879^2) b u a' w' n ∨
  (a'≤7652∧(m+(B+U))*178295+(a'+w')*102332<2130706433 ∧
   Quote 7745500000 b u a' w' n)
instance {B U b u n a w m:ℕ}:Decidable (Price B U b u n a w m):=by
 unfold Price
 infer_instance
def prices(s:Sides)(B U a w m:ℕ):Bool:=
 s.all fun x=>decide (Price B U x.1 x.2.1 x.2.2 a w m)
inductive Step
 | direct (x:Biv.Step)
 | joint (x:SlopeStep)
def Step.high:Step→ℕ
 | .direct x=>x.high
 | .joint x=>x.high
def Step.pass(s:Sides)(B U A W i:ℕ):Step→Bool
 | .direct ⟨a,w,m,e,j,δ⟩=>
  decide (e*(j+178295-132145)+j≤ m*178295) &&
  prices s B U a w m &&
  Biv.endTest 132145 i B U a w m e δ &&
  Biv.endTest 132145 j B U a w m e δ &&
  Biv.tokenMeter B U a w m e δ
 | .joint ⟨j,a,w,m,e,c,r,p,q,δ,y⟩=>
  decide (e*(j+178295-132145)+j≤ m*178295∧0<W∧0<r ∧
   r*j≤c*178295∧c*178295≤225*178295+(r-1)*i) &&
  prices s B U a w m &&
  slopeEnd 132145 i B U a w m e A W y c r p q δ &&
  slopeEnd 132145 j B U a w m e A W y c r p q δ &&
  slopeMeterTest B U a w m e A W y c r p q δ
def schedule(s:Sides)(B U A W:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((B+U)*178295< i)
 | i,x::xs=>x.pass s B U A W i && schedule s B U A W (x.high+1) xs
def test(s:Sides)(B U A W:ℕ)(xs:List Step):=
 decide (A+B≤303∧W+U≤132) &&
 s.all (fun x=>decide (Quote (117879^2) x.1 x.2.1 303 132 x.2.2)) &&
 schedule s B U A W (132145*B) xs
def Usable(s:Sides)(B U A W L:ℕ):=
 ∃a w m e δ,prices s B U a w m=true ∧
  ((Meter B U a w m e δ∧Gain 132145 L B U a w m e δ) ∨
  ∃c r p q y,0<W∧0<r∧c*178295≤225*178295+(r-1)*L ∧
   SlopeMeter B U a w m e A W y c r p q δ∧SlopeGain 132145 L B U a w m e A W y c r p q δ)
variable{s:Sides}{B U A W L i:ℕ}{xs:List Step}
theorem Step.sound{x:Step}(h:x.pass s B U A W i=true)(hi:i≤L)(hl:L≤x.high):
  Usable s B U A W L:=by
 rcases x with ⟨⟨a,w,m,e,j,δ⟩⟩|⟨⟨j,a,w,m,e,c,r,p,q,δ,y⟩⟩
 · simp only[pass,Biv.tokenMeter_eq,Bool.and_eq_true,decide_eq_true_eq] at h
   obtain⟨⟨⟨⟨he,hp⟩,h₁⟩,h₂⟩,hm⟩:=h
   exact⟨_,_,_,_,_,hp,Or.inl ⟨Biv.meter_sound hm,
    Biv.interpolate (Biv.end_sound h₁) (Biv.end_sound h₂) ⟨by decide,he⟩ hi hl⟩⟩
 · simp only[pass,Biv.tokenMeter_eq,Bool.and_eq_true,decide_eq_true_eq] at h
   obtain⟨⟨⟨⟨⟨he,hw,hr,hc,hb⟩,hp⟩,h₁⟩,h₂⟩,hm⟩:=h
   exact⟨_,_,_,_,_,hp,Or.inr ⟨_,_,_,_,_,hw,hr,
    hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _),slopeMeterTest.sound hm,
    slopeInterpolation (slopeEnd.sound h₁) (slopeEnd.sound h₂) ⟨by decide,he⟩ hc hi hl⟩⟩
theorem schedule_sound(h:schedule s B U A W i xs=true)(hi:i≤L)(hl:L≤(B+U)*178295):
  Usable s B U A W L:=by
 induction xs generalizing i with
 | nil=>rw[schedule,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)
theorem test_sound(h:test s B U A W xs=true):
  (A+B≤303∧W+U≤132) ∧
  (∀b u n,(b,u,n)∈s→Quote (117879^2) b u 303 132 n) ∧
  (∀L,132145*B≤L→ L≤(B+U)*178295→Usable s B U A W L):=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1.1,fun b u n hn=>of_decide_eq_true (List.all_eq_true.mp h.1.2 _ hn),
  fun _=>schedule_sound h.2⟩
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
structure Residual(ρ₀:K →+* k) (fam₀:Family) (E₀:Type) [Field E₀]
  [Algebra (Polynomial k) E₀](H F:Form k)(A U:ℕ):Prop where
 nonzero:F≠0
 degree:F.totalDegree≤A
 width:Raw.index F≤U
 height:altitude 132145 (H*F)<225*178295
 hits:∀z∈fam₀.labels,eval (fieldJet E₀ ρ₀ fam₀ z)
  (MvPolynomial.map (algebraMap (Polynomial k) E₀) (H*F))=0
theorem Residual.on_complement{A U:ℕ}(s:Residual ρ fam E H F A U)
  {z:K}(hz:z∈fam.labels)(hh:eval (jets z) (toE H)≠0):
  eval (jets z) (toE F)=0:=by
 have ht:=s.hits z hz
 rw[map_mul,map_mul,mul_eq_zero] at ht
 exact ht.resolve_left hh
theorem assemble{A U M r:ℕ}{μ:I→ℕ}(fit:Fits fam 132145)
  (hH₀:H≠0)(hr:0<r)(hM:M*178295≤225*178295+(r-1)*altitude 132145 H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hF:F∈physical k A U U 132145 (M*178295-r*altitude 132145 H))
  (hF₀:F≠0)
  (hcontact:∀i,lineX (grid ρ i)^(M-r*μ i)∣tube (grid ρ i) (word ρ fam i) F):
  Residual ρ fam E H F A U:=by
 obtain⟨x,hx⟩:=support_nonempty.mpr hF₀
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 obtain⟨hb,hu⟩:=full_box.mp hbox
 have hpow (j:ℕ):altitude 132145 (H^j*F)=j*altitude 132145 H+altitude 132145 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,altitude_mul hH₀ (mul_ne_zero (pow_ne_zero _ hH₀) hF₀),
    ih,Nat.succ_mul]
   omega
 have hshift:(r-1)*altitude 132145 H+altitude 132145 H=r*altitude 132145 H:=by
  have he:r-1+1=r:=by omega
  calc
   _=(r-1+1)*altitude 132145 H:=by rw[Nat.add_mul,one_mul]
   _=_:=by rw[he]
 have hf:altitude 132145 (H^r*F)<M*178295:=by
  rw[hpow]
  omega
 have hf':altitude 132145 (H*F)<225*178295:=by
  rw[altitude_mul hH₀ hF₀]
  omega
 have had:accepts (grid ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];omega)).trans ?_
  rw[pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hcontact i)
 refine⟨hF₀,hb,hu,hf',fun z hz=> ?_⟩
 have hv:eval (jets z) (toE (H^r*F))=0:=by
  rw[←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46150) hz (fit z hz) (by decide)
   (by rw[mul_zero,add_zero];exact hf) had
 rw[map_mul,map_pow,eval_mul,eval_pow] at hv
 rw[map_mul,eval_mul]
 rcases mul_eq_zero.mp hv with he|he
 · rw[eq_zero_of_pow_eq_zero he,zero_mul]
 · rw[he,mul_zero]
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Window18
structure Chart where
 b:ℕ
 u:ℕ
 n:ℕ
 pack:ℕ
 a:ℕ
 w:ℕ
 deriving DecidableEq
def unpack:ℕ→ℕ→ Sides
 | 0,_=>[]
 | n+1,p=>
  let b:=p%64
  let u:=(p/64)%32
  (b,u,1000000000000*(3130*u)+1)::unpack n (p/2048)
def Chart.sides(x:Chart):=unpack x.n x.pack
def Chart.testify(x:Chart)(xs:List Step):=test x.sides x.b x.u x.a x.w xs
def Grid(xs:List Chart):Prop:= ∀x∈xs, ∃ys,x.testify ys=true
theorem introGrid{xs:List Chart}(x:Chart)(ys:List Step)
  (hx:x.testify ys=true)(hb:Grid xs):Grid (x::xs):=by
 intro z hz
 rcases List.mem_cons.mp hz with rfl|hz
 · exact⟨ys,hx⟩
 exact hb _ hz
theorem combineGrid{xs ys:List Chart}(hx:Grid xs)(hy:Grid ys):Grid (xs++ys):=by
 intro z hz
 exact(List.mem_append.mp hz).elim (hx z) (hy z)
theorem baseGrid:Grid []:=fun _ h=>False.elim (List.not_mem_nil h)
end Aster71.Contact.Window18
end
