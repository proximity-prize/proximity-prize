import ProximityPrize.SubmissionLower.CoupledSeed
import ProximityPrize.SubmissionLower.EntrySolid
import ProximityPrize.SubmissionLower.EntryOrbit
import ProximityPrize.SubmissionLower.Slateord9_14
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.MidGrid
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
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

theorem Quote.basic{b u a w n:ℕ}(h:Quote (117768^2) b u a w n):mid_slice b u a w<n:=by
 have h':=h.sound
 norm_num[mid_slice] at h' ⊢
 exact h'

def Price(b u n a w m:ℕ):=
 let a':=a+(b-1)
 let w':=w+(u-3)
 Quote (117768^2) b u a' w' n ∨
  (a'≤7652∧(m+(b+u))*178305+(a'+w')*102332<2130706433 ∧
   Quote 7729500000 b u a' w' n)

instance {b u n a w m:ℕ}:Decidable (Price b u n a w m):=by
 unfold Price
 infer_instance

def stepTest(b u n i:ℕ)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178305-132125)+x.high≤x.depth*178305 ∧
  Price b u n x.total x.width x.depth) &&
  Biv.endTest 132125 i b u x.total x.width x.depth x.step x.toll &&
  Biv.endTest 132125 x.high b u x.total x.width x.depth x.step x.toll &&
  Biv.meterTest b u x.total x.width x.depth x.step x.toll

def schedule(b u n:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide ((b+u)*178305< i)
 | i,x::xs=>stepTest b u n i x && schedule b u n (x.high+1) xs

theorem schedule_sound{b u n i L:ℕ}{xs:List Biv.Step}(h:schedule b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178305):
  ∃a w m e δ,Meter b u a w m e δ∧Gain 132125 L b u a w m e δ∧Price b u n a w m:=by
 induction xs generalizing i with
 | nil=>rw[schedule,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · have hs:=h.1
    simp only[stepTest,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain⟨⟨⟨⟨hr,hp⟩,h₁⟩,h₂⟩,hm⟩:=hs
    exact⟨_,_,_,_,_,Biv.meter_sound hm,
     Biv.interpolate (Biv.end_sound h₁) (Biv.end_sound h₂) ⟨by decide,hr⟩ hi hx,hp⟩
  exact ih h.2 (by omega)

structure Certificate(b u n:ℕ):Prop where
 tall:Quote (117768^2) b u 292 128 n
 supply:∀L,132125*b≤L→ L≤(b+u)*178305 →
  ∃a w m e δ,Meter b u a w m e δ∧Gain 132125 L b u a w m e δ∧Price b u n a w m

def check(b u n:ℕ)(xs:List Biv.Step):Bool:=
 decide (Quote (117768^2) b u 292 128 n) && schedule b u n (132125*b) xs

theorem check_sound{b u n:ℕ}{xs:List Biv.Step}(h:check b u n xs=true):
  Certificate b u n:=by
 rw[check,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1,fun _=>schedule_sound h.2⟩

local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

private theorem mapped_frame{a w:ℕ}(h:F∈box k a w w):toE F∈flat.frame E a w:=by
 rw[flat_mem,base_degree,base_index]
 exact full_box.mp h

private theorem solid_intersection{G P:MvPolynomial Coord E}{b u a w:ℕ}
  (h:Full fam jets P b u T)(g:MidConcrete k fam jets)(hP:PolyBox k 1100000000 P)
  (hG:G∈flat.frame E a w)(hdegree:a≤7652)(hs:ShortEq k G)
  (hn:¬ P∣G)(hv:∀z∈T,eval (jets z) G=0):
  (T.card:ℚ)≤(7729500000/720)*costM b u (originRate b u) a w:=by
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
 have heq:=renormalize hg.speed.pos B b u a w 7729500000
 rw[hg.mixed_eq] at heq
 linarith only[h',heq]

private theorem tall_cost(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (fit:Fits fam 132125)(ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H):
  (T.card:ℚ)≤ mid_slice H.totalDegree (Raw.index H) 292 128:=by
 obtain⟨F,hF,hne⟩:=JointSeed.Ordinary.pick (JointSeed.Ordinary.ranked ρ fam)
 have f:=JointSeed.Ordinary.to_raw hF hne
 obtain⟨G,hG,hn,m,hh,ha⟩:=remove_tall hA ht f.ne f.height f.local_contact
  (full_box.mpr ⟨f.degree,f.order⟩)
 refine h.mid_intersection g.toMidSetup (mapped_frame hG)
  (fun he=>hn ((local_dvd hA.prime hA.degree_pos).mp he)) ?_
 intro z hz
 have hz':=h.inside hz
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46180) hz' (fit z hz') (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha

private theorem quote_meter{a w m e δ n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132125)
  (ht:altitude 132125 H≤(H.totalDegree+Raw.index H)*178305)
  (hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain 132125 (altitude 132125 H) H.totalDegree (Raw.index H) a w m e δ)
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
 have hFlt:altitude 132080 F≤ m*178305:=
  (altitude_mono (by decide:132080≤132125) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178305:=
  (altitude_mono (by decide:132080≤132125) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(m+(H.totalDegree+Raw.index H))*178305:=by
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

theorem reject{n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132125)
  (hn:n≤T.card)(cert:Certificate H.totalDegree (Raw.index H) n):False:=by
 apply(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H
 · exact(tall_cost hA h g fit ht).trans_lt cert.tall.basic
 have hl:=altitude_degree 132125 hA.prime.ne_zero
 obtain⟨a,w,m,e,δ,hm,hg,hp⟩:=cert.supply _ hl (le_of_lt (lt_of_not_ge ht))
 exact quote_meter hA h g hH fit (le_of_lt (lt_of_not_ge ht)) hm hg hp

end Aster71.Contact.MidGrid
end
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000

namespace Aster71.Contact.MidSeed
open Biv MidGrid
def Usable(height b u n A U:ℕ):Prop:=
 ∃a w m e M r p q δ y,
  0<r∧M*178305≤217*178305+(r-1)*height ∧
  SlopeMeter b u a w m e A U y M r p q δ ∧
  SlopeGain 132125 height b u a w m e A U y M r p q δ∧Price b u n a w m

structure Plan(b u n A U:ℕ):Prop where
 reduced:A+b≤292∧U+u≤128
 tall:Quote (117768^2) b u 292 128 n
 care:∀L,132125*b≤L→ L≤(b+u)*178305→Usable L b u n A U

def stepTest(b u n A U lo:ℕ)(x:SlopeStep):Bool:=
 let a:=x.degree
 let w:=x.width
 let m:=x.depth
 let e:=x.charge
 let hi:=x.high
 let y:=x.trim
 let M:=x.cover
 let r:=x.copies
 let p:=x.first
 let q:=x.second
 let δ:=x.bill
 decide (e*(hi+178305-132125)+hi≤ m*178305 ∧
  0<r∧r*hi≤M*178305∧M*178305≤217*178305+(r-1)*lo∧Price b u n a w m) &&
  slopeEnd 132125 lo b u a w m e A U y M r p q δ &&
  slopeEnd 132125 hi b u a w m e A U y M r p q δ &&
  slopeMeterTest b u a w m e A U y M r p q δ

theorem step_sound{b u n A U lo L:ℕ}{x:SlopeStep}
  (h:stepTest b u n A U lo x=true)(hl:lo≤L)(hh:L≤x.high):
  Usable L b u n A U:=by
 simp only[stepTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨he,hr,hf,hm,hp⟩,h₁⟩,h₂⟩,hs⟩:=h
 have hM:=hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (x.copies-1) hl) _)
 exact⟨_,_,_,_,_,_,_,_,_,_,hr,hM,slopeMeterTest.sound hs,
  slopeInterpolation (slopeEnd.sound h₁) (slopeEnd.sound h₂) ⟨by decide,he⟩ hf hl hh,hp⟩

def schedule(b u n A U:ℕ):ℕ→ List SlopeStep→Bool
 | lo,[]=>decide ((b+u)*178305<lo)
 | lo,x::xs=>stepTest b u n A U lo x && schedule b u n A U (x.high+1) xs

theorem schedule_sound{b u n A U lo L:ℕ}{xs:List SlopeStep}
  (h:schedule b u n A U lo xs=true)(hl:lo≤L)(hh:L≤(b+u)*178305):
  Usable L b u n A U:=by
 induction xs generalizing lo with
 | nil=>rw[schedule,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact step_sound h.1 hl hx
  exact ih h.2 (by omega)

def check(b u n A U:ℕ)(xs:List SlopeStep):Bool:=
 decide (A+b≤292∧U+u≤128∧Quote (117768^2) b u 292 128 n) &&
  schedule b u n A U (132125*b) xs

theorem check_sound{b u n A U:ℕ}{xs:List SlopeStep}
  (h:check b u n A U xs=true):Plan b u n A U:=by
 rw[check,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2,fun _=>schedule_sound h.2⟩

end Aster71.Contact.MidSeed
