import ProximityPrize.SubmissionLower.EntrySeedGrid
import ProximityPrize.SubmissionLower.BevelTangent
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 22000
namespace Aster71.Contact.MidPair
open MidGrid
set_option maxHeartbeats 3500000
def Side(clear:Bool)(b u n c v a w m:ℕ):Prop:=
 if clear then Price b u n a w m else Price b u n (a+c) (w+v) (m+(c+v))

instance {clear:Bool} {b u n c v a w m:ℕ}:Decidable (Side clear b u n c v a w m):=by
 unfold Side
 cases clear<;>infer_instance

structure Window(b u n c v p lo hi:ℕ) (clearH clearG:Bool):Prop where
 supply:∀L,lo≤L→ L≤hi →
  ∃a w m e δ,Meter (b+c) (u+v) a w m e δ∧Gain 132125 L (b+c) (u+v) a w m e δ ∧
   Side clearH b u n c v a w m∧Side clearG c v p b u a w m

structure Certificate(b u n c v p:ℕ) (clearH clearG:Bool):Prop where
 tallH:Quote (117768^2) b u 292 128 n
 tallG:Quote (117768^2) c v 292 128 p
 window:Window b u n c v p (132125*(b+c)) ((b+c+(u+v))*178305) clearH clearG

def stepTest(b u n c v p i:ℕ)(clearH clearG:Bool)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178305-132125)+x.high≤x.depth*178305 ∧
  Side clearH b u n c v x.total x.width x.depth ∧
  Side clearG c v p b u x.total x.width x.depth) &&
 Biv.endTest 132125 i (b+c) (u+v) x.total x.width x.depth x.step x.toll &&
 Biv.endTest 132125 x.high (b+c) (u+v) x.total x.width x.depth x.step x.toll &&
 Biv.meterTest (b+c) (u+v) x.total x.width x.depth x.step x.toll

def schedule(b u n c v p hi:ℕ)(clearH clearG:Bool):ℕ→ List Biv.Step→Bool
 | i,[]=>decide (hi< i)
 | i,x::xs=>stepTest b u n c v p i clearH clearG x &&
   schedule b u n c v p hi clearH clearG (x.high+1) xs

theorem schedule_sound{b u n c v p lo hi:ℕ}{clearH clearG:Bool}{xs:List Biv.Step}
  (h:schedule b u n c v p hi clearH clearG lo xs=true):
  Window b u n c v p lo hi clearH clearG:=by
 induction xs generalizing lo with
 | nil=>
  rw[schedule,decide_eq_true_eq] at h
  exact⟨fun L hl hh=>by omega⟩
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  refine⟨fun L hl hh=> ?_⟩
  by_cases hx:L≤x.high
  · have hs:=h.1
    simp only[stepTest,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain⟨⟨⟨⟨hr,hp,hq⟩,h₁⟩,h₂⟩,hm⟩:=hs
    exact⟨_,_,_,_,_,Biv.meter_sound hm,
     Biv.interpolate (Biv.end_sound h₁) (Biv.end_sound h₂) ⟨by decide,hr⟩ hl hx,hp,hq⟩
  exact(ih h.2).supply L (by omega) hh

def check(b u n c v p:ℕ)(clearH clearG:Bool)(xs:List Biv.Step):Bool:=
 decide (Quote (117768^2) b u 292 128 n∧Quote (117768^2) c v 292 128 p) &&
  schedule b u n c v p ((b+c+(u+v))*178305) clearH clearG (132125*(b+c)) xs

theorem check_sound{b u n c v p:ℕ}{clearH clearG:Bool}{xs:List Biv.Step}
  (h:check b u n c v p clearH clearG xs=true):
  Certificate b u n c v p clearH clearG:=by
 rw[check,Bool.and_eq_true,decide_eq_true_eq] at h
 exact⟨h.1.1,h.1.2,schedule_sound h.2⟩

end Aster71.Contact.MidPair
set_option maxHeartbeats 3000000

noncomputable section
namespace Aster71.Contact.MidPair
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census MidGrid ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T S:Finset K}{R H G F P:Form k}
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

theorem tall_cost(hA:Atom R H)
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

theorem force_with_mask{a w m c v q n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (g:MidConcrete k fam jets)(hH:PolyBox k 1100000000 (toE H))
  (hn:n≤T.card)(hF:F≠0)(hfb:F∈box k a w w)
  (hfl:altitude 132125 F≤ m*178305)
  (hP:P≠0)(hpb:P∈box k c v v)(hpl:altitude 132125 P≤q*178305)
  (hpn:¬ toE H∣toE P)
  (ht:altitude 132125 H≤(H.totalDegree+Raw.index H)*178305)
  (hp:Price H.totalDegree (Raw.index H) n (a+c) (w+v) (m+q))
  (hz:∀z∈T,eval (jets z) (toE P)≠0→eval (jets z) (pderiv 3 (toE H))≠0 →
   eval (jets z) (toE F)=0):H∣F:=by
 by_contra hh
 let Q:=F*pderiv 3 H*P
 have hmap:toE Q=toE F*pderiv 3 (toE H)*toE P:=by
  simp only[Q,map_mul,pderiv_map]
 have hframe:=mapped_frame (E:=E) (F:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩:
  H∈box k H.totalDegree (Raw.index H) (Raw.index H))
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.mem_frame.mpr ⟨(flat.mem_frame.mp hframe).1.pd 3,(flat.mem_frame.mp hframe).2.pd 3⟩
 have hQ:toE Q∈flat.frame E (a+c+(H.totalDegree-1)) (w+v+(Raw.index H-3)):=by
  rw[hmap]
  simpa only[add_assoc,add_left_comm,add_comm] using
   flat.frame_mul (flat.frame_mul (mapped_frame (E:=E) hfb) hder) (mapped_frame (E:=E) hpb)
 have hQn:¬ toE H∣toE Q:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₁
  · rcases h.prime.dvd_or_dvd h₁ with h₂|h₂
    · exact hh ((local_dvd hA.prime hA.degree_pos).mp h₂)
    · exact partial_out h.derivative (Ideal.mem_span_singleton.mpr h₂)
  · exact hpn h₁
 have hQz:∀z∈T,eval (jets z) (toE Q)=0:=by
  intro z hz'
  simp only[hmap,map_mul,mul_eq_zero]
  by_cases ha:eval (jets z) (toE P)=0
  · exact Or.inr ha
  by_cases hb:eval (jets z) (pderiv 3 (toE H))=0
  · exact Or.inl (Or.inr hb)
  exact Or.inl (Or.inl (hz z hz' ha hb))
 apply(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.mid_intersection g.toMidSetup hQ hQn hQz).trans_lt hp.basic
 have hpd:pderiv 3 H≠0:=by
  intro he
  apply h.derivative
  rw[pderiv_map,he,map_zero]
 have hFlt:=(altitude_mono (by decide:132080≤132125) F).trans hfl
 have hPlt:=(altitude_mono (by decide:132080≤132125) P).trans hpl
 have hHlt:=(altitude_mono (by decide:132080≤132125) H).trans ht
 have hDlt:altitude 132080 (pderiv 3 H)≤(H.totalDegree+Raw.index H)*178305:=
  (Nat.le_add_right ..).trans ((partial_height 3 hpd 132080).trans hHlt)
 have hQlt:altitude 132080 Q≤(m+q+(H.totalDegree+Raw.index H))*178305:=by
  change altitude 132080 (F*pderiv 3 H*P)≤_
  rw[altitude_mul (mul_ne_zero hF hpd) hP,altitude_mul hF hpd]
  omega
 have hs:ShortEq k (toE Q):=by
  refine⟨Q,_,_,⟨altitude_iff.mp hQlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=flat_mem.mp hQ
  rw[base_degree,base_index] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(solid_intersection h g hH hQ hdegree hs hQn hQz).trans_lt hp.sound

private theorem force_side{a w m n:ℕ}{clear:Bool}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (g:MidConcrete k fam jets)(hH:PolyBox k 1100000000 (toE H))(hn:n≤T.card)
  (hF:F≠0)(hfb:F∈box k a w w)(hfl:altitude 132125 F≤ m*178305)
  (hG:G≠0)(hgn:¬ toE H∣toE G)
  (ht:altitude 132125 H≤(H.totalDegree+Raw.index H)*178305)
  (htG:altitude 132125 G≤(G.totalDegree+Raw.index G)*178305)
  (hp:Side clear H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) a w m)
  (hc:clear=true→ ∀z∈T,eval (jets z) (toE G)≠0)
  (hz:∀z∈T,eval (jets z) (toE G)≠0→eval (jets z) (pderiv 3 (toE H))≠0 →
   eval (jets z) (toE F)=0):H∣F:=by
 cases clear with
 | false=>
  exact force_with_mask hA h g hH hn hF hfb hfl hG (full_box.mpr ⟨le_rfl,le_rfl⟩)
   htG hgn ht hp hz
 | true=>
  have hb:(1:Form k)∈box k 0 0 0:=
   full_box.mpr ⟨by simp,by simp[Raw.index,weightedTotalDegree,support_one,Finsupp.weight_apply]⟩
  have hl:altitude 132125 (1:Form k)≤0*178305:=by
   simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
  have hnt:¬ toE H∣toE (1:Form k):=by simpa using h.prime.not_dvd_one
  exact force_with_mask hA h g hH hn hF hfb hfl one_ne_zero hb hl hnt ht
   (by simpa[Side] using hp) (fun z hz' _ hd=>hz z hz' (hc rfl z hz') hd)

private theorem factor_regular{J:Form k}
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (hvan:∀z∈fam.labels,eval (jets z) (toE (H*J))=0 →
   eval (jets z) (pderiv 3 (toE (H*J)))≠0→eval (jets z) (toE F)=0):
  ∀z∈T,eval (jets z) (toE J)≠0→eval (jets z) (pderiv 3 (toE H))≠0 →
   eval (jets z) (toE F)=0:=by
 intro z hz hj hd
 have hh:=h.vanishes z hz
 apply hvan z (h.inside hz)
 · simp[map_mul,hh]
 · simpa only[map_mul,pderiv_mul,map_add,hh,zero_mul,add_zero] using mul_ne_zero hd hj

theorem reject_window{lo hi n p:ℕ}{clearH clearG:Bool}
  (hA:Atom R H)(gA:Atom R G)(g:MidConcrete k fam jets)(fit:Fits fam 132125)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (j:Full fam jets (toE G) G.totalDegree (Raw.index G) S)
  (hH:PolyBox k 1100000000 (toE H))(hG:PolyBox k 1100000000 (toE G))
  (hn:n≤T.card)(hp:p≤S.card)(hc:IsRelPrime (toE H) (toE G))
  (ht:altitude 132125 H≤(H.totalDegree+Raw.index H)*178305)
  (htG:altitude 132125 G≤(G.totalDegree+Raw.index G)*178305)
  (hl:lo≤altitude 132125 (H*G))(hh:altitude 132125 (H*G)≤hi)
  (ch:clearH=true→ ∀z∈T,eval (jets z) (toE G)≠0)
  (cg:clearG=true→ ∀z∈S,eval (jets z) (toE H)≠0)
  (cert:Window H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p lo hi clearH clearG):
  False:=by
 have h0:=hA.prime.ne_zero
 have g0:=gA.prime.ne_zero
 have hdg:=totalDegree_mul_of_isDomain h0 g0
 have hix:=index_mul h0 g0
 obtain⟨a,w,m,e,δ,hm,hg,hs₁,hs₂⟩:=cert.supply _ hl hh
 rw[←hdg,←hix] at hm hg
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 choose ν₀ hν using fun i=>precision_exists gA (grid ρ i) (word ρ fam i)
 have hu (i:I):μ i+ν₀ i≤(H*G).totalDegree+Raw.index (H*G):=by
  have:=contact_bound hA (hμ i).divides
  have:=contact_bound gA (hν i).divides
  omega
 obtain⟨F,hF,hnd,hr⟩:=hm.pick_exact (μ:=fun i=>μ i+ν₀ i)
  (fun i=>(hμ i).times (hν i)) hu hg
 have hF₀:F≠0:=fun he=>hnd (he ▸ dvd_zero (H*G))
 obtain⟨x,hx⟩:=support_nonempty.mpr hF₀
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 have hf:altitude 132125 F≤ m*178305:=halt.le.trans (Nat.sub_le ..)
 have hvan:∀z∈fam.labels,eval (jets z) (toE (H*G))=0 →
   eval (jets z) (pderiv 3 (toE (H*G)))≠0→eval (jets z) (toE F)=0:=by
  intro z hz hz₁ hz₂
  obtain⟨s,hs,ht'⟩:=chosen ρ fam hz
  rw[pderiv_map] at hz₂
  apply read_zero.mpr
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
   ht' hs (fun i=>(hμ i).times (hν i)) hr (read_zero.mp hz₁) (mt read_zero.mpr hz₂) halt
 have hcopr:=h.prime.irreducible.isRelPrime_iff_not_dvd.mp hc
 have hcopr':=j.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm
 have hraw:IsRelPrime H G:=hA.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  (fun hdiv=>hcopr (map_dvd _ hdiv))
 have hd₁:=force_side hA h g hH hn hF₀ hbox hf g0 hcopr ht htG hs₁ ch (factor_regular h hvan)
 have hvan':∀z∈fam.labels,eval (jets z) (toE (G*H))=0 →
   eval (jets z) (pderiv 3 (toE (G*H)))≠0→eval (jets z) (toE F)=0:=by
  rw[mul_comm G H]
  exact hvan
 have hd₂:=force_side gA j g hG hp hF₀ hbox hf h0 hcopr' htG ht hs₂ cg (factor_regular j hvan')
 exact hnd (hraw.mul_dvd hd₁ hd₂)

theorem reject{n p:ℕ}{clearH clearG:Bool}
  (hA:Atom R H)(gA:Atom R G)(g:MidConcrete k fam jets)(fit:Fits fam 132125)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (j:Full fam jets (toE G) G.totalDegree (Raw.index G) S)
  (hH:PolyBox k 1100000000 (toE H))(hG:PolyBox k 1100000000 (toE G))
  (hn:n≤T.card)(hp:p≤S.card)(hc:IsRelPrime (toE H) (toE G))
  (ch:clearH=true→ ∀z∈T,eval (jets z) (toE G)≠0)
  (cg:clearG=true→ ∀z∈S,eval (jets z) (toE H)≠0)
  (cert:Certificate H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p clearH clearG):
  False:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H
 · exact(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
    ((tall_cost hA h g fit ht).trans_lt cert.tallH.basic)
 by_cases htG:(G.totalDegree+Raw.index G)*178305≤altitude 132125 G
 · exact(not_lt_of_ge (Nat.cast_le.mpr hp:(p:ℚ)≤S.card))
    ((tall_cost gA j g fit htG).trans_lt cert.tallG.basic)
 have hl:=altitude_degree 132125 (mul_ne_zero hA.prime.ne_zero gA.prime.ne_zero)
 rw[totalDegree_mul_of_isDomain hA.prime.ne_zero gA.prime.ne_zero] at hl
 have hh:altitude 132125 (H*G) ≤
  (H.totalDegree+G.totalDegree+(Raw.index H+Raw.index G))*178305:=by
  rw[altitude_mul hA.prime.ne_zero gA.prime.ne_zero]
  omega
 exact reject_window hA gA g fit h j hH hG hn hp hc (le_of_lt (lt_of_not_ge ht))
  (le_of_lt (lt_of_not_ge htG)) hl hh ch cg cert.window

end Aster71.Contact.MidPair
end
