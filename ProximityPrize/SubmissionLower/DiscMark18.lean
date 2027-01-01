import ProximityPrize.SubmissionLower.DiscCenter18
import ProximityPrize.SubmissionLower.Sides18
import ProximityPrize.SubmissionLower.LineResult18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:Form k}{b j q:ℕ}
theorem fits_data(ρ:K →+* k)(h:Fits fam 132145):
  AffineData (grid ρ) (word ρ fam) 132145 178295:=by
 have occ (z:K) (hz:z∈fam.labels):
   178295≤(∑i,if ((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i then 1 else 0:ℕ):=by
  obtain⟨s,hs,hh⟩:=chosen ρ fam hz
  rw[←hs]
  calc
   _= ∑i∈s,(1:ℕ):=by simp
   _≤ ∑i∈s,if ((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i then 1 else 0:=by
    exact sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
   _≤_:=sum_le_sum_of_subset (subset_univ _)
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
 exact AffineData.of_two (fun he=>hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective he)))
  ((Polynomial.natDegree_map_le ..).trans (h x hx)) ((Polynomial.natDegree_map_le ..).trans (h y hy))
  (occ x hx) (occ y hy)
theorem profile6:Profile 132145 6 16 14 44 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨44,92,3,by decide+kernel⟩
 · exact⟨16,174,3,by decide+kernel⟩
 · exact⟨44,420,7,by decide+kernel⟩
 · exact⟨44,634,9,by decide+kernel⟩
 · exact⟨44,924,11,by decide+kernel⟩
def affine6(b:ℕ):AffineBar:=
 ⟨30,14*2*262144+44*(132145*b),44,30*2*262144+6479820*(b-2)⟩
open Koala73.Pivot7101
variable{ν:Shape}{μ:I→ℕ}
include E in
theorem punch{u:ℕ}(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤8)
  (hp:ν.degree=2∧u=6∨3≤ν.degree∧ν.degree≤4∧u=7)
  (hv:LocalLaw (grid ρ) (word ρ fam) μ H ν u):
  (affine6 H.totalDegree).Pays (altitude 132145 H) (∑i,μ i):=by
 have h₁:=total_rate E (grid_inj ρ) IRSProfile.card_index profile6 hf (by omega)
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index (by decide) (by decide) _) (by decide) hv
 change (16+14)*(∑i,μ i)+14*((u+2)/3)*262144+44*(132145*H.totalDegree)
  ≤ 44*altitude 132145 H+(16+14)*ν.degree*262144+6479820*(H.totalDegree-ν.degree) at h₁
 have h₂:=fiber_degree hf
 simp only[affine6,AffineBar.Pays]
 omega
theorem punch5{L t S:ℕ}(hd:b≤8)(ht:t≤b)(hl:L≤(b+6)*178295)
  (hs:2*S+262144*5+3*132145*t≤3*L+2*262144*t):
  (affine6 b).Pays L S:=by
 simp only[affine6,AffineBar.Pays]
 omega
def LocalBundle(ρ:K →+* k)(fam:Family)(μ:I→ℕ)(H:Form k):=
 (∃ν:Shape,fiber H ν≠0∧3≤ν.degree∧ν.degree≤4 ∧
  LocalLaw (grid ρ) (word ρ fam) μ H ν 7) ∨
 (∃t:ℕ,t≤H.totalDegree ∧
  2*(∑i,μ i)+262144*5+3*132145*t≤3*altitude 132145 H+2*262144*t)
def AboveTwo:Prop:=
 ∀{k:Type} [Field k] [CharP k 2130706433] {ρ:K →+* k} {fam:Family}
  {μ:I→ℕ}{H:Form k},H≠0→Raw.index H=6 →
  (∀x∈H.support,ord x=6→3≤Harvest.size (Harvest.pos x)) →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  LocalBundle ρ fam μ H
include E in
theorem payment(ha:AboveTwo)(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hH:H≠0)(hu:Raw.index H=6)(hd:H.totalDegree≤8)
  (hl:altitude 132145 H≤(H.totalDegree+6)*178295)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132145 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=6→3≤Harvest.size (Harvest.pos x)
 · rcases ha hH hu hmin hm with ⟨ν,hf,h₁,h₂,hv⟩ | ⟨t,ht,hs⟩
   · exact punch (E:=E) hdata hf hd (Or.inr ⟨h₁,h₂,rfl⟩) hv
   · exact punch5 hd ht hl hs
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ord_eq] at hw
 simp only[Harvest.size,Harvest.pos] at hz
 have hν:ν.degree=2:=by simp[ν,deg_eq];omega
 have hw':ord ν=6:=by simpa[ν,ord_eq] using hw
 exact punch (E:=E) hdata hf hd (Or.inl ⟨hν,rfl⟩)
  (localLaw_of_precision (Or.inl rfl) (Finsupp.erase_same ..) hw' hu hf hm)
theorem certify6(ha:AboveTwo)(hd:b≤8)
  (hl:Reach18.High b 6 (unit18*q) j)(hj:j≤(b+6)*178295)
  (x:MeanRow)(hx:x.check b 6 (unit18*q+1) (132145*b) j (affine6 b)=true):
  Bound18 b 6 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 subst b
 obtain⟨s,hs⟩:=hl.high
 have hq:=hl.tall
 rw[←hu] at hs hq
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
 have he:=ht.trans hj
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 have hz:=payment (E:=E) ha (fits_data ρ pkt.fits) r.prime.ne_zero hu hd he hm
 rw[←hu] at hx he
 have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
  (altitude_degree _ r.prime.ne_zero) ht hz
 exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
end Aster71.Contact.DiscDone18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscMark18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Aster71.Biv High18 Disc18
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T T':Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ χ:ι→ℕ}
/-- Costs for a variable local order m−τχ. -/
structure Row where
 a:ℕ
 w:ℕ
 m:ℕ
 tau:ℕ
 base:ℕ
 slope:ℕ
 gain:ℕ
def Row.budget(x:Row)(h:ℕ):=x.m*178295-x.tau*h
def Row.test(b u n r:ℕ)(x:Row):Bool:=
 decide (b≤x.a∧u≤x.w∧x.w≤x.a∧x.w-u≤x.a-b ∧
  Quote (117879^2) b u x.a x.w n) &&
 Biv.hot (x.a-b) (x.w-u) x.m &&
 Tests.check (fun j=>Tests.check (fun v=>decide
  (costFast x.a x.w (x.m-x.tau*j)+x.gain*j ≤
   x.base+x.slope*v+costFast (x.a-b) (x.w-u) (x.m-x.tau*j-v)))
  (b+u+1)) (r+1)
def Row.financed(x:Row)(b u h L S U:ℕ):Prop:=
 262144*x.base+x.slope*S +
  columns (x.a-b) (x.w-u) (x.w-u) 132145 (x.budget h-L) <
  columns x.a x.w x.w 132145 (x.budget h)+x.gain*U
variable{x:Row}
theorem Row.pick(ht:x.test H.totalDegree (Raw.index H) n r=true)
  (hc:Fintype.card ι=262144)(hm:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H)(hχ:∀i,χ i≤r)
  (hz:x.financed H.totalDegree (Raw.index H) h (altitude 132145 H)
   (∑i,μ i) (∑i,χ i)):
  ∃F∈physical k x.a x.w x.w 132145 (x.budget h), ¬ H∣F ∧
   congruent pin msg (fun i=>x.m-x.tau*χ i) H F:=by
 let δ (i:ι):=finrank k ((physical k x.a x.w x.w 132145 (x.budget h)).map
  (modTest H (pin i) (msg i) (x.a-H.totalDegree) (x.w-Raw.index H) (x.m-x.tau*χ i)))
 have bill (i:ι):δ i+x.gain*χ i≤x.base+x.slope*μ i:=by
  simp only[test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨⟨hb,hu',hw,hw',_⟩,hhot⟩,hfee⟩:=ht
  obtain⟨t,hmt,hth⟩:=Biv.hot_sound hw' hhot
  have hfee':=Tests.checked hfee (Nat.lt_succ_of_le (hχ i))
  have hf:=of_decide_eq_true (Tests.checked hfee' (Nat.lt_succ_of_le (hu i)))
  have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
   hb hu' (hm i) hth (show x.m-x.tau*χ i-μ i≤t by omega)
   (physical k x.a x.w x.w 132145 (x.budget h)) phys_le
  rw[cost_fast hw,cost_fast hw'] at hh
  unfold δ
  omega
 apply quotient_sum (δ:=δ) (r₀:=fun i=>x.m-x.tau*χ i) (fun _=>le_rfl)
 have hs:=sum_le_sum (s:=univ) fun i _=>bill i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←mul_sum,←mul_sum] at hs
 unfold financed at hz
 omega
def IsMark(ρ:K →+* k)(fam:Family)(T:Finset K)(χ:I→ℕ)(h:ℕ):Prop:=
 ∀z∈T, ∃J:Finset I,J.card=178295 ∧
  (∀i∈J,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i)∧(∑i∈J,χ i)≤h
theorem Row.quote{μ χ:I→ℕ}
  (hA:Atom R H)
  (hT:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (g:MidConcrete k fam jets)(fit:Fits fam 132145)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r)
  (hmark:IsMark ρ fam T χ h)
  (ht:x.test H.totalDegree (Raw.index H) n r=true)
  (hz:x.financed H.totalDegree (Raw.index H) h (altitude 132145 H)
   (∑i,μ i) (∑i,χ i)):(T.card:ℚ)<n:=by
 obtain⟨F,hF,hn,he⟩:=x.pick ht IRSProfile.card_index hm
  (fun y=>contact_bound hA (hm y).divides) hχ hz
 have hp:Quote (117879^2) H.totalDegree (Raw.index H) x.a x.w n:=by
  simp only[test,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact ht.1.1.2.2.2.2
 have hf:F≠0:=fun he=>hn (he ▸ dvd_zero H)
 obtain⟨v,hv⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hv).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 refine(hT.mid_intersection g.toMidSetup (mapped_frame hbox)
  (fun ht=>hn ((local_dvd hA.prime hA.degree_pos).mp ht)) ?_).trans_lt hp.basic
 intro z hz
 obtain⟨J,hc,hJ,hx⟩:=hmark z hz
 apply read_zero.mpr
 apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z (hT.inside hz)))
  hJ he (read_zero.mp (hT.vanishes z hz))
 have hs:=sum_shortfall J χ x.tau x.m
 rw[hc] at hs
 have hh:=Nat.mul_le_mul_left x.tau hx
 change altitude 132145 F < ∑i∈J,(x.m-x.tau*χ i)
 unfold budget at halt
 omega
open Scalar7109.Discs
variable{P:Scalar7109.Discs.Biv k}{f₀:Polynomial k}
theorem trace_height(hp:Irreducible P)(hd:P.natDegree=1)(hf:f₀.natDegree≤d):
  (tr P f₀).natDegree≤height d P:=by
 have hh:=height_le.mp (show height d P≤height d P from le_rfl)
 have hl:=hh P.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)
 rw[Polynomial.coeff_natDegree,hd,mul_one] at hl
 have hz:(P.coeff 0).natDegree≤height d P:=by
  by_cases h₀:P.coeff 0=0
  · simp[h₀]
  simpa only[mul_zero,add_zero] using hh 0 h₀
 unfold tr
 rw[hd,Nat.cast_one,one_mul,Nat.sub_self]
 exact(Polynomial.natDegree_add_le ..).trans (max_le hz
  ((Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add_left hf _).trans hl)))
def agree(pin msg:ι→k)(P:Scalar7109.Discs.Biv k)(i:ι):ℕ:=
 level (pin i) (msg i) 2 P
theorem agree_le(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k)(i:ι):agree pin msg P i≤1:=
 (level_cap hp (by omega) _ _).trans_eq hd
theorem subtotal(hp:Irreducible P)(hd:P.natDegree=1)
  (hi:Function.Injective pin)(hf:f₀.natDegree≤d)(hn:tr P f₀≠0)
  (J:Finset ι)(hh:∀i∈J,f₀.eval (pin i)=msg i):
  (∑i∈J,agree pin msg P i)≤height d P:=by
 have cell (i:ι) (h:i∈J):
   agree pin msg P i≤Polynomial.rootMultiplicity (pin i) (tr P f₀):=by
  have hz:=agree_le hp hd pin msg i
  by_cases h0:agree pin msg P i=0
  · omega
  have he:=max_toll (α:=pin i) (β:=msg i) (by omega:0<P.natDegree)
   hn (by change _≤agree pin msg P i;omega)
  rw[toll,if_pos (hh i h)] at he
  omega
 exact(sum_le_sum cell).trans (roots_bound hi hn
  (fun i _=>Polynomial.pow_rootMultiplicity_dvd ..) |>.trans (trace_height hp hd hf))
theorem mark_tail(hp:Irreducible P)(hd:P.natDegree=1)(fit:Fits fam 132145)
  (ρ:K →+* k)(hT:T⊆fam.labels)(hm:n<T.card):
  ∃T'⊆T,n≤T'.card∧IsMark ρ fam T' (agree (grid ρ) (word ρ fam) P) (height 132145 P):=by
 have choose_mark (U:Finset K) (hu:U⊆T)
   (he:∀z∈U,tr P ((fam.g z).map ρ)≠0):
   IsMark ρ fam U (agree (grid ρ) (word ρ fam) P) (height 132145 P):=by
  intro z hz
  have hi:=hT (hu hz)
  obtain⟨J,hJ,hc⟩:=chosen ρ fam hi
  exact⟨J,hJ,hc,subtotal hp hd (grid_inj ρ)
   ((Polynomial.natDegree_map_le ..).trans (fit z hi)) (he z hz) J hc⟩
 by_cases hn:∀z∈T,tr P ((fam.g z).map ρ)≠0
 · exact⟨T,Subset.rfl,hm.le,choose_mark T Subset.rfl hn⟩
 push Not at hn
 obtain⟨z,hz,he⟩:=hn
 refine⟨T.erase z,erase_subset ..,?_,choose_mark _ (erase_subset ..) ?_⟩
 · rw[card_erase_of_mem hz];omega
 intro y hy hy'
 have ht:=hy'.trans he.symm
 rw[tr,tr,hd,Nat.cast_one,one_mul] at ht
 exact(mem_erase.mp hy).1 (fam.inj (hT (mem_erase.mp hy).2) (hT hz)
  (Polynomial.map_injective _ ρ.injective
   (mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero) (add_left_cancel ht))))
theorem Row.linear{μ:I→ℕ}
  (hA:Atom R H)
  (hT:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (g:MidConcrete k fam jets)(fit:Fits fam 132145)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hp:Irreducible P)(hd:P.natDegree=1)
  (hn:0<n)(ht:x.test H.totalDegree (Raw.index H) n 1=true)
  (hz:x.financed H.totalDegree (Raw.index H) (height 132145 P)
   (altitude 132145 H) (∑i,μ i) (∑i,agree (grid ρ) (word ρ fam) P i)):
  T.card≤n:=by
 by_contra! he
 obtain⟨U,hU,hc,hmk⟩:=mark_tail hp hd fit ρ hT.inside he
 have hl:=hT.restrict hU (card_pos.mp (hn.trans_le hc))
 have hh:=x.quote hA hl g fit hm (agree_le hp hd _ _) hmk ht hz
 exact hh.not_ge (Nat.cast_le.mpr hc)
end Aster71.Contact.DiscMark18
end
end
