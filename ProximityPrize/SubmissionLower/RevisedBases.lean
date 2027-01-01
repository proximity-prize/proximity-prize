import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.Sky105
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.RevisedMoves
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable{N:Net Ω (Fin 5)}{J P:Ideal R}{G C:ℕ}{z:ℚ}
variable{g:Decoders}{w:K}{Γ:Finset K}{cut:K→Ideal R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
def atDim(z:ℚ):ℕ→ℚ
 | 1=>value 45000
 | 2=>value 215000
 | 3=>value 900000
 | 4=>z
 | _=>0
structure Pick(N:Net Ω (Fin 5)) (C:ℕ) (z:ℚ) (J:Ideal R):Prop where
 prime:J.IsPrime
 proper:dim J<5
 small:age N C J≤atDim z (dim J)
 pure:∀P:Ideal R,P.IsPrime→ P<J→dim P<5→atDim z (dim P)<age N C P
structure Assignment(N:Net Ω (Fin 5)) (C:ℕ) (z:ℚ)
  (g:Decoders)(w:K)(Γ:Finset K)(cut:K→Ideal R):Prop where
 has:∀v∈Γ,Pick N C z (cut v)
 onMark:∀v∈Γ,cut v≤ stamp g w v
theorem chooseCut(C:ℕ)(z:ℚ)(hz:∀v∈Γ,N.top (stamp g w v)=0):
  ∃cut,Assignment N C z g w Γ cut:=by
 have there (v) (h:v∈Γ):∃J,Pick N C z J∧J≤ stamp g w v:=by
  let U:=(Finset.range 5).filter fun d=>
   ∃J:Ideal R,J.IsPrime∧J≤ stamp g w v∧dim J=d∧age N C J≤atDim z d
  have h₀:0∈U:=by
   refine mem_filter.mpr ⟨mem_range.mpr (by decide),_,stamp_prime ..,le_rfl,stamp_dim ..,?_⟩
   simp[age,hz v h,atDim]
  have hh:U.Nonempty:=⟨_,h₀⟩
  obtain⟨hd,J,hj,hle,he,ht⟩:=mem_filter.mp (max'_mem U hh)
  refine⟨J,⟨hj,he.trans_lt (mem_range.mp hd),by rw[he];exact ht,?_⟩,hle⟩
  intro P hp hl hu
  by_contra! hg
  have hm:dim P∈U:=mem_filter.mpr ⟨mem_range.mpr hu,P,hp,hl.le.trans hle,rfl,hg⟩
  have hs:=dim_strict hp hl hj.ne_top
  exact hs.not_ge ((le_max' _ _ hm).trans he.symm.le)
 choose! u hu hv using there
 exact⟨u,hu,hv⟩
theorem Pick.antichain(q:Pick N C z J)(r:Pick N C z P)(h:J≤P):J=P:=by
 by_contra h₀
 exact q.small.not_gt (r.pure J q.prime (lt_of_le_of_ne h h₀) q.proper)
theorem Pick.over(h:Pick N C z J)(d:ℕ)(hd:d<5):Over N C J d (atDim z d):=by
 intro P hp hj he
 exact he ▸ (h.pure P hp hj (he ▸ hd)).le
theorem Pick.divisor{E:ℚ}(p:Pick N C z J)(s:ScaleEq G C E)(hd:dim J=4):
  DivisorBox.Early N (z*Atlas71.Physical.factor C) J:=by
 have h:=p.small
 rw[hd] at h
 exact⟨p.prime,hd,(div_le_iff₀ s.fac).mp h⟩
def divisors(Γ:Finset K)(cut:K→Ideal R):=Γ.filter fun v=>dim (cut v)=4
theorem Assignment.divisors{E:ℚ}(h:Assignment N C z g w Γ cut)
  (s:ScaleEq G C E):
  ∀P∈(Section.divisors Γ cut).image cut,DivisorBox.Early N (z*Atlas71.Physical.factor C) P:=by
 intro P hp
 obtain⟨v,hv,rfl⟩:=mem_image.mp hp
 obtain⟨hs,hd⟩:=mem_filter.mp hv
 exact(h.has v hs).divisor s hd
theorem Assignment.product{A:Finset (Ideal R)}{φ:Ideal R→R}{Δ:Finset K}
  (h:Assignment N C z g w Γ cut)(hs:Δ⊆Γ)(hc:∀v∈Δ,cut v∈A)
  (hr:DivisorBox.Roots A φ):
  ∀v∈Δ,MvPolynomial.aeval (point g w v) (∏P∈A,φ P)=0:=by
 intro v hv
 apply h.onMark v (hs hv)
 rw[hr.span _ (hc v hv)]
 exact Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ (hc v hv))
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{J P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{I₀:Finset (Ideal R)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def closeTime(i:Bin)(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=
 if P= ⊥ then value i.stop else max (value 215000) (age N C P)
def gateTime(j:Bin):=value (j.gap+215100)
theorem Pick.clear(q:Pick N C (gateTime j₁) J):
  Over N C J 4 (value 215000+value j₁.gap):=by
 refine fun M hm hl hd=>le_trans ?_ (q.over 4 (by decide) M hm hl hd)
 norm_num[atDim,gateTime,value,rat]
 linarith
def mine(I:Finset (Ideal R))(owner:Ideal R→Ideal R)(P:Ideal R):=I.filter fun J=>owner J=P
structure Chosen(N:Net Ω (Fin 5)) (C:ℕ) (i₁:Bin) (J P:Ideal R):Prop where
 cover:P≤J
 real:P≠ ⊥ → P.IsPrime∧dim P=3∧age N C P≤(value i₁.stop)
 least:∀M:Ideal R,M.IsPrime→dim M=3→M≤J→(if P= ⊥ then (value i₁.stop) else age N C P)≤age N C M
theorem findOwner(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(J:Ideal R):
  ∃P,Chosen N C i₁ J P:=by
 by_cases h:∃j, ∃P:Ideal R,P.IsPrime∧dim P=3∧P≤J ∧
   age N C P≤(value i₁.stop)∧j=N.top P
 · obtain⟨P,hp,hd,hj,ht,he⟩:=Nat.find_spec h
   refine⟨P,hj,fun _=>⟨hp,hd,ht⟩,?_⟩
   intro M hm hm' hl
   have hn:P≠ ⊥ := by intro hb;rw[hb,dim_zero_ideal,Fintype.card_fin] at hd;omega
   rw[ite_eq_right hn]
   rcases le_total (value i₁.stop) (age N C M) with ha|ha
   · exact ht.trans ha
   have hh:N.top P≤N.top M:=he.symm.trans_le (Nat.find_min' h ⟨M,hm,hm',hl,ha,rfl⟩)
   exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by unfold Atlas71.Physical.factor;positivity)
 refine⟨⊥,bot_le,fun he=>(he rfl).elim,?_⟩
 intro M hm hd hl
 rw[ite_eq_left rfl]
 exact le_of_not_ge fun ht=>h ⟨_,M,hm,hd,hl,ht,rfl⟩
def seating(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(J:Ideal R):=(findOwner N C i₁ J).choose
theorem seated(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(J:Ideal R):
  Chosen N C i₁ J (seating N C i₁ J):=(findOwner N C i₁ J).choose_spec
theorem Chosen.high(hc:value 900000<value i₁.stop)(h:Chosen N C i₁ J P):closeTime i₁ N C P≤(value i₁.stop):=by
 unfold closeTime;split
 · exact le_rfl
 next hn=>exact max_le ((show value 215000<value 900000 by norm_num[value,rat]).trans hc).le (h.real hn).2.2
theorem Chosen.high3(h:Chosen N C i₁ J P)(q:Pick N C (gateTime j₁) J)(hd:dim J=3):
  closeTime i₁ N C P≤(value 900000):=by
 have ht:=q.small
 rw[hd] at ht
 have hm:(if P= ⊥ then (value i₁.stop) else age N C P)≤(value 900000):=
  (h.least J q.prime hd le_rfl).trans ht
 unfold closeTime
 split<;>rename_i he
 · rwa[ite_eq_left he] at hm
 rw[ite_eq_right he] at hm
 exact max_le (show value 215000<value 900000 by norm_num[value,rat]).le hm
theorem Chosen.low(hc:value 900000<value i₁.stop)(h:Chosen N C i₁ J P)(q:Pick N C (gateTime j₁) J)(hd:dim J≤2):
  (value 900000)<closeTime i₁ N C P:=by
 unfold closeTime;split
 · exact hc
 next hn=>
  obtain⟨hp,he,_⟩:=h.real hn
  have hl:P<J:=lt_of_le_of_ne h.cover (by rintro rfl;omega)
  have ht:=q.pure P hp hl (by omega)
  rw[he] at ht
  exact lt_of_lt_of_le ht (le_max_right _ _)
theorem Chosen.early(h:Chosen N C i₁ J P)(q:Pick N C (gateTime j₁) J)(hn:P≠ ⊥):
  Early N C P (value 215000) (value j₁.gap) (closeTime i₁ N C P):=by
 refine⟨by rw[closeTime,ite_eq_right hn];exact le_max_right _ _,?_⟩
 intro M hm hl hd
 exact q.clear M hm (hl.trans_le h.cover) hd
theorem Pick.later{τ:ℚ}(q:Pick N C (gateTime j₁) J)(hd:1≤dim J)(hu:dim J≤2)
  (hs:Over N C J 3 τ):Later N C J (rankKid J) (value 215000) (value j₁.gap) (value 170000) (τ-(value 215000)):=by
 refine⟨?_,q.clear,by rw[add_sub_cancel];exact hs,(q.over 2 (by decide))⟩
 have h:=q.small
 unfold rankKid
 interval_cases he:dim J
 · change age N C J≤value 45000 at h
   have hh:value 45000=baseTime (value 215000) (value 170000) (1-1):=by
    norm_num[baseTime,value,rat]
   rwa[←hh]
 exact h
theorem Chosen.later(h:Chosen N C i₁ J P)(q:Pick N C (gateTime j₁) J)(hd:1≤dim J)(hu:dim J≤2):
  Later N C J (rankKid J) (value 215000) (value j₁.gap) (value 170000) (closeTime i₁ N C P-(value 215000)):=by
 apply q.later hd hu
 intro M hm hl he
 have hh:=h.least M hm he hl.le
 unfold closeTime;split<;>rename_i hn
 · rwa[ite_eq_left hn] at hh
 rw[ite_eq_right hn] at hh
 exact max_le ((show value 215000<value 900000 by norm_num[value,rat]).le.trans (q.over 3 (by decide) M hm hl he)) hh
def fiber(Δ:Finset K)(cut:K→Ideal R)(J:Ideal R):=
 Δ.filter fun z=>cut z=J
theorem fiber_mem{v:K}:v∈fiber Δ cut J↔v∈Δ∧cut v=J:=mem_filter
theorem fiber_sum(Δ:Finset K)(cut:K→Ideal R)(hh:∀v∈Δ,cut v∈I₀):
  (∑J∈I₀,((fiber Δ cut J).card:ℚ))=Δ.card:=by
 have h:=sum_fiberwise_of_maps_to hh (fun _=>(1:ℚ))
 simpa[fiber] using h
theorem fiber_disjoint(Δ:Finset K)(cut:K→Ideal R)(I₀:Finset (Ideal R)):
  Set.PairwiseDisjoint (I₀:Set (Ideal R)) (fiber Δ cut):=by
 intro i _ j _ h
 exact Finset.disjoint_left.mpr fun _ h₁ h₂=>
  h ((fiber_mem.mp h₁).2.symm.trans (fiber_mem.mp h₂).2)
theorem Assignment.fiber_on(q:Assignment N C (gateTime j₁) g w₀ Γ cut)(hs:Δ⊆Γ):
  On g w₀ J (fiber Δ cut J):=by
 intro z hz f hf
 obtain⟨h,he⟩:=fiber_mem.mp hz
 rw[←he] at hf
 exact q.onMark z (hs h) hf
def home(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(cut:K→Ideal R):=seating N C i₁ ∘ cut
def sponsors(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(Δ:Finset K)(cut:K→Ideal R):=
 insert ⊥ (Δ.image (home N C i₁ cut))
def kids(Δ:Finset K)(cut:K→Ideal R):=(Δ.image cut).filter fun J=>dim J≤2
def Usable(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(J:Ideal R):Prop:=
 1≤dim J∧dim J≤3 ∧
 (dim J≤2→ Child J (rankKid J)) ∧
 (seating N C i₁ J≠ ⊥ → Parent (seating N C i₁ J) (isAxis (seating N C i₁ J)))
structure Regular(N:Net Ω (Fin 5)) (C:ℕ) (i₁:Bin) (j₁:Bin)
  (g:Decoders)(w₀:K)(Γ Δ:Finset K)(cut:K→Ideal R):Prop
  extends Assignment N C (gateTime j₁) g w₀ Γ cut where
 time:value 900000<value i₁.stop
 sub:Δ⊆Γ
 ok:∀z∈Δ,Usable N C i₁ (cut z)
namespace Regular
variable(q:Regular N C i₁ j₁ g w₀ Γ Δ cut)
include q
theorem kid(h:J∈kids Δ cut):
  Pick N C (gateTime j₁) J∧1≤dim J∧dim J≤2∧Child J (rankKid J):=by
 obtain⟨hi,hd⟩:=mem_filter.mp h
 obtain⟨v,hv,rfl⟩:=mem_image.mp hi
 exact⟨q.has v (q.sub hv),(q.ok v hv).1,hd,(q.ok v hv).2.2.1 hd⟩
theorem sponsor(hp:P∈sponsors N C i₁ Δ cut)(hn:P≠ ⊥):
  Parent P (isAxis P)∧Early N C P (value 215000) (value j₁.gap) (closeTime i₁ N C P) ∧
   closeTime i₁ N C P≤(value i₁.stop):=by
 obtain⟨v,hv,rfl⟩:=mem_image.mp ((mem_insert.mp hp).resolve_left hn)
 have h:=seated N C i₁ (cut v)
 exact⟨(q.ok v hv).2.2.2 hn,h.early (q.has v (q.sub hv)) hn,h.high q.time⟩
theorem sponsors_on:On g w₀ P (fiber Δ (home N C i₁ cut) P):=by
 intro z hz F hf
 obtain⟨hv,he⟩:=fiber_mem.mp hz
 rw[←he] at hf
 exact q.onMark z (q.sub hv) ((seated N C i₁ (cut z)).cover hf)
theorem cover(ht:(value 900000)<closeTime i₁ N C P):
  ((fiber Δ (home N C i₁ cut) P).card:ℚ) ≤
   ∑i∈mine (kids Δ cut) (seating N C i₁) P,((fiber Δ cut i).card:ℚ):=by
 let I:=mine (kids Δ cut) (seating N C i₁) P
 have hs:fiber Δ (home N C i₁ cut) P⊆I.biUnion (fiber Δ cut):=by
  intro v hv
  obtain⟨h,he⟩:=fiber_mem.mp hv
  have hh:=(q.ok v h).2.1
  have hl:dim (cut v)≤2:=by
   by_contra! hn
   rw[←he] at ht
   exact ht.not_ge ((seated N C i₁ (cut v)).high3 (q.has v (q.sub h)) (by omega))
  exact mem_biUnion.mpr ⟨cut v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem cut h,hl⟩,he⟩,
   fiber_mem.mpr ⟨h,rfl⟩⟩
 have h:=card_le_card hs
 rw[card_biUnion (fiber_disjoint Δ cut I)] at h
 exact_mod_cast h
end Regular
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M:ℕ}{E:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
def children:Auction.Children N C i j where
 nodes:=kids Δ cut
 dim:=rankKid
 hours:=fun a=>closeTime i N C (seating N C i a)-value 215000
 separate:=fun a ha b hb=>(q.kid ha).1.antichain (q.kid hb).1
 valid:=fun _ ha=>(q.kid ha).2.2.2
 later:=by
  intro a ha
  obtain⟨h,h₁,h₂,_⟩:=q.kid ha
  exact(seated N C i a).later h h₁ h₂
 nonneg:=by
  intro a ha
  obtain⟨h,_,h₂,_⟩:=q.kid ha
  have ht:=(seated N C i a).low q.time h h₂
  exact sub_nonneg.mpr ((show value 215000≤value 900000 by norm_num[value,rat]).trans ht.le)
 stop:=by
  intro a _
  have hc:215000≤ i.stop:=by
   have ht:=q.time
   norm_num[value,rat] at ht
   by_contra! hh
   have hm:(i.stop:ℚ)<215000:=by exact_mod_cast hh
   linarith
  refine(sub_le_sub ((seated N C i a).high q.time) le_rfl).trans ?_
  unfold value rat
  rw[Nat.cast_sub hc,sub_div]
theorem node_paid(E:ℚ):
  (∑a∈kids Δ cut,firstProjection.payment E (value 170000)
   (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)) =
   q.children.due firstProjection E:=rfl
theorem count_bags:
  (∑a∈sponsors N C i Δ cut,((fiber Δ (home N C i cut) a).card:ℚ))=Δ.card:=by
 exact fiber_sum _ _ fun _ hv=>mem_insert_of_mem (mem_image_of_mem _ hv)
end Regular
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g:Decoders}{w:K}{t:Finset K}{h m:ℕ}
variable{N:Net Ω (Fin 5)}{rows:Layers (Dual.val (panel h m).mass)}{i j:Bin}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem audit_panel(h m:ℕ)(hl:1108≤h):
  Settlement.audit (panel h m).mass (panel h m).slope
   (Settlement.price (band h m)) (Settlement.lane (band h m))=true:=by
 unfold band panel
 split_ifs
 · exact Settlement.audited0
 · exact Settlement.audited1
 · exact Settlement.audited2
 · exact Settlement.audited3
 · exact Settlement.audited4
theorem Scene.safe(s:Scene g w t h m N rows i j):
  (Settlement.mkFrame (panel h m).mass (panel h m).slope i j).safe (Settlement.price (band h m) i):=
 Settlement.audit.safe (audit_panel h m (by have:=s.low;omega)) s.sel.located.row s.sel.located.chosen s.sel.located.adjacent
theorem Scene.assignment(s:Scene g w t h m N rows i j):
  ∃cut,Section.Assignment N ((panel h m).cost h*1000) (Section.gateTime j) g w t cut:=
 Section.chooseCut _ _ s.hits
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox Settlement
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M:ℕ}{E z:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def ceilingFee(d:Settlement.Frame):=
 max d.trim (max (Settlement.Frame.four 6-2435/1000*d.pay)
  (Settlement.Frame.four 7-2499/1000*d.pay))
theorem fee_valid(d:Settlement.Frame)(u:ℚ)(h:0≤d.pay)(hl:d.trim≤u)
  (hb:4≤wt (jetF slots) F→1≤wt (idxF slots) F →
   6≤wt (seedF slots 1) F→ceilingFee d≤u):
  Available F (d.pay*Settlement.scale) (u*Settlement.scale):=by
 unfold Settlement.Frame.trim at hl
 obtain⟨ht,hl⟩:=max_le_iff.mp hl
 obtain⟨h5,h4⟩:=max_le_iff.mp hl
 refine⟨mul_nonneg h (by norm_num[Settlement.scale]),?_,?_,?_,?_,?_⟩
 · unfold Settlement.scale;linarith only[ht]
 · norm_num[fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h4 ⊢
   linarith only[h4]
 · norm_num[fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h5 ⊢
   linarith only[h5]
 · intro hx hy h₆
   have h6:=(max_le_iff.mp (max_le_iff.mp (hb hx hy h₆)).2).1
   norm_num[fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h6 ⊢
   linarith only[h6]
 intro hx hy h₇
 have h7:=(max_le_iff.mp (max_le_iff.mp (hb hx hy (by omega))).2).2
 norm_num[fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h7 ⊢
 linarith only[h7]
theorem charge_of_shadow(d:Settlement.Frame)(hp:0≤d.pay)
  (ss:WindowSurvey N G C E rows)(b:Bounded N (z*unitC C) G C)
  (hf:Force N (z*unitC C) C F)
  (u:Quartz72.Input r g Γ B₁ V₁ J a w)(hs:Δ⊆Γ)
  (hz:∀v∈Δ,MvPolynomial.aeval (point g w v) F=0)(loss:ℚ)
  (hl:d.trim≤loss)(hw:TagShadow N C z (304/100)→ceilingFee d≤loss):
  (Δ.card:ℚ)/Settlement.scale≤d.pay*movingFee F+loss:=by
 have ha:Available F (d.pay*Settlement.scale) (loss*Settlement.scale):=by
  refine fee_valid d loss hp hl ?_
  intro hx hy h₆
  rcases ss.tagAlternative b with q|q
  · exact hw q
  have hb:=(q hf).2 hx hy
  omega
 have h₁:=ha.bound u hs hf.1 (b.moving hf) hz
 apply(div_le_iff₀ (show 0<Settlement.scale by norm_num[Settlement.scale])).mpr
 linarith only[h₁]
theorem charge_travelling(d:Settlement.Frame)(hp:0≤d.pay)
  (ss:WindowSurvey N G C E rows)(b:Bounded N (z*unitC C) G C)
  (u:Quartz72.Input r g Γ B₁ V₁ J a w)(sel:Assignment N C z g w Γ cut)
  (hs:Δ⊆Γ)(hc:∀v∈Δ,cut v∈A₀)
  (hr:Iris71.Geo.DivisorBox.Roots A₀ φ)(he:∀P∈A₀,DivisorBox.Early N (z*unitC C) P)
  (hm:∀P∈A₀, ¬ Fixed (φ P))
  (loss:ℚ)(hl:d.trim≤loss)(hw:TagShadow N C z (304/100)→ceilingFee d≤loss):
  (Δ.card:ℚ)/Settlement.scale≤d.pay*movingFee (∏P∈A₀,φ P)+loss:=by
 refine charge_of_shadow d hp ss b (hr.force ?_) u hs (sel.product hs hc hr) loss hl hw
 intro P hP
 have hx:=hr.span P hP
 have hv:=he P hP
 obtain⟨i,hi,hi'⟩:=moving_deriv b.weights (early_small hv b hx) (hm _ hP)
 exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable{h a b G C n r d l:ℕ}{N:Net Ω (Fin 5)}{P:Ideal R}
variable{τ F:Type} [Field F][Algebra Ω F][Finite τ]
variable{π:R →ₐ[Ω] MvPolynomial τ F}{J:Ideal (MvPolynomial τ F)}
variable{axis:Bool}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Weigh.one4(q:Weigh N G C)(hπ:Restriction π)(hj:J.IsPrime)
  (h:OneLight (J.comap π))(hd:dim (J.comap π)=4)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:Probe N π J n C,Accounts Q r:=by
 obtain⟨f,hf,hg⟩:=h
 obtain⟨i,hi,hw⟩:∃i,pderiv i f∉J.comap π∧N.w i=C:=by
  rcases hg with ht|ht
  · exact⟨3,ht,q.first⟩
  · exact⟨4,ht,q.second⟩
 have he:(univ.erase i).card=4:=by simp
 refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _=>q.high j)
  (by omega) hn ((Fintype.card_fin _).trans hn') ?_
 · let:=hj.comap π
   apply exp_one (f:=f) N.bound
   · rwa[ker_geomPoint]
   · rwa[ker_geomPoint]
 · erw [exp_erase N.w (mem_univ i)]
   rw[he,hd,hw,show normalProduct N.w univ=1 by simp[normalProduct],one_mul,
    show 4-4=0 by decide,pow_zero,mul_one]
end Atlas71.Physical
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
abbrev stageBox:=paddedBox slots Ω Atlas71.Physical.Revised.limits
def house:ℚ:=20*Settlement.A*Settlement.B*Settlement.V
def area5(P:Ideal R)(d:ℕ):=deg P stageBox/88024^d
def normal5(b₁ G C d:ℕ):=C^b₁*G^(5-d-b₁)
def fiveCost(b₁:ℕ)(E:ℚ)(P:Ideal R)(d:ℕ):=
 area5 P d/(house*E^(5-d-b₁))
theorem house_pos:0<house:=by norm_num[house,Settlement.A,Settlement.B,Settlement.V]
theorem area5_nn(P:Ideal R)(d:ℕ):0≤area5 P d:=
 div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn(he:0<E):0≤fiveCost b₁ E P d:=
 div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq:(spaceMass 5 Atlas71.Physical.Revised.limits:ℚ)=house*88024^5:=by
 norm_num[spaceMass,Nat.factorial,Fin.prod_univ_two,house,Settlement.A,Settlement.B,Settlement.V,Atlas71.Physical.Revised.limits]
theorem five_mass(hs:ScaleEq G C E)(hd:d+b₁≤5):
  fiveCost b₁ E P d*(spaceMass 5 Atlas71.Physical.Revised.limits:ℚ)/(unitC C)^(5-d)*normal5 b₁ G C d =
   deg P stageBox:=by
 rw[fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio,mul_pow,mul_pow]
 have hc:=hs.pos
 have he:=hs.large
 have hm:=house_pos
 have he₁:(C:ℚ)^(5-d)=C^b₁*C^(5-d-b₁):=
  by rw[←pow_add,show b₁+(5-d-b₁)=5-d by omega]
 have he₂:(88024:ℚ)^5=88024^d*88024^(5-d):=
  by rw[←pow_add,show d+(5-d)=5 by omega]
 rw[he₁,he₂]
 field_simp
def divLevel(P:Ideal R):=if OneLight P then 1 else 0
def divWeight(E:ℚ)(P:Ideal R):=fiveCost (divLevel P) E P 4
theorem Pick.divSite(h:Pick N C z P)(ss:WindowSurvey N G C E rows)(hd:dim P=4)
  (hb:z≤b)(a:ℚ):
  Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P b (divWeight E P) 4 (fun _=>a):=by
 have hv:4+divLevel P≤5:=by unfold divLevel;split<;>decide
 have hp:Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 4)):=by
  unfold divLevel
  split
  · obtain⟨Q,_⟩:=ss.weights.one4 (π:=whole) (restriction_id ..) h.prime (by assumption) hd
     (n:=5) (r:=0) rfl rfl
    simp only[normal5,show 5-4-1=0 from rfl,pow_zero,pow_one,mul_one]
    exact⟨Q⟩
  letI:=h.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) h.prime ss.weights.valid
   (solves_all _ _) (fun i _=>ss.weights.high i)
   (by change dim P≤_;simp[hd]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
  simp[normalProduct,hd,normal5]
 refine⟨hd,fiveCost_nn ss.scale.large,⟨_,hp,(five_mass ss.scale hv).le⟩,?_,?_⟩
 · have ht:=h.small
   rw[hd,atDim] at ht
   exact ht.trans hb
 intro J hj hJ hu
 have:=dim_strict hj hJ h.prime.ne_top
 omega
theorem principal_cost(hf:F≠0)(hd:dim (Ideal.span {F})=4):
  movingFee F≤area5 (Ideal.span {F}) 4/house:=by
 have hs:Sharp stageBox (envelope slots F) F:=
  box_sharp slots (D:=88024) (m:=14448) (by decide) _ hf
 have he:Multi.price slots stageBox 4 F=deg (Ideal.span {F}) stageBox:=by
  unfold Multi.price deg mixed
  rw[hd,hs.symbol (n:=4) (padded_ample slots Ω Atlas71.Physical.Revised.limits) (padded_good ..)
   (envelope_good ..) (by rw[dim_zero_ideal];decide)]
 have hu:=unit5 (E:=slots) Atlas71.Physical.Revised.limits hf
 rw[Multi.normalized,house_eq,he,spaceVolume] at hu
 have hn:=area_pos (wt (jetF slots) F) (wt (idxF slots) F)
 norm_num[movingFee,area5,staticFee,Atlas71.Physical.Revised.limits,house,Settlement.A,Settlement.B,Settlement.V] at hu ⊢
 linarith only[hu,hn,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 0) F),
  Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
theorem seed_sum(hs:Iris71.Geo.DivisorBox.Roots A₀ φ):
  movingFee (∏P∈A₀,φ P)= ∑P∈A₀,movingFee (φ P):=by
 induction A₀ using Finset.induction_on with
 | empty=>
  simp[movingFee,staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF,seedF]
 | @insert a s ha ih=>
  have hr:=hs.sub (subset_insert a s)
  have hn:=(hs.prime a (mem_insert_self _ _)).ne_zero
  rw[prod_insert ha,sum_insert ha,←ih hr]
  simp only[movingFee,staticFee,area_formula,wt,
   sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
   sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,
   sup_weight_mul_field _ (seedF_add slots 1) hn hr.prod_ne,Nat.cast_add]
  ring
theorem fee_budget(hs:Iris71.Geo.DivisorBox.Roots A₀ φ)(he:∀P∈A₀,Early N t P)
  (th:Bounded N t G C)(hh:0<E)(hr:E≤20)
  (r:ℚ)(h0:0≤r)(h1:r≤1)
  (hn:1/20<r→ ∀P∈A₀, ¬ Fixed (φ P)):
  r*movingFee (∏P∈A₀,φ P)≤ ∑P∈A₀,divWeight E P:=by
 rw[seed_sum hs,mul_sum]
 refine sum_le_sum fun P hP=> ?_
 have hsp:=hs.span P hP
 have hdim:=(he P hP).2.1
 have hl:movingFee (φ P)≤area5 P 4/house:=by
  rw[hsp] at hdim
  have hi:=principal_cost (hs.prime P hP).ne_zero hdim
  rwa[←hsp] at hi
 have hg:0≤ movingFee (φ P):=movingFee_nonneg _
 rw[divWeight,fiveCost,divLevel]
 split
 · simp only[show 5-4-1=0 from rfl,pow_zero,mul_one]
   simpa only[one_mul] using (mul_le_mul_of_nonneg_right h1 hg).trans (by simpa only[one_mul] using hl:1*movingFee (φ P)≤_)
 rename_i hL
 have hr':r≤1/20:=by
  by_contra! h
  have hm:=hn h P hP
  have hu:=early_small (he P hP) th hsp
  have hv (i:Fin 5) (hd:degreeOf i (φ P)≠0):pderiv i (φ P)∉P:=by
   have hi:=small_deriv hu hd
   intro hq
   have hdv:φ P∣pderiv i (φ P):=by
    apply Ideal.mem_span_singleton.mp
    rwa[←hsp]
   exact(partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hi)
  apply hL
  have hz:φ P∈P:=by
   have hi:φ P∈Ideal.span ({φ P}:Set R):=Ideal.subset_span (Set.mem_singleton _)
   rwa[←hsp] at hi
  refine⟨φ P,hz,?_⟩
  by_cases h₃:degreeOf 3 (φ P)=0
  · exact .inr (hv 4 (fun h₄=>hm ⟨h₃,h₄⟩))
  exact .inl (hv 3 h₃)
 rw[show 5-4-0=1 from rfl,pow_one,←div_div]
 apply(le_div_iff₀ hh).mpr
 have hlt:=mul_le_mul hr' hr hh.le (by norm_num)
 linarith only[hl,hg,mul_le_mul_of_nonneg_right hlt hg]
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Multi
section
open Iris71 Finset
variable{a b m q x y d v μ:ℚ}{rows:Layers μ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
/-- A supporting line for the cost of a family with two starting times. -/
theorem rising_tangent(hb:0≤b)(hm:b< m)(ha:b<a)(hq:0≤q)
  (hx:0≤x)(hy:1-b*y>0)(hd:0≤d)
  (hx':a*x=a*y+(b*q/m)*(a-m))
  (hd':d*(1-b*y)=(m-b)*b*q/m^2)
  (hv:v≤1)(h:(a-b*v)*x≤1-v):
  (a-b)*(y+d)-(m-b)*d≤(1-v)*(1-b*y):=by
 have hp:=hb.trans_lt ha
 have hn:=hb.trans_lt hm
 have ht:(a-b)*x≤(1-v)*(1-b*x):=by linarith only[h]
  -- The residual denominator is positive.
 have hr:0<1-b*x:=by
  by_contra! hu
  have h₁:=ht.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hu)
  have h₂:=nonpos_of_mul_nonpos_right h₁ (sub_pos.mpr ha)
  rw[le_antisymm h₂ hx] at hu
  norm_num at hu
 have hw:(1-b*x)*d*(a-m)≤(a-b)*(x-y):=by
  have he:a*((a-b)*(x-y)-(1-b*x)*d*(a-m)) =
    ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2:=by
   have he':a*(x-y)=b*q/m*(a-m):=by linarith only[hx']
   calc
    _=((a-b)+b*d*(a-m))*(a*(x-y))-a*(d*(1-b*y))*(a-m):=by ring
    _=_:=by rw[he',hd'];field_simp;ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ (show 0 ≤
    ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 by positivity)) hp)
 apply le_of_mul_le_mul_left _ hr
 linarith only[hw,mul_le_mul_of_nonneg_left ht hy.le]
theorem mixed_integral(hb:0≤b)(hm:b< m)(hu:m<μ)
  (hx:0≤x)(hq:0≤q)
  (h:∀i<rows.n,b<rows.level i→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (1-b/rows.level i*v)*(rows.level i*x+(rows.level i-b)*q)≤1-v):
  (m-b+1673/10000*b)*(x+((m-b)/m)*q)≤1673/10000:=by
 have hp:=hb.trans_lt hm
 let y:=x+((m-b)/m)*q
 have hn:0≤y:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
 have hh:∃i<rows.n,0<rows.R i∧m<rows.level i:=by
  by_contra! hs
  have he:∀j<1,rows.Width (strip 1 j) m:=by
   intro j hj
   have he':j=0:=by omega
   exact⟨hp.le,fun i hi hr=>hs i hi (by simpa[he',strip] using hr)⟩
  exact hu.not_ge (by simpa using rows.integrate (by decide:0<1) he)
 obtain⟨i,hi,hv,ha⟩:=hh
 have hy:0<1-b*y:=by
  have he:=h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
  simp only[mul_zero,sub_zero,one_mul] at he
  have h₀:m*y≤1:=by
   have h₁:m*y=m*x+(m-b)*q:=by unfold y;field_simp
   rw[h₁]
   linarith only[he,mul_le_mul_of_nonneg_right ha.le hx,
    mul_le_mul_of_nonneg_right ha.le hq]
  by_cases h':y=0
  · simp[h']
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
 let d:=(m-b)*b*q/m^2/(1-b*y)
 have hd:0≤d:=by unfold d;have:=sub_pos.mpr hm;positivity
 by_cases hz:y+d=0
 · change _*y≤_
   rw[show y=0 by linarith only[hz,hn,hd]]
   norm_num
 have hs:=lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
 let z:=b+(m-b)*d/(y+d)
 have hl:b≤z:=le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
 have he (a:ℚ):(a-z)*(y+d)=(a-b)*(y+d)-(m-b)*d:=by
  unfold z
  rw[sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
 have ht:(μ-z)*(y+d)≤1673/10000*(1-b*y):=by
  apply fifth_integral (rows:=rows) (hb.trans hl) hs.le hy.le
  intro j hj h₀ v hv hw hr
  rw[he]
  let a:=rows.level j
  have ha:b<a:=hl.trans_lt h₀
  have h₁:=hb.trans_lt ha
  let u:=x+((a-b)/a)*q
  have hu':0≤u:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
  refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
  · unfold u y;field_simp;ring
  have hw':(a-b*v)*u=(1-b/a*v)*(a*x+(a-b)*q):=by unfold u;field_simp
  rw[hw']
  exact h j hj ha v hv hw hr
 rw[he] at ht
 change _*y≤_
 linarith only[ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Focus.blended{m₀:ℚ}(L₁:ι→ℚ)(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,0≤z i∧z i≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hp:∀i∈U,0≤L₁ i)(hm:b₀< m₀)(hu:m₀<μ)
  (hg:∀a>b₀, ∀i∈U,a*ℓ i+(a-b₀)*L₁ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (m₀-b₀+1673/10000*b₀)*((∑i∈U,ℓ i)+((m₀-b₀)/m₀)*∑i∈U,L₁ i)≤1673/10000:=by
 apply mixed_integral (rows:=rows) hb hm hu (sum_nonneg ho) (sum_nonneg hp)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=hb.trans_lt h₀
 have hu:=div_nonneg hb hp.le
 have hl:=(div_le_one hp).mpr h₀.le
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hs.stage he hn (by rw[hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
  (fun j hj=>Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hs.leak hu hl hv hw hr.le)
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hc
 exact hc
end
section
open Iris71 Finset
variable{a b m q x y d v μ:ℚ}{rows:Layers μ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem offset_integral{s:ℚ}(hs₀:0≤ s)(hb:0≤b)(hm:b< m)(hu:m<μ-s)
  (hx:0≤x)(hq:0≤q)
  (h:∀i<rows.n,b<(rows.level i-s)→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (1-b/(rows.level i-s)*v)*((rows.level i-s)*x+((rows.level i-s)-b)*q)≤1-v):
  (m-b+1673/10000*b)*(x+((m-b)/m)*q)≤1673/10000:=by
 have hp:=hb.trans_lt hm
 let y:=x+((m-b)/m)*q
 have hn:0≤y:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
 have hh:∃i<rows.n,0<rows.R i∧m<(rows.level i-s):=by
  by_contra! hs
  have he:∀j<1,rows.Width (strip 1 j) (m+s):=by
   intro j hj
   have he':j=0:=by omega
   exact⟨add_nonneg hp.le hs₀,fun i hi hr=>sub_le_iff_le_add.mp (hs i hi (by simpa[he',strip] using hr))⟩
  exact hu.not_ge (sub_le_iff_le_add.mpr (by simpa using rows.integrate (by decide:0<1) he))
 obtain⟨i,hi,hv,ha⟩:=hh
 have hy:0<1-b*y:=by
  have he:=h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
  simp only[mul_zero,sub_zero,one_mul] at he
  have h₀:m*y≤1:=by
   have h₁:m*y=m*x+(m-b)*q:=by unfold y;field_simp
   rw[h₁]
   linarith only[he,mul_le_mul_of_nonneg_right ha.le hx,
    mul_le_mul_of_nonneg_right ha.le hq]
  by_cases h':y=0
  · simp[h']
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
 let d:=(m-b)*b*q/m^2/(1-b*y)
 have hd:0≤d:=by unfold d;have:=sub_pos.mpr hm;positivity
 by_cases hz:y+d=0
 · change _*y≤_
   rw[show y=0 by linarith only[hz,hn,hd]]
   norm_num
 have hs:=lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
 let z:=b+(m-b)*d/(y+d)
 have hl:b≤z:=le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
 have he (a:ℚ):(a-z)*(y+d)=(a-b)*(y+d)-(m-b)*d:=by
  unfold z
  rw[sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
 have ht:(μ-s-z)*(y+d)≤1673/10000*(1-b*y):=by
  rw[sub_sub]
  apply fifth_integral (rows:=rows) (add_nonneg hs₀ (hb.trans hl)) hs.le hy.le
  intro j hj h₀ v hv hw hr
  rw[←sub_sub,he]
  let a:=(rows.level j-s)
  have ha:b<a:=hl.trans_lt (by unfold a;linarith only[h₀])
  have h₁:=hb.trans_lt ha
  let u:=x+((a-b)/a)*q
  have hu':0≤u:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
  refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
  · unfold u y;field_simp;ring
  have hw':(a-b*v)*u=(1-b/a*v)*(a*x+(a-b)*q):=by unfold u;field_simp
  rw[hw']
  exact h j hj ha v hv hw hr
 rw[he] at ht
 change _*y≤_
 linarith only[ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Focus.offset{m₀:ℚ}(L₁:ι→ℚ)(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,z i=x₀∨(z i=b₀∧k i=4))
  (hb:0≤x₀)(hs:x₀≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hp:∀i∈U,0≤L₁ i)(hm:b₀< m₀)(hu:m₀<μ)
  (hg:∀a>b₀, ∀i∈U,(a-x₀)*ℓ i+(a-b₀)*L₁ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (m₀-b₀+1673/10000*(b₀-x₀))*((∑i∈U,ℓ i)+((m₀-b₀)/(m₀-x₀))*∑i∈U,L₁ i)≤1673/10000:=by
 have hh':=offset_integral (rows:=rows) hb (sub_nonneg.mpr hs)
  (show b₀-x₀< m₀-x₀ by linarith) (show m₀-x₀<μ-x₀ by linarith) (sum_nonneg ho) (sum_nonneg hp)
 rw[sub_sub_sub_cancel_right] at hh'
 apply hh'
 intro i hi ht₀ v hv hw hr
 have h₀:b₀<rows.level i:=by linarith only[ht₀]
 obtain⟨t,d,ht,he,hw'⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hn':=sub_pos.mpr (hs.trans_lt h₀)
 have hu':=div_nonneg (sub_nonneg.mpr hs) hn'.le
 have hl:=(div_le_one hn').mpr (sub_le_sub h₀.le (le_refl x₀))
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hw'.stage he hn (by rw[hw'.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu')
  (by
   intro j hj
   rcases ha j hj with h|⟨h,he⟩
   · rw[h]
     exact Balance.drop (hs.trans_lt h₀) hs (hq _ h₀ j hj)
   rw[h,he]
   refine⟨h₀,?_,fun _ _ _ _=>le_rfl⟩
   intro l hl hl'
   rw[show l=4 by omega]
   simp[dropScale])
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu' hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hw'.leak hu' hl hv hw hr.le)
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hc
 rw[sub_sub_sub_cancel_right]
 exact hc
end
end Atlas71.Multi
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}  {F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{a τ m₀:ℚ}{I₀:Finset (Ideal R)}{ω:Ideal R→ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def beginAt:=value 215000
def median:=value 900000
theorem begin_lt:beginAt< median:=by norm_num[beginAt,median,value,rat]
theorem last_lt:lastAt<beginAt:=by norm_num[lastAt,beginAt,value,rat]
def stair(z τ a:ℚ):ℕ→ℚ
| 1=>lastAt
| 2=>beginAt
| 3=>τ
| 4=>z
| _=>a
def markAt:ℕ→ℚ
| 0=>0
| 1=>lastAt
| _=>beginAt
structure Late(N:Net Ω (Fin 5)) (C:ℕ) (z:ℚ) (P:Ideal R) (d:ℕ) (τ:ℚ):Prop where
 prime:P.IsPrime
 dimP:dim P=d
 lower:median≤τ
 upper:τ≤z
 top:age N C P≤ markAt d
 above:∀J:Ideal R,J.IsPrime→J<P→dim J<5→stair z τ 0 (dim J)≤age N C J
theorem Late.site(hl:Late N C z P d τ)(hs:ScaleEq G C E)(hd:d+b₁≤5)
  (hq:Nonempty (Probe N whole P 5 (normal5 b₁ G C d)))(a:ℚ):
  Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P (markAt d) (fiveCost b₁ E P d) d
   (stair z τ a):=by
 refine⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
 intro J hj hJ hu
 have hv:=hl.above J hj hJ hu
 have hd':=dim_strict hj hJ hl.prime.ne_top
 have hv':1≤dim J:=by omega
 change stair z τ a (dim J)≤age N C J
 have he:stair z τ a (dim J)=stair z τ 0 (dim J):=by interval_cases he:dim J<;>rfl
 rw[he];exact hv
theorem Late.raw(hl:Late N C z P d τ)(q:Weigh N G C)(hd:d≤5):
  Nonempty (Probe N whole P 5 (normal5 0 G C d)):=by
 letI:=hl.prime.comap whole
 refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
 change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[normalProduct,hl.dimP,normal5]
theorem Late.both(hl:Late N C z P d τ)(q:Weigh N G C)(hd:d≤3)
  (ht:TwoLight P):Nonempty (Probe N whole P 5 (normal5 2 G C d)):=by
 obtain⟨Q,_⟩:=q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
 change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
 rw[normal5,pow_two,show 5-d-2=3-d by omega,←hl.dimP]
 exact⟨Q⟩
def width5(z:ℚ)(d:ℕ)(τ:ℚ):=
 match d with
 | 0=>lastAt*beginAt*τ*z
 | 1=>(beginAt-lastAt)*(τ-lastAt)*(z-lastAt)
 | _=>(τ-beginAt)*(z-beginAt)
theorem width5_pos(hz:median<z)(ht:median≤τ)(d:ℕ):0<width5 z d τ:=by
 have h₁:=lastAt_pos
 have h₂:=h₁.trans last_lt
 have h₃:=h₂.trans (begin_lt.trans_le ht)
 have h₄:=(lastAt_pos.trans (last_lt.trans (begin_lt.trans hz)))
 have hv:=sub_pos.mpr last_lt
 have hw:=sub_pos.mpr (last_lt.trans (begin_lt.trans_le ht))
 have hx:=sub_pos.mpr (last_lt.trans (begin_lt.trans (hz)))
 have hy:=sub_pos.mpr (begin_lt.trans_le ht)
 have hz:=sub_pos.mpr (begin_lt.trans (hz))
 unfold width5;split<;>positivity
theorem mark_le(hz:median<z)(hd:d≤2):markAt d≤z:=by
 have h₀:=(lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))).le
 have h₁:=(begin_lt.trans (hz)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases d<;>assumption
theorem reach(hz:median<z)(hd:d≤2)(ht:median≤τ)(ha:z<a)
  (j:ℕ)(hj:j<5)(hl:d≤j):markAt d≤ stair z τ a (j+1):=by
 have h₀:=lastAt_pos.le
 have h₁:=last_lt.le
 have h₂:=begin_lt.le.trans ht
 have h₃:=begin_lt.le.trans (hz.le)
 have h₄:=ha.le
 interval_cases d<;>interval_cases j<;>simp[markAt,stair]<;>linarith
theorem under(hz:median<z)(ht:τ≤z)(j:ℕ)(hj:j<4):stair z τ a (j+1)≤z:=by
 have h₁:=(begin_lt.trans (hz)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases j<;>first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq(hz:median<z)(hd:d≤2)(ht:τ≤z)(ha:z<a)(x:ℚ):
  (a-markAt d)*(x*width5 z d τ)=rise a (markAt d) (stair z τ a) x d 5:=by
 have h₁:=(begin_lt.trans (hz)).le.trans ha.le
 have h₂:=last_lt.le.trans h₁
 interval_cases d <;>
  simp[width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
   min_eq_right (ht.trans ha.le),min_eq_right ha.le]<;>ring
def jointShare(z E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(fiveCost 2 E P d*width5 z d x)
theorem joint_nonneg(hz:median<z)(he:0<E)(ht:median≤τ):0≤jointShare z E P d τ:=by
 have hh:=mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos hz ht d).le
 unfold jointShare
 split<;>exact mul_nonneg (by norm_num) hh
theorem joint_le(hz:median<z)(he:0<E)(hd:d≤1)(ht:median≤τ)(hu:τ≤z)
  (ha:z<a):a*jointShare z E P d τ ≤
   rise a (markAt d) (stair z τ a) (fiveCost 2 E P d) d 5:=by
 rw[←stair_eq hz (by omega) hu ha,jointShare, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (fiveCost_nn he) (width5_pos hz ht _).le)
 have hx:2*lastAt≤z:=by
  exact(show 2*lastAt≤ median by norm_num[lastAt,median,value,rat]).trans hz.le
 interval_cases d<;>simp[markAt]<;>linarith
theorem blended_total(ss:WindowSurvey N G C E rows)(hz:median<z)
  (hm:z< m₀)(hu:m₀<value M)
  (hp:∀i∈I₀,Pick N C z i)
  (hl:∀i∈I₀,dim i≠4→dim i≤1∧TwoLight i∧Late N C z i (dim i) (ω i)):
  (m₀-z+1673/10000*z) *
   ((∑i∈I₀,if dim i=4 then 0 else jointShare z E i (dim i) (ω i)) +
   ((m₀-z)/m₀)*∑i∈I₀,if dim i=4 then divWeight E i else 0)≤1673/10000:=by
 have hb:z≤z:=le_rfl
 have hpos:0<z:=lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
 refine Focus.blended (L:=id) (U:=I₀) (b₀:=z)
  (z:=fun i=>if dim i=4 then z else markAt (dim i))
  (q:=fun i=>if dim i=4 then divWeight E i else fiveCost 2 E i (dim i))
  (k:=dim)
  (y₀:=fun i a j=>if dim i=4 then a else stair z (ω i) a j)
  (ℓ:=fun i=>if dim i=4 then 0 else jointShare z E i (dim i) (ω i))
  (fun i=>if dim i=4 then divWeight E i else 0) ss.five
  (fun i hi j hj=>(hp i hi).antichain (hp j hj)) ?_ ?_ ?_ ?_ ?_
  (hpos.le.trans hb) ?_ ?_ hm hu ?_
 · intro a ha i hi
   by_cases hd:dim i=4
   · simp only[hd,ite_true]
     exact(hp i hi).divSite ss hd le_rfl a
   simp only[if_neg hd]
   obtain⟨hn,hq,ht⟩:=hl i hi hd
   exact ht.site ss.scale (by omega) (ht.both ss.weights (by omega) hq) a
 · intro a ha i hi j hj hk
   by_cases hd:dim i=4
   · simpa only[hd,ite_true] using ha.le
   simp only[if_neg hd]
   obtain⟨hn,hq,ht⟩:=hl i hi hd
   exact reach hz (by omega) ht.lower (hb.trans_lt ha) j hj hk
 · intro a _ i _;split<;>exact le_rfl
 · intro a ha i hi j hj hk hx
   by_cases hd:dim i=4
   · omega
   simp only[if_neg hd]
   exact(under hz (hl i hi hd).2.2.upper j hx).trans hb
 · intro i hi
   split
   · exact⟨hpos.le.trans hb,le_rfl⟩
   rename_i hd
   have he:=(hl i hi hd).1
   refine⟨?_,(mark_le hz (by omega)).trans hb⟩
   rcases he.eq_or_lt with h|h
   · rw[h];exact lastAt_pos.le
   rw[show dim i=0 by omega];exact le_rfl
 · intro i hi;split
   · exact le_rfl
   rename_i hd
   exact joint_nonneg hz ss.scale.large (hl i hi hd).2.2.lower
 · intro i _;split
   · exact fiveCost_nn ss.scale.large
   exact le_rfl
 intro a ha i hi
 by_cases hd:dim i=4
 · simp only[hd,ite_true,mul_zero,zero_add]
   simp[rise,mul_comm]
 simp only[if_neg hd,mul_zero,add_zero]
 obtain⟨hn,_,ht⟩:=hl i hi hd
 exact joint_le hz ss.scale.large hn ht.lower ht.upper (hb.trans_lt ha)
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{J P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem full_face : stageBox = «Y» * S^3120000 * T^276800 := by
 rw[←seedBox]
 change boxSpace slots Ω 88024 28896 _=_
 congr 1
 funext i;fin_cases i<;>rfl
theorem wide_ge(hp:P.IsPrime):1≤deg P stageBox:=by
 have hh:0<deg P stageBox:=deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω Atlas71.Physical.Revised.limits)
 unfold deg mixed at hh ⊢
 have hcast:(0:ℤ)<symbol P (List.replicate (dim P) stageBox):=by exact_mod_cast hh
 exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) stageBox) by omega)
theorem area5_line(hp:dim P=1):
  area5 P 1=lineH P+Settlement.A*lineN P+Settlement.B*lineR P:=by
 have h₀:ProperList ([]:List System):=by simp[ProperList]
 rw[area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
  mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
  mixed_plus h₀ hp.le jet_good S_good]
 unfold lineH lineN lineR Settlement.A Settlement.B
 push_cast;ring
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
def lineError(P:Ideal R)(τ:ℚ):=
 35*lineR P+lineN P+710000000*(17/10000)*timeL τ*lineH P
def lineBill(I:Finset (Ideal R))(t₀:Ideal R→ℚ):=
 ∑P∈curvePart I,lineError P (t₀ P)
theorem curve_debit(hp:dim P=1)(hn:median≤τ)(hz:median<z):
  lineError P τ≤710000000/(z-lastAt)*(area5 P 1*width5 z 1 τ):=by
 have h₁:0≤lineN P:=lineN_nn hp.le
 have h₂:0≤lineR P:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hp.le
 have he:171/20000≤timeL τ:=by
  unfold timeL
  norm_num[median,lastAt,value,rat] at hn ⊢
  linarith
 have hu:=mul_le_mul_of_nonneg_right he h₁
 have hv:=mul_le_mul_of_nonneg_right he h₂
 unfold lineError
 rw[area5_line hp]
 change _≤_*(_*((beginAt-lastAt)*timeL τ*(z-lastAt)))
 rw[←mul_assoc _ _ (z-lastAt),←mul_assoc _ _ (z-lastAt)]
 have hpos:=sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
 rw[mul_right_comm _ _ (z-lastAt),div_mul_cancel₀ _ hpos.ne']
 norm_num[lastAt,beginAt,value,rat,Settlement.A,Settlement.B]
 linarith only[hu,hv,h₁,h₂]
theorem joint_point(he:0<E)(hz:median<z)(hP:P.IsPrime)
  (hp:house*E^3/(lastAt*beginAt*median*z)≤b₀):
  1≤b₀*jointShare z E P 0 median:=by
 have hh:1≤area5 P 0:=by simpa[area5] using wide_ge hP
 have hn:=house_pos
 have hd:=width5_pos hz (le_refl median) 0
 have hv:0<b₀:=lt_of_lt_of_le (div_pos (mul_pos hn (pow_pos he _)) hd) hp
 rw[jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 have h₀:=(div_le_iff₀ hd).mp hp
 exact h₀.trans (mul_le_mul_of_nonneg_left (by simpa using (mul_le_mul_of_nonneg_right hh hd.le)) hv.le)
theorem joint_line(he:0<E)(hz:median<z)
  (hp:2*(house*E^2*710000000/(z-lastAt))≤b₀)
  (hP:dim P=1)(ht:median≤τ):
  lineError P τ≤b₀*jointShare z E P 1 τ:=by
 apply(curve_debit hP ht hz).trans
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (joint_nonneg hz he ht))
 rw[jointShare,ite_eq_right (by decide:¬(1:ℕ)=0),fiveCost]
 have hn:=house_pos
 have hd:=sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
 exact le_of_eq (by norm_num;field_simp)
theorem Pick.late(q:Pick N C z P)(hz:median<z)(hd:dim P≤2):
  Late N C z P (dim P) median:=by
 refine⟨q.prime,rfl,le_rfl,hz.le,?_,?_⟩
 · have hh:=q.small
   interval_cases he:dim P
   · exact hh
   · exact(show age N C P≤value 45000 from hh).trans (by norm_num[markAt,lastAt,value,rat])
   exact hh
 intro J hj hl hv
 have hx:=q.pure J hj hl hv
 have h₀:=dim_strict hj hl q.prime.ne_top
 have hpos:1≤dim J:=by omega
 interval_cases he:dim J
 · exact(show age N C J>value 45000 from hx).le.trans' (by norm_num[stair,lastAt,value,rat])
 · exact hx.le
 · exact hx.le
 exact hx.le
theorem Chosen.late{F₀:Ideal R}(h:Chosen N C i₁ P F₀)(q:Pick N C (gateTime j₁) P)
  (hc:median<value i₁.stop)(hu:value i₁.stop≤gateTime j₁)(hd:dim P≤2):
  Late N C (gateTime j₁) P (dim P) (closeTime i₁ N C F₀):=by
 have hq:=q.late (hc.trans_le hu) hd
 refine⟨q.prime,rfl,(h.low hc q hd).le,(h.high hc).trans hu,hq.top,?_⟩
 intro J hj hl hv
 have h₀:=hq.above J hj hl hv
 by_cases he:dim J=3
 · rw[he]
   have hh:=h.least J hj he hl.le
   change closeTime i₁ N C F₀≤_
   unfold closeTime;split<;>rename_i hn
   · rwa[ite_eq_left hn] at hh
   rw[ite_eq_right hn] at hh
   exact max_le (begin_lt.le.trans (q.over 3 (by decide) J hj hl he)) hh
 interval_cases hh:dim J<;>first | exact h₀ | omega
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def pointsOnly(Γ:Finset K)(cut:K→Ideal R):=Γ.filter fun z=>dim (cut z)=0
theorem Regular.mixed_bill{p₁:ℚ}(q:Regular N C i₁ j₁ g w₀ Γ Δ cut)
  (ss:WindowSurvey N G C E rows)(hsTime:value i₁.stop<gateTime j₁)
  (hb₀:house*E^3/(lastAt*beginAt*median*gateTime j₁)≤b₀)
  (hb₁:2*(house*E^2*710000000/(gateTime j₁-lastAt))≤b₀)
  (hm:gateTime j₁< m₀)(hu:m₀<value M)
  (hc:p₁*Census.scale≤b₀*((m₀-gateTime j₁)/m₀))
  (hmax:b₀*(1673/10000)≤x*Census.scale*(m₀-gateTime j₁+1673/10000*gateTime j₁)):
  ((pointsOnly Γ cut).card:ℚ)+lineBill (kids Δ cut)
   (fun i=>closeTime i₁ N C (seating N C i₁ i)) +
   p₁*Census.scale*(∑i∈(divisors Γ cut).image cut,divWeight E i)≤x*Census.scale:=by
 have hz:median<gateTime j₁:=q.time.trans hsTime
 let picks₀:=(pointsOnly Γ cut).image cut
 let picks₁:=curvePart (kids Δ cut)
 let t':=fun i=>closeTime i₁ N C (seating N C i₁ i)
 let ω:=fun i=>if dim i=0 then median else t' i
 have hs (v) (hv:v∈pointsOnly Γ cut):cut v=stamp g w₀ v:=by
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact prime_eq_of_dim (q.has v h).prime (stamp_prime g w₀ v).ne_top (q.onMark v h)
   (by rw[h'];exact Nat.zero_le _)
 have hx (i) (hi:i∈picks₀):Pick N C (gateTime j₁) i∧dim i=0∧TwoLight i:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨q.has v h,h',by rw[hs v hv];exact stamp_light ..⟩
 have hy (i) (hi:i∈picks₁):Pick N C (gateTime j₁) i∧dim i=1∧TwoLight i∧Late N C (gateTime j₁) i 1 (t' i):=by
  have hv:i∈kids Δ cut:=(mem_filter.mp hi).1
  obtain⟨h₀,hd,hu,hc⟩:=q.kid hv
  have hb:=(mem_filter.mp hi).2
  unfold rankKid at hb
  have hi₁:dim i=1:=by omega
  have hline:Line i:=by
   rcases hc with hl|hl
   · exact hl.2
   have:=hl.2.size
   omega
  have hl:=(seated N C i₁ i).late h₀ q.time hsTime.le hu
  rw[hi₁] at hl
  exact⟨h₀,hi₁,hline.light,hl⟩
 have pick (i) (hi:i∈picks₀ ∪ picks₁):Pick N C (gateTime j₁) i∧dim i≤1∧TwoLight i ∧
   Late N C (gateTime j₁) i (dim i) (ω i):=by
  dsimp only[ω]
  rcases mem_union.mp hi with h|h
  · obtain⟨hp,hd,hl⟩:=hx i h
    rw[ite_eq_left hd]
    exact⟨hp,by omega,hl,hp.late hz (by omega)⟩
  obtain⟨hp,hd,hl,ht⟩:=hy i h
  rw[hd,ite_eq_right (by decide:¬(1:ℕ)=0)]
  exact⟨hp,le_rfl,hl,ht⟩
 let divs:=(divisors Γ cut).image cut
 have hv (i) (hi:i∈divs):Pick N C (gateTime j₁) i∧dim i=4:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨q.has v h,h'⟩
 have ha (i) (hi:i∈picks₀ ∪ picks₁):dim i≠4:=by
  have:=(pick i hi).2.1
  omega
 have hd:Disjoint (picks₀ ∪ picks₁) divs:=
  disjoint_left.mpr (fun i hi hj=>ha i hi (hv i hj).2)
 have hh:=blended_total (I₀:=(picks₀ ∪ picks₁) ∪ divs) (ω:=ω) ss hz hm hu
  (fun i hi=>(mem_union.mp hi).elim (fun h=>(pick i h).1) (fun h=>(hv i h).1))
  (fun i hi hn=>(pick i ((mem_union.mp hi).resolve_right (fun h=>hn (hv i h).2))).2)
 have split_sum (u w:Ideal R→ℚ):
   (∑i∈(picks₀ ∪ picks₁) ∪ divs,if dim i=4 then u i else w i) =
   (∑i∈picks₀ ∪ picks₁,w i) + ∑i∈divs,u i:=by
  rw[sum_union hd]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi=>if_neg (ha i hi))
   (sum_congr rfl fun i hi=>if_pos (hv i hi).2)
 rw[split_sum (fun _=>0) (fun i=>jointShare (gateTime j₁) E i (dim i) (ω i)),
  split_sum (divWeight E) (fun _=>0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hh
 have hx':0<gateTime j₁:=lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
 have hn:0≤b₀:=le_trans (div_nonneg (mul_nonneg house_pos.le (pow_nonneg ss.scale.large.le _))
  (width5_pos hz (le_refl median) 0).le) hb₀
 have hb:b₀*((∑i∈picks₀ ∪ picks₁,jointShare (gateTime j₁) E i (dim i) (ω i))+
    ((m₀-gateTime j₁)/m₀)*∑i∈divs,divWeight E i)≤x*Census.scale:=by
  apply le_of_mul_le_mul_right _ (show 0< m₀-gateTime j₁+1673/10000*gateTime j₁ from
   add_pos (sub_pos.mpr hm) (by positivity))
  linarith only[hmax,mul_le_mul_of_nonneg_left hh hn]
 have hdis:Disjoint picks₀ picks₁:=by
  refine disjoint_left.mpr fun i hi hj=> ?_
  have h:=(hx i hi).2.1
  have h':=(hy i hj).2.1
  omega
 have hcard:picks₀.card=(pointsOnly Γ cut).card:=by
  apply card_image_of_injOn
  intro i hi j hj he
  rw[hs i hi,hs j hj] at he
  exact stamp_inj g w₀ he
 rw[mul_add,mul_sum,←mul_assoc] at hb
 refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc
  (sum_nonneg (s:=divs) (fun i _=>show 0≤divWeight E i from fiveCost_nn ss.scale.large)))) hb
 rw[sum_union hdis]
 refine add_le_add ?_ ?_
 · rw[←hcard,show(picks₀.card:ℚ)= ∑_∈picks₀,(1:ℚ) by simp]
   refine sum_le_sum fun i hi=> ?_
   have hd:=(hx i hi).2.1
   rw[show ω i=median by exact ite_eq_left hd,hd]
   exact joint_point ss.scale.large hz (hx i hi).1.prime hb₀
 unfold lineBill
 refine sum_le_sum fun i hi=> ?_
 obtain⟨_,hd,_,hl⟩:=hy i hi
 rw[show ω i=t' i by exact ite_eq_right (by omega),hd]
 exact joint_line ss.scale.large hz hb₁ hd hl.lower
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{I₀ J₀:Finset (Ideal R)}{m₀ τ:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def quickStep(z:ℚ)(a:ℚ)(j:ℕ):=if j=4 then z else a
structure Quick(N:Net Ω (Fin 5)) (C:ℕ) (z τ:ℚ) (P:Ideal R):Prop where
 prime:P.IsPrime
 dimP:dim P=3
 early:age N C P≤τ
 clear:∀J:Ideal R,J.IsPrime→J<P→dim J=4→z<age N C J
theorem Quick.advance_raw(hf:Quick N C z τ P)(q:Weigh N G C):
  Nonempty (Probe N whole P 5 (normal5 0 G C 3)):=by
 letI:=hf.prime.comap whole
 refine get_probe (u:=univ) (restriction_id ..) hf.prime q.valid
  (solves_all _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hf.dimP]) (r:=0) rfl (Fintype.card_fin _) ?_
 change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[normalProduct,hf.dimP,normal5]
theorem Quick.advance_one(hf:Quick N C z τ P)(q:Weigh N G C)(hh:OneLight P):
  Nonempty (Probe N whole P 5 (normal5 1 G C 3)):=by
 obtain⟨Q,_⟩:=q.one (π:=whole) (restriction_id ..) hf.prime hh hf.dimP (n:=5) (r:=0) rfl rfl
 rw[normal5,show 5-3-1=1 from rfl,pow_one,pow_one,mul_comm]
 exact⟨Q⟩
theorem Quick.advance(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(a:ℚ):
  Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P τ (fiveCost (divLevel P) E P 3)
   3 (quickStep z a):=by
 have hb:3+divLevel P≤5:=by unfold divLevel;split<;>decide
 have hq:Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 3)):=by
  unfold divLevel
  split
  · exact hf.advance_one ss.weights (by assumption)
  exact hf.advance_raw ss.weights
 refine⟨hf.dimP,fiveCost_nn ss.scale.large,⟨_,hq,(five_mass ss.scale hb).le⟩,hf.early,?_⟩
 intro J hj hJ hu
 have hd:=dim_strict hj hJ hf.prime.ne_top
 rw[hf.dimP] at hd
 have he:dim J=4:=by omega
 rw[he]
 exact(hf.clear J hj hJ he).le
theorem speed(ss:WindowSurvey N G C E rows)(hs₀:0≤τ)(hs:τ≤z)
  (hm:z< m₀)(hu:m₀<value M)
  (h₃:∀i∈I₀,Quick N C z τ i)
  (h₄:∀i∈J₀,Pick N C z i∧dim i=4):
  (m₀-z+1673/10000*(z-τ))*
   ((∑i∈I₀,fiveCost (divLevel i) E i 3*(z-τ))+
   ((m₀-z)/(m₀-τ))*∑i∈J₀,divWeight E i)≤1673/10000:=by
 have hn:∀i∈I₀ ∪ J₀, ∀j∈I₀ ∪ J₀,i≤j→i=j:=by
  intro i hi j hj h
  rcases mem_union.mp hi with hi|hi<;>rcases mem_union.mp hj with hj|hj
  · exact prime_eq_of_dim (h₃ i hi).prime (h₃ j hj).prime.ne_top h
     (by rw[(h₃ i hi).dimP,(h₃ j hj).dimP])
  · exact prime_eq_of_dim (h₃ i hi).prime (h₄ j hj).1.prime.ne_top h
     (by rw[(h₃ i hi).dimP,(h₄ j hj).2];decide)
  · by_contra hh
    obtain⟨hp,hd⟩:=h₄ i hi
    have ht:=hp.small
    rw[hd,atDim] at ht
    exact ht.not_gt ((h₃ j hj).clear _ hp.prime (lt_of_le_of_ne h hh) hd)
  exact(h₄ i hi).1.antichain (h₄ j hj).1 h
 have hd:Disjoint I₀ J₀:=by
  refine disjoint_left.mpr (fun i hi hj=> ?_)
  have:=(h₃ i hi).dimP
  have:=(h₄ i hj).2
  omega
 have hh (i) (hi:i∈I₀ ∪ J₀) (h:i∉J₀):=h₃ i ((mem_union.mp hi).resolve_right h)
 have split_sum (u w:Ideal R→ℚ):
   (∑i∈I₀ ∪ J₀,if i∈J₀ then u i else w i) =
   (∑i∈I₀,w i) + ∑i∈J₀,u i:=by
  rw[sum_union hd]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi=>if_neg (disjoint_left.mp hd hi))
   (sum_congr rfl fun i hi=>if_pos hi)
 have hv:=Focus.offset (L:=id) (U:=I₀ ∪ J₀) (b₀:=z) (x₀:=τ)
  (z:=fun i=>if i∈J₀ then z else τ)
  (q:=fun i=>if i∈J₀ then divWeight E i else fiveCost (divLevel i) E i 3)
  (k:=fun i=>if i∈J₀ then 4 else 3)
  (y₀:=fun i a j=>if i∈J₀ then a else quickStep z a j)
  (ℓ:=fun i=>if i∈J₀ then 0 else fiveCost (divLevel i) E i 3*(z-τ))
  (fun i=>if i∈J₀ then divWeight E i else 0) ss.five hn
  (by
   intro a ha i hi
   by_cases hj:i∈J₀
   · simp only[if_pos hj]
     exact(h₄ i hj).1.divSite ss (h₄ i hj).2 le_rfl a
   simp only[if_neg hj]
   exact(hh i hi hj).advance ss a)
  (by
   intro a ha i hi j hj hk
   split
   · exact ha.le
   unfold quickStep
   split
   · exact hs
   exact hs.trans ha.le)
  (by intro a _ i _;split<;>exact le_rfl)
  (by
   intro a ha i hi j hj hk hx
   split<;>rename_i hv
   · rw[if_pos hv] at hk
     omega
   rw[if_neg hv] at hk
   rw[show j=3 by omega]
   rfl)
  (by intro i _;split<;>simp[*])
  hs₀ hs
  (by intro i _;split;exact le_rfl;exact mul_nonneg (fiveCost_nn ss.scale.large) (sub_nonneg.mpr hs))
  (by intro i _;split;exact fiveCost_nn ss.scale.large;exact le_rfl)
  hm hu (by
   intro a ha i _
   by_cases hj:i∈J₀<;>simp[hj,quickStep,rise,min_eq_right ha.le]<;>exact le_of_eq (by ring))
 rw[split_sum (fun _=>0) (fun i=>fiveCost (divLevel i) E i 3*(z-τ)),
  split_sum (divWeight E) (fun _=>0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hv
 exact hv
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def badOwner(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=
 P≠ ⊥ ∧ ¬ Parent P (isAxis P)
def drops(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>badOwner N C (home N C i₁ cut z)
def failsLine(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>dim (cut z)=1∧ ¬Line (cut z)
def failsSurface(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>dim (cut z)=2∧ ¬Surface (cut z)
def keepOnly(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>Usable N C i₁ (cut z)
def extra3(P:Ideal R):ℚ:=
 if OneLight P then 371882391*area5 P 3 else 6700000*area5 P 3
theorem Assignment.keep(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)
  (hc:median<value i₁.stop):Regular N C i₁ j₁ g w₀ Γ (keepOnly N C i₁ Γ cut) cut:=
 ⟨sel,hc,Finset.filter_subset ..,fun _ h=>(mem_filter.mp h).2⟩
theorem Assignment.cover(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)(i₁:Bin):(Γ.card:ℚ)≤(keepOnly N C i₁ Γ cut).card+(Section.divisors Γ cut).card +
  (drops N C i₁ Γ cut).card+(pointsOnly Γ cut).card +
  (failsLine Γ cut).card+((failsSurface Γ cut).card:ℚ):=by
 have hc:Γ⊆keepOnly N C i₁ Γ cut ∪ (Section.divisors Γ cut ∪ (drops N C i₁ Γ cut ∪
   (pointsOnly Γ cut ∪ (failsLine Γ cut ∪ failsSurface Γ cut)))):=by
  intro z hz
  simp only[keepOnly,Section.divisors,drops,pointsOnly,failsLine,failsSurface,mem_union,mem_filter,hz,true_and]
  by_cases ht:dim (cut z)=4
  · exact .inr (.inl ht)
  by_cases hb:badOwner N C (home N C i₁ cut z)
  · exact .inr (.inr (.inl hb))
  by_cases h₀:dim (cut z)=0
  · exact .inr (.inr (.inr (.inl h₀)))
  by_cases hl:dim (cut z)=1∧ ¬Line (cut z)
  · exact .inr (.inr (.inr (.inr (.inl hl))))
  by_cases hs:dim (cut z)=2∧ ¬Surface (cut z)
  · exact .inr (.inr (.inr (.inr (.inr hs))))
  have h₅:=(sel.has z hz).proper
  left
  refine⟨by omega,by omega,?_,fun he=>Classical.byContradiction fun h=>hb ⟨he,h⟩⟩
  intro hd
  have hh:dim (cut z)=1∨dim (cut z)=2:=by omega
  rcases hh with hh|hh
  · exact .inl ⟨by rw[rankKid,hh],Classical.byContradiction fun h=>hl ⟨hh,h⟩⟩
  exact .inr ⟨by rw[rankKid,hh],Classical.byContradiction fun h=>hs ⟨hh,h⟩⟩
 have hu:=Finset.card_le_card hc
 have hv:Γ.card≤(keepOnly N C i₁ Γ cut).card+((Section.divisors Γ cut).card +
   ((drops N C i₁ Γ cut).card+((pointsOnly Γ cut).card +
   ((failsLine Γ cut).card+(failsSurface Γ cut).card)))):=by
  apply le_trans hu
  iterate 4
   apply le_trans (card_union_le _ _)
   apply Nat.add_le_add_left
  exact card_union_le _ _
 simp only[←add_assoc] at hv
 exact_mod_cast hv
theorem Assignment.quick_bill(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)
  (ss:WindowSurvey N G C E rows)(hg:value i₁.stop≤gateTime j₁)
  (hd:∀P:Ideal R,Quick N C (gateTime j₁) (value i₁.stop) P→(¬∃axis,Parent P axis) →
   ∀Δ⊆Γ,On g w₀ P Δ→(Δ.card:ℚ)≤extra3 P)
  (hm:gateTime j₁< m₀)(hu:m₀<value M)
  {u w:ℚ}(hp:0≤u)
  (hq:371882391*(house*E)≤u*Census.scale*(gateTime j₁-value i₁.stop))
  (hr:6700000*(house*E^2)≤u*Census.scale*(gateTime j₁-value i₁.stop))
  (hc:w≤u*((m₀-gateTime j₁)/(m₀-value i₁.stop)))
  (hx:u*(1673/10000)≤x*(m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop))):
  ((drops N C i₁ Γ cut).card:ℚ) +
   w*Census.scale*(∑i∈(Section.divisors Γ cut).image cut,divWeight E i)≤x*Census.scale:=by
 let B₀:=drops N C i₁ Γ cut
 let R₀:=B₀.image (home N C i₁ cut)
 have hh (P) (hP:P∈R₀):Quick N C (gateTime j₁) (value i₁.stop) P∧ ¬∃axis,Parent P axis:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hne,hbad⟩:=mem_filter.mp hz
  have h₀:=seated N C i₁ (cut z)
  obtain⟨hp,hd,hv⟩:=h₀.real hne
  refine⟨⟨hp,hd,hv,?_⟩,?_⟩
  · intro J hj hJ he
    have h:=(sel.has z hz).pure J hj (hJ.trans_le h₀.cover) (by omega)
    rw[he] at h
    exact h
  rintro ⟨axis,h⟩
  exact hbad (by rw[h.axis_eq];exact h)
 let V₀:=(Section.divisors Γ cut).image cut
 have hv (i) (hi:i∈V₀):Pick N C (gateTime j₁) i∧dim i=4:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨sel.has v h,h'⟩
 have hh':=speed ss (by unfold value rat;positivity) hg hm hu (fun i hi=>(hh i hi).1) hv
 have hs:0≤Census.scale:=by norm_num[Census.scale]
 have he:u*Census.scale*((∑i∈R₀,fiveCost (divLevel i) E i 3*(gateTime j₁-value i₁.stop))+
   ((m₀-gateTime j₁)/(m₀-value i₁.stop))*∑i∈V₀,divWeight E i)≤x*Census.scale:=by
  apply le_of_mul_le_mul_right _ (show 0< m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop) from
   add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
  linarith only[mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
 rw[mul_add,mul_sum] at he
 refine le_trans (add_le_add ?_ ?_) he
 swap
 ·
  rw[←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _=>fiveCost_nn ss.scale.large))
  linarith only[mul_le_mul_of_nonneg_right hc hs]
 rw[←fiber_sum (I₀:=R₀) B₀ (home N C i₁ cut) (fun i hi=>mem_image_of_mem _ hi)]
 refine le_trans (b:=∑i∈R₀,extra3 i) (sum_le_sum ?_) (sum_le_sum ?_)
 ·
  intro P hP
  refine hd P (hh P hP).1 (hh P hP).2 _ ?_ ?_
  · exact fun _ hz=>(mem_filter.mp (fiber_mem.mp hz).1).1
  intro z hz f hf
  obtain⟨hz,he⟩:=fiber_mem.mp hz
  rw[←he] at hf
  exact sel.onMark z (mem_filter.mp hz).1 ((seated N C i₁ (cut z)).cover hf)
 let y:=u*Census.scale
 intro i hi
 rw[fiveCost,div_mul_eq_mul_div (area5 i 3),mul_div_assoc' y]
 apply(le_div_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mpr
 have ha:=area5_nn i 3
 have ht₁:=mul_le_mul_of_nonneg_left hq ha
 have ht₀:=mul_le_mul_of_nonneg_left hr ha
 by_cases hv':OneLight i <;>
  norm_num[divLevel,hv',extra3,y]<;>linarith only[ht₁,ht₀]
end Iris71.Certificate.Corridor.Section
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasSimplex71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
theorem full_simplex(a:ℕ)(ha:a≤14448):standard (Fin 5) Ω^a≤ stageBox:=by
 rw[standard_pow]
 intro f hf
 rw[MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
 rw[stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
 intro m hm
 have hh:=(Finset.sup_le_iff.mp hf) m hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hh
 change m 0+m 1+m 2≤88024∧m 1+2*m 2≤28896∧_
 refine⟨by omega,by omega,?_⟩
 intro i
 fin_cases i
 · change m 3≤3119999+1;omega
 change m 4≤276799+1;omega
theorem degree_power_sub{a:ℕ}(P:Ideal R)(h:standard (Fin 5) Ω^a≤ stageBox):
  (a:ℚ)^dim P*deg P (standard (Fin 5) Ω)≤deg P stageBox:=by
 rw[←deg_pow (standard_good _ _)]
 exact deg_mono P ((standard_good _ _).pow a) (padded_good slots Ω Atlas71.Physical.Revised.limits) h
theorem area5_standard(hp:P.IsPrime)(hd:dim P=d):
  (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω)≤area5 P d:=by
 have h:=degree_power_sub P (full_simplex 14448 le_rfl)
 rw[hd] at h
 rw[div_pow,div_mul_eq_mul_div,area5]
 exact div_le_div_of_nonneg_right h (by positivity)
theorem area5_floor(hp:P.IsPrime)(hd:dim P=d):
  (14448/88024:ℚ)^d≤area5 P d:=by
 let D:=standard (Fin 5) Ω
 have hh:0<deg P D:=deg_positive hp.ne_top (standard_good ..) (standard_ample _ _)
 have h:1≤deg P D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol P (List.replicate (dim P) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) D) by omega)
 exact le_trans (le_mul_of_one_le_right (by positivity) h) (area5_standard hp hd)
theorem parts_count(hp:∀P∈I₀,P.IsPrime)(hd:∀P∈I₀,dim P=d)
  (hs:(∑P∈I₀,area5 P d)≤x):(I₀.card:ℚ)*(14448/88024:ℚ)^d≤x:=by
 simpa using (sum_le_sum (s:=I₀) fun i hi=>area5_floor (hp i hi) (hd i hi)).trans hs
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable{n p:ℕ}{j:σ}
/- AtlasPowerBase71 -/
section
def PowersFree(π:R →ₐ[K] S)(J:Ideal S)(n:ℕ)(j:σ):Prop:=
 ∀r:Fin n→R,(∑i,π (r i)*MvPolynomial.X j^i.val)∈J→ ∀i,π (r i)∈J
theorem PowersFree.indep(hp:PowersFree π (RingHom.ker δ) n j)
  (hm:Ratios θ)(h:δ.comp π=castTo θ L):
  LinearIndependent E (fun i:Fin n=>δ (MvPolynomial.X j)^i.val):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 choose a b hb ha using fun i=>hm (c i)
 let D:= ∏i,b i
 let f:=fun i=>a i * ∏j∈univ.erase i,b j
 have hn:θ D≠0:=by
  unfold D;rw[map_prod];exact prod_ne_zero_iff.mpr fun i _=>hb i
 have hh (i):θ (f i)=θ D*c i:=by
  have hx:b i*(∏j∈univ.erase i,b j)=D:=mul_prod_erase _ b (mem_univ _)
  rw[←ha i,←hx,map_mul]
  rw[map_mul]
  field_simp [hb i]
 have hv (i):δ (π (f i))=algebraMap E L (θ D*c i):=by
  rw[←hh,←AlgHom.comp_apply,h]
  rfl
 have ht:(∑i,π (f i)*MvPolynomial.X j^i.val)∈RingHom.ker δ:=by
  rw[RingHom.mem_ker,map_sum]
  simp only[Algebra.smul_def] at hc
  simp only[map_mul,hv,map_pow,mul_assoc]
  rw[←mul_sum]
  exact mul_eq_zero_of_right _ hc
 have hz:=RingHom.mem_ker.mp (hp f ht i)
 change δ (π (f i))=0 at hz
 rw[hv] at hz
 exact(mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E L).injective).mp hz)).resolve_left hn
theorem PowersFree.size(hp:PowersFree π (RingHom.ker δ) n j)
  (hm:Ratios θ)(h:δ.comp π=castTo θ L){m:ℕ}(he:n≤ m):
  n≤extensionSize E δ m:=by
 have:=((standard_good σ K).pow m).2
 let U := «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)
 have hu (i:Fin n):δ (MvPolynomial.X j)^i.val∈U:=by
  apply over_mem
  refine⟨MvPolynomial.X j^i.val,?_,map_pow δ _ _⟩
  change MvPolynomial.X j^i.val∈standard σ K^m
  rw[standard_pow,mem_restrictTotalDegree]
  exact((totalDegree_pow _ _).trans (by simpa using (i.isLt.le.trans he)))
 haveI:Module.Finite E U:=by unfold U;infer_instance
 simpa[extensionSize,U] using ((hp.indep hm h).codRestrict U hu).fintype_card_le_finrank
end
/- AtlasPowerFloor71 -/
section
variable[Infinite K]
theorem powers_projection(hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hd:dim (RingHom.ker δ)=dim (RingHom.ker θ))(hfree:PowersFree π (RingHom.ker δ) n j):
  ∃d:ℕ,n≤d∧ ∀l:List (Submodule K R),ProperList l →
   dim (RingHom.ker θ)≤l.length →
   mixed (RingHom.ker δ) (l.map (carry π))=(d:ℚ)*mixed (RingHom.ker θ) l:=by
 let I:=RingHom.ker θ
 let p:=List.replicate (dim I) (standard ι K)
 have hp:ProperList p:=ProperList.replicate (standard_good _ _) _
 have hq:dim (RingHom.ker θ)≤p.length:=(List.length_replicate ..).ge
 have hpos:0< mixed I p:=deg_positive (RingHom.ker_isPrime θ).ne_top
  (standard_good _ _) (standard_ample _ _)
 obtain⟨r,hr⟩:=horizontal hm h hp (hd.le.trans hq) hq
 refine⟨extensionSize E δ (r+n),hfree.size hm h (Nat.le_add_left ..),?_⟩
 intro l hl hd'
 obtain⟨s,hs⟩:=horizontal hm h hl (hd.le.trans hd') hd'
 have he:=(hr (r+n+s) (by omega)).symm.trans (hr (r+n) (Nat.le_add_right ..))
 rw[hs (r+n+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem projection_floor(hj:J.IsPrime)
  (π:R →ₐ[K] S)(hd:dim J=dim (J.comap π))(hfree:PowersFree π J n j):
  ∃d:ℕ,n≤d∧ ∀l:List (Submodule K R),ProperList l →
   dim (J.comap π)≤l.length →
   mixed J (l.map (carry π))=(d:ℚ)*mixed (J.comap π) l:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (S ⧸ J)
 let E:=FractionRing (R ⧸ I)
 let ψ:=(geomPoint J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal S=>Q.comap π) (ker_geomPoint J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(geomPoint J).comp π=castTo (geomPoint I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 have hh:=powers_projection (j:=j) (n:=n) (geom_ratios I) h (by rw[ker_geomPoint,ker_geomPoint];exact hd)
  (by rw[ker_geomPoint];exact hfree)
 rw[ker_geomPoint,ker_geomPoint] at hh
 exact hh
end
/- AtlasPowerTangent71 -/
section
theorem derivation_free[CharP K p](hp:J.IsPrime)(D:Derivation K S S)
  (hj:D (MvPolynomial.X j)∉J)(hπ:∀r,D (π r)=0)
  (hD:∀f∈J,D f∈J)(h:n≤p):PowersFree π J n j:=by
 induction n with
 | zero=>exact fun _ _ i=>Fin.elim0 i
 | succ n ih=>
  intro r hr i
  let x:=(MvPolynomial.X j:S)
  let g:Fin n→R:=fun i=>(i.succ.val:R)*r i.succ
  have he:D (∑i,π (r i)*x^i.val)=D x*(∑i,π (g i)*x^i.val):=by
   rw[Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,mul_one,hπ,zero_add,map_sum,mul_sum]
   apply sum_congr rfl
   intro b _
   rw[Derivation.leibniz,hπ,Derivation.leibniz_pow,smul_zero,add_zero,smul_eq_mul,
    nsmul_eq_mul,Fin.val_succ,Nat.add_sub_cancel]
   unfold g
   rw[map_mul,map_natCast,Fin.val_succ]
   ring
  have hm:=hD _ hr
  rw[he] at hm
  have ht:=ih (by omega) g ((hp.mem_or_mem hm).resolve_left hj)
  have hs (v:Fin n):π (r v.succ)∈J:=by
   have hn:(v.succ.val:K)≠0:=by
    rw[Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by simp) (v.succ.isLt.trans_le h)
   have hh:=ht v
   unfold g at hh
   rw[map_mul,map_natCast] at hh
   refine(hp.mem_or_mem hh).resolve_left ?_
   rw[←map_natCast (algebraMap K S)]
   exact fun hz=>hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
    ((isUnit_iff_ne_zero.mpr hn).map _))
  refine Fin.cases ?_ hs i
  rw[Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hr
  exact(J.add_mem_iff_left (J.sum_mem fun v _=>Ideal.mul_mem_right _ _ (hs v))).mp hr
theorem kills_rename{f:ι→σ}(D:Derivation K S S)
  (hx:∀i,D (MvPolynomial.X (f i))=0)(a:R):
  D (rename f a)=0:=by
 induction a using MvPolynomial.induction_on with
 | C c=>rw[rename_C];exact D.map_algebraMap _
 | add a b ha hb=>rw[map_add,map_add,ha,hb,add_zero]
 | mul_X a i ha=>rw[map_mul,rename_X,Derivation.leibniz,hx,ha,smul_zero,smul_zero,add_zero]
end
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
/- AtlasPowerJet71 -/
section
theorem one_free(h:¬ OneLight P)(hf:F∈P):pderiv 3 F∈P∧pderiv 4 F∈P:=
 ⟨Classical.byContradiction fun h'=>h ⟨F,hf,Or.inl h'⟩,Classical.byContradiction fun h'=>h ⟨F,hf,Or.inr h'⟩⟩
theorem seed_normal (hp : P.IsPrime) (h : ¬TwoLight P) :
    ∃ D : Derivation Ω R R, (∀ f ∈ P, D f ∈ P) ∧
      (∀ i, D (MvPolynomial.X (xSlot slots i)) = 0) ∧ ∃ j, D (MvPolynomial.X j) ∉ P := by
  by_cases hh : OneLight P
  · obtain ⟨F,hF,h'⟩ := hh
    let D : Derivation Ω R R := (pderiv 3 F) • pderiv 4 - (pderiv 4 F) • pderiv 3
    have he (i : Fin 5) : D (MvPolynomial.X i) = pderiv 3 F * pderiv 4 (MvPolynomial.X i : R) -
        pderiv 4 F * pderiv 3 (MvPolynomial.X i : R) := rfl
    refine ⟨D,fun f hf => Classical.byContradiction fun hn => h ⟨F,hF,f,hf,hn⟩,?_,?_⟩
    · intro i
      rw [he,pderiv_X_of_ne (show xSlot slots i ≠ 4 by fin_cases i <;> decide),
        pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),mul_zero,mul_zero,sub_zero]
    rcases h' with h'|h'
    · exact ⟨4,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (4:Fin 5) ≠ 3 by decide)]
                  simpa using h'⟩
    exact ⟨3,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (3:Fin 5) ≠ 4 by decide)]
                simpa using h'⟩
  refine ⟨pderiv 3,fun f hf => (one_free hh hf).1,fun i =>
    pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),3,?_⟩
  rw [pderiv_X_self]
  exact hp.one_notMem
theorem powers_jet(hp:P.IsPrime)(h:¬ TwoLight P):
  ∃j,PowersFree fromJet P p7000 j:=by
 let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
 obtain⟨D,hd,hv,j,hj⟩:=seed_normal hp h
 exact⟨j,derivation_free hp D hj (kills_rename D hv) hd le_rfl⟩
theorem jet_bound(hp:P.IsPrime)(h:¬ TwoLight P)(hd:dim P=dim (jetIdeal P)):
  (p7000:ℚ)*deg (jetIdeal P) jetBox ≤ deg P «Y» := by
 obtain⟨j,hj⟩:=powers_jet hp h
 obtain⟨a,ha,he⟩:=projection_floor hp fromJet hd hj
 have hh:=he _ (ProperList.replicate jet_box_good (dim P)) (by
  rw[List.length_replicate];exact hd.ge)
 rw [List.map_replicate,show carry fromJet jetBox = «Y» from jet_box_eq] at hh
 rw[deg,deg,hh,hd]
 exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deg_nonneg jet_box_good _)
end
/- AtlasPowerAxis71 -/
section
def jetMass(P:Ideal R):=deg (jetIdeal P) jetBox/88024^(dim (jetIdeal P))
theorem jetMass_nn(P:Ideal R):0≤jetMass P:=
 div_nonneg (deg_nonneg jet_box_good _) (by positivity)
theorem jetMass_top(hp:P.IsPrime)(hd:dim (jetIdeal P)=3):
  jetMass P=Dual.V:=by
 have hz:jetIdeal P= ⊥ := (prime_eq_of_dim (show(⊥ : Ideal JetRing).IsPrime from inferInstance)
  (hp.comap fromJet).ne_top bot_le (by rw[dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
 let V:=boxSpace threeSlots Ω 88021 28892 (rest orderBoth limits)
 have hn:V≠ ⊥ := by
  have he:(1:JetRing)∈V:=box_one threeSlots
  intro h
  rw[h,Submodule.mem_bot] at he
  exact one_ne_zero he
 obtain⟨d,q⟩:=data_exists (E:=threeSlots) (A:=rest orderBoth limits) MonomialOrder.lex
  (Fintype.card_fin 3) le_rfl hn le_rfl
 have he:d 0=spaceMass 3 (rest orderBoth limits):=q.volume
 rw[jetMass,hd,hz,jetBox,q.stage.dim_deg.2,he,base_mass]
 ring
theorem jet_wide : «Y» ≤ stageBox := by
 intro f hf
 obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
 apply(box_mem slots).mpr
 exact⟨h₁,h₂,fun i=>(h₃ i).trans (by fin_cases i<;>exact Nat.zero_le _)⟩
theorem jet_cost(hp:P.IsPrime)(h:¬TwoLight P)(hd:dim P=dim (jetIdeal P)):
  (p7000:ℚ)*jetMass P≤area5 P (dim P):=by
 have hh:=(jet_bound hp h hd).trans (deg_mono _ jet_good (padded_good ..) jet_wide)
 rw[area5,jetMass,←hd,←mul_div_assoc]
 exact div_le_div_of_nonneg_right hh (by positivity)
end
end Iris71.Certificate.Corridor.Section
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasCylinder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n i:ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable{P:Ideal (MvPolynomial (Fin (n+1)) k)}{F:MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable{I:Ideal (MvPolynomial (Fin n) k)}
variable{U:Submodule k (MvPolynomial (Fin n) k)}
section
abbrev incl(k:Type) [Field k] (n:ℕ):
  MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n+1)) k:=rename Fin.castSucc
def axes(I:Ideal B):A →ₐ[k] Polynomial (B ⧸ I):=
 (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k I)).comp (roll k n).toAlgHom
def cyl(I:Ideal B):=RingHom.ker (axes I)
def base(P:Ideal A):=P.comap (incl k n)
theorem axes_eq(f:A):axes I f=Polynomial.map (Ideal.Quotient.mk I) (roll k n f):=rfl
theorem cylinder_prime(hp:I.IsPrime):(cyl I).IsPrime:=RingHom.ker_isPrime _
theorem cylinder_mem(f:A):f∈cyl I↔ ∀i,(roll k n f).coeff i∈I:=by
 rw[cyl,RingHom.mem_ker,axes_eq,Polynomial.ext_iff]
 simp only[Polynomial.coeff_zero,Polynomial.coeff_map,Ideal.Quotient.eq_zero_iff_mem]
theorem cylinder_dim(hp:I.IsPrime):dim (cyl I)=dim I+1:=by
 have hs:Function.Surjective (axes I):=(Polynomial.map_surjective (Ideal.Quotient.mk I)
  Ideal.Quotient.mk_surjective).comp (roll k n).surjective
 have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ cyl I) (A':=Polynomial (B ⧸ I))
  (Ideal.quotientKerAlgEquivOfSurjective (f:=axes I) hs)
 rw [←trdeg_add_eq k (B ⧸ I) («A»:=Polynomial (B ⧸ I)),Polynomial.trdeg_of_isDomain,quotient_dimension hp,
  quotient_dimension (cylinder_prime hp)] at he
 exact_mod_cast he
theorem roll_X:roll k n (MvPolynomial.X (Fin.last n))=Polynomial.X:=by
 rw[roll_eq,rename_X,finRotate_last,finSuccEquiv_X_zero]
theorem cyl_le(P:Ideal A):cyl (base P)≤P:=by
 intro f hf
 have hh:=(cylinder_mem f).mp hf
 have he:f= ∑i∈(roll k n f).support,
   incl k n ((roll k n f).coeff i)*MvPolynomial.X (Fin.last n)^i:=by
  apply(roll k n).injective
  rw[map_sum]
  simp only[map_mul,map_pow,roll_X,incl,roll_rename]
  exact Polynomial.as_sum_support_C_mul_X_pow _
 rw[he]
 exact P.sum_mem (fun i _=>Ideal.mul_mem_right _ _ (hh i))
theorem base_step(hp:P.IsPrime):dim P≤dim (base P)+1:=
 (dim_anti (cyl_le P)).trans_eq (cylinder_dim (hp.comap (incl k n)))
theorem cylinder_of_dim(hp:P.IsPrime)(hd:dim (base P)<dim P):cyl (base P)=P:=
 prime_eq_of_dim (cylinder_prime (hp.comap _)) hp.ne_top (cyl_le P)
  (by rw[cylinder_dim (I:=base P) (hp.comap (incl k n))];exact hd)
end
section
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
/- AtlasCylinderCut71 -/
section
theorem axes_surj(I:Ideal B):Function.Surjective (axes I):=
 (Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
  (roll k n).surjective
theorem axes_t(I:Ideal B):axes I tₓ=Polynomial.X:=by
 rw[axes_eq,roll_X,Polynomial.map_X]
theorem axes_incl(I:Ideal B)(f:B):
  axes I (incl k n f)=Polynomial.C (Ideal.Quotient.mk I f):=by
 rw[axes_eq,incl,roll_rename,Polynomial.map_C]
theorem cyl_comap(I:Ideal B):base (cyl I)=I:=by
 ext f
 rw[base,Ideal.mem_comap,cyl,RingHom.mem_ker,axes_incl,Polynomial.C_eq_zero,
  Ideal.Quotient.eq_zero_iff_mem]
def atZero(I:Ideal B):A →ₐ[k] B ⧸ I:=
 ((Polynomial.aeval 0).restrictScalars k).comp (axes I)
theorem atZero_eq(I:Ideal B)(f:A):
  atZero I f=Polynomial.eval 0 (axes I f):=rfl
theorem atZero_comap(I:Ideal B):base (RingHom.ker (atZero I))=I:=by
 ext f
 rw[base,Ideal.mem_comap,RingHom.mem_ker,atZero_eq,axes_incl,
  Polynomial.eval_C,Ideal.Quotient.eq_zero_iff_mem]
theorem atZero_cut(I:Ideal B):cyl I⊔Ideal.span {tₓ}=RingHom.ker (atZero I):=by
 apply le_antisymm
 · apply sup_le
   · intro f hf
     have hh:axes I f=0:=hf
     rw[RingHom.mem_ker,atZero_eq,hh,Polynomial.eval_zero]
   rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,atZero_eq,axes_t,Polynomial.eval_X]
 intro f hf
 rw[RingHom.mem_ker,atZero_eq,←Polynomial.coeff_zero_eq_eval_zero] at hf
 obtain⟨g,hg⟩:=Polynomial.X_dvd_iff.mpr hf
 obtain⟨u,rfl⟩:=axes_surj I g
 have he:f-tₓ*u∈cyl I:=by
  rw[cyl,RingHom.mem_ker,map_sub,map_mul,axes_t,hg,sub_self]
 exact Submodule.mem_sup.mpr ⟨_,he,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩
theorem atZero_dim(hp:I.IsPrime):dim (RingHom.ker (atZero I))=dim I:=by
 have hs:Function.Surjective (atZero I):=by
  intro z
  obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact⟨incl k n y,by rw[atZero_eq,axes_incl,Polynomial.eval_C]⟩
 have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ RingHom.ker (atZero I)) (A':=B ⧸ I)
  (Ideal.quotientKerAlgEquivOfSurjective hs)
 rw[quotient_dimension (RingHom.ker_isPrime _),quotient_dimension hp] at he
 exact_mod_cast he
end
/- AtlasCylinderSize71 -/
section
variable[Infinite k]
variable{l:List (Submodule k (MvPolynomial (Fin n) k))}
def ray(k:Type)[Field k](n:ℕ):=varied k (MvPolynomial.X (Fin.last n):
 MvPolynomial (Fin (n+1)) k)
theorem cylinder_cut(hp:I.IsPrime)(hl:ProperList l)(hd:dim I≤l.length):
  mixed I l≤ mixed (cyl I) (ray k n :: l.map (carry (incl k n))):=by
 have ht:tₓ∉cyl I:=by
  rw[cyl,RingHom.mem_ker,axes_t]
  exact Polynomial.X_ne_zero
 have hh:NZ (cyl I) tₓ:=fun _ h=>((cylinder_prime hp).mem_or_mem h).resolve_left ht
 have h₀:ProperList (l.map (carry (incl k n))):=by
  intro B₀ h
  obtain⟨V,hV,rfl⟩:=List.mem_map.mp h
  exact carry_good _ (hl _ hV)
 have hx:=hh.mixed_cut h₀ (by rw[cylinder_dim hp,List.length_map];omega)
  (varied_good tₓ) (Submodule.subset_span (by simp))
 rw[atZero_cut] at hx
 apply le_trans _ hx
 obtain⟨a,ha,he⟩:=projection_degree (RingHom.ker_isPrime (atZero I)) (incl k n)
  ((atZero_dim hp).trans (congrArg dim (atZero_comap I).symm))
 have hv:=he l hl ((congrArg dim (atZero_comap I)).le.trans hd)
 change _=_*mixed (base (RingHom.ker (atZero I))) l at hv
 rw[atZero_comap] at hv
 rw[hv]
 exact le_mul_of_one_le_left (mixed_nonneg hl hd) (by exact_mod_cast (show 1≤a from ha))
theorem cylinder_bound(hp:P.IsPrime)(he:dim P=dim (base P)+1)
  (hl:ProperList l)(hd:dim (base P)≤l.length):
  mixed (base P) l≤ mixed P (ray k n :: l.map (carry (incl k n))):=by
 have h:=cylinder_cut (I:=base P) (hp.comap _) hl hd
 rwa[cylinder_of_dim hp (by omega)] at h
end
end
end Atlas71.Last
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
/- AtlasExtraSeed71 -/
section
abbrev Ring4:=MvPolynomial (Fin 4) Ω
def retainVar(i:Fin 5):Fin 4→Fin 5:= ![0,1,2,i]
def projectVar(i:Fin 5):Ring4 →ₐ[Ω] R:=rename (retainVar i)
def removeOne(i:Fin 5)(P:Ideal R):=P.comap (projectVar i)
def segment(i:Fin 5):=varied Ω (MvPolynomial.X i:R)
theorem projectVar_cast(i:Fin 5):
  (projectVar i).comp (incl Ω 3)=fromJet:=by
 ext j:1
 simp only[projectVar,incl,fromJet,AlgHom.comp_apply,MvPolynomial.rename_X]
 fin_cases j<;>rfl
theorem projectVar_s:projectVar 3=incl Ω 4:=by
 have he:retainVar 3=Fin.castSucc:=by funext i;fin_cases i<;>rfl
 rw[projectVar,he]
theorem first_base(P:Ideal R):removeOne 3 P=base (n:=4) P:=by
 rw[removeOne,projectVar_s];rfl
theorem extra_base(P:Ideal R)(i:Fin 5):base (n:=3) (removeOne i P)=jetIdeal P:=by
 ext f
 change (projectVar i).comp (incl Ω 3) f∈P↔fromJet f∈P
 rw[projectVar_cast]
theorem roll_project(f:Ring4):
  roll Ω 4 (projectVar 4 f)=Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 f):=by
 let h:=(roll Ω 4).toAlgHom.comp (projectVar 4)
 let h':=(Polynomial.mapAlgHom (incl Ω 3)).comp (roll Ω 3).toAlgHom
 have he:h=h':=by
  ext i:1
  change roll Ω 4 (projectVar 4 (MvPolynomial.X i)) =
   Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 (MvPolynomial.X i))
  induction i using Fin.lastCases with
  | last=>
   rw[projectVar,MvPolynomial.rename_X,roll_X,Polynomial.map_X]
   exact roll_X (n:=4)
  | cast i=>
   rw[projectVar,MvPolynomial.rename_X]
   have hh:retainVar 4 i.castSucc=i.castSucc.castSucc:=by fin_cases i<;>rfl
   rw[hh,←MvPolynomial.rename_X,roll_rename,←MvPolynomial.rename_X,roll_rename,Polynomial.map_C]
   rfl
 exact AlgHom.congr_fun he f
theorem extra_t(hp:P.IsPrime)(hd:dim (removeOne 3 P)<dim P):
  removeOne 4 P=cyl (n:=3) (jetIdeal P):=by
 rw[first_base] at hd
 have hc:=cylinder_of_dim (n:=4) hp hd
 ext f
 rw[removeOne,Ideal.mem_comap,cylinder_mem]
 conv_lhs=>rw[←hc]
 rw[cylinder_mem,roll_project]
 simp only[Polynomial.coeff_map,←extra_base P 3,first_base]
 rfl
theorem jet_steps(hp:P.IsPrime)(i:Fin 5):
  dim (jetIdeal P)≤dim (removeOne i P)∧dim (removeOne i P)≤dim (jetIdeal P)+1:=by
 have h:(removeOne i P).IsPrime:=hp.comap _
 rw[←extra_base P i]
 exact⟨dim_pullback _ h,base_step h⟩
theorem select_seed(hp:P.IsPrime)(hd:dim (jetIdeal P)<dim P):
  dim (removeOne 3 P)=dim (jetIdeal P)+1∨dim (removeOne 4 P)=dim (jetIdeal P)+1:=by
 by_cases he:dim (removeOne 3 P)<dim P
 · right;rw[extra_t hp he,cylinder_dim (I:=jetIdeal P) (hp.comap _)]
 exact Or.inl (le_antisymm (jet_steps hp 3).2 (by omega))
end
/- AtlasExtraPower71 -/
section
theorem carry_ray(i:Fin 5):
  carry (projectVar i) (ray Ω 3)=segment i:=by
 simp[carry,projectVar,ray,varied,segment,Submodule.map_span]
 rfl
theorem carry_jet(i:Fin 5):
  carry (projectVar i) (carry (incl Ω 3) jetBox) = «Y» := by
 have h : carry ((projectVar i).comp (incl Ω 3)) jetBox = «Y» := by
  rw[projectVar_cast];exact jet_box_eq
 rw[carry,carry,←Submodule.map_comp]
 exact h
theorem independent_seed(hp:P.IsPrime)(h:¬OneLight P)(hs:i₀=3∨i₀=4):
  ∃j,PowersFree (projectVar i₀) P p7000 j:=by
 let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
 rcases hs with rfl | rfl
 · exact⟨4,derivation_free hp (pderiv 4) (by rw[pderiv_X_self];exact hp.one_notMem)
    (kills_rename (f:=retainVar 3) _ (fun i=>pderiv_X_of_ne (by fin_cases i<;>decide)))
    (fun _ hf=>(one_free h hf).2) le_rfl⟩
 exact⟨3,derivation_free hp (pderiv 3) (by rw[pderiv_X_self];exact hp.one_notMem)
   (kills_rename (f:=retainVar 4) _ (fun i=>pderiv_X_of_ne (by fin_cases i<;>decide)))
   (fun _ hf=>(one_free h hf).1) le_rfl⟩
theorem seed_deg(hp:P.IsPrime)(he:dim P=dim (jetIdeal P)+1)
  (hd:dim P=dim (removeOne i₀ P))(hs:i₀=3∨i₀=4)
  (hn:n=1∨(n=p7000∧ ¬ OneLight P)):
  (n:ℚ)*deg (jetIdeal P) jetBox ≤ mixed P (segment i₀::List.replicate (dim (jetIdeal P)) «Y») := by
 have ha:∃a:ℕ,n≤a∧ ∀l:List (Submodule Ω Ring4),ProperList l →
   dim (removeOne i₀ P)≤l.length →
   mixed P (l.map (carry (projectVar i₀)))=(a:ℚ)*mixed (removeOne i₀ P) l:=by
  rcases hn with rfl | ⟨rfl,hn⟩
  · exact projection_degree hp (projectVar i₀) hd
  obtain⟨j,hj⟩:=independent_seed hp hn hs
  exact projection_floor hp _ hd hj
 obtain⟨a,ha,hm⟩:=ha
 have hp':(removeOne i₀ P).IsPrime:=hp.comap _
 have hc:=cylinder_bound (n:=3) hp' (by rw[extra_base,←hd,he])
  (ProperList.replicate jet_box_good (dim (jetIdeal P))) (by rw[extra_base,List.length_replicate])
 rw[extra_base,List.map_replicate] at hc
 have hm':=hm _ ((ProperList.replicate (carry_good (incl Ω 3) jet_box_good)
  (dim (jetIdeal P))).cons (varied_good (MvPolynomial.X (Fin.last 3):Ring4))) (by
   rw[List.length_cons,List.length_replicate,←hd,he])
 change mixed P ((ray Ω 3::List.replicate (dim (jetIdeal P))
  (carry (incl Ω 3) jetBox)).map (carry (projectVar i₀)))=_ at hm'
 rw[List.map_cons,List.map_replicate,carry_jet,carry_ray] at hm'
 rw[hm']
 exact mul_le_mul (Nat.cast_le.mpr ha) hc (deg_nonneg jet_box_good _) (by positivity)
end
/- AtlasExtraFloor71 -/
section
theorem jet_simplex(hk:k≤14448):standard (Fin 3) Ω^k≤jetBox:=by
 rw[standard_pow]
 intro f hf
 rw[MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
 rw[jetBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
 intro m hm
 have hh:=(Finset.sup_le_iff.mp hf) m hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three] at hh
 change m 0+m 1+m 2≤88024∧m 1+2*m 2≤28896∧_
 exact⟨by omega,by omega,fun i=>Fin.elim0 i⟩
theorem jetSimplex_power{J:Ideal JetRing}(h:standard (Fin 3) Ω^k≤jetBox):
  (k:ℚ)^dim J*deg J (standard (Fin 3) Ω)≤deg J jetBox:=by
 rw[←deg_pow (standard_good ..)]
 exact deg_mono _ ((standard_good ..).pow k) jet_box_good h
theorem jetMass_floor(hp:P.IsPrime):
  (14448/88024:ℚ)^dim (jetIdeal P)≤jetMass P:=by
 let D:=standard (Fin 3) Ω
 have hh:0<deg (jetIdeal P) D:=deg_positive
  (show(jetIdeal P).IsPrime from hp.comap _).ne_top (standard_good ..) (standard_ample _ _)
 have h:1≤deg (jetIdeal P) D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) by omega)
 have he:=jetSimplex_power (J:=jetIdeal P) (k:=14448) (jet_simplex le_rfl)
 rw[jetMass,div_pow]
 apply div_le_div_of_nonneg_right _ (by positivity)
 push_cast at he
 exact(le_mul_of_one_le_right (by positivity) h).trans he
theorem segment_wide(hk:k≤276800)(hs:i₀=3∨i₀=4):segment i₀^k≤ stageBox:=by
 have hb (f:R) (a:Fin 2→ℕ) (ha:∀i,a i≤Atlas71.Physical.Revised.limits i+1)
   (hf:f∈boxSpace slots Ω 0 0 a):f∈stageBox:=by
  obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
  apply(box_mem slots).mpr
  exact⟨h₁.trans (by decide),h₂.trans (by decide),fun i=>(h₃ i).trans (ha i)⟩
 rcases hs with rfl | rfl
 · rw[segment,←S_varied,S,seeds_pow]
   exact fun f hf=>hb f _ (by intro i;fin_cases i<;>simp[Atlas71.Physical.Revised.limits];omega) hf
 rw[segment,←T_varied,T,seeds_pow]
 exact fun f hf=>hb f _ (by intro i;fin_cases i<;>simp[Atlas71.Physical.Revised.limits];omega) hf
theorem segment_mass_aux(hk:k≤276800)(hs:i₀=3∨i₀=4)(hd:dim P=d+1):
  (k:ℚ)*mixed P (segment i₀::List.replicate d «Y») ≤ deg P stageBox := by
 have h₁:=ProperList.replicate jet_good d
 have h₂:Good (segment i₀):=varied_good _
 have h₃:Good stageBox:=padded_good ..
 have hv:=mixed_mono (I:=P) h₁ (by simp[hd]) (h₂.pow k) h₃ (segment_wide hk hs)
 rw[mixed_pow h₁ (by simp[hd]) h₂] at hv
 rw[deg,hd,List.replicate_succ]
 refine le_trans hv ?_
 have h₄:ProperList [stageBox]:=by simpa[ProperList] using h₃
 have hh:=replicate_mono (I:=P) (n:=d) h₄ (by simp[hd]) jet_good h₃ jet_wide
 rw[mixed_perm (h₁.cons h₃) (by simp[hd]) (List.perm_append_singleton _ _).symm,
   mixed_perm ((ProperList.replicate h₃ d).cons h₃) (by simp[hd]) (List.perm_append_singleton _ _).symm]
 exact hh
end
/- AtlasExtraLight71 -/
section
theorem seed_price(hp:P.IsPrime)(he:dim P=dim (jetIdeal P)+1)
  (hn:n=1∨(n=p7000∧ ¬ OneLight P)):
  Settlement.B*(n:ℚ)*jetMass P≤area5 P (dim P):=by
 have ha (i:Fin 5) (hs:i=3∨i=4) (hd:dim (removeOne i P)=dim (jetIdeal P)+1):
   Settlement.B*(n:ℚ)*jetMass P≤area5 P (dim P):=by
  have hh:=(mul_le_mul_of_nonneg_left (seed_deg hp he (he.trans hd.symm) hs hn)
   (show(0:ℚ)≤(276800:ℕ) by norm_num)).trans (segment_mass_aux (by decide:276800≤276800) hs he)
  push_cast at hh
  unfold Settlement.B jetMass area5
  rw[he,pow_succ]
  apply(le_div_iff₀ (by positivity)).mpr
  convert hh using 1
  field_simp
 rcases select_seed hp (by omega) with h|h
 · exact ha 3 (.inl rfl) h
 exact ha 4 (.inr rfl) h
/-- In dimension three there are two copies of the chosen segment in
the linear part of the expansion with one fixed jet factor. -/
private theorem twice_segment_aux(hu:Good U)(hv:Good V)(hd:dim P=3)
  (e : stageBox = «Y» * U^k * V^n) (hn : 276800 ≤ n) :
  (553600:ℚ) * mixed P [V,«Y»,«Y»] ≤ deg P stageBox := by
 have hw:Good stageBox:=padded_good ..
 have h₀:=mixed_mono (I:=P) (repeat_pair hw hw) hd.le jet_good hw jet_wide
 rw[deg,hd]
 refine le_trans ?_ h₀
 rw[e,full_seed jet_good (jet_good.mul (hu.pow k)) hv hd]
 have h₁:=mixed_nonneg (I:=P)
  ((repeat_pair (jet_good.mul (hu.pow k)) jet_good).cons (jet_good.mul (hu.pow k))) hd.le
 have h₂:=mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hv) hd.le
 have h₃:=mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hu) hd.le
 have h₄:=mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons jet_good) hd.le
 have h₅:(553600:ℚ)≤2*(n:ℚ):=by exact_mod_cast (show 553600≤2*n by omega)
 have he:=mixed_perm (I:=P) ((repeat_pair jet_good jet_good).cons hv) hd.le
  ((List.Perm.swap «Y» V [«Y»]).trans ((List.Perm.swap «Y» V []).cons «Y»))
 rw[he,mixed_plus (repeat_pair jet_good hv) hd.le jet_good hu]
 linarith only[h₁,mul_nonneg (sq_nonneg (n:ℚ)) h₂,
  mul_nonneg (show 0≤2*(n:ℚ) by positivity) (mul_nonneg (Nat.cast_nonneg k) h₃),
  mul_le_mul_of_nonneg_right h₅ h₄]
private theorem twice_segment(hs:i₀=3∨i₀=4)(hd:dim P=3):
  (553600:ℚ) * mixed P [segment i₀,«Y»,«Y»] ≤ deg P stageBox := by
 rcases hs with rfl | rfl
 · rw[segment,←S_varied]
   exact twice_segment_aux T_good S_good hd
    (show stageBox = «Y» * T^276800 * S^3120000 by rw [full_face,mul_right_comm]) (by decide)
 rw[segment,←T_varied]
 exact twice_segment_aux S_good T_good hd full_face (by decide)
theorem double_seed_price(hp:P.IsPrime)(hd:dim P=3)(hj:dim (jetIdeal P)=2)
  (hn:¬ OneLight P):
  2*Settlement.B*(p7000:ℚ)*jetMass P≤area5 P 3:=by
 have he:dim P=dim (jetIdeal P)+1:=by omega
 have ha (i:Fin 5) (hs:i=3∨i=4) (h:dim (removeOne i P)=dim (jetIdeal P)+1):
   2*Settlement.B*(p7000:ℚ)*jetMass P≤area5 P 3:=by
  have hs':=seed_deg hp he (he.trans h.symm) hs (.inr ⟨rfl,hn⟩)
  rw[hj] at hs'
  have h₁:=(mul_le_mul_of_nonneg_left hs' (show(0:ℚ)≤553600 by norm_num)).trans
   (twice_segment hs hd)
  rw[Settlement.B,jetMass,area5,hj]
  apply(le_div_iff₀ (by norm_num)).mpr
  convert h₁ using 1
  ring
 rcases select_seed hp (by omega) with h|h
 · exact ha 3 (.inl rfl) h
 exact ha 4 (.inr rfl) h
theorem jet_dimension(hp:P.IsPrime):
  dim (jetIdeal P)≤dim P∧dim P≤dim (jetIdeal P)+2:=by
 have hh:=base_step (n:=4) hp
 rw[←first_base] at hh
 exact⟨dim_pullback _ hp,by have:=(jet_steps hp 3).2;omega⟩
end
end Iris71.Certificate.Corridor.Section
end
end
end
