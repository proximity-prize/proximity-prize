import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.PeakLots7114
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgPeak:Motion:=
 ⟨3,(14875/1000),(179983597752/1332089297027),(95307986/24914673),(2677256016561/1332089297027),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1061/1000)⟩
def dgPeak:DualRate:=⟨1000000000000000000000,3825375753476676173915,2009817226620007093175,2154668918628656253043,24494532,9686054913552017,22587668,5981749139843208,1072072072072072072073,182710656965455190289,343813906404146902318,1061⟩
theorem okgPeak:dgPeak.Valid mgPeak 100000000 (1002473/866200):=by
 constructor<;>norm_num[dgPeak,mgPeak,rat]
def mhPeak:Motion:=
 ⟨4,(14875/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(3569674688748/1332089297027),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dhPeak:DualRate:=⟨1000000000000000000000,2948533260194212332748,2009817226620007093175,2154668918628656253043,31778780,7465843073512290,30116891,4486311854882406,1072072072072072072073,243614209287273587052,806897323427407471520,1000⟩
theorem okhPeak:dhPeak.Valid mhPeak 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dhPeak,mhPeak,rat]
def billPeak:Terms (14875/1000) where
 g:=mgPeak
 h:=mhPeak
 gl:=dgPeak
 hl:=dhPeak
 gc:=by constructor<;>norm_num[mgPeak,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mhPeak,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mgPeak]
 hm:=by norm_num[Projection.lens,mhPeak]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okgPeak using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mgPeak]
 hv:=by
  convert okhPeak using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mhPeak]
end Iris71.Certificate.Interval
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
def peakRates:DualRate:=Iris71.Certificate.Interval.dgPeak
structure PeakRecord where
 A:ℕ
 T:ℕ
 witnesses:ℕ→ Witness
def PeakRecord.checked(o:PeakRecord)(r:Range)(M W z:ℕ)(root:ℕ→ℕ):Bool:=
 peakRates.check S W o.A o.T &&
 decide (sumN r.n (fun i=>(o.witnesses i).x)<r.n*M) &&
 allN r.n (fun i=>(o.witnesses i).test r z o.A o.T (root i) i)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{E s d Q z:ℚ}{F:Motion}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{o:PeakRecord}{W y:ℕ}
structure PeakSource(N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ} (L:Layers (value M))
  (I:Finset ι)(w t v:ι→ℚ)(s d Q z:ℚ)(F:Motion):Prop where
 origin:baseProjection.TightSource N C F L I w t v
 lower:EitherPane N C L (value 215000) s d (value 170000) Q
 tag:TagShadow N C z (304/100)
 rate:peakRates.Valid F S (baseProjection.cutoff F)
theorem PeakRecord.bound(sv:WindowSurvey N G C E L)(h:Valid r s d Q z)
  (src:PeakSource N C L I w t v s d Q z F)(hZ:rankTest r.n S root=true)
  (hk:o.checked r M W y root=true):AtMass I w t (value W) (value y):=by
 intro J hJ hp hW
 by_contra! hy
 simp only[checked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hk
 obtain⟨⟨hs,hc⟩,hd⟩:=hk
 have hs₀:0<S:=by decide
 have hr:=DualRate.check.sound hs₀ src.rate hs
 have together:=sv.tightBase src.lower src.origin
 have hw:=fun i hi=>together.nonneg i (hJ hi)
 have hprice:=fun i hi=>together.price i (hJ hi)
 have bound (j:ℕ) (hj:j<r.n):
   L.Width (strip r.n j) (value (o.witnesses j).x):=by
  refine⟨rat_nonneg _ _,?_⟩
  intro i hi hh
  have hR:=(strip_nonneg _ _).trans_lt hh
  obtain⟨P,U,hP,ha,hf⟩:=together.layer J hJ hp i hi hR
  obtain⟨D,V,hD,hb,hg⟩:=sv.tightTag src.tag src.origin hJ hp hi hR
  refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
  · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
     (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.moving hr hw hW hprice)
  · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
     (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.moving hr hw hW hprice)
 have hl:=L.integrate h.count bound
 have hl':=rat_lt hs₀ hc
 rw[rat_sum] at hl'
 apply hl'.not_ge
 refine le_trans ?_ hl
 unfold value rat S
 push_cast
 exact le_of_eq (by ring)
end
section
open Auction
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
structure PeakComplete(r:Range) (M:ℕ) (root:ℕ→ℕ) (J:Rows):Prop where
 rank:rankTest r.n S root=true
 ends:J.z 0≤215000∧r.top<J.z (J.last+1)
 lines:Every (fun j=> ∃o:PeakRecord,o.checked r M (J.w j) (J.z (j+1)) root=true) (J.last+1)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{E s d Q z:ℚ}{F:Motion}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{J:Rows}{U B:ℕ}
theorem PeakComplete.ready(hc:PeakComplete r M root J)(sv:WindowSurvey N G C E L)
  (h:Valid r s d Q z)(src:PeakSource N C L I w t v s d Q z F):
  J.Ready S 215000 r.top I w t:=by
 refine⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide:0<S) hc.ends.2,?_⟩
 intro j hj
 obtain⟨o,ho⟩:=hc.lines.get j (Nat.lt_succ_of_le hj)
 exact PeakRecord.bound sv h src hc.rank ho
theorem PeakComplete.moment(hc:PeakComplete r M root J)(sv:WindowSurvey N G C E L)
  (h:Valid r s d Q z)(src:PeakSource N C L I w t v s d Q z F)
  (hm:Mass I w t (value 215000) (value r.top))(hB:pulse J U B=true):
  (∑a∈I,w a*max 0 (value U-t a))≤Auction.budget B:=by
 have hb:0≤Auction.budget B:=by unfold Auction.budget;positivity
 apply Grid.moment (hc.ready sv h src) hm hb
 intro j hj
 have hx:J.w j*(U-J.z j)≤B:=
  of_decide_eq_true (allN_eq.mp hB j (Nat.lt_succ_of_le hj))
 change value (J.w j)*max 0 (value U-value (J.z j))≤Auction.budget B
 unfold value
 rcases le_total U (J.z j) with hle|hle
 · rw[max_eq_left (sub_nonpos.mpr ((rat_le (by decide:0<100000000)).mpr hle)),mul_zero]
   exact hb
 · rw[max_eq_right (sub_nonneg.mpr ((rat_le (by decide:0<100000000)).mpr hle)), ←rat_sub hle]
   have hc':=(Nat.cast_le (α:=ℚ)).mpr hx
   unfold rat Auction.budget
   push_cast at hc' ⊢
   linarith only[hc']
end
end Iris71.Certificate.Corridor.ExtraJet
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Finset Iris71.Geo Iris71.Certificate.Data
variable{ι:Type}{pool:Finset ι}{w t:ι→ℚ}
variable{M k:ℕ}{E:ℚ}{i:Bin}{L:Layers (value M)}
variable{a:Interval.Terms E}
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
def peakLimitTest(M:ℕ)(i:Bin)(a:Interval.Terms E)(r:CoarseRows):Bool:=
 decide (i.hi≤8420∧M≤100000000∧r.w r.last≤153200000000) &&
  r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
   (unbounded 1024 100000000) cumU cumV
def PeakLimits(M:ℕ)(a:Interval.Terms E):Prop:=
 ∀i∈(bp0 :: peakLane), ∃r,peakLimitTest M i a r=true
theorem PeakLimits.prices(h:PeakLimits M a)(hi:i∈(bp0 :: peakLane)):rat 200 i.hi≤421/10:=by
 obtain⟨_,h⟩:=h i hi
 have u:=(of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
 exact((rat_le (by decide:0<200)).mpr u).trans (by norm_num[rat])
theorem PeakLimits.bound(h:PeakLimits M a)(hi:i∈(bp0 :: peakLane))
  (h₀:CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
  (ht:∀P∈pool,t P≤value i.stop):(∑P∈pool,w P)≤1532:=by
 obtain⟨r,hr⟩:=h i hi
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hr
 obtain⟨_,hm,hf⟩:=of_decide_eq_true hc
 have he:a.g.E*a.g.V=E*Dual.V:=by rw[a.gc.heavy,a.gc.volume]
 rw[←he] at h₀
 have hl:value M≤1:=(Dual.val_le.mpr hm).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hg:=CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
 have hu:=(Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
 rw[filter_true_of_mem ht] at hu
 exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num[Dual.val,Dual.unit,rat]))
def peakBand(i:Bin)(T r p:ℕ):CoarseRows:=
 ⟨⟨0,fun _=>153200000000,fun b=>if b=0 then 215000 else i.stop+1⟩,
  fun _=>T,fun _=>r,fun _=>p⟩
def atPeak(i:Bin):CoarseRows:=
 if i.lo=0 then peakBand i 3622004 10070394 10183008158068882 else
 if i.lo=1250 then peakBand i 3622004 9675336 10092879343103842 else
 if i.lo=2602 then peakBand i 3622004 9574123 10145297271467778 else
 if i.lo=4072 then peakBand i 3622004 9199612 10149522445544898 else
 if i.lo=4832 then peakBand i 3622004 8688310 10066690780015554 else
 if i.lo=5067 then peakBand i 3622004 8710716 10125784161299410 else
 if i.lo=5190 then peakBand i 3622004 8569972 10099060874783538 else
 if i.lo=5294 then peakBand i 3622004 8449261 10073621783489202 else
 if i.lo=5408 then peakBand i 3622004 8468312 10111791157848770 else
 if i.lo=5504 then peakBand i 3622004 8342388 10086890011208242 else
 if i.lo=5544 then peakBand i 3622004 8285888 10075390236273138 else
 if i.lo=5591 then peakBand i 3622004 8332797 10110038811191842 else
 if i.lo=5640 then peakBand i 3622004 8262805 10095874009049554 else
 if i.lo=5693 then peakBand i 3622004 8183409 10080654792436082 else
 if i.lo=5738 then peakBand i 3622004 8116849 10070889110546706 else
 if i.lo=5788 then peakBand i 3622004 8147027 10098386564917570 else
 if i.lo=5830 then peakBand i 3622004 8131409 10110585345780002 else
 if i.lo=5878 then peakBand i 3622004 8052657 10095177150605506 else
 if i.lo=5936 then peakBand i 3622004 7954405 10077270358206530 else
 if i.lo=5997 then peakBand i 3622004 7935524 10096345381709858 else
 if i.lo=6066 then peakBand i 3622004 7807097 10073911693780850 else
 if i.lo=6137 then peakBand i 3622004 7774088 10094701482977090 else
 if i.lo=6216 then peakBand i 3622004 7687488 10100715510933186 else
 if i.lo=6270 then peakBand i 3622004 7560170 10080446486521346 else
 if i.lo=6297 then peakBand i 3622004 7561791 10097797080655378 else
 if i.lo=6331 then peakBand i 3622004 7464034 10084199214196082 else
 if i.lo=6379 then peakBand i 3622004 7362318 10075674777855186 else
 if i.lo=6404 then peakBand i 3622004 7345211 10086254356047026 else
 if i.lo=6424 then peakBand i 3622004 7283042 10075790741972050 else
 if i.lo=6463 then peakBand i 3622004 7260201 10094160317096994 else
 if i.lo=6554 then peakBand i 3622004 7080294 10087300180583154 else
 if i.lo=6658 then peakBand i 3622004 6836385 10088744363335970 else
 if i.lo=6769 then peakBand i 3622004 6424548 10056272263093714 else
 if i.lo=6883 then peakBand i 3622004 6006832 10038937775086066 else
 if i.lo=6999 then peakBand i 3622004 6045585 10057196754803282 else
 if i.lo=7115 then peakBand i 3622004 6084842 10075633975663282 else
 if i.lo=7240 then peakBand i 3622004 6133203 10096056545155890 else
 if i.lo=7293 then peakBand i 3622004 6159117 10107701275237234 else
 if i.lo=7351 then peakBand i 3622004 6182338 10119834557848482 else
 if i.lo=7443 then peakBand i 3622004 6226350 10138491895782418 else
 peakBand i 0 0 0
theorem peak_limits:PeakLimits 11168834 Interval.billPeak:=by
 have h:(bp0::peakLane).all (fun i=>peakLimitTest 11168834 i Interval.billPeak (atPeak i))=true:=by decide+kernel
 exact fun i hi=>⟨atPeak i,List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
open Auction
variable{τ:ℚ}{M G k f:ℕ}{L:Layers (value M)}{J P:Ideal R}
variable{a:Certificate.Interval.Terms E}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
theorem peak_heights(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a):
  (∑P∈sponsors N C i Δ cut,posted firstProjection E P)≤1532 ∧
  (∑P∈sponsors N C i Δ cut,posted secondProjection E P)≤1532:=by
 have reg:=q.register E (fun _=> .base) s.located.gap
 exact⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
   s.survey.left reg.first (fun P hp he=>(reg.idle P hp he).2.1)) reg.stop,
  h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
   s.survey.right reg.second (fun P hp he=>(reg.idle P hp he).2.2)) reg.stop⟩
theorem peak_child_adjustments(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a)(hm:E≤20):
  (∑A∈kids Δ cut,adjustment N C i A)≤2105000000000 +
   lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A)):=by
 let R:=kids Δ cut
 have hx:q.children.due secondProjection E≤421/10:=by
  let c:=q.children
  have u:c.due secondProjection E<rat 200 i.hi:=
   s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop
  exact u.le.trans (h.prices s.located.row)
 have he:=s.survey.scale.large
 have ht (A) (ha:A∈R):=(seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
 unfold lineBill curvePart
 rw[sum_filter]
 apply le_trans _ (add_le_add
  (show 50000000000*q.children.due secondProjection E≤2105000000000 by linarith only[hx]) le_rfl)
 unfold Children.due
 rw[mul_sum]
 change (∑A∈R,adjustment N C i A) ≤
  (∑A∈R,50000000000*secondProjection.payment E (value 170000)
   (closeTime i N C (seating N C i A)-value 215000) A (rankKid A))+_
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro A ha
 have hc:=(q.kid ha).2.2.2
 unfold adjustment
 by_cases hf:rankKid A=1
 · rw[if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
   exact sheet_charge ((hc.resolve_left (fun z=>by have:=z.1;omega)).2) he hm (ht A ha)
 rw[if_neg hf,if_pos hf]
 exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
  (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))
theorem peak_sum_charged(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a)(hm:E≤20):
  (∑P∈sponsors N C i Δ cut,chargedAt N C i E Δ cut P) ≤
   lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A))+965/1000*Settlement.scale:=by
 have seats:∀A∈kids Δ cut,seating N C i A∈sponsors N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
 unfold chargedAt reserveAt mine
 rw[sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
 obtain⟨h₁,h₂⟩:=q.peak_heights s h
 unfold Settlement.scale
 linarith only[h₁,h₂,q.peak_child_adjustments s h hm]
theorem peak_net_total(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a)(hm:E≤20)(pick:Ideal R→Family):
  (Δ.card:ℚ) ≤
   (∑P∈sponsors N C i Δ cut,(registerRow N C i E Δ cut pick P).N)*Settlement.scale +
   (lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A))+965/1000*Settlement.scale):=by
 apply le_trans _ (add_le_add le_rfl (q.peak_sum_charged s h hm))
 rw[←q.count_bags,Finset.sum_mul,←sum_add_distrib]
 exact sum_le_sum fun P hp=>netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
