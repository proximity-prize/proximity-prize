import ProximityPrize.SubmissionLower.RevisedWave
import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.QuinticSequence
import ProximityPrize.SubmissionLower.QuinticPanel1N1
import ProximityPrize.SubmissionLower.QuinticCut1N1
import ProximityPrize.SubmissionLower.QuinticCut1N2
import ProximityPrize.SubmissionLower.QuinticCut2N0
import ProximityPrize.SubmissionLower.QuinticCut2N1
import ProximityPrize.SubmissionLower.QuinticCut3N0
import ProximityPrize.SubmissionLower.QuinticCut3N1
import ProximityPrize.SubmissionLower.QuinticCut3N2
import ProximityPrize.SubmissionLower.QuinticCut4N0
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.RevisedEnrol
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 58000
set_option maxHeartbeats 300000000
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Iris71.Certificate.Data
variable{M G C k:ℕ}{E:ℚ}{D D':Interval.Terms E}{L:Layers (value M)}{i j:Bin}
variable{F:Motion}{mode d limit:ℕ}{xx rt pt:ℕ→ℕ}{cut:ℚ}{r:Sequence72}{cfg:DualRate}
variable{ι:Type}{I:Finset ι}{w t N':ι→ℚ}
theorem span_limits(hi:i.check=true):
  0< i.gap∧0< i.stop-215000∧i.stop-215000≤ i.gap:=by
 obtain⟨hs,hδ,ht,hu⟩:=clock_range hi
 refine⟨?_,?_,Dual.val_le.mp (ht.trans hu)⟩
 · by_contra! h
   rw[show i.gap=0 by omega] at hs
   norm_num[value,rat] at hs
 by_contra! h
 rw[show i.stop-215000=0 by omega] at hδ
 norm_num[value,rat] at hδ
theorem expanded{p:WindowRows}{N:Net Ω (Fin 5)}{cost:ℕ→ℕ→ Prop}{l:List Bin}
  (sv:WindowSurvey N G C E L)(loc:Located N C L cost l i j)
  (hc:p.clock i M=true):PayTable L 8192 100000000 (maxClock i (p.cap i)):=by
 have hq:ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo):=
  fun a ha hr hz=>EitherPane.row loc.lower sv.left sv.right a ha hr hz
 obtain⟨hs,hδ,hδs⟩:=span_limits loc.valid
 unfold WindowRows.clock at hc
 unfold maxClock WindowRows.cap
 by_cases hlo:i.lo=0
 · rw[ite_eq_left hlo] at hc ⊢
   have ha:M≤100000000:=of_decide_eq_true hc
   apply PayTable.free Dp Dp
   exact(Dual.val_le.mpr ha).trans (by norm_num[Dual.val,Dual.unit,rat])
 simp only[hlo,if_false] at hc ⊢
 apply Ribbon.Store.stretch_table
 · simp only[clockTable,Bool.and_eq_true] at hc
   exact hc.1
 intro a ha
 have e:=clockTable.sound fourthRoots twoThirdsValid hs hδ hδs
  Dp Dp hc ha
 have w:=hq.width (rat_nonneg _ _) (rat_pos Dp hs)
  (rat_pos Dp hδ) ((rat_le Dp).mpr hδs) (rat_pos Dp Dp)
  (rat_pos Dp (Nat.pos_of_ne_zero hlo)) le_rfl (strip_nonneg _ _) e
 rw[add_sub_cancel] at w
 exact w
theorem Trail.ready{v:Trail}{p:Sheet}{u:Span→ℕ}{factor:ℕ}
  (H:F.Timed cut mode L I w t N' (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo))
  (hD:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hX:PayTable L 8192 100000000 (maxClock i xx))
  (hi:i.check=true)(hC:cfg.Valid F 100000000 cut)
  (ok:r.checked i cfg=true)(cap:(∑l∈I,w l)≤value limit)
  (audit:v.test i M d u factor cfg rt pt xx p=true)
  (paths:v.timed cfg r limit=true):r.toRows.Ready 100000000 215000 i.stop I w t:=by
 have hs₀:0<100000000:=by decide
 apply Rows.ready hs₀ ok
 intro b hb _
 by_cases hh:r.w b≤limit
 · have h:=allN_eq.mp paths b (Nat.lt_succ_of_le hb)
   rw[ite_eq_left hh] at h
   obtain⟨hs,hδ,hδs⟩:=span_limits hi
   simp only[Trail.test,Bool.and_eq_true] at audit
   exact Ribbon.Store.pay (m:=config i d) H hD hs hδ hδs hR hX hC audit.1 h
 intro J hJ _ hw
 have hu:(∑l∈J,w l)≤ ∑l∈I,w l:=
  sum_le_sum_of_subset_of_nonneg hJ (fun l hl _=>H.nonneg l hl)
 exact(hh ((rat_le hs₀).mp (hw.trans (hu.trans cap)))).elim
variable{N:Net Ω (Fin 5)}{pool:Finset (Ideal R)}{row:Ideal R→Dual.Entry}{b:Ideal R→Bool}
variable{cost:ℕ→ℕ→ Prop}{l:List Bin}{d₀:Docket}
theorem Stamped.receipt{sheet:Sheet}(h:Stamped k M i sheet D D' d₀)(ok:d₀.ok k M i D=true)
  (cert:Limits M k D)(hi:i∈Settlement.lane k)
  (sv:WindowSurvey N G C E L)(loc:Located N C L cost l i j)
  (src:FourSources D N C L i pool row)(reg:Register N C E i pool b row)
  (a:Lot)(ha:a∈(fees k i).lots)(hs:WindowRows.serves k i a.slot=false):
  GridBound pool row a:=by
 obtain⟨u,hu⟩:=h
 simp only[Bundle72.test,Bool.and_eq_true] at hu
 obtain⟨⟨⟨⟨⟨⟨_,_⟩,g⟩,h⟩,_⟩,tg⟩,th⟩:=hu
 simp only[Docket.ok,Bool.and_eq_true] at ok
 obtain⟨⟨⟨hc,hg⟩,hh⟩,hfees⟩:=ok
 have cap:=total_gh cert hi sv src reg
 have paid:=expanded (p:=d₀.parcel) sv loc hc
 have good:a.affords (d₀.get a.slot).toRows=true:=by
  have he:=List.all_eq_true.mp hfees a ha
  simpa only[hs,Bool.false_eq_true,if_false] using he
 have need:Docket.needed k i a.slot=true:=by
  unfold Docket.needed
  rw[hs,Bool.and_eq_true,List.any_eq_true]
  exact⟨rfl,a,ha,by simp⟩
 refine⟨(d₀.get a.slot).last,fun j=>value ((d₀.get a.slot).w j),
  fun j=>value ((d₀.get a.slot).z j),value 215000,value i.stop,?_,?_,Lot.cost good⟩
 · match he:a.slot with
   | 0=>
    rw[he] at need
    rw[ite_eq_left need] at hg
    rw[ite_eq_left need] at tg
    exact Trail.ready src.jet rfl Ribbon.Store.cubic paid loc.valid D.gv hg cap.1 g tg
   | 1=>
    rw[he] at need
    rw[ite_eq_left need] at hh
    rw[ite_eq_left need] at th
    exact Trail.ready src.plane rfl Ribbon.Store.quartic paid loc.valid D.hv hh cap.2 h th
   | s+2=>
    rw[he] at hs
    contradiction
 refine⟨?_,reg.time,reg.stop⟩
 match a.slot with
 | 0=>exact src.jet.nonneg
 | 1=>exact src.plane.nonneg
 | 2=>exact src.B.nonneg
 | _+3=>exact src.J.nonneg
def Bundle72.Lane(k M:ℕ){E:ℚ}(a b:Interval.Terms E)(l:List Bin):=
 ∀i∈l,Stamped k M i (venue k i).sheet a b (book72 k i)
theorem Bundle72.cons(h:Stamped k M i (venue k i).sheet D D' (book72 k i))
  (t:Lane k M D D' l):Lane k M D D' (i::l):=by
 intro u hu
 rcases List.mem_cons.mp hu with rfl|hu
 · exact h
 exact t u hu
set_option maxHeartbeats 40000000
theorem bills0:Bundle72.Lane 0 11912438 Interval.bill0 Interval.highBill0 (Settlement.lane 0):=
 fun _ h=>by simp[Settlement.lane] at h
theorem bills1:Bundle72.Lane 1 12176043 Interval.bill1 Interval.highBill1 (Settlement.lane 1):=
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_0) nr6s <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_1) nr6t <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_2) nr6x <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_3) nr6y <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_4) nr6z <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_5) nr6A <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_6) nr6B <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_7) nr6C <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_8) nr6D <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_9) nr6E <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_10) nr6u <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_11) nr6v <|
 Bundle72.cons (k:=1) (M:=12176043) (D:=Interval.bill1) (D':=Interval.highBill1) (i:=b1_12) nr6w <|
 fun u hu=>by simp at hu
theorem bills2:Bundle72.Lane 2 12559854 Interval.bill2 Interval.highBill2 (Settlement.lane 2):=
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_0) nr6F <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_1) nr6G <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_2) nr6I <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_3) nr6J <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_4) nr6K <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_5) nr6L <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_6) nr6M <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_7) nr6N <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_8) nr6O <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_9) nr6P <|
 Bundle72.cons (k:=2) (M:=12559854) (D:=Interval.bill2) (D':=Interval.highBill2) (i:=b2_10) nr6H <|
 fun u hu=>by simp at hu
theorem bills3:Bundle72.Lane 3 12113000 Interval.bill3 Interval.highBill3 (Settlement.lane 3):=
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_0) nr6Q <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_1) nr6R <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_2) nr6V <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_3) nr6W <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_4) nr6X <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_5) nr6Y <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_6) nr6Z <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_7) nr60 <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_8) nr61 <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_9) nr62 <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_10) nr6S <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_11) nr6T <|
 Bundle72.cons (k:=3) (M:=12113000) (D:=Interval.bill3) (D':=Interval.highBill3) (i:=b3_12) nr6U <|
 fun u hu=>by simp at hu
theorem bills4:Bundle72.Lane 4 13706000 Interval.bill4 Interval.highBill4 (Settlement.lane 4):=
 Bundle72.cons (k:=4) (M:=13706000) (D:=Interval.bill4) (D':=Interval.highBill4) (i:=b4_0) nr63 <|
 fun u hu=>by simp[lane4] at hu
end Iris71.Certificate.Corridor.Auction
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000
namespace Iris71.Certificate.Corridor.Auction
theorem schedule0:WindowRows.Scheduled 0 11912438 Interval.bill0 (Settlement.lane 0):=
 fun _ h=>by simp[Settlement.lane] at h
theorem schedule1:WindowRows.Scheduled 1 12176043 Interval.bill1 (Settlement.lane 1):=
 WindowRows.cons nB2H <|
 WindowRows.cons nB2I <|
 WindowRows.cons nB2M <|
 WindowRows.cons nB2N <|
 WindowRows.cons nB2O <|
 WindowRows.cons nB2P <|
 WindowRows.cons nB2Q <|
 WindowRows.cons nB2R <|
 WindowRows.cons nB2S <|
 WindowRows.cons nB2T <|
 WindowRows.cons nB2J <|
 WindowRows.cons nB2K <|
 WindowRows.cons nB2L <|
 WindowRows.empty
theorem schedule2:WindowRows.Scheduled 2 12559854 Interval.bill2 (Settlement.lane 2):=
 WindowRows.cons nB2U <|
 WindowRows.cons nB2V <|
 WindowRows.cons nB2X <|
 WindowRows.cons nB2Y <|
 WindowRows.cons nB2Z <|
 WindowRows.cons nB20 <|
 WindowRows.cons nB21 <|
 WindowRows.cons nB22 <|
 WindowRows.cons nB23 <|
 WindowRows.cons nB24 <|
 WindowRows.cons nB2W <|
 WindowRows.empty
theorem schedule3:WindowRows.Scheduled 3 12113000 Interval.bill3 (Settlement.lane 3):=
 WindowRows.cons nB25 <|
 WindowRows.cons nB26 <|
 WindowRows.cons nB3a <|
 WindowRows.cons nB3b <|
 WindowRows.cons nB3c <|
 WindowRows.cons nB3d <|
 WindowRows.cons nB3e <|
 WindowRows.cons nB3f <|
 WindowRows.cons nB3g <|
 WindowRows.cons nB3h <|
 WindowRows.cons nB27 <|
 WindowRows.cons nB28 <|
 WindowRows.cons nB29 <|
 WindowRows.empty
theorem schedule4:WindowRows.Scheduled 4 13706000 Interval.bill4 (Settlement.lane 4):=
 WindowRows.cons nB3i <|
 WindowRows.empty
end Iris71.Certificate.Corridor.Auction
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Auction Settlement
open scoped Classical
variable{G C:ℕ}{N:Net Ω (Fin 5)}{rows:Layers (value 11912438)}
variable{pool:Finset (Ideal R)}{row:Ideal R→Dual.Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{fees:ℕ→ℕ→ Prop}{rng:Range}
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
theorem trim0(reg:Register N C (15959/1000) i pool b row)
  (sv:WindowSurvey N G C (15959/1000) rows)
  (loc:Located N C rows fees (lane 0) i j)
  (src:FourSources Interval.bill0 N C rows i pool row)
  (t:TagShadow N C (value (j.gap+215100)) (304/100))(a:Lot):
  a.Trim (group 0 i) pool row:=by
 have h:=loc.row
 simp[lane] at h
end Iris71.Certificate.Corridor.ExtraJet
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open scoped Classical
variable{N:Net Ω (Fin 5)}{C M G h k d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
/-- A single fixed form can occur at several parents. Their assigned sets
    are disjoint, so the fixed-form estimate is paid only once. -/
theorem Regular.invoices(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(ht:264940000000000000=Γ.card)(hh:Span72 h)
  (choice:(h≤1434∧d=76142)∨(h≤1747∧d=76770)∨(h≤5547∧d=84370))
  (a:Motion)(hl:a.L≤11)(ha:trimRate d≤a.A*Settlement.scale)
  (E:ℚ)(pick:Ideal R→Dual.Family):
  Lens.Invoices a (sponsors N C i Δ cut) id (fun P=>(registerRow N C i E Δ cut pick P).N):=by
 intro F hp hf _ hc U _ hu
 let map₀:=home N C i cut
 let B:=U.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (fiber_mem.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.sponsors_on (P:=P) x he F (hu P hP)
 have cost:(B.card:ℚ)≤trimRate d*staticFee slots F^3:=by
  obtain⟨D,hD,rfl,hw⟩:=static_choice p ht choice
  obtain⟨f,rfl⟩:=hf.of_jet
  exact static_jet hD hb hw (hc.trans_le hl) hp p hh hz
 have size:(∑P∈U,(registerRow N C i E Δ cut pick P).N)≤(B.card:ℚ)/Settlement.scale:=by
  unfold B map₀
  rw[card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>netSamples_le _ _
 apply size.trans
 apply(div_le_iff₀ Settlement.Frame.scale_pos).mpr
 exact cost.trans (by
  rw[mul_right_comm a.A]
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg (area_pos ..) _))
/-- For a nonzero, used direction the parent must pass its projection test. -/
structure ActiveDirections{E:ℚ} (a:Certificate.Interval.Terms E)
  (pool:Finset (Ideal R))(r:Ideal R→Dual.Entry):Prop where
 base:∀P∈pool,(r P).g≠0 →
  baseProjection.Screen a.g P∧a.g.f*(r P).g≤(r P).N
 projected:∀P∈pool,(r P).h≠0 →
  firstProjection.lens.Screen a.h P∧a.h.f*(r P).h≤(r P).N
structure Pricing(h M slope k:ℕ) where
 terms:Certificate.Interval.Terms (slope/1000)
 strong:Certificate.Interval.Terms (slope/1000)
 weakGOne:terms.g.gain=1000/1000
 weakHOne:terms.h.gain=1000/1000
 strongGOne:strong.g.gain=1000/1000
 strongHOne:strong.h.gain=1000/1000
 stamped:Auction.Bundle72.Lane k M terms strong (Settlement.lane k)
 early:strong.g.Y=topRate∧strong.h.Y=halfTop ∧
  strong.g.f=3/100∧strong.h.f=303/10000∧strong.g.A=terms.g.A∧strong.g.L=terms.g.L
 gates:terms.g.Y=95307986/24914673∧terms.h.Y=3389035031273/1149396914400
 ratios:terms.g.f=3/100∧terms.h.f=303/10000
 limits:Auction.Limits M k terms
 booked:Auction.WindowRows.Scheduled k M terms (Settlement.lane k)
 ordered:∀i∈Settlement.lane k,(Auction.book72 k i).ok k M i terms=true
 limit:terms.g.L≤11
 bound:∃d,((h≤1434∧d=76142)∨(h≤1747∧d=76770)∨(h≤5547∧d=84370)) ∧
  trimRate d≤terms.g.A*Settlement.scale
 trim:∀{N:Net Ω (Fin 5)} {C G:ℕ} {rows:Layers (value M)} {i j:Bin}
  {fees:ℕ→ℕ→ Prop}{pool:Finset (Ideal R)}{row:Ideal R→Dual.Entry},
  Register N C (slope/1000) i pool isAxis row →
  WindowSurvey N G C (slope/1000) rows →
  Located N C rows fees (Settlement.lane k) i j →
  FourSources terms N C rows i pool row →
  TagShadow N C (gateTime j) (304/100) →
  ∀a:Auction.Lot,a.Trim (Auction.group k i) pool row
end Iris71.Certificate.Corridor.Section
end
section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Ruling.Tuned
open Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g:Decoders}{w:K}{t:Finset K}{h m:ℕ}
variable{N:Net Ω (Fin 5)}{rows:Layers (Dual.val (panel h m).mass)}{i j:Iris71.Certificate.Corridor.Bin}
def naH0(h m:ℕ)(hh:h≤5547):
  Section.Pricing h (panel h m).mass (panel h m).slope (band h m):=by
 unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
 split_ifs
 · refine⟨Interval.bill0,Interval.highBill0,rfl,rfl,rfl,rfl,Iris71.Certificate.Corridor.Auction.bills0,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,limits0,schedule0,ordered0,by norm_num[Interval.bill0,Interval.mg0], ?_, ?_⟩
   · refine⟨76142,Or.inl ⟨by omega,rfl⟩, ?_⟩
     norm_num[trimRate,Dual.V,Interval.bill0,Interval.mg0,Settlement.scale]
   intro _ _ _ _ _ _ _ _ _ reg sv loc src tag a
   exact ExtraJet.trim0 reg sv loc src tag a
 · refine⟨Interval.bill1,Interval.highBill1,rfl,rfl,rfl,rfl,Iris71.Certificate.Corridor.Auction.bills1,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,limits1,schedule1,ordered1,by norm_num[Interval.bill1,Interval.mg1], ?_, ?_⟩
   · refine⟨76142,Or.inl ⟨by omega,rfl⟩, ?_⟩
     norm_num[trimRate,Dual.V,Interval.bill1,Interval.mg1,Settlement.scale]
   intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
   simp[group,quota] at hq
 · refine⟨Interval.bill2,Interval.highBill2,rfl,rfl,rfl,rfl,Iris71.Certificate.Corridor.Auction.bills2,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,limits2,schedule2,ordered2,by norm_num[Interval.bill2,Interval.mg2], ?_, ?_⟩
   · refine⟨76142,Or.inl ⟨by omega,rfl⟩, ?_⟩
     norm_num[trimRate,Dual.V,Interval.bill2,Interval.mg2,Settlement.scale]
   intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
   simp[group,quota] at hq
 · refine⟨Interval.bill3,Interval.highBill3,rfl,rfl,rfl,rfl,Iris71.Certificate.Corridor.Auction.bills3,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,limits3,schedule3,ordered3,by norm_num[Interval.bill3,Interval.mg3], ?_, ?_⟩
   · refine⟨76770,Or.inr (Or.inl ⟨by omega,rfl⟩), ?_⟩
     norm_num[trimRate,Dual.V,Interval.bill3,Interval.mg3,Settlement.scale]
   intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
   simp[group,quota] at hq
 · refine⟨Interval.bill4,Interval.highBill4,rfl,rfl,rfl,rfl,Iris71.Certificate.Corridor.Auction.bills4,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,limits4,schedule4,ordered4,by norm_num[Interval.bill4,Interval.mg4], ?_, ?_⟩
   · refine⟨84370,Or.inr (Or.inr ⟨by omega,rfl⟩), ?_⟩
     norm_num[trimRate,Dual.V,Interval.bill4,Interval.mg4,Settlement.scale]
   intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
   simp[group,quota] at hq
end Atlas71.Physical.Mixed.Numeric
end
end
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
open Iris71.Geo Auction Settlement
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:Layers (value M)}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A:Ideal R}{E:ℚ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
/-- A projection can only be used if the residual count pays the required rate. -/
def assign(D:Certificate.Interval.Terms E)(P:Ideal R)(r:Dual.Entry):Dual.Family:=
 if P= ⊥ then .base
 else if firstProjection.lens.Screen D.h P∧D.h.f*r.H≤r.N then
  if baseProjection.Screen D.g P∧D.g.f*r.G≤r.N then .full else .front
 else .base
def choose(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(D:Certificate.Interval.Terms E)
  (Δ:Finset K)(cut:K→Ideal R)(P:Ideal R):Dual.Family:=
 assign D P (registerRow N C i E Δ cut (fun _=> .base) P)
def postedRow(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(D:Certificate.Interval.Terms E)
  (Δ:Finset K)(cut:K→Ideal R):=
 registerRow N C i E Δ cut (choose N C i D Δ cut)
end Iris71.Certificate.Corridor.Section
end
end
