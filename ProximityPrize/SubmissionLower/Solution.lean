import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.AffineLower
import ProximityPrize.SubmissionLower.RibbonJoint
import ProximityPrize.SubmissionLower.RibbonCues
import ProximityPrize.SubmissionLower.RibbonCues1
import ProximityPrize.SubmissionLower.RibbonCues2
import ProximityPrize.SubmissionLower.RibbonCues3
import ProximityPrize.SubmissionLower.RibbonCues4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
section
set_option maxHeartbeats 9000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Ticket} {d : ℕ} {N : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

abbrev currents : ℕ → Sea.Mode
  | 0 => rowMode0
  | 1 => rowMode1
  | 2 => rowMode2
  | 3 => rowMode3
  | _ => rowMode4

def finish : ℕ → ℕ
  | 0 => 999
  | 1 => 978
  | 2 => 949
  | 3 => 1467
  | _ => 5460

def Received (k : ℕ) (j : ℕ) :=
  ∃ u tilt, @Sea.verify (currents k) (decide (k = 0)) ((desk k).book.row j) u tilt (finish k) = true

theorem receipts {k j : ℕ} (hk : k ≤ 4) (hj : j < (desk k).book.size) : Received k j := by
  interval_cases k
  · exact ⟨note0 j,decide (cap0_9 j = 1),allN_eq.mp paid0 j hj⟩
  · exact ⟨note1 j,decide (cap1_9 j = 1),allN_eq.mp paid1 j hj⟩
  · exact ⟨note2 j,decide (cap2_9 j = 1),allN_eq.mp paid2 j hj⟩
  · exact ⟨note3 j,decide (cap3_9 j = 1),allN_eq.mp paid3 j hj⟩
  · exact ⟨note4 j,decide (cap4_9 j = 1),allN_eq.mp paid4 j hj⟩

theorem rate_five {a b A B : ℕ} (peak : Bool) (ha : a ≤ A) (hb : b ≤ B) :
    Quintic.Catalog.charge peak a b ≤ Quintic.Catalog.charge peak A B := by
  cases peak <;> unfold Quintic.Catalog.charge <;> split_ifs <;> omega

theorem fee {k j : ℕ} (hk : k ≤ 4) (hj : j < (desk k).book.size)
    (site : @Sea.Site (currents k) g w t (h-(currents k).shift))
    (hi : h-(currents k).shift ≤ finish k)
    (main : Quintic.Catalog.mainBand h m = decide (k = 0))
    (pr : Quintic.Catalog.Price5 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : ((desk k).book.row j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : 0 ≤ N) (hu : N ≤ 251) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost (currents k).start (planeX F) (planeY F) (planeB F)) :
    N ≤ val ((desk k).book.row j).rate := by
  letI : Sea.Mode := currents k
  obtain ⟨u,tilt,ok⟩ := receipts hk hj
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have use (c : ((desk k).book.row j).validSea (currents k).start (finish k)) :
      N ≤ val ((desk k).book.row j).rate :=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only [Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.easy_valid ok)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
    have c := pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw [main] at c
    have hr := (Nat.mul_le_mul_right 10000000 (rate_five (decide (k = 0)) ha' hb')).trans h₇
    apply Sea.easy_scale hc
    exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price ok)

open Atlas71.Physical.Mixed.Numeric

theorem sailing (pk : Packet72 g w t h) (hl : 970 ≤ h) (hu : h ≤ 5460)
    (hm : m ≤ h) (lf : CommonLift g w t h m) :
    let k := Atlas71.Physical.Mixed.Numeric.band h m
    let z := currents k
    @Sea.Site z g w t (h-z.shift) ∧ h-z.shift ≤ finish k ∧
    Quintic.Catalog.mainBand h m = decide (k = 0) ∧
    (z.start = 1468 → ((factor72 k:ℚ)/1000) < 1595/100) := by
  let k := Atlas71.Physical.Mixed.Numeric.band h m
  let z := currents k
  have ht : z.shift ≤ h := z.small.trans (by omega)
  have hh := Nat.sub_add_cancel ht
  have a : z.start ≤ h-z.shift ∧ h-z.shift ≤ finish k ∧
      2*h+m ≤ 3*(h-z.shift) ∧ 3*(h-z.shift) ≤ z.tip+(h-z.shift) ∧
      47284+h ≤ z.tip+(h-z.shift)+2*m ∧
      Quintic.Catalog.mainBand h m = decide (k = 0) ∧ (z.start = 1468 → k = 4) := by
    have hk : k ≤ 4 := by unfold k Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
    have hw : k = Atlas71.Physical.Mixed.Numeric.band h m := rfl
    unfold z
    generalize k = n at hk hw ⊢
    unfold Atlas71.Physical.Mixed.Numeric.band at hw
    unfold Quintic.Catalog.mainBand
    interval_cases n
    · change 970 ≤ h-0 ∧ h-0 ≤ 999 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 45468+(h-0) ∧ 47284+h ≤ 45468+(h-0)+2*m ∧
        decide (h ≤ 999 ∧ 908 ≤ m) = decide (0 = 0) ∧ (970 = 1468 → 0 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 949 ≤ h-21 ∧ h-21 ≤ 978 ∧ 2*h+m ≤ 3*(h-21) ∧
        3*(h-21) ≤ 45665+(h-21) ∧ 47284+h ≤ 45665+(h-21)+2*m ∧
        decide (h ≤ 999 ∧ 908 ≤ m) = decide (1 = 0) ∧ (949 = 1468 → 1 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 920 ≤ h-50 ∧ h-50 ≤ 949 ∧ 2*h+m ≤ 3*(h-50) ∧
        3*(h-50) ≤ 47334+(h-50) ∧ 47284+h ≤ 47334+(h-50)+2*m ∧
        decide (h ≤ 999 ∧ 908 ≤ m) = decide (2 = 0) ∧ (920 = 1468 → 2 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1000 ≤ h-0 ∧ h-0 ≤ 1467 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47284+(h-0) ∧ 47284+h ≤ 47284+(h-0)+2*m ∧
        decide (h ≤ 999 ∧ 908 ≤ m) = decide (3 = 0) ∧ (1000 = 1468 → 3 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1468 ≤ h-0 ∧ h-0 ≤ 5460 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47284+(h-0) ∧ 47284+h ≤ 47284+(h-0)+2*m ∧
        decide (h ≤ 999 ∧ 908 ≤ m) = decide (4 = 0) ∧ (1468 = 1468 → 4 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := a
  refine ⟨⟨hh.symm ▸ pk,by omega,by omega,ha,by have := z.small;omega,?_⟩,hb,hf,?_⟩
  · rw [hh]
    exact lf _ _ hc hd he
  intro hs
  change (factor72 k:ℚ)/1000 < _
  rw [hg hs]
  norm_num [factor72]

end Iris71.Certificate.Corridor.Auction.Port
end
end
section
set_option maxHeartbeats 7000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

namespace Live72
variable (q : Live72 g w t Γ h P r)
include q

theorem tiny72 (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hp : 0 < tinyFee (planeX F) (planeY F)) :
    Γ.card ≤ Quartz72.Pressure.Tiny.whole (planeX F) (planeY F)
      (2130706433*planeB F+11010+2000000*planeY F) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  have hs : Quartz72.Pressure.Tiny.Small (Quartz72.jetDegree G) (MvPolynomial.degreeOf 1 G) := by
    change Quartz72.Pressure.Tiny.Small (Quartz71.jetDegree G) _
    rw [l.width,l.slope]
    unfold Quartz72.Pressure.Tiny.Small
    unfold tinyFee at hp
    split at hp <;> omega
  have hc := Quartz72.Pressure.Tiny.direct Iris71.Line.line_law u q.subset l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  have he : Quartz72.jetDegree G = planeX F := l.width
  rw [he,l.slope] at hc
  exact hc

theorem quartic72 (p : PlaneLaw P F d) (v : InGraph P F H) (ha : planeA F ≤ 11000)
    (hb : 1 ≤ planeB F) (hx : planeX F = 4) (hy : planeY F = 1) :
    Γ.card ≤ 392000*(2130706433*planeB F+30100) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact u.quartic q.subset l.irred (l.width.trans_le hx.le) (l.slope.trans hy)
    (l.first.trans_le (ha.trans (by decide))) (l.second.symm ▸ hb) l.second.le l.samples

theorem more72 (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (v : InGraph P F H)
    (a : Fence72 r P E) (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hy : planeY F = 2) : 4 ≤ planeX F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < tinyFee (planeX F) (planeY F) := by
    rw [hy]
    rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.tiny72 p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*planeB F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [Settlement.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.floors hv p
  have hf : 2 ≤ Plane.fee θ (planeX F) (planeY F) :=
    (show (2:ℚ) ≤ planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have h₁ := mul_le_mul_of_nonneg_right a.size hm
  unfold Port.height floorG at hb'
  norm_num [Plane.a,θ,Lines.B] at hb'
  unfold θ at hf'
  rcases a.wide with hw|hw
  · have h₂ := mul_le_mul_of_nonneg_right hw hm
    linarith only [hh,he,hb',hf',h₂,hw,hm]
  by_cases h : 18 ≤ planeB F
  · have h₂ := hw.2.2.2 (p.front (by omega) (.inl ⟨by omega,h⟩))
    linarith only [hh,he,hb',hf',h₁,h₂,a.size]
  have h₂ : (planeB F:ℚ) < 18 := by exact_mod_cast Nat.lt_of_not_ge h
  linarith only [hh,he,hb',hf',h₁,h₂,a.size,hm]

theorem budget72 (tot : 250590000000000000 = t.card) : 0 ≤ r.N ∧ r.N ≤ 251 := by
  have h₁ := (mul_nonneg (val_nn _) q.degrees.2.2.1).trans q.high.le
  have h₂ := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
  rw [← tot] at h₂
  norm_num [Settlement.scale] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩
end Live72
theorem Fence72.byProbe {k : ℕ} (f : Fence72 r P E) (q : Live72 g w t Γ h P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (cfg : Edge72.Pass k b) (tune : Tuning72 b.sheet.law.phase h) :
    Live72.Outlet72 b P r := by
  have hc : b.sheet.law.phase.L ≤ 72936 := cfg.1.1.trans (by decide)
  have hh := q.degrees.2.2.1
  rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
  · refine ⟨.base,trivial,by simp,.small (.front rfl ?_)⟩
    intro x h
    change r.H ≤ x at h
    have h₁ : val 8400*(r.H+35) ≤ val b.sheet.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (val_nn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) :
      r.N ≤ b.sheet.law.phase.curveFee x*r.H := by
    exact (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
  rcases hv with hv|hv
  · exact ⟨.full,hv,by simp,.small (.proper (.inr rfl) (fun x _ hx => hl x hx))⟩
  exact ⟨.front,hv,by simp,.small (.proper (.inl rfl) (fun x _ hx => hl x hx))⟩

theorem Fence72.last {k : ℕ} (cfg : Edge72.Pass k b) (last : Ends72 b)
    (o : OpenGroup b r) (cap : Live72.AllGrades72 b P r)
    (hk : k = 4) :
    r.H ≤ 207 ∧ r.J ≤ 207 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 75) ∧
      (Iris71.Geo.Classified .front P → r.H ≤ 64) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg,hh⟩ := cfg.2.2.2 hk
  have u := cap .base trivial (by simp) _ le_rfl ht
  have c := (val_le.mpr hc).trans (show Dual.val (207*unit) ≤ 207 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h => ?_,fun h => ?_⟩
  · exact (cap .full h (by simp) _ le_rfl ht).1.trans
      ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat]))
  exact (cap .front h (by simp) _ le_rfl ht).2.1.trans
    ((val_le.mpr hh).trans (by norm_num [Dual.val,unit,rat]))

theorem Fence72.cutoff (f : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 3 ≤ planeY F) (hs : E < 1595/100) : planeB F ≤ 120 := by
  by_contra! hb
  have hx := p.xy
  have h₀ := (f.wide.resolve_left hs.not_ge).2.2.2 (p.front (by omega) (.inl ⟨by omega,by omega⟩))
  have h₁ := (f.floors hv p).2.1
  have h₂ := Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast hx)
  have h₃ := mul_le_mul_of_nonneg_left
    ((show (3:ℚ) ≤ planeY F by exact_mod_cast hy).trans h₂) (show 0 ≤ E by linarith only [f.size])
  have h₄ := mul_le_mul_of_nonneg_left (show (120:ℚ) < planeB F by exact_mod_cast hb).le
    (show 0 ≤ E by linarith only [f.size])
  unfold Port.height floorG at h₁
  norm_num [Plane.a,θ,Lines.B] at h₁
  unfold θ at h₃
  linarith only [h₀,h₁,h₃,h₄,f.size]
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open Atlas71.Physical.Mixed.Numeric
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {i : Bin}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

theorem Live72.lastGraph (q : Live72 g w t Γ h P r)
    (f : Fence72 r P ((Port.factor72 (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
    (hk : Atlas71.Physical.Mixed.Numeric.band h m ≤ 4) (hi : i ∈ Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
    (hm : m ≤ h) (tot : 250590000000000000 = t.card)
    (pr : Quintic.Catalog.Price5 g w t h m) (lf : CommonLift g w t h m)
    (pay : Physical72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Live72.Outlet72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.more72 hv p v f ha' hb (by omega)
  obtain ⟨hl,hu⟩ := q.budget72 tot
  apply f.voted hv p hy hx' hb pay
  apply Port.Panel.locate (Port.prices hk hi) hy p.xy hx' ha ha' hb hb' hu
  intro j hj cov
  obtain ⟨site,top,main,hs⟩ := Port.sailing q.data q.span.low q.span.high hm lf
  refine Port.fee hk hj site top main pr q.subset q.cover p v lt cov hl hu q.count
    (fun hl hh _ => q.quartic72 p v ha' hb hl hh) ?_
  intro hl hf
  unfold smallCost
  rw [min_eq_left (by split
                      next h => exact f.cutoff hv p hl (hs h)
                      exact hb')]
  exact q.tiny72 p v ha' hb hf

theorem Live72.axisRoute (q : Live72 g w t Γ h P r)
    (axis : isAxis P = true)
    (f : Fence72 r P ((Port.factor72 (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
    (hk : Atlas71.Physical.Mixed.Numeric.band h m ≤ 4) (hi : i ∈ Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
    (hm : m ≤ h) (tot : 250590000000000000 = t.card)
    (pr : Quintic.Catalog.Price5 g w t h m) (lf : CommonLift g w t h m)
    (pay : Physical72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
    (tune : Tuning72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i).sheet.law.phase h) :
    Live72.Outlet72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r := by
  obtain ⟨hv,F,d,p⟩ := q.plane
  have hc := q.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · exact f.byProbe q hv p hy hx hn (Edge72.edgeAt hk hi).2 tune
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact q.lastGraph f hk hi hm tot pr lf pay hv p hy hx v

end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 11000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Dual
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section.Live72
open scoped Classical

theorem axisGrades : AxisGrades72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let E : ℚ := (panel h m).slope/1000
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have eq : ((Port.factor72 (band h m):ℚ)/1000) = E := by
    unfold E Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
    split_ifs <;> rfl
  have he : 11 ≤ E := by
    rw [← eq]
    generalize band h m = k at hk ⊢
    interval_cases k <;> norm_num [Port.factor72]
  have hw (hn : band h m ≠ 4) : 1595/100 ≤ E := by
    rw [← eq]
    generalize band h m = k at hk hn ⊢
    interval_cases k <;> norm_num [Port.factor72]
    exact (hn rfl).elim
  have loc := s.sel.located.row
  have hq := quoted_at hk loc
  have a := audited hk loc
  have u := ready i loc
  have cfg := (Edge72.edgeAt hk loc).2
  have last := endsAt hk loc
  intro _ _ _ P hp _ hn ho live cap axis
  let r := postedRow N C i plan.terms Δ cut P
  have lid := lids last ho cap
  have f : Fence72 r P E := by
    refine ⟨?_,he,?_,?_,?_,live.left,live.right,?_,fun h => (lid.full h).1,lid.front,lid.back⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hn,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hn,axis]
      change E*degreeI P = 4*Lines.B*(E*(degreeG P/2+degreeI P/(4*Lines.B))-E*degreeG P/2)
      norm_num [Lines.B];ring
    · simp only [r,postedRow,registerRow,ite_eq_right hn,axis]
      change E*degreeJ P = 4*Lines.A*(E*(degreeG P/2+degreeJ P/(4*Lines.A))-E*degreeG P/2)
      norm_num [Lines.A];ring
    by_cases hd : band h m = 4
    · exact .inr (Fence72.last cfg last ho cap hd)
    exact .inl (hw hd)
  have pay : Physical72 (venue (band h m) i) P r := by
    intro F d p hy b hx hz
    have hi := (live.budget72 s.count).1
    apply (q.batch (D:=plan.terms) s.sel hp).payPlane s.sel u.1 hc s.low s.high s.data
      ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.verified⟩ hm cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  obtain ⟨_,_,h₁,h₂,h₃⟩ := u.1
  exact live.axisRoute axis (eq.symm ▸ f) hk loc s.simple s.count s.five.1 s.five.2 pay
    ⟨s.low,s.high,by omega,by omega,by omega⟩

theorem finalShape : Shape72 := shapeByGrades motion72 axisGrades
end Atlas71.Physical.Mixed.Numeric
end
end

namespace Koala7112Strong
open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
noncomputable section

abbrev A := Koala7101.Protocol.A
abbrev countBudget := Koala7101.Protocol.countBudget
def queryRadius926 : ℝ≥0 := claimedRadius 926 2897
def radius926 : ℝ := queryRadius926

theorem admissible926 : claimedRadius 926 2897 ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := by
  constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]

theorem threshold926_raw {s : ℕ} (h : 262144 * (1 - (queryRadius926 : ℝ)) ≤ s) : 178353 ≤ s := by
  have strict : (178352 : ℝ) < 262144 * (1 - (queryRadius926 : ℝ)) := by
    norm_num [queryRadius926, claimedRadius]
  exact (show 178352 < s by exact_mod_cast strict.trans_le h)

theorem threshold926 {s : ℕ} (h : (Fintype.card P1.I : ℝ) * (1 - radius926) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  exact threshold926_raw h

theorem power926 : (1971 : ℕ) ^ 12800 * 2 ^ 7112 ≤ 2897 ^ 12800 := by decide +kernel

theorem query_score926 : (1 - queryRadius926) ^ IRSProfile.repetitions ≤ claimedError 7112 := by
  have small : queryRadius926 ≤ 1 := by
    unfold queryRadius926 claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - queryRadius926 = (1971 : ℝ≥0) / 2897 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [queryRadius926, claimedRadius]
  have h : (0 : ℝ) < ((100 : ℕ) : ℝ) := by norm_num
  apply (NNReal.rpow_le_rpow_iff h).mp
  rw [claimedError, ← NNReal.rpow_mul, neg_mul, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div, diff]
  change (((1971 : ℝ≥0) / 2897) ^ (128 : ℕ)) ^ (100 : ℝ) ≤ _
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast, ← pow_mul,
      div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp := Nat.cast_le (α := ℝ≥0) |>.mpr power926
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hp
  exact hp

private theorem close_agreement_ge926 (f w : P1.I → A16) (hd : (δᵣ(w, f) : ℝ) ≤ radius926) :
    A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card P1.I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card P1.I := by exact_mod_cast hpos
  have hradius : radius926 = 1 - ((Fintype.card P1.I : ℝ) * (1 - radius926)) / Fintype.card P1.I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w, f) : ℝ) ≤ 1 - ((Fintype.card P1.I : ℝ) * (1 - radius926)) / Fintype.card P1.I by
      rwa [← hradius])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact (threshold926 hagree).trans hcard

private def nativeBadSlopes926 (U : Sol1.C64.NativePair) : Finset P1.K := by
  classical
  exact Finset.univ.filter fun γ => IsMCA (AffineLineGenerator P1.K) IRSProfile.code γ U radius926

private theorem bad_mark926 {u : P1.Words} {γ : P1.K}
    (hγ : IsMCA (AffineLineGenerator P1.K) IRSProfile.baseCode γ u radius926) :
    Nonempty (P1.BadMarkAt A u γ) := by
  let : NeZero P1.k := ⟨by decide⟩
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ :=
    Principal.isMCA_implies_badSlope P1.node u P1.k A radius926 (fun _ h => threshold926 h) γ hγ
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩

private theorem native_cap926 {cap : ℕ} (room : cap + 1 ≤ Fintype.card P1.K)
    (bound : Koala7101.Protocol.MarkBound cap) (U : Sol1.C64.NativePair) : (nativeBadSlopes926 U).card ≤ cap := by
  classical
  apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode P1.I P1.K P1.K)
    radius926 cap room (fun u _ Γ hΓ => bound u Γ (fun γ hγ => bad_mark926 (hΓ γ hγ)))
    U (by simp) (nativeBadSlopes926 U)
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator P1.K) IRSProfile.code z U radius926) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [Sol1.C64.native_code_eq] at hγ
  exact hγ

private theorem mca_bound926 {cap : ℕ} (room : cap + 1 ≤ Fintype.card P1.K)
    (bound : Koala7101.Protocol.MarkBound cap) :
    mcaError (AffineLineGenerator P1.K) IRSProfile.code radius926 ≤
      (cap : ENNReal) / (Fintype.card P1.K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes926 U).card : ℝ) / Fintype.card P1.K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((cap : ℝ) / Fintype.card P1.K) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap926 room bound U) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem claim_of_list_and_marks926 {lCap mCap : ℕ}
    (budget : mCap + lCap ≤ countBudget)
    (hList : CJ0.ScalarList A lCap) (hMarks : Koala7101.Protocol.MarkBound mCap) :
    ProtocolClaim 7112 926 2897 := by
  have scalarRoom : mCap + 1 ≤ Fintype.card P1.K := by
    rw [Sol1.C64.native_field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1) ^ 2 ≤ Fintype.card P1.K := by
    rw [Sol1.C64.native_field_card]
    have h : lCap ≤ countBudget := by omega
    exact (pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide +kernel)
  have fieldBudget : (mCap + lCap) * 2 ^ 128 ≤ Fintype.card P1.K := by
    rw [Sol1.C64.native_field_card]
    exact (Nat.mul_le_mul_right _ budget).trans (by decide +kernel)
  have hNat := ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius926 close_agreement_ge926)
  have hL : ((Code.Lambda (squaredCode : Set (P1.I → A16)) radius926).toNat : ENNReal) /
      (Fintype.card P1.K : ENNReal) ≤ (lCap : ENNReal) / Fintype.card P1.K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((mCap + lCap : ℕ) : ℝ) / Fintype.card P1.K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast fieldBudget
  have hENN : ((mCap + lCap : ℕ) : ENNReal) / Fintype.card P1.K ≤ (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  refine ⟨?_, ?_, query_score926⟩
  · exact admissible926
  · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius926 ≤ reductionTarget
    rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
    calc
      _ ≤ (mCap : ENNReal) / Fintype.card P1.K + (lCap : ENNReal) / Fintype.card P1.K :=
        add_le_add (mca_bound926 scalarRoom hMarks) hL
      _ = ((mCap + lCap : ℕ) : ENNReal) / Fintype.card P1.K := by
        rw [← ENNReal.add_div, Nat.cast_add]
      _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
      _ = (reductionTarget : ENNReal) := by norm_num [reductionTarget, ProximityGap.prizeThreshold]

theorem join_intervals926
    (lower : GoalPacket7101.ExcludeAt 250590000000000000 1 969)
    (upper : GoalPacket7101.ExcludeAt 250590000000000000 970 5460) :
    ProtocolClaim 7112 926 2897 := by
  apply claim_of_list_and_marks926 (mCap := 250630728111395088) (by decide +kernel) Koala7101.Protocol.scalar_list
  intro u s hs
  by_contra! hcard
  obtain ⟨f, hf⟩ := Koala7101.Slices.family_of_marks u s hs
  obtain ⟨r, g, t, B, V, F, a, w, h, ht, hm⟩ := Koala73.Slices.Orbit.mere_chord_large7101 hf hcard
  have hpos := Koala73.Slices.Orbit.Hemlock7101.positive Koala7101.Protocol.scalar_list h (by omega) hm
  have hup := Koala73.Slices.Orbit.Hemlock7101.upper h (by omega) hm
  have hb := Koala73.Slices.Orbit.Hemlock7101.pole_bound h (by omega) hm hup
  by_cases cut : B.natDegree ≤ a + 969
  · exact GoalPacket7101.exclude_large lower (by decide) h ht hm (by omega) cut
  exact GoalPacket7101.exclude_large upper (by decide) h (by omega) hm (by omega) (by omega)

end
end Koala7112Strong

namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric

theorem candidate : ProtocolClaim 7112 926 2897 := by
  have col : Reported72 := reported (group_allocated (classified_groups (shaped finalShape)))
  apply Koala7112Strong.join_intervals926 Aster71.through969
  intro r g t B V F a w c n u lo hi
  exact exclude_reported col c n u lo hi

end ProximityPrize.Benchmark
