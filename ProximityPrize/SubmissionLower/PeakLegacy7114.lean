import ProximityPrize.SubmissionLower.PortBridge7117
import ProximityPrize.SubmissionLower.PortRidge7117
import ProximityPrize.SubmissionLower.RibbonEarly7115
import ProximityPrize.SubmissionLower.PeakParent7114
import ProximityPrize.SubmissionLower.PeakPrices7114
import ProximityPrize.SubmissionLower.PeakAllocation7114
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.RibbonJoint
import ProximityPrize.SubmissionLower.RibbonCues
import ProximityPrize.SubmissionLower.RibbonCues1
import ProximityPrize.SubmissionLower.RibbonCues2
import ProximityPrize.SubmissionLower.RibbonCues3
import ProximityPrize.SubmissionLower.RibbonCues4
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
def OrdinaryEnd (k : ℕ) (b : QuotePanel) : Prop :=
  ((b.sheet.row b.sheet.n).G ≤ 365*unit ∨ k=1 ∧ (b.sheet.row b.sheet.n).G ≤ 379*unit) ∧
  ((b.sheet.row b.sheet.n).J ≤ 640*unit ∨ k=1)
instance (k : ℕ) (b : QuotePanel) : Decidable (OrdinaryEnd k b) := by unfold OrdinaryEnd;infer_instance
theorem nextOrdinaryEnd {k : ℕ} {l : List Bin} {i : Bin}
    (h : OrdinaryEnd k (venue k i))
    (next : ∀ j ∈ l, OrdinaryEnd k (venue k j)) :
    ∀ j ∈ i::l, OrdinaryEnd k (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem ordinaryEndBand0 : ∀ i ∈ Settlement.lane 0, OrdinaryEnd 0 (venue 0 i) :=
  fun _ h => by simp [Settlement.lane] at h
theorem ordinaryEndBand1 : ∀ i ∈ Settlement.lane 1, OrdinaryEnd 1 (venue 1 i) :=
  nextOrdinaryEnd (i:=b1_0) (show OrdinaryEnd 1 panel67 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_1) (show OrdinaryEnd 1 panel93 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_2) (show OrdinaryEnd 1 panel16 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_3) (show OrdinaryEnd 1 panel42 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_4) (show OrdinaryEnd 1 panel68 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_5) (show OrdinaryEnd 1 panel94 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_6) (show OrdinaryEnd 1 panel17 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_7) (show OrdinaryEnd 1 panel43 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_8) (show OrdinaryEnd 1 panel69 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_9) (show OrdinaryEnd 1 panel95 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_10) (show OrdinaryEnd 1 panel18 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_11) (show OrdinaryEnd 1 panel44 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b1_12) (show OrdinaryEnd 1 panel70 from by decide +kernel) <|
  (by simp)
theorem ordinaryEndBand2 : ∀ i ∈ Settlement.lane 2, OrdinaryEnd 2 (venue 2 i) :=
  nextOrdinaryEnd (i:=b2_0) (show OrdinaryEnd 2 panel96 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_1) (show OrdinaryEnd 2 panel19 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_2) (show OrdinaryEnd 2 panel45 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_3) (show OrdinaryEnd 2 panel71 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_4) (show OrdinaryEnd 2 panel97 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_5) (show OrdinaryEnd 2 panel20 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_6) (show OrdinaryEnd 2 panel46 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_7) (show OrdinaryEnd 2 panel72 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_8) (show OrdinaryEnd 2 panel98 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_9) (show OrdinaryEnd 2 panel21 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b2_10) (show OrdinaryEnd 2 panel47 from by decide +kernel) <|
  (by simp)
theorem ordinaryEndBand3 : ∀ i ∈ Settlement.lane 3, OrdinaryEnd 3 (venue 3 i) :=
  nextOrdinaryEnd (i:=b3_0) (show OrdinaryEnd 3 panel73 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_1) (show OrdinaryEnd 3 panel99 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_2) (show OrdinaryEnd 3 panel22 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_3) (show OrdinaryEnd 3 panel48 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_4) (show OrdinaryEnd 3 panel74 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_5) (show OrdinaryEnd 3 panel100 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_6) (show OrdinaryEnd 3 panel23 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_7) (show OrdinaryEnd 3 panel49 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_8) (show OrdinaryEnd 3 panel75 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_9) (show OrdinaryEnd 3 panel101 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_10) (show OrdinaryEnd 3 panel24 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_11) (show OrdinaryEnd 3 panel50 from by decide +kernel) <|
  nextOrdinaryEnd (i:=b3_12) (show OrdinaryEnd 3 panel76 from by decide +kernel) <|
  (by simp)
theorem ordinaryEndBand4 : ∀ i ∈ Settlement.lane 4, OrdinaryEnd 4 (venue 4 i) :=
  nextOrdinaryEnd (i:=b4_0) (show OrdinaryEnd 4 panel102 from by decide +kernel) <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem ordinaryEndAt {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    OrdinaryEnd k (venue k i) := by
  interval_cases k
  · exact ordinaryEndBand0 i hi
  · exact ordinaryEndBand1 i hi
  · exact ordinaryEndBand2 i hi
  · exact ordinaryEndBand3 i hi
  · exact ordinaryEndBand4 i hi
end Iris71.Certificate.Corridor.Auction
end

section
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
  | 0 => 1208
  | 1 => 1122
  | 2 => 1095
  | 3 => 1686
  | _ => 5526

def Received (k : ℕ) (j : ℕ) :=
  ∃ u tilt, @Sea.verify (currents k) (decide (k = 0)) ((desk k).book.row j) u tilt (finish k) = true

theorem receipts {k j : ℕ} (hk₀ : 2 ≤ k) (hk : k ≤ 4) (hj : j < (desk k).book.size) : Received k j := by
  interval_cases k
  · exact ⟨note2 j,tilt2 j,allN_eq.mp paid2 j hj⟩
  · exact ⟨note3 j,decide (cap3_9 j = 1),allN_eq.mp paid3 j hj⟩
  · exact ⟨note4 j,decide (cap4_9 j = 1),allN_eq.mp paid4 j hj⟩

theorem rate_five {a b A B : ℕ} (peak : Bool) (ha : a ≤ A) (hb : b ≤ B) :
    Quintic.Catalog.charge peak a b ≤ Quintic.Catalog.charge peak A B := by
  cases peak <;> unfold Quintic.Catalog.charge <;> split_ifs <;> omega

theorem fee {k j : ℕ} (hk₀ : 2 ≤ k) (hk : k ≤ 4) (hj : j < (desk k).book.size)
    (site : @Sea.Site (currents k) g w t (h-(currents k).shift))
    (hi : h-(currents k).shift ≤ finish k)
    (main : Quintic.Catalog.mainBand h m = decide (k = 0))
    (pr : Quintic.Catalog.Price5 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : ((desk k).book.row j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost (currents k).start (planeX F) (planeY F) (planeB F)) :
    N ≤ val ((desk k).book.row j).rate := by
  letI : Sea.Mode := currents k
  obtain ⟨u,tilt,ok⟩ := receipts hk₀ hk hj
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

namespace Early
theorem fee {j : ℕ} (hj : j < desk2.book.size)
    (site : @Sea.Site mode g w t (h-mode.shift))
    (hi : h-mode.shift ≤ 1078)
    (main : Quintic.Catalog.mainBand h m = false)
    (pr : Quintic.Catalog.Price5 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost mode.start (planeX F) (planeY F) (planeB F)) :
    N ≤ val (offer j).rate := by
  letI : Sea.Mode := mode
  have ok := allN_eq.mp paid j hj
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  rw [inspect,Bool.or_eq_true] at ok
  rcases ok with ok|ok
  · rw [splitCheck] at ok
    have complete := (Bool.and_eq_true_iff.mp ok).2
    let j' := planeB F - (offer j).bl
    have hk : j' < (offer j).bh+1-(offer j).bl := by unfold j'; omega
    have eq : (offer j).bl + j' = planeB F := Nat.add_sub_of_le hb
    have payment := allN_eq.mp complete j' hk
    have use (c : (sliceOffer j j').validSea mode.start 1078) : N ≤ val (offer j).rate :=
      c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm)
        hn hu hc q₄ q₃
    simp only [segmentCheck] at payment
    split at payment
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
  have use (c : (offer j).validSea mode.start (1078)) :
      N ≤ val (offer j).rate :=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only [Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.easy_valid ok)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
    have c := pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw [main] at c
    have hr := (Nat.mul_le_mul_right 10000000 (rate_five (false) ha' hb')).trans h₇
    apply Sea.easy_scale hc
    exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price ok)

end Early

open Atlas71.Physical.Mixed.Numeric

theorem sailing (pk : Packet72 g w t h) (hl : 1004 ≤ h) (hu : h ≤ 5526)
    (hm : m ≤ h) (lf : CommonLift g w t h m) (base : 1043 ≤ h) (late : ¬(h ≤ 1208 ∧ m ≤ 653)) :
    let k := Atlas71.Physical.Mixed.Numeric.band h m
    let z := currents k
    @Sea.Site z g w t (h-z.shift) ∧ h-z.shift ≤ finish k ∧
    Quintic.Catalog.mainBand h m = decide (k = 0) ∧
    (z.start = 1687 → ((factor72 k:ℚ)/1000) < 1595/100) := by
  let k := Atlas71.Physical.Mixed.Numeric.band h m
  let z := currents k
  obtain ⟨clear,lf⟩ := lf
  have ht : z.shift ≤ h := z.small.trans (by omega)
  have hh := Nat.sub_add_cancel ht
  have a : z.start ≤ h-z.shift ∧ h-z.shift ≤ finish k ∧
      2*h+m ≤ 3*(h-z.shift) ∧ 3*(h-z.shift) ≤ z.tip+(h-z.shift) ∧
      47275+h ≤ z.tip+(h-z.shift)+2*m ∧
      Quintic.Catalog.mainBand h m = decide (k = 0) ∧ (z.start = 1687 → k = 4) := by
    have hk : k ≤ 4 := by unfold k Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
    have hw : k = Atlas71.Physical.Mixed.Numeric.band h m := rfl
    unfold z
    generalize k = n at hk hw ⊢
    unfold Atlas71.Physical.Mixed.Numeric.band at hw
    unfold Quintic.Catalog.mainBand
    interval_cases n
    · split_ifs at hw <;> omega
    · split_ifs at hw <;> omega
    · change 930 ≤ h-113 ∧ h-113 ≤ 1095 ∧ 2*h+m ≤ 3*(h-113) ∧
        3*(h-113) ≤ 46080+(h-113) ∧ 47275+h ≤ 46080+(h-113)+2*m ∧
        decide (h ≤ 1208 ∧ 908 ≤ m) = decide (2 = 0) ∧ (930 = 1687 → 2 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1209 ≤ h-0 ∧ h-0 ≤ 1686 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47275+(h-0) ∧ 47275+h ≤ 47275+(h-0)+2*m ∧
        decide (h ≤ 1208 ∧ 908 ≤ m) = decide (3 = 0) ∧ (1209 = 1687 → 3 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1687 ≤ h-0 ∧ h-0 ≤ 5526 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47275+(h-0) ∧ 47275+h ≤ 47275+(h-0)+2*m ∧
        decide (h ≤ 1208 ∧ 908 ≤ m) = decide (4 = 0) ∧ (1687 = 1687 → 4 = 4)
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

theorem budget72 (tot : 264940000000000000 = t.card) : 0 ≤ r.N ∧ r.N ≤ 265 := by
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
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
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
  by_cases roof : h < 1043
  · have clear := lf.1
    have lo : 1026 ≤ h := by omega
    by_cases bridge : h < m+360
    · have mid : 1032 ≤ h := by omega
      have minor : 673 ≤ m := by omega
      have count : m+267 ≤ h := by omega
      have via : Atlas71.Physical.Mixed.Numeric.band h m = 1 := by
        unfold Atlas71.Physical.Mixed.Numeric.band
        split_ifs <;> omega
      have small : Quintic.Catalog.mainBand h m = false := by
        unfold Quintic.Catalog.mainBand
        exact decide_eq_false (by omega)
      obtain ⟨site,top⟩ := Port.Bridge.sails q.data mid roof minor count lf.2
      rw [via] at hi ⊢
      rw [(Edge72.edgeAt (k:=1) (by decide) hi).1]
      refine Port.Bridge.locate Port.Bridge.paid Port.voted1 hy p.xy hx' ha ha' hb hb' hu ?_
      intro ticket cue tilt cov ok
      refine Port.Bridge.fee ticket cue tilt ok site top small pr q.subset q.cover p v lt cov
        hl hu q.count (fun z w _ => q.quartic72 p v ha' hb z w) ?_
      intro h₀ h₁
      unfold smallCost
      have hs : Port.Bridge.season.start ≠ 1687 := by decide
      rw [min_eq_left (by rw [if_neg hs]; exact hb')]
      exact q.tiny72 p v ha' hb h₁
    have count : m+360 ≤ h := by omega
    have via : Atlas71.Physical.Mixed.Numeric.band h m = 2 := by
      unfold Atlas71.Physical.Mixed.Numeric.band
      split_ifs <;> omega
    have small : Quintic.Catalog.mainBand h m = false := by
      unfold Quintic.Catalog.mainBand
      exact decide_eq_false (by omega)
    obtain ⟨early,site,top⟩ := Port.Ridge.sails q.data lo roof count lf.2
    rw [via] at hi ⊢
    rw [(Edge72.edgeAt (k:=2) (by decide) hi).1]
    refine Port.Ridge.locate Port.Ridge.paid Port.voted2 early hy p.xy hx' ha ha' hb hb' hu ?_
    intro ticket cue tilt cov ok
    refine Port.Ridge.fee ticket cue tilt ok site top small pr q.subset q.cover p v lt cov
      hl hu q.count (fun z w _ => q.quartic72 p v ha' hb z w) ?_
    intro h₀ h₁
    unfold smallCost
    have hs : (Port.Ridge.season early).start ≠ 1687 := by cases early <;> decide
    rw [min_eq_left (by rw [if_neg hs]; exact hb')]
    exact q.tiny72 p v ha' hb h₁
  have base : 1043 ≤ h := by omega
  apply Port.Panel.locate (Port.prices hk hi) hy p.xy hx' ha ha' hb hb' hu
  intro j hj cov
  by_cases early : h ≤ 1208 ∧ m ≤ 653
  · have clear := lf.1
    have low : 1043 ≤ h := by omega
    have via : Atlas71.Physical.Mixed.Numeric.band h m = 2 := by
      unfold Atlas71.Physical.Mixed.Numeric.band
      split_ifs <;> omega
    rw [via] at hj cov ⊢
    have st : @Sea.Site Port.Early.mode g w t (h-130) := by
      change Packet72 g w t (h-130+130) ∧ 1004 ≤ h-130+130 ∧ h-130+130 ≤ 5526 ∧
        913 ≤ h-130 ∧ 2*(h-130+130) ≤ 3*(h-130) ∧
        Atlas71.Lift.HasMixedLift g w t (h-130+130) (47405+(h-130)) (3*(h-130))
      rw [show h-130+130 = h by omega]
      exact ⟨q.data,by omega,by omega,by omega,by omega,lf.2 _ _ (by omega) (by omega) (by omega)⟩
    have m₀ : Quintic.Catalog.mainBand h m = false := by
      unfold Quintic.Catalog.mainBand
      exact decide_eq_false (by omega)
    refine Port.Early.fee (h:=h) (j:=j) hj st (show h-130 ≤ 1078 by omega) m₀ pr
      q.subset q.cover p v lt cov hl hu q.count (fun z w _ => q.quartic72 p v ha' hb z w) ?_
    intro h₀ h₁
    unfold smallCost
    rw [min_eq_left (by rw [if_neg (by decide : ¬ Port.Early.mode.start = 1687)]; exact hb')]
    exact q.tiny72 p v ha' hb h₁
  obtain ⟨site,top,main,hs⟩ := Port.sailing q.data q.span.low q.span.high hm lf base early
  have hk₀ : 2 ≤ Atlas71.Physical.Mixed.Numeric.band h m := by
    have := lf.1
    unfold Atlas71.Physical.Mixed.Numeric.band
    split_ifs <;> omega
  refine Port.fee hk₀ hk hj site top main pr q.subset q.cover p v lt cov hl hu q.count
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
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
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
  have he : 10751/1000 ≤ E := by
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
  have fast (h : band h m = 1) : 166/10 ≤ E := by rw [←eq,h]; norm_num [Port.factor72]
  have tick := ho.2.1.le.trans (val_le.mpr last.1)
  have sharp (hc : Iris71.Geo.Classified .full P) : r.G ≤ 365 ∨ 166/10 ≤ E ∧ r.G ≤ 379 := by
    have hu := cap .full hc (by simp) _ le_rfl tick
    rcases (ordinaryEndAt hk loc).1 with a|⟨k,a⟩
    · exact Or.inl (hu.1.trans ((val_le.mpr a).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat])))
    exact Or.inr ⟨fast k,hu.1.trans ((val_le.mpr a).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat]))⟩
  have tight (hc : Iris71.Geo.Classified .front P) : r.H ≤ 640 ∨ 166/10 ≤ E := by
    rcases (ordinaryEndAt hk loc).2 with a|k
    · exact Or.inl ((cap .front hc (by simp) _ le_rfl tick).2.1.trans
        ((val_le.mpr a).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat])))
    exact Or.inr (fast k)
  have f : Fence72 r P E := by
    refine ⟨?_,he,?_,?_,?_,live.left,live.right,?_,sharp,lid.front,lid.back,tight⟩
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
    apply (q.batch (D:=plan.terms) s.sel hp).payPlane s.sel u.1 hc (by have := s.low; omega) s.high s.data
      ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.verified⟩ hm cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  have hjet := jetCeiling71_mono hc
  have hjFrame := jetFrame72_mono hc
  obtain ⟨_,_,h₁,h₂,h₃⟩ := u.1
  exact live.axisRoute axis (eq.symm ▸ f) hk loc s.simple s.count s.five.1 s.five.2 pay
    ⟨by have := s.low; omega,s.high,by omega,by omega,by omega⟩

theorem finalShape : Shape72 := shapeByGrades motion72 axisGrades
end Atlas71.Physical.Mixed.Numeric
end
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable {x y a k : ℕ} {N : ℚ}

theorem remote (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265)
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) (hc : x=6 → y=6 → k ≤ 60 → N ≤ val (cornerRate k)) : CoveredPeak x y a k N := by

  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht18 : x+2*y ≤ 18
  · have eq₁ : x = 6 := by omega
    have eq₂ : y = 6 := by omega
    subst x
    subst y
    by_cases h12 : k ≤ 12
    · have rate : N ≤ val 16332291022 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_pos h12] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner0
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 1 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand0] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h24 : k ≤ 24
    · have rate : N ≤ val 19975565569 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_pos h24] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner1
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 13 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand1] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h32 : k ≤ 32
    · have rate : N ≤ val 21807645304 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_neg h24,if_pos h32] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner2
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 25 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand2] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h46 : k ≤ 46
    · have rate : N ≤ val 22601100329 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_neg h24,if_neg h32,if_pos h46] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner3
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 33 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand3] at open'
      simp [OpenFlags,open'] <;> omega
    by_cases h60 : k ≤ 60
    · have rate : N ≤ val 24893849058 := by
        have paid := hc rfl rfl (by omega)
        simp only [cornerRate,if_neg h12,if_neg h24,if_neg h32,if_neg h46,if_pos h60] at paid
        exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner4
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) ?_ (le_refl _) ha (show 47 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      · exact b.cls
      simp [visible,cornerBand4] at open'
      simp [OpenFlags,open'] <;> omega
    have rate : N ≤ val 26500000000 := hn.trans (by norm_num [val,rat,unit])
    obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner5
    obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
    have open' := of_decide_eq_true hf'
    have b := (test.sound ok).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ (le_refl _) ha (show 61 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
    · exact b.cls
    simp [visible,cornerBand5] at open'
    simp [OpenFlags,open'] <;> omega
  by_cases ht19 : x+2*y ≤ 19
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge19
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(17 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 17 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band19,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 20*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(20*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band19] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht20 : x+2*y ≤ 20
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge20
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(18 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 18 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band20,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 21*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(21*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band20] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht21 : x+2*y ≤ 21
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge21
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(19 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 19 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band21,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 22*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(22*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band21] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht22 : x+2*y ≤ 22
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge22
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(20 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 20 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band22,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 23*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(23*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band22] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht23 : x+2*y ≤ 23
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge23
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(21 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 21 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band23,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 24*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(24*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band23] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht24 : x+2*y ≤ 24
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge24
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(22 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 22 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band24,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 25*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(25*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band24] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht25 : x+2*y ≤ 25
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge25
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(23 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 23 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band25,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 26*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(26*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band25] at hf₀
    simp [OpenFlags,hf₀]
  by_cases ht26 : x+2*y ≤ 26
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge26
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(24 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 24 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band26,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 27*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(27*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    simp [visible,band26] at hf₀
    simp [OpenFlags,hf₀]
  obtain ⟨i,hp,hc⟩ := traverse_ok outside
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
  have b := (test.sound hc).1
  refine ⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inl hh),?_⟩
  · rw [hf]
    exact b.cls
  · change Plane.fee θ (↑(25 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
    rw [fee_num,fee_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show numeratorF 25 1 ≤ numeratorF x y by unfold numeratorF; omega)
  · exact hn.trans (by norm_num [outsideRow,val,rat,unit])
  simp [visible,outsideRow] at hf₀
  simp [OpenFlags,hf₀]

end Iris71.Certificate.Corridor.Auction.Port.Peak
end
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

theorem morePeak (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (v : InGraph P F H)
    (a : PeakFence r P E) (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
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
  have hw := a.wide
  have h₂ := mul_le_mul_of_nonneg_right hw hm
  linarith only [hh,he,hb',hf',h₂,hw,hm]
end Live72
theorem PeakFence.byProbe {k : ℕ} (f : PeakFence r P E) (q : Live72 g w t Γ h P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (cfg : Edge72.Pass k b) (tune : Tuning72 b.sheet.law.phase h) :
    ∃ v, Eligible72 v P ∧ Small b.sheet.law.phase (WithGrade r v) := by
  have hc : b.sheet.law.phase.L ≤ 72936 := cfg.1.1.trans (by decide)
  have hh := q.degrees.2.2.1
  rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
  · refine ⟨.base,⟨trivial,by simp⟩,.front rfl ?_⟩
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
  · exact ⟨.full,⟨hv,by simp⟩,.proper (.inr rfl) (fun x _ hx => hl x hx)⟩
  exact ⟨.front,⟨hv,by simp⟩,.proper (.inl rfl) (fun x _ hx => hl x hx)⟩

variable {m : ℕ}
theorem Live72.peakGraphRoute (q : Live72 g w t Γ h P r)
    (f : PeakFence r P (15480/1000))
    (hl : 1032 ≤ h) (hu : h ≤ 1208) (hs : 704 ≤ m) (hm : m ≤ h) (region : 1062 ≤ h ∨ (1043 ≤ h ∧ m + 51 ≤ h) ∨ (766 ≤ m ∧ ((m + 81 ≤ h ∨ (1033 ≤ h ∧ m + 78 ≤ h)) ∨ (1035 ≤ h ∧ m + 66 ≤ h))))
    (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Tight5 g w t h m) (pr6 : Sextic.Catalog.Price6 g w t h m)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.morePeak hv p v f ha' hb (by omega)
  obtain ⟨hn,ht⟩ := q.budget72 tot
  by_cases hbr : planeX F + 2*planeY F ≤ 18 ∧ planeY F ≤ 5
  · have st : Radial.Site (planeX F) (planeY F) (planeA F) (planeB F) :=
      ⟨by have := p.xy;unfold firstColumn;split <;> omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
    obtain ⟨j,hj,cov⟩ := Port.Peak.coverage st
    have site := Port.Peak.site q.data hl hu hs hm region lf
    refine Port.Peak.to_forest hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
      (q.unit51Ridge hl hu hm region lf p v lt ha hb)
      (q.quartic72 p v ha' hb) (q.pair42Bound p v ha') (q.pair52Bound p v ha') ?_
    intro _ hf
    unfold smallCost
    rw [min_eq_left (by rw [if_neg (by decide : ¬ 1004 = 1687)]; exact hb')]
    exact q.tiny72 p v ha' hb hf
  exact Port.Peak.remote hy p.xy ha hb ht hbr
    (Port.Peak.cornerPrice (Port.Peak.site q.data hl hu hs hm region lf) hu
      q.subset q.cover p v lt ha ha' hb hn ht q.count)
end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

open Live72 Iris71.Certificate.Interval

theorem peakClosed {c : Peak.Concert} (cfg : Peak.Layout c) (ok : c.panel.well = true)
    (q : Live72 g w t Γ h P r)
    (f : PeakFence r P (15480/1000))
    (hne : P ≠ ⊥) (o : OpenGroup c.panel r) (meas : Measured c.panel r)
    (ctr : val c.core.sheet.law.tax.s*r.Q ≤ r.H) (caps : AllGrades72 c.panel P r)
    (pay : Physical72 c.panel P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H)
    (chosen : Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N)
    :
    ChoiceAt c P r := by
  obtain ⟨k,i,hk,ht,path,bid,flags⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := f.floors hv p
  have hb := (Radial.seed_positive p v f.par.light hy).2
  let fam := Radial.family (planeX F) (planeY F) (planeB F)
  have elig : Eligible72 fam P := by
    constructor
    · unfold fam Radial.family
      split
      · exact p.full (by omega)
      split
      · exact ⟨F,1,p,hy,by omega,hb⟩
      split
      · exact p.front hy (by omega)
      trivial
    unfold fam Radial.family;split_ifs <;> simp
  have obs := fullObservation meas ctr caps elig
  have fee : PricedAxis c.core.sheet.law (Peak.boundsPeak i) (WithGrade r fam) := by
    refine ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
    intro hz
    have u := bid.paid.resolve_left hz
    exact pay p hy u.1 u.2
  have alert : Peak.Alerts c (WithGrade r fam) i := by
    constructor
    · intro h j hj ht
      exact (caps .back trivial (fun _ => p.back (flags.1 h)) j hj ht).2.2.1
    · intro h j hj ht
      exact (caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
    intro _ he
    rw [cfg.direct] at he
    contradiction
  have anchor : fam = .weak → Weak.Site baseProjection billPeak.g P := by
    intro he
    have hxy : planeX F = 5 ∧ planeY F = 1 := by
      unfold fam Radial.family at he
      split_ifs at he <;> first | contradiction | omega
    exact Weak.Site.of_graph p v hv hxy.1 hxy.2
  have site : Weak.ZSite baseProjection mZPeak P :=
    Weak.ZSite.from_graph p v hv hy (by norm_num [mZPeak,weakTop])
  exact chooseFrom hne o meas elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,p.peak_z (by omega)⟩,site⟩) (Peak.axis obs ok cfg hk ht path fee alert)

theorem PeakFence.endpoints {i : Bin} (cfg : Peak.Last i) (last : Ends72 (Peak.venue i).panel)
    (o : OpenGroup (Peak.venue i).panel r) (cap : AllGrades72 (Peak.venue i).panel P r) :
    r.H ≤ 1200 ∧ r.J ≤ 1200 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 620) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg⟩ := cfg
  have u := cap .base trivial (by simp) _ le_rfl ht
  have c := (val_le.mpr hc).trans (show Dual.val (1200*unit) ≤ 1200 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h => ?_⟩
  exact (cap .full h (by simp) _ le_rfl ht).1.trans
    ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat]))
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
open Iris71.Dual Iris71.Certificate.Interval Iris71.Geo.Ruling Iris71.Geo.Flow
private theorem peakEndSmall :
    (bp0::peakLane).all (fun i => decide (((Peak.venue i).panel.sheet.row
      (Peak.venue i).panel.sheet.n).J ≤ 640*unit)) = true := by decide +kernel

theorem peakAxes : PeakAxes := by
  intro g w t h m u hn hl hu hs hm region h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o axis meas live caps
  let C := c*1000
  let Δ := keepOnly N C i t cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have loc := s.located.row
  have terms := Peak.all_terms i loc
  have prices := Peak.specs i loc
  have cfg := Peak.physical i loc
  have tune := terms.tuning hl hu
  have ctr := q.control (D:=billPeak) s hp hne terms.frame.2.2.1
  have lid := lids prices.2 o caps
  obtain ⟨left,right,full⟩ := PeakFence.endpoints (Peak.last i loc) prices.2 o caps
  have tick := o.2.1.le.trans (val_le.mpr prices.2.1)
  have small : Dual.val (((Peak.venue i).panel.sheet.row (Peak.venue i).panel.sheet.n).J) ≤ 640 :=
    (val_le.mpr (of_decide_eq_true (List.all_eq_true.mp peakEndSmall i loc))).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat])
  have f : PeakFence r P (15480/1000) := by
    refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,
      fun hc => (caps .front hc (by simp) _ le_rfl tick).2.1.trans small,
      fun hc => (caps .back trivial (fun _ => hc) _ le_rfl tick).2.2.1.trans small⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      change 15480/1000*degreeI P = 4*Lines.B*(15480/1000*(degreeG P/2+degreeI P/(4*Lines.B))-15480/1000*degreeG P/2)
      norm_num [Lines.B];ring
    simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
    change 15480/1000*degreeJ P = 4*Lines.A*(15480/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-15480/1000*degreeG P/2)
    norm_num [Lines.A];ring
  have pay : Physical72 (Peak.venue i).panel P r := by
    intro F d p hy b hx hz
    have hi := (live.budget72 hn).1
    have high := (Peak.all_ready i loc).high.symm.trans_le terms.upper
    have srv := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
    apply (q.batch (D:=billPeak) s hp).payPeak s (Sheets.frame terms.frame) tune u high
      (by decide) srv cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  obtain ⟨hv,F,d,p⟩ := live.plane
  have hc := live.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · obtain ⟨v,hv,small⟩ := f.byProbe live hv p hy hx hn cfg tune
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases small with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFrom hne o meas hv.1 (fun h => (hn h).elim) (z:=0) (fun h => (h rfl).elim)
      (Peak.small (fullObservation meas ctr caps hv) terms.ok small)
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact peakClosed (Peak.layouts i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
    (live.peakGraphRoute f hl hu hs hm region hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
end
