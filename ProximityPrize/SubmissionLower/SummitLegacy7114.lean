import ProximityPrize.SubmissionLower.SummitParent7114
import ProximityPrize.SubmissionLower.SummitPrices7114
import ProximityPrize.SubmissionLower.SummitAllocation7114
set_option Elab.async false
set_option linter.all false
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
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) : CoveredPeak x y a k N := by
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht22 : x+2*y ≤ 22
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge22
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]; exact b.cls
    · change Plane.fee θ (↑(6 : ℕ)) (↑(6 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 6 6 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [band22,val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [fee_num]
      have hv : numeratorF x y ≤ 24*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(24*28896:ℕ) at hq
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
    · rw [hf]; exact b.cls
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
    · rw [hf]; exact b.cls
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
    · rw [hf]; exact b.cls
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
    · rw [hf]; exact b.cls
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
  · rw [hf]; exact b.cls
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
    (f : PeakFence r P (15058/1000))
    (hl : 1033 ≤ h) (hu : h ≤ 1165) (hs : 827 ≤ m) (hm : m ≤ h)
    (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Tight5 g w t h m) (pr6 : Sextic.Catalog.Price6 g w t h m)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)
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
    have site := Port.Peak.site q.data hl hu hs hm lf
    refine Port.Peak.to_forest hj site hu hs pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
      (q.quartic72 p v ha' hb) (q.pair42Bound p v ha') (q.pair52Bound p v ha') ?_
    intro _ hf
    unfold smallCost
    rw [min_eq_left (by rw [if_neg (by decide : ¬ 1033 = 1644)]; exact hb')]
    exact q.tiny72 p v ha' hb hf
  exact Port.Peak.remote hy p.xy ha hb ht hbr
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
    (f : PeakFence r P (15058/1000))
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
  have anchor : fam = .weak → Weak.Site baseProjection billPeakB.g P := by
    intro he
    have hxy : planeX F = 5 ∧ planeY F = 1 := by
      unfold fam Radial.family at he
      split_ifs at he <;> first | contradiction | omega
    exact Weak.Site.of_graph p v hv hxy.1 hxy.2
  have site : Weak.ZSite baseProjection mZPeakB P :=
    Weak.ZSite.from_graph p v hv hy (by norm_num [mZPeakB,mZPeak,weakTop])
  exact chooseFrom hne o meas elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,p.peak_z (by omega)⟩,site⟩) (Peak.axis obs ok cfg hk ht path fee alert)

theorem PeakFence.endpoints {i : Bin} (cfg : Peak.Last i) (last : Peak.EndsPeak72 (Peak.venue i).panel)
    (o : OpenGroup (Peak.venue i).panel r) (cap : AllGrades72 (Peak.venue i).panel P r) :
    r.H ≤ 1200 ∧ r.J ≤ 1200 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 425) := by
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
theorem peakAxes : PeakAxes := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits _narrow cut chosen P hp hne r o axis meas live caps
  let C := 3*h*1000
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
  have ctr := q.controlPeak (D:=billPeak) s hp hne terms.frame.2.2.1
  have lid := lidsPeak prices.2 o caps
  obtain ⟨left,right,full⟩ := PeakFence.endpoints (Peak.last i loc) prices.2 o caps
  have f : PeakFence r P (15058/1000) := by
    refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,lid.front,lid.back⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      change 15058/1000*degreeI P = 4*Lines.B*(15058/1000*(degreeG P/2+degreeI P/(4*Lines.B))-15058/1000*degreeG P/2)
      norm_num [Lines.B];ring
    simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
    change 15058/1000*degreeJ P = 4*Lines.A*(15058/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-15058/1000*degreeG P/2)
    norm_num [Lines.A];ring
  have pay : Physical72 (Peak.venue i).panel P r := by
    intro F d p hy b hx hz
    have hi := (live.budget72 hn).1
    have high := (Peak.all_ready i loc).high.symm.trans_le terms.upper
    have srv := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
    apply (q.batchPeak (D:=billPeak) s hp).payPeak s (Sheets.frame terms.frame) tune u high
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
    have hnw : v ≠ .weak := by
      intro he
      subst v
      cases small with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFrom hne o meas hv.1 (fun h => (hnw h).elim) (z:=0) (fun h => (h rfl).elim)
      (Peak.small (fullObservation meas ctr caps hv) terms.ok small)
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact peakClosed (Peak.layouts i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
    (live.peakGraphRoute f hl hu hs hm hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
end

namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric
theorem upper15full : GoalPacket7101.ExcludeAt 264940000000000000 1033 5516 := by
  intro r g t B V F a w c n u lo hi
  by_cases hh : a+1166 ≤ B.natDegree
  · exact upper15 c n u hh hi
  have col : Reported72 := reported (group_allocated (classified_groups (shaped finalShape)))
  exact no_peak (peak_report (peak_of_groups (groups_of_axes peakAxes)))
    (reduce_peak col c n u lo (by omega))
end ProximityPrize.Benchmark
