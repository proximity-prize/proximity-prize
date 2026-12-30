import ProximityPrize.SubmissionLower.Frost092
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.SummitJet7114
import ProximityPrize.SubmissionLower.SummitWindow7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Geo Iris71.Certificate.Data
variable {ι : Type} {pool : Finset ι} {w t : ι → ℚ}
variable {M k : ℕ} {E : ℚ} {i : Bin} {L : Layers (value M)}
variable {a : Interval.Terms E}

def peakLimitTest (M : ℕ) (i : Bin) (a : Interval.Terms E) (r : CoarseRows) : Bool :=
  decide (i.hi ≤ 8420 ∧ M ≤ 100000000 ∧ r.w r.last ≤ 146000000000) &&
    r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
      (unbounded 1024 100000000) cumU cumV

def PeakLimits (M : ℕ) (a : Interval.Terms E) : Prop :=
  ∀ i ∈ (bp0 :: peakLane), ∃ r, peakLimitTest M i a r = true

theorem PeakLimits.prices (h : PeakLimits M a) (hi : i ∈ (bp0 :: peakLane)) : rat 200 i.hi ≤ 421/10 := by
  obtain ⟨_,h⟩ := h i hi
  have u := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  exact ((rat_le (by decide : 0<200)).mpr u).trans (by norm_num [rat])

theorem PeakLimits.bound (h : PeakLimits M a) (hi : i ∈ (bp0 :: peakLane))
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1460 := by
  obtain ⟨r,hr⟩ := h i hi
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨_,hm,hf⟩ := of_decide_eq_true hc
  have he : a.g.E*a.g.V = E*Dual.V := by rw [a.gc.heavy,a.gc.volume]
  rw [← he] at h₀
  have hl : value M ≤ 1 := (Dual.val_le.mpr hm).trans (by norm_num [Dual.val,Dual.unit,rat])
  have hg := CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
  have hu := (Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
  rw [filter_true_of_mem ht] at hu
  exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num [Dual.val,Dual.unit,rat]))

def atPeak (i : Bin) : CoarseRows :=
  if i.lo = 0 then lastBand i 3773430 21932328 13732572068691026 else
  if i.lo = 1250 then lastBand i 3773430 21614280 13674900321582130 else
  if i.lo = 2602 then lastBand i 3773430 21259041 13620036409342994 else
  if i.lo = 4072 then lastBand i 3773430 20720619 13529332068760546 else
  if i.lo = 4832 then lastBand i 3773430 20352242 13471176064089010 else
  if i.lo = 5067 then lastBand i 3773430 20173979 13433298747505570 else
  if i.lo = 5190 then lastBand i 3773430 20094064 13415862254025634 else
  if i.lo = 5294 then lastBand i 3773430 20047129 13414776701041554 else
  if i.lo = 5408 then lastBand i 3773430 19942456 13393301864561538 else
  if i.lo = 5504 then lastBand i 3773430 19875675 13378836414708610 else
  if i.lo = 5544 then lastBand i 3773430 19855442 13375952344169346 else
  if i.lo = 5591 then lastBand i 3773430 19820203 13368096848984962 else
  if i.lo = 5640 then lastBand i 3773430 19777971 13363370237475698 else
  if i.lo = 5693 then lastBand i 3773430 19743307 13356957851302770 else
  if i.lo = 5738 then lastBand i 3773430 19705437 13348206855437170 else
  if i.lo = 5788 then lastBand i 3773430 19653785 13340310558063458 else
  if i.lo = 5830 then lastBand i 3773430 19619339 13332677327436642 else
  if i.lo = 5878 then lastBand i 3773430 19595066 13329685882714978 else
  if i.lo = 5936 then lastBand i 3773430 19533936 13314441970039650 else
  if i.lo = 5997 then lastBand i 3773430 19460092 13300358772276050 else
  if i.lo = 6066 then lastBand i 3773430 19393987 13290075546827586 else
  if i.lo = 6137 then lastBand i 3773430 19334261 13277761875589954 else
  if i.lo = 6216 then lastBand i 3773430 19244057 13260633546013490 else
  if i.lo = 6270 then lastBand i 3773430 19166372 13239748193794866 else
  if i.lo = 6297 then lastBand i 3773430 19149308 13237834785864498 else
  if i.lo = 6313 then lastBand i 3773430 19123615 13235862322133794 else
  if i.lo = 6323 then lastBand i 3773430 19109730 13232482182871842 else
  if i.lo = 6331 then lastBand i 3773430 19109679 13233726649645858 else
  if i.lo = 6351 then lastBand i 3773430 19099092 13232709816138530 else
  if i.lo = 6369 then lastBand i 3773430 19059645 13220777323248418 else
  if i.lo = 6375 then lastBand i 3773430 19064059 13223514291157794 else
  if i.lo = 6379 then lastBand i 3773430 19050847 13219095843552034 else
  if i.lo = 6394 then lastBand i 3773430 19047304 13220431578381090 else
  if i.lo = 6404 then lastBand i 3773430 19013934 13214599012793106 else
  if i.lo = 6409 then lastBand i 3773430 18996963 13208916771060498 else
  if i.lo = 6415 then lastBand i 3773430 19002844 13212145512725266 else
  if i.lo = 6424 then lastBand i 3773430 18991667 13209663021628178 else
  if i.lo = 6463 then lastBand i 3773430 18967683 13206669429422866 else
  if i.lo = 6554 then lastBand i 3773430 18844104 13180625821481730 else
  if i.lo = 6658 then lastBand i 3773430 18700068 13150118668778226 else
  if i.lo = 6769 then lastBand i 3773430 18528129 13116591080323794 else
  if i.lo = 6883 then lastBand i 3773430 18359630 13081270343023298 else
  if i.lo = 6999 then lastBand i 3773430 18159640 13041552632953506 else
  if i.lo = 7115 then lastBand i 3773430 17912323 12985446401424002 else
  if i.lo = 7240 then lastBand i 3773430 17636040 12927888470948434 else
  if i.lo = 7293 then lastBand i 3773430 17506525 12899913201465922 else
  if i.lo = 7351 then lastBand i 3773430 17370184 12873305879067170 else
  if i.lo = 7411 then lastBand i 3773430 17280443 12859968931871250 else
  if i.lo = 7443 then lastBand i 3773430 17202737 12844504902121986 else
  if i.lo = 7478 then lastBand i 3773430 17144760 12831987219937794 else
  if i.lo = 7507 then lastBand i 3773430 17108935 12832105331538418 else
  if i.lo = 7519 then lastBand i 3773430 17049586 12812891795339762 else
  if i.lo = 7529 then lastBand i 3773430 17048341 12816171002870258 else
  if i.lo = 7537 then lastBand i 3773430 17023535 12813866752915938 else
  if i.lo = 7549 then lastBand i 3773430 17001319 12808674137455074 else
  if i.lo = 7645 then lastBand i 3773430 16875924 12793814624352722 else
  if i.lo = 7800 then lastBand i 3773430 16594786 12759295972194706 else
  if i.lo = 8100 then lastBand i 3773430 16000924 12707080981035298 else
  if i.lo = 8400 then lastBand i 3773430 11917467 11620642159965138 else
  lastBand i 0 0 0

theorem peak_limits : PeakLimits 11673472 Interval.billPeak := by
  have h : (bp0::peakLane).all (fun i => peakLimitTest 11673472 i Interval.billPeak (atPeak i)) = true := by decide +kernel
  exact fun i hi => ⟨atPeak i,List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

open Auction
variable {τ : ℚ} {M G k f : ℕ} {L : Layers (value M)} {J P : Ideal R}
variable {a : Certificate.Interval.Terms E}

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

theorem peak_heights (s : Selection N G C E L f (bp0 :: peakLane) i j)
    (h : PeakLimits M a) :
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1460 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1460 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
      s.survey.right reg.second (fun P hp he => (reg.idle P hp he).2.2)) reg.stop⟩

theorem peak_child_adjustments (s : Selection N G C E L f (bp0 :: peakLane) i j)
    (h : PeakLimits M a) (hm : E ≤ 20) :
    (∑ A ∈ kids Δ cut, adjustment N C i A) ≤ 2105000000000 +
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) := by
  let R := kids Δ cut
  have hx : q.children.due secondProjection E ≤ 421/10 := by
    let c := q.children
    have u : c.due secondProjection E < rat 200 i.hi :=
      s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
        c.separate c.valid c.later c.nonneg c.stop
    exact u.le.trans (h.prices s.located.row)
  have he := s.survey.scale.large
  have ht (A) (ha : A ∈ R) := (seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
  unfold lineBill curvePart
  rw [sum_filter]
  apply le_trans _ (add_le_add
    (show 50000000000 * q.children.due secondProjection E ≤ 2105000000000 by linarith only [hx]) le_rfl)
  unfold Children.due
  rw [mul_sum]
  change (∑ A ∈ R, adjustment N C i A) ≤
    (∑ A ∈ R, 50000000000 * secondProjection.payment E (value 170000)
      (closeTime i N C (seating N C i A)-value 215000) A (rankKid A)) + _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have hc := (q.kid ha).2.2.2
  unfold adjustment
  by_cases hf : rankKid A = 1
  · rw [if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
    exact sheet_charge ((hc.resolve_left (fun z => by have := z.1; omega)).2) he hm (ht A ha)
  rw [if_neg hf,if_pos hf]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))

theorem peak_sum_charged (s : Selection N G C E L f (bp0 :: peakLane) i j)
    (h : PeakLimits M a) (hm : E ≤ 20) :
    (∑ P ∈ sponsors N C i Δ cut, chargedAt N C i E Δ cut P) ≤
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 945/1000*Settlement.scale := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  unfold chargedAt reserveAt mine
  rw [sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
  obtain ⟨h₁,h₂⟩ := q.peak_heights s h
  unfold Settlement.scale
  linarith only [h₁,h₂,q.peak_child_adjustments s h hm]

theorem peak_net_total (s : Selection N G C E L f (bp0 :: peakLane) i j)
    (h : PeakLimits M a) (hm : E ≤ 20) (pick : Ideal R → Family) :
    (Δ.card : ℚ) ≤
      (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).N)*Settlement.scale +
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 945/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.peak_sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
