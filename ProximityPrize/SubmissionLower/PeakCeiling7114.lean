import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.PeakWindow7114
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
  decide (i.hi ≤ 8420 ∧ M ≤ 100000000 ∧ r.w r.last ≤ 149300000000) &&
    r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
      (unbounded 1024 100000000) cumU cumV

def PeakLimits (M : ℕ) (a : Interval.Terms E) : Prop :=
  ∀ i ∈ (bp0 :: peakLane), ∃ r, peakLimitTest M i a r = true

theorem PeakLimits.prices (h : PeakLimits M a) (hi : i ∈ (bp0 :: peakLane)) : rat 200 i.hi ≤ 421/10 := by
  obtain ⟨_,h⟩ := h i hi
  have u := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  exact ((rat_le (by decide : 0<200)).mpr u).trans (by norm_num [rat])

theorem PeakLimits.bound1493 (h : PeakLimits M a) (hi : i ∈ (bp0 :: peakLane))
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1493 := by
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

theorem PeakLimits.bound (h : PeakLimits M a) (hi : i ∈ (bp0 :: peakLane))
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1532 := by
  exact (h.bound1493 hi h₀ ht).trans (by norm_num)

def peakBand (i : Bin) (T r p : ℕ) : CoarseRows :=
  ⟨⟨0,fun _ => 149300000000,fun b => if b=0 then 215000 else i.stop+1⟩,
    fun _ => T,fun _ => r,fun _ => p⟩

def atPeak (i : Bin) : CoarseRows :=
  if i.lo = 0 then peakBand i 3742876 9965167 10437052252401474 else
  if i.lo = 1250 then peakBand i 3742876 9710511 10410884090408562 else
  if i.lo = 2602 then peakBand i 3742876 9378309 10385709139602754 else
  if i.lo = 4072 then peakBand i 3742876 8896946 10348726249958242 else
  if i.lo = 4832 then peakBand i 3742876 8569276 10327356640176626 else
  if i.lo = 5067 then peakBand i 3742876 8441661 10319081311938898 else
  if i.lo = 5190 then peakBand i 3742876 8372292 10313353973049602 else
  if i.lo = 5294 then peakBand i 3742876 8316610 10310140263770306 else
  if i.lo = 5408 then peakBand i 3742876 8243991 10304817725548642 else
  if i.lo = 5504 then peakBand i 3742876 8182535 10300915747760146 else
  if i.lo = 5544 then peakBand i 3742876 8156922 10299525252098034 else
  if i.lo = 5591 then peakBand i 3742876 8125380 10298782222755778 else
  if i.lo = 5640 then peakBand i 3742876 8090696 10296567093372818 else
  if i.lo = 5693 then peakBand i 3742876 8055534 10295215252416354 else
  if i.lo = 5738 then peakBand i 3742876 8022472 10293621819549490 else
  if i.lo = 5788 then peakBand i 3742876 7983001 10289050900604674 else
  if i.lo = 5830 then peakBand i 3742876 7950621 10287653962491602 else
  if i.lo = 5878 then peakBand i 3742876 7915836 10286237697025698 else
  if i.lo = 5936 then peakBand i 3742876 7868812 10282446314645090 else
  if i.lo = 5997 then peakBand i 3742876 7815353 10278883639272978 else
  if i.lo = 6066 then peakBand i 3742876 7754305 10276084394337714 else
  if i.lo = 6137 then peakBand i 3742876 7691369 10273340983977298 else
  if i.lo = 6216 then peakBand i 3742876 7614270 10270303368357074 else
  if i.lo = 6270 then peakBand i 3742876 7555060 10263314382824578 else
  if i.lo = 6297 then peakBand i 3742876 7526234 10262889181062226 else
  if i.lo = 6313 then peakBand i 3742876 7506244 10261084221056050 else
  if i.lo = 6323 then peakBand i 3742876 7494803 10263320825275410 else
  if i.lo = 6331 then peakBand i 3742876 7486757 10260625733297170 else
  if i.lo = 6351 then peakBand i 3742876 7467310 10260165098054642 else
  if i.lo = 6369 then peakBand i 3742876 7444679 10260299315782594 else
  if i.lo = 6375 then peakBand i 3742876 7437738 10258114251170754 else
  if i.lo = 6379 then peakBand i 3742876 7431508 10258400940237746 else
  if i.lo = 6394 then peakBand i 3742876 7417917 10260682641613714 else
  if i.lo = 6404 then peakBand i 3742876 7402274 10256453172568962 else
  if i.lo = 6409 then peakBand i 3742876 7393597 10255553376920434 else
  if i.lo = 6415 then peakBand i 3742876 7388181 10257341157057378 else
  if i.lo = 6424 then peakBand i 3742876 7378581 10257118892499794 else
  if i.lo = 6463 then peakBand i 3742876 7337511 10254887656989458 else
  if i.lo = 6554 then peakBand i 3742876 7227836 10249720811332178 else
  if i.lo = 6658 then peakBand i 3742876 7083961 10242148783989074 else
  if i.lo = 6769 then peakBand i 3742876 6907435 10237336273133554 else
  if i.lo = 6883 then peakBand i 3742876 6698282 10228809689308754 else
  if i.lo = 6999 then peakBand i 3742876 6455819 10223217641888834 else
  if i.lo = 7115 then peakBand i 3742876 6497740 10241839546342562 else
  if i.lo = 7240 then peakBand i 3742876 6549382 10265607895358738 else
  if i.lo = 7293 then peakBand i 3742876 6577056 10277364294589778 else
  if i.lo = 7351 then peakBand i 3742876 6601851 10289651122281858 else
  if i.lo = 7411 then peakBand i 3742876 6633110 10304300181986754 else
  if i.lo = 7443 then peakBand i 3742876 6648851 10311661755932130 else
  if i.lo = 7478 then peakBand i 3742876 6667838 10318607791791634 else
  if i.lo = 7507 then peakBand i 3742876 6686935 10328790085508658 else
  if i.lo = 7519 then peakBand i 3742876 6690128 10328355220069954 else
  if i.lo = 7529 then peakBand i 3742876 6699727 10333463009926738 else
  if i.lo = 7537 then peakBand i 3742876 6702932 10336235411316306 else
  if i.lo = 7549 then peakBand i 3742876 6709353 10338580463459938 else
  if i.lo = 7645 then peakBand i 3742876 6770966 10365856727015138 else
  if i.lo = 7800 then peakBand i 3742876 6887477 10416218439786450 else
  peakBand i 0 0 0

theorem peak_limits : PeakLimits 11431922 Interval.billPeak := by
  have h : (bp0::peakLane).all (fun i => peakLimitTest 11431922 i Interval.billPeak (atPeak i)) = true := by decide +kernel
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
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1493 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1493 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound1493 s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound1493 s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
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
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale := by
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
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.peak_sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
