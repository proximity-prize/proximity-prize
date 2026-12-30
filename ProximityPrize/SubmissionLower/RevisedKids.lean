import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.PeakRoutes0
import ProximityPrize.SubmissionLower.PeakRoutes1
import ProximityPrize.SubmissionLower.PeakRoutes2
import ProximityPrize.SubmissionLower.PeakRoutes3
import ProximityPrize.SubmissionLower.PeakRoutes4
import ProximityPrize.SubmissionLower.PeakRoutes5
import ProximityPrize.SubmissionLower.PeakRoutes6
import ProximityPrize.SubmissionLower.PeakRoutes7
import ProximityPrize.SubmissionLower.PeakRoutes8
import ProximityPrize.SubmissionLower.PeakRoutes9
import ProximityPrize.SubmissionLower.PeakRoutes10
import ProximityPrize.SubmissionLower.PeakRoutes11
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.PeakJet7114
import ProximityPrize.SubmissionLower.RevisedGuide
import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedWave
import ProximityPrize.SubmissionLower.RevisedService

section PackPeakVenues7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def venue (i : Bin) : Concert :=
  if i.lo = 0 then cell0 else
  if i.lo = 1250 then cell1 else
  if i.lo = 2602 then cell2 else
  if i.lo = 4072 then cell3 else
  if i.lo = 4832 then cell4 else
  if i.lo = 5067 then cell5 else
  if i.lo = 5190 then cell6 else
  if i.lo = 5294 then cell7 else
  if i.lo = 5408 then cell8 else
  if i.lo = 5504 then cell9 else
  if i.lo = 5544 then cell10 else
  if i.lo = 5591 then cell11 else
  if i.lo = 5640 then cell12 else
  if i.lo = 5693 then cell13 else
  if i.lo = 5738 then cell14 else
  if i.lo = 5788 then cell15 else
  if i.lo = 5830 then cell16 else
  if i.lo = 5878 then cell17 else
  if i.lo = 5936 then cell18 else
  if i.lo = 5997 then cell19 else
  if i.lo = 6066 then cell20 else
  if i.lo = 6137 then cell21 else
  if i.lo = 6216 then cell22 else
  if i.lo = 6270 then cell23 else
  if i.lo = 6297 then cell24 else
  if i.lo = 6313 then cell25 else
  if i.lo = 6323 then cell26 else
  if i.lo = 6331 then cell27 else
  if i.lo = 6351 then cell28 else
  if i.lo = 6369 then cell29 else
  if i.lo = 6375 then cell30 else
  if i.lo = 6379 then cell31 else
  if i.lo = 6394 then cell32 else
  if i.lo = 6404 then cell33 else
  if i.lo = 6409 then cell34 else
  if i.lo = 6415 then cell35 else
  if i.lo = 6424 then cell36 else
  if i.lo = 6463 then cell37 else
  if i.lo = 6554 then cell38 else
  if i.lo = 6658 then cell39 else
  if i.lo = 6769 then cell40 else
  if i.lo = 6883 then cell41 else
  if i.lo = 6999 then cell42 else
  if i.lo = 7115 then cell43 else
  if i.lo = 7240 then cell44 else
  if i.lo = 7293 then cell45 else
  if i.lo = 7351 then cell46 else
  if i.lo = 7411 then cell47 else
  if i.lo = 7443 then cell48 else
  if i.lo = 7478 then cell49 else
  if i.lo = 7507 then cell50 else
  if i.lo = 7519 then cell51 else
  if i.lo = 7529 then cell52 else
  if i.lo = 7537 then cell53 else
  if i.lo = 7549 then cell54 else
  if i.lo = 7645 then cell55 else
  cell56

structure Ready (i : Bin) : Prop where
  good : Certified (venue i)
  sale_eq : (venue i).core.sheet.rate = sale i
  high : (venue i).core.sheet.law.hi = i.hi
  stop : (venue i).stop = i.stop

private theorem prepend_ready {i : Bin} {l : List Bin} (h : Ready i) (t : ∀ j ∈ l, Ready j) :
    ∀ j ∈ i::l, Ready j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem all_ready : ∀ i ∈ bp0 :: peakLane, Ready i := by
  exact
    prepend_ready (i := bp0) ⟨seal0,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp1) ⟨seal1,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp2) ⟨seal2,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp3) ⟨seal3,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp4) ⟨seal4,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp5) ⟨seal5,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp6) ⟨seal6,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp7) ⟨seal7,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp8) ⟨seal8,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp9) ⟨seal9,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp10) ⟨seal10,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp11) ⟨seal11,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp12) ⟨seal12,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp13) ⟨seal13,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp14) ⟨seal14,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp15) ⟨seal15,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp16) ⟨seal16,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp17) ⟨seal17,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp18) ⟨seal18,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp19) ⟨seal19,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp20) ⟨seal20,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp21) ⟨seal21,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp22) ⟨seal22,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp23) ⟨seal23,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp24) ⟨seal24,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp25) ⟨seal25,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp26) ⟨seal26,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp27) ⟨seal27,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp28) ⟨seal28,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp29) ⟨seal29,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp30) ⟨seal30,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp31) ⟨seal31,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp32) ⟨seal32,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp33) ⟨seal33,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp34) ⟨seal34,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp35) ⟨seal35,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp36) ⟨seal36,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp37) ⟨seal37,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp38) ⟨seal38,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp39) ⟨seal39,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp40) ⟨seal40,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp41) ⟨seal41,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp42) ⟨seal42,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp43) ⟨seal43,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp44) ⟨seal44,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp45) ⟨seal45,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp46) ⟨seal46,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp47) ⟨seal47,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp48) ⟨seal48,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp49) ⟨seal49,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp50) ⟨seal50,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp51) ⟨seal51,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp52) ⟨seal52,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp53) ⟨seal53,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp54) ⟨seal54,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp55) ⟨seal55,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp56) ⟨seal56,rfl,rfl,rfl⟩ <|
    fun j hj => by simp at hj

theorem quotes {i : Bin} (hi : i ∈ bp0::peakLane) {e : Entry} {z : ℚ}
    (h : Classified (venue i) e z) :
    ∃ x : Quote, Applies x e z ∧ 10000000000000000 ≤ score x (sale i) := by
  rw [← (all_ready i hi).sale_eq]
  exact (all_ready i hi).good.award h
end Iris71.Certificate.Corridor.Auction.Peak
end PackPeakVenues7114

section PackPeakCeiling7114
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
end PackPeakCeiling7114

section PackRevisedEdges
set_option Elab.async false
-- Source module RevisedPowers
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasSimplex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
theorem full_simplex (a : ℕ) (ha : a ≤ 14448) : standard (Fin 5) Ω ^ a ≤ stageBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_five] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  refine ⟨by omega, by omega,?_⟩
  intro i
  fin_cases i
  · change m 3 ≤ 3119999+1;omega
  change m 4 ≤ 276799+1;omega
theorem degree_power_sub {a : ℕ} (P : Ideal R) (h : standard (Fin 5) Ω ^ a ≤ stageBox) :
    (a:ℚ)^dim P*deg P (standard (Fin 5) Ω) ≤ deg P stageBox := by
  rw [←deg_pow (standard_good _ _)]
  exact deg_mono P ((standard_good _ _).pow a) (padded_good slots Ω Atlas71.Physical.Revised.limits) h
theorem area5_standard (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem area5_floor (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp.ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (area5_standard hp hd)
theorem parts_count (hp : ∀ P ∈ I₀, P.IsPrime) (hd : ∀ P ∈ I₀, dim P = d)
    (hs : (∑ P ∈ I₀, area5 P d) ≤ x) : (I₀.card:ℚ)*(14448/88024:ℚ)^d ≤ x := by
  simpa using (sum_le_sum (s:=I₀) fun i hi => area5_floor (hp i hi) (hd i hi)).trans hs
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasPowerBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
def PowersFree (π : R →ₐ[K] S) (J : Ideal S) (n : ℕ) (j : σ) : Prop :=
  ∀ r : Fin n → R, (∑ i, π (r i) * MvPolynomial.X j ^ i.val) ∈ J → ∀ i, π (r i) ∈ J
theorem PowersFree.indep (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) :
    LinearIndependent E (fun i : Fin n => δ (MvPolynomial.X j) ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a b hb ha using fun i => hm (c i)
  let D := ∏ i, b i
  let f := fun i => a i * ∏ j ∈ univ.erase i, b j
  have hn : θ D ≠ 0 := by
    unfold D;rw [map_prod];exact prod_ne_zero_iff.mpr fun i _ => hb i
  have hh (i) : θ (f i) = θ D * c i := by
    have hx : b i * (∏ j ∈ univ.erase i, b j) = D := mul_prod_erase _ b (mem_univ _)
    rw [←ha i,←hx,map_mul]
    rw [map_mul]
    field_simp [hb i]
  have hv (i) : δ (π (f i)) = algebraMap E L (θ D * c i) := by
    rw [← hh,←AlgHom.comp_apply,h]
    rfl
  have ht : (∑ i, π (f i) * MvPolynomial.X j ^ i.val) ∈ RingHom.ker δ := by
    rw [RingHom.mem_ker,map_sum]
    simp only [Algebra.smul_def] at hc
    simp only [map_mul,hv,map_pow,mul_assoc]
    rw [←mul_sum]
    exact mul_eq_zero_of_right _ hc
  have hz := RingHom.mem_ker.mp (hp f ht i)
  change δ (π (f i)) = 0 at hz
  rw [hv] at hz
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E L).injective).mp hz)).resolve_left hn
theorem PowersFree.size (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) {m : ℕ} (he : n ≤ m) :
    n ≤ extensionSize E δ m := by
  have := ((standard_good σ K).pow m).2
  let U := «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)
  have hu (i : Fin n) : δ (MvPolynomial.X j) ^ i.val ∈ U := by
    apply over_mem
    refine ⟨MvPolynomial.X j ^ i.val,?_,map_pow δ _ _⟩
    change MvPolynomial.X j ^ i.val ∈ standard σ K ^ m
    rw [standard_pow,mem_restrictTotalDegree]
    exact ((totalDegree_pow _ _).trans (by simpa using (i.isLt.le.trans he)))
  haveI : Module.Finite E U := by unfold U;infer_instance
  simpa [extensionSize,U] using ((hp.indep hm h).codRestrict U hu).fintype_card_le_finrank
end Atlas71.Multi
end
end

/- AtlasPowerFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
variable [Infinite K]
theorem powers_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) = dim (RingHom.ker θ)) (hfree : PowersFree π (RingHom.ker δ) n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (l.map (carry π)) = (d:ℚ)*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := horizontal hm h hp (hd.le.trans hq) hq
  refine ⟨extensionSize E δ (r+n),hfree.size hm h (Nat.le_add_left ..),?_⟩
  intro l hl hd'
  obtain ⟨s,hs⟩ := horizontal hm h hl (hd.le.trans hd') hd'
  have he := (hr (r+n+s) (by omega)).symm.trans (hr (r+n) (Nat.le_add_right ..))
  rw [hs (r+n+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem projection_floor (hj : J.IsPrime)
    (π : R →ₐ[K] S) (hd : dim J = dim (J.comap π)) (hfree : PowersFree π J n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (J.comap π) ≤ l.length →
      mixed J (l.map (carry π)) = (d:ℚ)*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := powers_projection (j:=j) (n:=n) (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd)
    (by rw [ker_geomPoint];exact hfree)
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPowerTangent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
theorem derivation_free [CharP K p] (hp : J.IsPrime) (D : Derivation K S S)
    (hj : D (MvPolynomial.X j) ∉ J) (hπ : ∀ r, D (π r) = 0)
    (hD : ∀ f ∈ J, D f ∈ J) (h : n ≤ p) : PowersFree π J n j := by
  induction n with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ n ih =>
    intro r hr i
    let x := (MvPolynomial.X j : S)
    let g : Fin n → R := fun i => (i.succ.val:R) * r i.succ
    have he : D (∑ i, π (r i) * x ^ i.val) = D x * (∑ i, π (g i) * x ^ i.val) := by
      rw [Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,mul_one,hπ,zero_add,map_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Derivation.leibniz,hπ,Derivation.leibniz_pow,smul_zero,add_zero,smul_eq_mul,
        nsmul_eq_mul,Fin.val_succ,Nat.add_sub_cancel]
      unfold g
      rw [map_mul,map_natCast,Fin.val_succ]
      ring
    have hm := hD _ hr
    rw [he] at hm
    have ht := ih (by omega) g ((hp.mem_or_mem hm).resolve_left hj)
    have hs (v : Fin n) : π (r v.succ) ∈ J := by
      have hn : (v.succ.val:K) ≠ 0 := by
        rw [Ne,CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by simp) (v.succ.isLt.trans_le h)
      have hh := ht v
      unfold g at hh
      rw [map_mul,map_natCast] at hh
      refine (hp.mem_or_mem hh).resolve_left ?_
      rw [←map_natCast (algebraMap K S)]
      exact fun hz => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
        ((isUnit_iff_ne_zero.mpr hn).map _))
    refine Fin.cases ?_ hs i
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hr
    exact (J.add_mem_iff_left (J.sum_mem fun v _ => Ideal.mul_mem_right _ _ (hs v))).mp hr
theorem kills_rename {f : ι → σ} (D : Derivation K S S)
    (hx : ∀ i, D (MvPolynomial.X (f i)) = 0) (a : R) :
    D (rename f a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C];exact D.map_algebraMap _
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha => rw [map_mul,rename_X,Derivation.leibniz,hx,ha,smul_zero,smul_zero,add_zero]
end Atlas71.Multi
end
end

/- AtlasPowerJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
theorem one_free (h : ¬ OneLight P) (hf : F ∈ P) : pderiv 3 F ∈ P ∧ pderiv 4 F ∈ P :=
  ⟨Classical.byContradiction fun h' => h ⟨F,hf,Or.inl h'⟩,Classical.byContradiction fun h' => h ⟨F,hf,Or.inr h'⟩⟩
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
theorem powers_jet (hp : P.IsPrime) (h : ¬ TwoLight P) :
    ∃ j, PowersFree fromJet P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨D,hd,hv,j,hj⟩ := seed_normal hp h
  exact ⟨j,derivation_free hp D hj (kills_rename D hv) hd le_rfl⟩
theorem jet_bound (hp : P.IsPrime) (h : ¬ TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*deg (jetIdeal P) jetBox ≤ deg P «Y» := by
  obtain ⟨j,hj⟩ := powers_jet hp h
  obtain ⟨a,ha,he⟩ := projection_floor hp fromJet hd hj
  have hh := he _ (ProperList.replicate jet_box_good (dim P)) (by
    rw [List.length_replicate];exact hd.ge)
  rw [List.map_replicate,show carry fromJet jetBox = «Y» from jet_box_eq] at hh
  rw [deg,deg,hh,hd]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deg_nonneg jet_box_good _)
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasPowerAxis71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
def jetMass (P : Ideal R) := deg (jetIdeal P) jetBox/88024^(dim (jetIdeal P))
theorem jetMass_nn (P : Ideal R) : 0 ≤ jetMass P :=
  div_nonneg (deg_nonneg jet_box_good _) (by positivity)
theorem jetMass_top (hp : P.IsPrime) (hd : dim (jetIdeal P) = 3) :
    jetMass P = Dual.V := by
  have hz : jetIdeal P = ⊥ := (prime_eq_of_dim (show (⊥ : Ideal JetRing).IsPrime from inferInstance)
    (hp.comap fromJet).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
  let V := boxSpace threeSlots Ω 88021 28892 (rest orderBoth limits)
  have hn : V ≠ ⊥ := by
    have he : (1:JetRing) ∈ V := box_one threeSlots
    intro h
    rw [h,Submodule.mem_bot] at he
    exact one_ne_zero he
  obtain ⟨d,q⟩ := data_exists (E:=threeSlots) (A:=rest orderBoth limits) MonomialOrder.lex
    (Fintype.card_fin 3) le_rfl hn le_rfl
  have he : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  rw [jetMass,hd,hz,jetBox,q.stage.dim_deg.2,he,base_mass]
  ring
theorem jet_wide : «Y» ≤ stageBox := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  apply (box_mem slots).mpr
  exact ⟨h₁,h₂,fun i => (h₃ i).trans (by fin_cases i <;> exact Nat.zero_le _)⟩
theorem jet_cost (hp : P.IsPrime) (h : ¬TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*jetMass P ≤ area5 P (dim P) := by
  have hh := (jet_bound hp h hd).trans (deg_mono _ jet_good (padded_good ..) jet_wide)
  rw [area5,jetMass,←hd,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by positivity)
end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedBases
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
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
abbrev incl (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n+1)) k := rename Fin.castSucc
def axes (I : Ideal B) : A →ₐ[k] Polynomial (B ⧸ I) :=
  (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k I)).comp (roll k n).toAlgHom
def cyl (I : Ideal B) := RingHom.ker (axes I)
def base (P : Ideal A) := P.comap (incl k n)
theorem axes_eq (f : A) : axes I f = Polynomial.map (Ideal.Quotient.mk I) (roll k n f) := rfl
theorem cylinder_prime (hp : I.IsPrime) : (cyl I).IsPrime := RingHom.ker_isPrime _
theorem cylinder_mem (f : A) : f ∈ cyl I ↔ ∀ i, (roll k n f).coeff i ∈ I := by
  rw [cyl,RingHom.mem_ker,axes_eq,Polynomial.ext_iff]
  simp only [Polynomial.coeff_zero,Polynomial.coeff_map,Ideal.Quotient.eq_zero_iff_mem]
theorem cylinder_dim (hp : I.IsPrime) : dim (cyl I) = dim I + 1 := by
  have hs : Function.Surjective (axes I) := (Polynomial.map_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective).comp (roll k n).surjective
  have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ cyl I) (A':=Polynomial (B ⧸ I))
    (Ideal.quotientKerAlgEquivOfSurjective (f:=axes I) hs)
  rw [←trdeg_add_eq k (B ⧸ I) («A»:=Polynomial (B ⧸ I)),Polynomial.trdeg_of_isDomain,quotient_dimension hp,
    quotient_dimension (cylinder_prime hp)] at he
  exact_mod_cast he
theorem roll_X : roll k n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  rw [roll_eq,rename_X,finRotate_last,finSuccEquiv_X_zero]
theorem cyl_le (P : Ideal A) : cyl (base P) ≤ P := by
  intro f hf
  have hh := (cylinder_mem f).mp hf
  have he : f = ∑ i ∈ (roll k n f).support,
      incl k n ((roll k n f).coeff i) * MvPolynomial.X (Fin.last n)^i := by
    apply (roll k n).injective
    rw [map_sum]
    simp only [map_mul, map_pow, roll_X, incl, roll_rename]
    exact Polynomial.as_sum_support_C_mul_X_pow _
  rw [he]
  exact P.sum_mem (fun i _ => Ideal.mul_mem_right _ _ (hh i))
theorem base_step (hp : P.IsPrime) : dim P ≤ dim (base P) + 1 :=
  (dim_anti (cyl_le P)).trans_eq (cylinder_dim (hp.comap (incl k n)))
theorem cylinder_of_dim (hp : P.IsPrime) (hd : dim (base P) < dim P) : cyl (base P) = P :=
  prime_eq_of_dim (cylinder_prime (hp.comap _)) hp.ne_top (cyl_le P)
    (by rw [cylinder_dim (I:=base P) (hp.comap (incl k n))];exact hd)
end Atlas71.Last
end
end

/- AtlasCylinderCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
theorem axes_surj (I : Ideal B) : Function.Surjective (axes I) :=
  (Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
    (roll k n).surjective
theorem axes_t (I : Ideal B) : axes I tₓ = Polynomial.X := by
  rw [axes_eq,roll_X,Polynomial.map_X]
theorem axes_incl (I : Ideal B) (f : B) :
    axes I (incl k n f) = Polynomial.C (Ideal.Quotient.mk I f) := by
  rw [axes_eq,incl,roll_rename,Polynomial.map_C]
theorem cyl_comap (I : Ideal B) : base (cyl I) = I := by
  ext f
  rw [base,Ideal.mem_comap,cyl,RingHom.mem_ker,axes_incl,Polynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]
def atZero (I : Ideal B) : A →ₐ[k] B ⧸ I :=
  ((Polynomial.aeval 0).restrictScalars k).comp (axes I)
theorem atZero_eq (I : Ideal B) (f : A) :
    atZero I f = Polynomial.eval 0 (axes I f) := rfl
theorem atZero_comap (I : Ideal B) : base (RingHom.ker (atZero I)) = I := by
  ext f
  rw [base,Ideal.mem_comap,RingHom.mem_ker,atZero_eq,axes_incl,
    Polynomial.eval_C,Ideal.Quotient.eq_zero_iff_mem]
theorem atZero_cut (I : Ideal B) : cyl I ⊔ Ideal.span {tₓ} = RingHom.ker (atZero I) := by
  apply le_antisymm
  · apply sup_le
    · intro f hf
      have hh : axes I f = 0 := hf
      rw [RingHom.mem_ker,atZero_eq,hh,Polynomial.eval_zero]
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,atZero_eq,axes_t,Polynomial.eval_X]
  intro f hf
  rw [RingHom.mem_ker,atZero_eq,←Polynomial.coeff_zero_eq_eval_zero] at hf
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_iff.mpr hf
  obtain ⟨u,rfl⟩ := axes_surj I g
  have he : f - tₓ * u ∈ cyl I := by
    rw [cyl,RingHom.mem_ker,map_sub,map_mul,axes_t,hg,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,he,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩
theorem atZero_dim (hp : I.IsPrime) : dim (RingHom.ker (atZero I)) = dim I := by
  have hs : Function.Surjective (atZero I) := by
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨incl k n y,by rw [atZero_eq,axes_incl,Polynomial.eval_C]⟩
  have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ RingHom.ker (atZero I)) (A':=B ⧸ I)
    (Ideal.quotientKerAlgEquivOfSurjective hs)
  rw [quotient_dimension (RingHom.ker_isPrime _),quotient_dimension hp] at he
  exact_mod_cast he
end Atlas71.Last
end
end

/- AtlasCylinderSize71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
variable [Infinite k]
variable {l : List (Submodule k (MvPolynomial (Fin n) k))}
def ray (k : Type) [Field k] (n : ℕ) := varied k (MvPolynomial.X (Fin.last n) :
  MvPolynomial (Fin (n+1)) k)
theorem cylinder_cut (hp : I.IsPrime) (hl : ProperList l) (hd : dim I ≤ l.length) :
    mixed I l ≤ mixed (cyl I) (ray k n :: l.map (carry (incl k n))) := by
  have ht : tₓ ∉ cyl I := by
    rw [cyl,RingHom.mem_ker,axes_t]
    exact Polynomial.X_ne_zero
  have hh : NZ (cyl I) tₓ := fun _ h => ((cylinder_prime hp).mem_or_mem h).resolve_left ht
  have h₀ : ProperList (l.map (carry (incl k n))) := by
    intro B₀ h
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp h
    exact carry_good _ (hl _ hV)
  have hx := hh.mixed_cut h₀ (by rw [cylinder_dim hp,List.length_map];omega)
    (varied_good tₓ) (Submodule.subset_span (by simp))
  rw [atZero_cut] at hx
  apply le_trans _ hx
  obtain ⟨a,ha,he⟩ := projection_degree (RingHom.ker_isPrime (atZero I)) (incl k n)
    ((atZero_dim hp).trans (congrArg dim (atZero_comap I).symm))
  have hv := he l hl ((congrArg dim (atZero_comap I)).le.trans hd)
  change _ = _ * mixed (base (RingHom.ker (atZero I))) l at hv
  rw [atZero_comap] at hv
  rw [hv]
  exact le_mul_of_one_le_left (mixed_nonneg hl hd) (by exact_mod_cast (show 1 ≤ a from ha))
theorem cylinder_bound (hp : P.IsPrime) (he : dim P = dim (base P)+1)
    (hl : ProperList l) (hd : dim (base P) ≤ l.length) :
    mixed (base P) l ≤ mixed P (ray k n :: l.map (carry (incl k n))) := by
  have h := cylinder_cut (I:=base P) (hp.comap _) hl hd
  rwa [cylinder_of_dim hp (by omega)] at h
end Atlas71.Last
end
end

/- AtlasExtraSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
abbrev Ring4 := MvPolynomial (Fin 4) Ω
def retainVar (i : Fin 5) : Fin 4 → Fin 5 := ![0,1,2,i]
def projectVar (i : Fin 5) : Ring4 →ₐ[Ω] R := rename (retainVar i)
def removeOne (i : Fin 5) (P : Ideal R) := P.comap (projectVar i)
def segment (i : Fin 5) := varied Ω (MvPolynomial.X i : R)
theorem projectVar_cast (i : Fin 5) :
    (projectVar i).comp (incl Ω 3) = fromJet := by
  ext j : 1
  simp only [projectVar,incl,fromJet,AlgHom.comp_apply,MvPolynomial.rename_X]
  fin_cases j <;> rfl
theorem projectVar_s : projectVar 3 = incl Ω 4 := by
  have he : retainVar 3 = Fin.castSucc := by funext i;fin_cases i <;> rfl
  rw [projectVar,he]
theorem first_base (P : Ideal R) : removeOne 3 P = base (n:=4) P := by
  rw [removeOne,projectVar_s];rfl
theorem extra_base (P : Ideal R) (i : Fin 5) : base (n:=3) (removeOne i P) = jetIdeal P := by
  ext f
  change (projectVar i).comp (incl Ω 3) f ∈ P ↔ fromJet f ∈ P
  rw [projectVar_cast]
theorem roll_project (f : Ring4) :
    roll Ω 4 (projectVar 4 f) = Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 f) := by
  let h := (roll Ω 4).toAlgHom.comp (projectVar 4)
  let h' := (Polynomial.mapAlgHom (incl Ω 3)).comp (roll Ω 3).toAlgHom
  have he : h = h' := by
    ext i : 1
    change roll Ω 4 (projectVar 4 (MvPolynomial.X i)) =
      Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 (MvPolynomial.X i))
    induction i using Fin.lastCases with
    | last =>
      rw [projectVar,MvPolynomial.rename_X,roll_X,Polynomial.map_X]
      exact roll_X (n:=4)
    | cast i =>
      rw [projectVar,MvPolynomial.rename_X]
      have hh : retainVar 4 i.castSucc = i.castSucc.castSucc := by fin_cases i <;> rfl
      rw [hh,←MvPolynomial.rename_X,roll_rename,←MvPolynomial.rename_X,roll_rename,Polynomial.map_C]
      rfl
  exact AlgHom.congr_fun he f
theorem extra_t (hp : P.IsPrime) (hd : dim (removeOne 3 P) < dim P) :
    removeOne 4 P = cyl (n:=3) (jetIdeal P) := by
  rw [first_base] at hd
  have hc := cylinder_of_dim (n:=4) hp hd
  ext f
  rw [removeOne,Ideal.mem_comap,cylinder_mem]
  conv_lhs => rw [←hc]
  rw [cylinder_mem,roll_project]
  simp only [Polynomial.coeff_map,←extra_base P 3,first_base]
  rfl
theorem jet_steps (hp : P.IsPrime) (i : Fin 5) :
    dim (jetIdeal P) ≤ dim (removeOne i P) ∧ dim (removeOne i P) ≤ dim (jetIdeal P)+1 := by
  have h : (removeOne i P).IsPrime := hp.comap _
  rw [← extra_base P i]
  exact ⟨dim_pullback _ h,base_step h⟩
theorem select_seed (hp : P.IsPrime) (hd : dim (jetIdeal P) < dim P) :
    dim (removeOne 3 P) = dim (jetIdeal P)+1 ∨ dim (removeOne 4 P) = dim (jetIdeal P)+1 := by
  by_cases he : dim (removeOne 3 P) < dim P
  · right;rw [extra_t hp he,cylinder_dim (I:=jetIdeal P) (hp.comap _)]
  exact Or.inl (le_antisymm (jet_steps hp 3).2 (by omega))
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem carry_ray (i : Fin 5) :
    carry (projectVar i) (ray Ω 3) = segment i := by
  simp [carry,projectVar,ray,varied,segment,Submodule.map_span]
  rfl
theorem carry_jet (i : Fin 5) :
    carry (projectVar i) (carry (incl Ω 3) jetBox) = «Y» := by
  have h : carry ((projectVar i).comp (incl Ω 3)) jetBox = «Y» := by
    rw [projectVar_cast];exact jet_box_eq
  rw [carry,carry,←Submodule.map_comp]
  exact h
theorem independent_seed (hp : P.IsPrime) (h : ¬OneLight P) (hs : i₀ = 3 ∨ i₀ = 4) :
    ∃ j, PowersFree (projectVar i₀) P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  rcases hs with rfl | rfl
  · exact ⟨4,derivation_free hp (pderiv 4) (by rw [pderiv_X_self];exact hp.one_notMem)
      (kills_rename (f:=retainVar 3) _ (fun i => pderiv_X_of_ne (by fin_cases i <;> decide)))
      (fun _ hf => (one_free h hf).2) le_rfl⟩
  exact ⟨3,derivation_free hp (pderiv 3) (by rw [pderiv_X_self];exact hp.one_notMem)
      (kills_rename (f:=retainVar 4) _ (fun i => pderiv_X_of_ne (by fin_cases i <;> decide)))
      (fun _ hf => (one_free h hf).1) le_rfl⟩
theorem seed_deg (hp : P.IsPrime) (he : dim P = dim (jetIdeal P)+1)
    (hd : dim P = dim (removeOne i₀ P)) (hs : i₀ = 3 ∨ i₀ = 4)
    (hn : n = 1 ∨ (n = p7000 ∧ ¬ OneLight P)) :
    (n:ℚ)*deg (jetIdeal P) jetBox ≤ mixed P (segment i₀::List.replicate (dim (jetIdeal P)) «Y») := by
  have ha : ∃ a : ℕ, n ≤ a ∧ ∀ l : List (Submodule Ω Ring4), ProperList l →
      dim (removeOne i₀ P) ≤ l.length →
      mixed P (l.map (carry (projectVar i₀))) = (a:ℚ)*mixed (removeOne i₀ P) l := by
    rcases hn with rfl | ⟨rfl,hn⟩
    · exact projection_degree hp (projectVar i₀) hd
    obtain ⟨j,hj⟩ := independent_seed hp hn hs
    exact projection_floor hp _ hd hj
  obtain ⟨a,ha,hm⟩ := ha
  have hp' : (removeOne i₀ P).IsPrime := hp.comap _
  have hc := cylinder_bound (n:=3) hp' (by rw [extra_base,←hd,he])
    (ProperList.replicate jet_box_good (dim (jetIdeal P))) (by rw [extra_base,List.length_replicate])
  rw [extra_base,List.map_replicate] at hc
  have hm' := hm _ ((ProperList.replicate (carry_good (incl Ω 3) jet_box_good)
    (dim (jetIdeal P))).cons (varied_good (MvPolynomial.X (Fin.last 3) : Ring4))) (by
      rw [List.length_cons,List.length_replicate,←hd,he])
  change mixed P ((ray Ω 3::List.replicate (dim (jetIdeal P))
    (carry (incl Ω 3) jetBox)).map (carry (projectVar i₀))) = _ at hm'
  rw [List.map_cons,List.map_replicate,carry_jet,carry_ray] at hm'
  rw [hm']
  exact mul_le_mul (Nat.cast_le.mpr ha) hc (deg_nonneg jet_box_good _) (by positivity)
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem jet_simplex (hk : k ≤ 14448) : standard (Fin 3) Ω ^ k ≤ jetBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [jetBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  exact ⟨by omega,by omega,fun i => Fin.elim0 i⟩
theorem jetSimplex_power {J : Ideal JetRing} (h : standard (Fin 3) Ω ^ k ≤ jetBox) :
    (k:ℚ)^dim J * deg J (standard (Fin 3) Ω) ≤ deg J jetBox := by
  rw [←deg_pow (standard_good ..)]
  exact deg_mono _ ((standard_good ..).pow k) jet_box_good h
theorem jetMass_floor (hp : P.IsPrime) :
    (14448/88024:ℚ)^dim (jetIdeal P) ≤ jetMass P := by
  let D := standard (Fin 3) Ω
  have hh : 0 < deg (jetIdeal P) D := deg_positive
    (show (jetIdeal P).IsPrime from hp.comap _).ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg (jetIdeal P) D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) by omega)
  have he := jetSimplex_power (J:=jetIdeal P) (k:=14448) (jet_simplex le_rfl)
  rw [jetMass,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast at he
  exact (le_mul_of_one_le_right (by positivity) h).trans he
theorem segment_wide (hk : k ≤ 276800) (hs : i₀ = 3 ∨ i₀ = 4) : segment i₀ ^ k ≤ stageBox := by
  have hb (f : R) (a : Fin 2 → ℕ) (ha : ∀ i, a i ≤ Atlas71.Physical.Revised.limits i+1)
      (hf : f ∈ boxSpace slots Ω 0 0 a) : f ∈ stageBox := by
    obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
    apply (box_mem slots).mpr
    exact ⟨h₁.trans (by decide),h₂.trans (by decide),fun i => (h₃ i).trans (ha i)⟩
  rcases hs with rfl | rfl
  · rw [segment,← S_varied,S,seeds_pow]
    exact fun f hf => hb f _ (by intro i;fin_cases i <;> simp [Atlas71.Physical.Revised.limits];omega) hf
  rw [segment,← T_varied,T,seeds_pow]
  exact fun f hf => hb f _ (by intro i;fin_cases i <;> simp [Atlas71.Physical.Revised.limits];omega) hf
theorem segment_mass_aux (hk : k ≤ 276800) (hs : i₀ = 3 ∨ i₀ = 4) (hd : dim P = d+1) :
    (k:ℚ)*mixed P (segment i₀::List.replicate d «Y») ≤ deg P stageBox := by
  have h₁ := ProperList.replicate jet_good d
  have h₂ : Good (segment i₀) := varied_good _
  have h₃ : Good stageBox := padded_good ..
  have hv := mixed_mono (I:=P) h₁ (by simp [hd]) (h₂.pow k) h₃ (segment_wide hk hs)
  rw [mixed_pow h₁ (by simp [hd]) h₂] at hv
  rw [deg,hd,List.replicate_succ]
  refine le_trans hv ?_
  have h₄ : ProperList [stageBox] := by simpa [ProperList] using h₃
  have hh := replicate_mono (I:=P) (n:=d) h₄ (by simp [hd]) jet_good h₃ jet_wide
  rw [mixed_perm (h₁.cons h₃) (by simp [hd]) (List.perm_append_singleton _ _).symm,
      mixed_perm ((ProperList.replicate h₃ d).cons h₃) (by simp [hd]) (List.perm_append_singleton _ _).symm]
  exact hh
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraLight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem seed_price (hp : P.IsPrime) (he : dim P = dim (jetIdeal P)+1)
    (hn : n = 1 ∨ (n = p7000 ∧ ¬ OneLight P)) :
    Settlement.B*(n:ℚ)*jetMass P ≤ area5 P (dim P) := by
  have ha (i : Fin 5) (hs : i = 3 ∨ i = 4) (hd : dim (removeOne i P) = dim (jetIdeal P)+1) :
      Settlement.B*(n:ℚ)*jetMass P ≤ area5 P (dim P) := by
    have hh := (mul_le_mul_of_nonneg_left (seed_deg hp he (he.trans hd.symm) hs hn)
      (show (0:ℚ) ≤ (276800:ℕ) by norm_num)).trans (segment_mass_aux (by decide : 276800 ≤ 276800) hs he)
    push_cast at hh
    unfold Settlement.B jetMass area5
    rw [he,pow_succ]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hh using 1
    field_simp
  rcases select_seed hp (by omega) with h|h
  · exact ha 3 (.inl rfl) h
  exact ha 4 (.inr rfl) h
/-- In dimension three there are two copies of the chosen segment in
the linear part of the expansion with one fixed jet factor. -/
private theorem twice_segment_aux (hu : Good U) (hv : Good V) (hd : dim P = 3)
    (e : stageBox = «Y» * U^k * V^n) (hn : 276800 ≤ n) :
    (553600:ℚ) * mixed P [V,«Y»,«Y»] ≤ deg P stageBox := by
  have hw : Good stageBox := padded_good ..
  have h₀ := mixed_mono (I:=P) (repeat_pair hw hw) hd.le jet_good hw jet_wide
  rw [deg,hd]
  refine le_trans ?_ h₀
  rw [e,full_seed jet_good (jet_good.mul (hu.pow k)) hv hd]
  have h₁ := mixed_nonneg (I:=P)
    ((repeat_pair (jet_good.mul (hu.pow k)) jet_good).cons (jet_good.mul (hu.pow k))) hd.le
  have h₂ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hv) hd.le
  have h₃ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hu) hd.le
  have h₄ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons jet_good) hd.le
  have h₅ : (553600:ℚ) ≤ 2*(n:ℚ) := by exact_mod_cast (show 553600 ≤ 2*n by omega)
  have he := mixed_perm (I:=P) ((repeat_pair jet_good jet_good).cons hv) hd.le
    ((List.Perm.swap «Y» V [«Y»]).trans ((List.Perm.swap «Y» V []).cons «Y»))
  rw [he,mixed_plus (repeat_pair jet_good hv) hd.le jet_good hu]
  linarith only [h₁,mul_nonneg (sq_nonneg (n:ℚ)) h₂,
    mul_nonneg (show 0 ≤ 2*(n:ℚ) by positivity) (mul_nonneg (Nat.cast_nonneg k) h₃),
    mul_le_mul_of_nonneg_right h₅ h₄]
private theorem twice_segment (hs : i₀ = 3 ∨ i₀ = 4) (hd : dim P = 3) :
    (553600:ℚ) * mixed P [segment i₀,«Y»,«Y»] ≤ deg P stageBox := by
  rcases hs with rfl | rfl
  · rw [segment,← S_varied]
    exact twice_segment_aux T_good S_good hd
      (show stageBox = «Y» * T^276800 * S^3120000 by rw [full_face,mul_right_comm]) (by decide)
  rw [segment,← T_varied]
  exact twice_segment_aux S_good T_good hd full_face (by decide)
theorem double_seed_price (hp : P.IsPrime) (hd : dim P = 3) (hj : dim (jetIdeal P) = 2)
    (hn : ¬ OneLight P) :
    2*Settlement.B*(p7000:ℚ)*jetMass P ≤ area5 P 3 := by
  have he : dim P = dim (jetIdeal P)+1 := by omega
  have ha (i : Fin 5) (hs : i = 3 ∨ i = 4) (h : dim (removeOne i P) = dim (jetIdeal P)+1) :
      2*Settlement.B*(p7000:ℚ)*jetMass P ≤ area5 P 3 := by
    have hs' := seed_deg hp he (he.trans h.symm) hs (.inr ⟨rfl,hn⟩)
    rw [hj] at hs'
    have h₁ := (mul_le_mul_of_nonneg_left hs' (show (0:ℚ) ≤ 553600 by norm_num)).trans
      (twice_segment hs hd)
    rw [Settlement.B,jetMass,area5,hj]
    apply (le_div_iff₀ (by norm_num)).mpr
    convert h₁ using 1
    ring
  rcases select_seed hp (by omega) with h|h
  · exact ha 3 (.inl rfl) h
  exact ha 4 (.inr rfl) h
theorem jet_dimension (hp : P.IsPrime) :
    dim (jetIdeal P) ≤ dim P ∧ dim P ≤ dim (jetIdeal P)+2 := by
  have hh := base_step (n:=4) hp
  rw [←first_base] at hh
  exact ⟨dim_pullback _ hp,by have := (jet_steps hp 3).2;omega⟩
end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedEdges
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasGraphPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem power_colon (h : NZ P F) (n : ℕ) :
    (P ⊔ Ideal.span {F^(n+1)}).colon {F} = P ⊔ Ideal.span {F^n} := by
  ext x
  rw [Submodule.mem_colon_singleton]
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have hu' : x-y*F^n ∈ P := by
      apply h
      rw [show F*(x-y*F^n) = u by rw [pow_succ] at he;linear_combination -he]
      exact hu
    simpa using Submodule.add_mem_sup hu' (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩ : y*F^n ∈ Ideal.span {F^n})
  intro hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  rw [smul_eq_mul,add_mul,mul_assoc,← pow_succ]
  exact Submodule.add_mem_sup (P.mul_mem_right _ hu) (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩)
theorem power_nested (P : Ideal R) (F : R) (n : ℕ) :
    P ⊔ Ideal.span {F^(n+1)} ⊔ Ideal.span {F} = P ⊔ Ideal.span {F} := by
  rw [sup_assoc]
  congr 1
  apply sup_eq_right.mpr
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  rw [pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F)
theorem power_lower (hf : NZ P F) (hl : ProperList L) (hd : dim P ≤ L.length+1) (hn : 0 < n) :
    (n:ℚ) * mixed (P ⊔ Ideal.span {F}) L ≤ mixed (P ⊔ Ideal.span {F^n}) L := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := symbol_split hl ((hf.pow (n+1)).cut_dim hd) F
    rw [power_colon hf,power_nested] at hh
    have he : mixed (P ⊔ Ideal.span {F}) L + mixed (P ⊔ Ideal.span {F^n}) L ≤
        mixed (P ⊔ Ideal.span {F^(n+1)}) L := by
      unfold mixed
      exact_mod_cast hh
    push_cast
    linarith only [he,ih]
theorem power_compare (hf : NZ P F) (hl : ProperList L) (hd : dim P ≤ L.length+1)
    (hn : 0 < n) (h : F^n-H ∈ P) (hu : Good U) (hv : H ∈ U) :
    (n:ℚ) * mixed (P ⊔ Ideal.span {F}) L ≤ mixed P (U::L) := by
  have hq : NZ P H := by
    intro x hx
    apply hf.pow n
    have hx' := P.mul_mem_right x h
    rw [sub_mul] at hx'
    simpa using P.add_mem hx' hx
  have hh : P ⊔ Ideal.span {F^n} = P ⊔ Ideal.span {H} := by
    apply le_antisymm <;> apply sup_le le_sup_left <;> apply Ideal.span_le.mpr <;>
      apply Set.singleton_subset_iff.mpr
    · simpa using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self H)
    simpa using Submodule.add_mem_sup (P.neg_mem h) (Ideal.mem_span_singleton_self (F^n))
  refine (power_lower hf hl hd hn).trans ?_
  rw [hh]
  exact hq.mixed_cut hl hd hu hv
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasGraphFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem solid_standard (hp : P ≠ ⊤) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem solid_floor (hp : P ≠ ⊤) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (solid_standard hp hd)
def edgeCost (U : System) (P : Ideal R) (d : ℕ) :=
  mixed P (U::List.replicate d stageBox) / 88024^d
theorem edge_nn (hu : Good U) (hd : dim P = d+1) : 0 ≤ edgeCost U P d :=
  div_nonneg (mixed_nonneg ((ProperList.replicate (padded_good ..) _).cons hu) (by simp [hd]))
    (by positivity)
theorem graph_minimum (hp : P.IsPrime) (hd : dim P = d+1) (hs : Nonconstant P 3)
    (he : pEquation ∈ P) (hm : P ≤ stamp g w₀ z₀) :
    p7000*(14448/88024:ℚ)^d ≤ edgeCost T P d := by
  let F := shiftCoord 3 (point g w₀ z₀)
  let H := shiftCoord 4 (point g w₀ z₀)
  have hn : F ∉ P := hs _
  have hf : NZ P F := fun x h => (hp.mem_or_mem h).resolve_left hn
  have h₁ : P ⊔ Ideal.span {F} ≤ stamp g w₀ z₀ :=
    sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have h₂ := stamp_prime g w₀ z₀
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₃ : dim D₀+1 = dim P := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ : dim (P ⊔ Ideal.span {F}) = d :=
    le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
  have h₅ := solid_floor (show P ⊔ Ideal.span {F} ≠ ⊤ from fun e => h₂.ne_top (top_unique (e ▸ h₁))) h₄
  have hx : F^p7000-H ∈ P := by
    let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
    unfold F H shiftCoord
    rw [sub_pow_char,←map_pow,←(show point g w₀ z₀ 4 = point g w₀ z₀ 3^p7000 from seeds_eq g w₀ z₀),show ∀ a b c : R, a - b - (c-b) = a-c by intros;ring]
    exact he
  have hh : H ∈ T := by
    apply T.sub_mem
    · rw [T_varied];exact Submodule.subset_span (by simp)
    exact Submodule.one_le.mpr T_good.1 (Submodule.mem_one.mpr ⟨point g w₀ z₀ 4,rfl⟩)
  have hv := power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) d)
    (by simp [hd]) (show 0 < p7000 by decide) hx T_good hh
  refine (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg p7000)).trans ?_
  rw [area5,deg,h₄,←mul_div_assoc,edgeCost]
  exact div_le_div_of_nonneg_right hv (by positivity)
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasEdgeCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_low (hu : Good U) (hv : Good V) (h : stageBox = U*V^n) (hd : dim P = d+1) :
    ((n:ℚ)/88024) * edgeCost V P d ≤ area5 P (d+1) := by
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) d
  have hv' : n*mixed P (V::List.replicate d stageBox) ≤ deg P stageBox := by
    rw [deg,hd,List.replicate_succ]
    conv_rhs => arg 2;lhs;rw [h]
    rw [mixed_plus hl (by simp [hd]) hu hv]
    exact le_add_of_nonneg_left (mixed_nonneg (hl.cons hu) (by simp [hd]))
  rw [edgeCost,area5,pow_succ]
  convert div_le_div_of_nonneg_right hv' (show (0:ℚ) ≤ 88024^d*88024 by positivity) using 1
  ring
theorem edge_t (hd : dim P = d+1) :
    Settlement.B * edgeCost T P d ≤ area5 P (d+1) := by
  have hh := edge_low (jet_good.mul (S_good.pow _)) T_good full_face hd
  push_cast at hh
  exact hh
theorem other_face : stageBox = «Y» * T^276800 * S^3120000 := by
  rw [full_face,mul_right_comm]
theorem edge_s (hd : dim P = d+1) :
    Settlement.A * edgeCost S P d ≤ area5 P (d+1) := by
  have hh := edge_low (jet_good.mul (T_good.pow _)) S_good other_face hd
  push_cast at hh
  exact hh
theorem edge_square (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3) (hu : Good U) :
    mixed P [S,U,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  rw [hd,Fintype.card_fin] at hm
  have hj : dim (P.map (generic slotsS Ω)) ≤ 2 := by omega
  have h₁ := hu.change_system (Generic 1) (generic slotsS Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) U])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_perm (I:=P) ((repeat_pair hu S_good).cons S_good) hd.le ((List.Perm.swap S U []).cons S),
    mixed_slotsS hp hs (repeat_pair S_good hu) (by simp [hd]),List.map_cons,List.map_cons,
    List.map_nil,S_image,he]
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasEdgeTriple71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_expand (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3)
    (hu : Good U) (n : ℕ) :
    mixed P [S,U*S^n,U*S^n] = mixed P [U,U,S] ∧
    3*n*mixed P [S,U*S^n,U*S^n] ≤ mixed P [U*S^n,U*S^n,U*S^n] := by
  have hh := hu.mul (S_good.pow n)
  have h₁ : mixed P [U,S,S] = 0 := (mixed_perm ((repeat_pair S_good S_good).cons hu) hd.le
    (List.Perm.swap S U [S])).trans (edge_square hp hd hs hu)
  have h₃ := mixed_nonneg (I:=P) ((repeat_pair hu hu).cons hu) hd.le
  rw [mixed_plus (J:=P) (repeat_pair hh hh) hd.le hu S_good,
    full_seed (J:=P) S_good hu S_good hd,full_seed (J:=P) hu hu S_good hd,h₁,
    edge_square hp hd hs S_good,edge_square hp hd hs hu]
  constructor
  · ring
  linarith only [h₃]
theorem edge_three (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3) :
    3*Settlement.A * edgeCost S P 2 ≤ area5 P 3 ∧
    2*Settlement.B*degreeG P ≤ edgeCost S P 2 := by
  have hh := edge_expand hp hd hs (jet_good.mul (T_good.pow 276800)) 3120000
  rw [←other_face] at hh
  have hh' := hh.1
  have he := hh.2
  have hw : mixed P [«Y»*T^276800,«Y»*T^276800,S] = mixed P [S,«Y»*T^276800,«Y»*T^276800] :=
    mixed_perm ((repeat_pair (jet_good.mul (T_good.pow _)) S_good).cons
      (jet_good.mul (T_good.pow _))) hd.le
      (((List.Perm.swap S _ []).cons _).trans (List.Perm.swap S _ [_]))
  rw [hw,full_seed S_good jet_good T_good hd] at hh'
  have h₁ := mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons jet_good) hd.le
  have h₂ := mixed_nonneg (I:=P) ((repeat_pair S_good T_good).cons T_good) hd.le
  rw [area5,deg,hd,edgeCost,degreeG,Settlement.A,Settlement.B]
  simp only [List.replicate_succ,List.replicate_zero]
  push_cast at hh' he
  constructor <;> linarith only [hh',he,h₁,h₂]
end Iris71.Certificate.Corridor.Section
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

open MvPolynomial (aeval)
open Iris71.Height
variable {v : K}

theorem stamp_le_of_coord (h : ∀ i, shiftCoord i (point g w₀ v) ∈ J) :
    stamp g w₀ v ≤ J := by
  have he : Ideal.Quotient.mkₐ Ω J =
      (Algebra.ofId Ω (R ⧸ J)).comp (aeval (R:=Ω) (point g w₀ v)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact Ideal.Quotient.eq.mpr (h i)
  intro F hF
  change aeval (R:=Ω) (point g w₀ v) F = 0 at hF
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [←Ideal.Quotient.mkₐ_eq_mk Ω,he,AlgHom.comp_apply,hF,map_zero]

theorem two_coords (hp : P.IsPrime) (hd : dim P = 2)
    (hz : P ≤ stamp g w₀ v) :
    ∃ i ≠ (2:Fin 5), shiftCoord i (point g w₀ v) ∉ P := by
  by_contra! h
  let F := shiftCoord 2 (point g w₀ v)
  have hm : stamp g w₀ v ≤ P ⊔ Ideal.span {F} := by
    apply stamp_le_of_coord
    intro i
    by_cases hi : i = 2
    · subst i
      exact (le_sup_right : Ideal.span {F} ≤ P ⊔ Ideal.span {F})
        (Ideal.subset_span (Set.mem_singleton _))
    exact (le_sup_left : P ≤ P ⊔ Ideal.span {F}) (h i hi)
  have hu : P ⊔ Ideal.span {F} ≤ stamp g w₀ v :=
    sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have hn : F ∉ P := by
    intro ha
    have h₀ := dim_anti (hm.trans (sup_le le_rfl
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))))
    rw [stamp_dim] at h₀
    omega
  have h₂ := stamp_prime g w₀ v
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le hu
  have h₃ : dim D₀+1 = dim P :=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ := dim_anti (hm.trans h₀.le)
  rw [stamp_dim] at h₄
  omega

theorem strong_axis (i : Fin 5) (hi : i ≠ 2) (y : Fin 5 → Ω) (r : ℕ) (hr : r ≤ 28896) :
    shiftCoord i y ^ r ∈ stageBox := by
  have hh : (varied Ω (MvPolynomial.X i : R)) ^ r ≤ stageBox := by
    apply varied_le
    intro n hn
    rw [stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff,
      MvPolynomial.support_X_pow]
    intro m hm
    simp only [Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    let u := Finsupp.single i n
    change u 0 + u 1 + u 2 ≤ 88024 ∧ u 1 + 2*u 2 ≤ 28896 ∧ _
    have h₀ (j : Fin 5) : u j ≤ n := by
      rw [show u = Finsupp.single i n from rfl,Finsupp.single_apply]
      split <;> omega
    have hz : u 2 = 0 := Finsupp.single_eq_of_ne hi.symm
    refine ⟨by have := h₀ 0; have := h₀ 1; omega,by have := h₀ 1; omega,?_⟩
    intro k
    fin_cases k
    · change u 3 ≤ 3120000; exact (h₀ _).trans (by omega)
    change u 4 ≤ 276800; exact (h₀ _).trans (by omega)
  refine hh (Submodule.pow_mem_pow _ ?_ r)
  refine Submodule.sub_mem _ (varied_var _) ?_
  exact Submodule.one_le.mpr (varied_good _).1 (Submodule.mem_one.mpr ⟨y i,rfl⟩)

theorem marked_surface (hp : P.IsPrime) (hd : dim P = 2) (hz : P ≤ stamp g w₀ v) :
    (28896*14448:ℚ) ≤ mixed P (List.replicate 2 stageBox) := by
  obtain ⟨i,hi,hn⟩ := two_coords hp hd hz
  let F := shiftCoord i (point g w₀ v)
  have hf : NZ P F := fun x h => (hp.mem_or_mem h).resolve_left hn
  have h₁ : P ⊔ Ideal.span {F} ≤ stamp g w₀ v :=
    sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have h₂ := stamp_prime g w₀ v
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₃ : dim D₀+1 = dim P :=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ : dim (P ⊔ Ideal.span {F}) = 1 :=
    le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
  have h₅ := solid_floor (show P ⊔ Ideal.span {F} ≠ ⊤ from fun e => h₂.ne_top (top_unique (e ▸ h₁))) h₄
  have hx (r : ℕ) (hr : 0 < r) (hr' : r ≤ 28896) :=
    power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) 1)
      (by simp [hd]) hr (show F^r-F^r ∈ P from by rw [sub_self];exact zero_mem _)
      (show Good stageBox from padded_good ..) (strong_axis i hi (point g w₀ v) r hr')
  have hv := hx 28896 (by decide) le_rfl
  rw [area5,deg,h₄] at h₅
  norm_num [List.replicate_succ] at hv h₅ ⊢
  linarith only [hv,h₅]
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasSeedSingle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem single_s (hz : On g w₀ J Γ) (hv : ¬ Nonconstant J 3) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hv
  have he (z : K) (hx : z ∈ Γ) : point g w₀ z 3 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  exact Finset.card_le_one.mpr fun x hx y hy =>
    seed_injective g w₀ ((he x hx).trans (he y hy).symm)
theorem single_t (hz : On g w₀ J Γ) (hv : ¬ Nonconstant J 4) :
    (Γ.card:ℚ) ≤ 1 := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨c,hc⟩ := not_forall_not.mp hv
  have he (z : K) (hx : z ∈ Γ) : point g w₀ z 3^p7000 = c := by
    rw [←(show point g w₀ z 4 = point g w₀ z 3^p7000 from seeds_eq g w₀ z)]
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  exact Finset.card_le_one.mpr fun x hx y hy => seed_injective g w₀
    (frobenius_inj Ω p7000 ((he x hx).trans (he y hy).symm))
theorem seed_rise (hp : P.IsPrime) (hj : J.IsPrime) (hi : P ≤ J)
    (hd : seedIdeal P ≠ ⊥) (hf : pEquation ∉ P) (hg : pEquation ∈ J) :
    dim (seedIdeal J) = 0 := by
  let f : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0^p7000 - MvPolynomial.X 1
  have he (D₀ : Ideal R) : f ∈ seedIdeal D₀ ↔ pEquation ∈ D₀ := by
    rw [seedIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,map_pow,MvPolynomial.rename_X,MvPolynomial.rename_X]
    rfl
  have hs : seedIdeal P < seedIdeal J :=
    lt_of_le_not_ge (Ideal.comap_mono hi) fun h => hf ((he P).mp (h ((he J).mpr hg)))
  have ht : (seedIdeal P).IsPrime := hp.comap _
  have hu := dim_strict ht hs (show (seedIdeal J).IsPrime from hj.comap _).ne_top
  have hv := dim_strict (show (⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
    (bot_lt_iff_ne_bot.mpr hd) ht.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at hv
  omega
theorem seed_constant (hj : J.IsPrime) (hd : dim (seedIdeal J) = 0)
    (hm : J ≤ stamp g w₀ z₀) : ¬ Nonconstant J 3 := by
  have ht : (seedIdeal J).IsPrime := hj.comap _
  have hs : (seedIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by rw [hd];exact Nat.zero_le _)
  let f : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 3)
  have hv (D₀ : Ideal R) : f ∈ seedIdeal D₀ ↔ shiftCoord 3 (point g w₀ z₀) ∈ D₀ := by
    rw [seedIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact fun h => h _ ((hv J).mp (he.symm ▸ (hv _).mpr (shiftCoord_in _ _)))
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasSeedCount71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_charge (hp : P.IsPrime) (hd : dim P = d+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    (14448/88024:ℚ)^d * Γ.card ≤ p7000*edgeCost S P d + edgeCost T P d := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 14448^d by positivity) (price:=fun J => mixed J (List.replicate d stageBox))
    (by
      intro J hJ δ hδ hv
      obtain ⟨hj,hle,hf',hd'⟩ := hq.has J hJ
      have ho : (δ.card:ℚ) ≤ 1 := by
        rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
        · simp
        exact single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
          (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hv z hz' _ h))
      have he := area5_floor hj hd'
      rw [div_pow,area5,deg,hd'] at he
      exact (mul_le_of_le_one_right (by positivity) ho).trans
        ((div_le_div_iff_of_pos_right (by positivity)).mp he))
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) d
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) d D) :
      (D.map (fun J => mixed J (List.replicate d stageBox))).sum ≤
      n*mixed P (S::List.replicate d stageBox) + mixed P (T::List.replicate d stageBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_pow,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
theorem surface_charge (hp : P.IsPrime) (hd : dim P = 2+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    ((28896*14448:ℚ)/88024^2) * Γ.card ≤ p7000*edgeCost S P 2 + edgeCost T P 2 := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 28896*14448 by positivity) (price:=fun J => mixed J (List.replicate 2 stageBox))
    (by
      intro J hJ δ hδ hv
      obtain ⟨hj,hle,hf',hd'⟩ := hq.has J hJ
      rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
      · have he := area5_floor hj hd'
        rw [div_pow,area5,deg,hd'] at he
        rw [Finset.card_empty,Nat.cast_zero,mul_zero]
        exact le_trans (by positivity) ((div_le_div_iff_of_pos_right (by positivity)).mp he)
      have ho := single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
          (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hv z hz' _ h))
      have he := marked_surface hj hd' (g:=g) (w₀:=w₀) (v:=z) (fun _ h => hv z hz' _ h)
      exact (mul_le_of_le_one_right (show (0:ℚ) ≤ 28896*14448 by positivity) ho).trans he)
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) 2
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) 2 D) :
      (D.map (fun J => mixed J (List.replicate 2 stageBox))).sum ≤
      n*mixed P (S::List.replicate 2 stageBox) + mixed P (T::List.replicate 2 stageBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
end Iris71.Certificate.Corridor.Section
end
end
end
end PackRevisedEdges

section PackRevisedPick
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

/-- A projection can only be used if the residual count pays the required rate. -/
def assign (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) : Dual.Family :=
  if P = ⊥ then .base
  else if firstProjection.lens.Screen D.h P ∧ D.h.f*r.H ≤ r.N then
    if baseProjection.Screen D.g P ∧ D.g.f*r.G ≤ r.N then .full else .front
  else .base

theorem assign_ok (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) :
    let z := {r with family := assign D P r}
    (z.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*z.g ≤ z.N) ∧
    (z.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*z.h ≤ z.N) := by
  dsimp only [Dual.Entry.g,Dual.Entry.h,assign]
  split_ifs <;> simp_all [Dual.Family.useG,Dual.Family.useH]

def choose (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) (P : Ideal R) : Dual.Family :=
  assign D P (registerRow N C i E Δ cut (fun _ => .base) P)

def postedRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :=
  registerRow N C i E Δ cut (choose N C i D Δ cut)

theorem postings_active (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :
    ActiveDirections D (sponsors N C i Δ cut) (postedRow N C i D Δ cut) := by
  have hr (P : Ideal R) : postedRow N C i D Δ cut P =
      let z := registerRow N C i E Δ cut (fun _ => .base) P
      {z with family := assign D P z} := by
    by_cases hp : P = ⊥
    · simp only [postedRow,registerRow,assign,ite_eq_left hp]
    simp only [postedRow,choose,registerRow,ite_eq_right hp]
  constructor
  · intro P _
    rw [hr]
    exact (assign_ok D P _).1
  · intro P _
    rw [hr]
    exact (assign_ok D P _).2
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedPick

section PackRevisedSpot
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {D : Certificate.Interval.Terms E} {P : Ideal R}

structure Witness (b : QuotePanel) (r : Entry) : Prop where
  plain : b.sheet.law.Paid r (fun _ => 0)
  early : r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

theorem Witness.apply (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hs : val 215000 ≤ r.t) (ht : r.t ≤ val b.stop)
    (hn : 0 ≤ r.N) (hc : r.N ≤ 265) (hq : 0 ≤ r.Q) (hm : r.Q ≤ rat 200 b.sheet.law.hi)
    (hg : 0 ≤ r.G) (h₁ : r.G/2 ≤ r.H) (h₂ : r.G/2 ≤ r.J)
    (w : 0 < r.N → Witness b r) : b.Assessed r := by
  have hH : 0 ≤ r.H := ((div_nonneg hg (by norm_num : (0:ℚ) ≤ 2))).trans h₁
  have hJ : 0 ≤ r.J := (div_nonneg hg (by norm_num)).trans h₂
  have free : val b.free.q*r.N ≤ r.Q → b.Assessed r := by
    intro h
    have hg' : 0 ≤ r.g := by unfold Entry.g;split <;> first | exact hg | exact le_rfl
    have hh' : 0 ≤ r.h := by unfold Entry.h;split <;> first | exact hH | exact le_rfl
    exact Or.inl ⟨hn,hc,ht,h,hg',hh',hH,hJ⟩
  rcases hn.eq_or_lt with u|u
  · exact free (by rw [← u,mul_zero];exact hq)
  rcases le_or_gt (val b.free.q*r.N) r.Q with z|z
  · exact free z
  have a := w u
  rcases ht.eq_or_lt with h|h
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc'⟩ := QuotePanel.setup ok
    have hv := a.plain.local (w:=z) (q:=0) hc' hn hq h.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    apply free
    simp only [QuotePanel.free]
    exact hv
  obtain ⟨h₀,hp,hr⟩ := a.early z h
  exact hp.assessed ⟨hs,ht,hn,hc,hq,hm,h₀,hg,hH,hJ,h₁,h₂,a.plain,hr⟩ ok hl ha

theorem second_half (A : Ideal R) (axis : Bool) (he : 0 < E) (hp : Parent A axis) :
    (multiplier axis E * degreeG A) / 2 ≤ secondProjection.actual E axis A := by
  change multiplier axis E * degreeG A / 2 ≤
    multiplier axis E * (degreeG A / 2 + secondProjection.I A / (4*secondProjection.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
  have hi : 0 ≤ secondProjection.I A := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) secondProjection.β_pos).le)

theorem Regular.spot (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hp : P ∈ sponsors N C i Δ cut)
    (hw : 0 < (postedRow N C i D Δ cut P).N → Witness b (postedRow N C i D Δ cut P)) :
    b.Assessed (postedRow N C i D Δ cut P) := by
  let pick := choose N C i D Δ cut
  let row := postedRow N C i D Δ cut
  have he := s.survey.scale.large
  have reg := q.register E pick s.located.gap
  have hq (A : Ideal R) (_ : A ∈ sponsors N C i Δ cut) : 0 ≤ (row A).Q := by
    apply sum_nonneg
    intro a ha
    have ha' : a ∈ q.children.nodes := (mem_filter.mp ha).1
    exact firstProjection.pay_nn he (rat_nonneg _ _) (q.children.nonneg a ha') (q.children.valid a ha')
  have degree : 0 ≤ (row P).G ∧ (row P).G/2 ≤ (row P).H ∧ (row P).G/2 ≤ (row P).J := by
    by_cases h : P = ⊥
    · simp [row,postedRow,registerRow,h]
    have u := reg.parent P hp h
    simp only [row,postedRow,registerRow,ite_eq_right h]
    exact ⟨mul_nonneg (mult_pos he _).le (degreeG_nn u),first_half P _ he u,second_half P _ he u⟩
  refine Witness.apply ok hl ha (reg.time P hp) ?_ (reg.samples P hp) ?_ (hq P hp) ?_
    degree.1 degree.2.1 degree.2.2 hw
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 264940000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedSpot

section PackRevisedKids
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

/-- At a late time all samples are already attached to a child of dimension
    one or two, and a sample can be attached to only one child. -/
theorem Regular.late_sum (q : Regular N C i j g w Γ Δ cut) (P : Ideal R)
    (ht : value 900000 < closeTime i N C P) :
    ((fiber Δ (home N C i cut) P).card : ℚ) ≤
      ∑ A ∈ mine (kids Δ cut) (seating N C i) P, ((fiber Δ cut A).card : ℚ) := by
  let B := fiber Δ (home N C i cut) P
  let U := mine (kids Δ cut) (seating N C i) P
  have cov : ∀ z ∈ B, cut z ∈ U := by
    intro z hz
    obtain ⟨hv,he⟩ := fiber_mem.mp hz
    change seating N C i (cut z) = P at he
    have hu := (q.ok z hv).2.1
    have hd : dim (cut z) ≤ 2 := by
      by_contra! bad
      have h₀ := (seated N C i (cut z)).high3 (q.has z (q.sub hv)) (by omega)
      rw [he] at h₀
      exact ht.not_ge h₀
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem cut hv,hd⟩,he⟩
  have hsum := fiber_sum B cut cov
  apply hsum.ge.trans
  apply sum_le_sum
  intro A _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hv,he⟩ := fiber_mem.mp hz
  exact fiber_mem.mpr ⟨(fiber_mem.mp hv).1,he⟩

def adjustedChild (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin)
    (Δ : Finset K) (cut : K → Ideal R) (A : Ideal R) :=
  max 0 ((((fiber Δ cut A).card : ℚ) - adjustment N C i A)/scale)

theorem Regular.family_size {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j)
    (P : Ideal R) (hp : P ∈ sponsors N C i Δ cut)
    (ht : value 900000 < closeTime i N C P) :
    (postedRow N C i D Δ cut P).N ≤
      ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustedChild N C i Δ cut A := by
  have hp' : 0 ≤ reserveAt E P := by
    by_cases hn : P = ⊥
    · simp [reserveAt,posted,hn]
    have h₀ := (q.sponsor hp hn).1
    have h₁ := firstProjection.actual_nn s.survey.scale.large h₀
    have h₂ := secondProjection.actual_nn s.survey.scale.large h₀
    simp only [reserveAt,posted,ite_eq_right hn]
    exact add_nonneg (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)
  let U := mine (kids Δ cut) (seating N C i) P
  have h : (∑ A ∈ U, ((((fiber Δ cut A).card : ℚ)-adjustment N C i A)/scale)) ≤
      ∑ A ∈ U, adjustedChild N C i Δ cut A := sum_le_sum fun _ _ => le_max_right ..
  rw [← Finset.sum_div,sum_sub_distrib] at h
  apply max_le (sum_nonneg fun _ _ => le_max_left ..)
  apply le_trans _ h
  exact div_le_div_of_nonneg_right
    (sub_le_sub (q.late_sum P ht) ((le_add_of_nonneg_left hp').trans (le_max_right ..))) Frame.scale_pos.le

def ChildRates (p : Tariff) (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ)
    (Δ : Finset K) (cut : K → Ideal R) :=
  ∀ A ∈ kids Δ cut, ∀ r : ℚ, 0 < r → r ≤ closeTime i N C (seating N C i A) - value 215000 →
    p.receipt 0 r * adjustedChild N C i Δ cut A ≤ nodeDebit N C i E A

theorem Regular.base_charge (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (P : Ideal R) (hp : P ∈ sponsors N C i Δ cut)
    (p : Tariff) (fees : ChildRates p N C i E Δ cut) :
    p.Paid (postedRow N C i D Δ cut P) (fun _ => 0) := by
  intro r h
  have hi := q.family_size (D:=D) s P hp h.1
  by_cases hz : 0 ≤ p.receipt 0 r
  · apply le_trans (mul_le_mul_of_nonneg_left hi hz)
    rw [mul_sum]
    change _ ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
    apply sum_le_sum
    intro A ha
    obtain ⟨hA,he⟩ := mem_filter.mp ha
    apply fees A hA r h.2.1
    rw [he]
    exact h.2.2
  apply le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (le_max_left ..))
  change 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  apply sum_nonneg
  intro A ha
  have hA := (mem_filter.mp ha).1
  exact firstProjection.pay_nn s.survey.scale.large (Dual.val_nn _) (q.children.nonneg A hA)
    (q.kid hA).2.2.2

end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedKids
