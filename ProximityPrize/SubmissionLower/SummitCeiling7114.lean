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
  if i.lo = 0 then lastBand i 3732992 8863331 10015822261103442 else
  if i.lo = 1250 then lastBand i 3732992 8543885 9954235651303922 else
  if i.lo = 2602 then lastBand i 3732992 8678472 10103566295476882 else
  if i.lo = 4072 then lastBand i 3732992 8373259 10124512850979106 else
  if i.lo = 4832 then lastBand i 3732992 8163312 10142170535274514 else
  if i.lo = 5067 then lastBand i 3732992 8030639 10128345035548514 else
  if i.lo = 5190 then lastBand i 3732992 8059374 10164271363237762 else
  if i.lo = 5294 then lastBand i 3732992 7981657 10149063957784354 else
  if i.lo = 5408 then lastBand i 3732992 7979454 10172997663041298 else
  if i.lo = 5504 then lastBand i 3732992 7996652 10198054502246194 else
  if i.lo = 5544 then lastBand i 3732992 7959827 10191281338820354 else
  if i.lo = 5591 then lastBand i 3732992 7920301 10186524662539970 else
  if i.lo = 5640 then lastBand i 3732992 7877547 10180213208098434 else
  if i.lo = 5693 then lastBand i 3732992 7829867 10171551332804162 else
  if i.lo = 5738 then lastBand i 3732992 7882158 10202872381810322 else
  if i.lo = 5788 then lastBand i 3732992 7835459 10197962160449090 else
  if i.lo = 5830 then lastBand i 3732992 7821162 10201494771050034 else
  if i.lo = 5878 then lastBand i 3732992 7774603 10193207631652338 else
  if i.lo = 5936 then lastBand i 3732992 7716912 10186227236054418 else
  if i.lo = 5997 then lastBand i 3732992 7734043 10208570729670066 else
  if i.lo = 6066 then lastBand i 3732992 7661220 10197681913832770 else
  if i.lo = 6137 then lastBand i 3732992 7671088 10222784923936082 else
  if i.lo = 6216 then lastBand i 3732992 7579600 10209421133194434 else
  if i.lo = 6270 then lastBand i 3732992 7512480 10200641146299474 else
  if i.lo = 6297 then lastBand i 3732992 7476010 10193152870818850 else
  if i.lo = 6313 then lastBand i 3732992 7455088 10192989662061554 else
  if i.lo = 6323 then lastBand i 3732992 7441430 10189751256720354 else
  if i.lo = 6331 then lastBand i 3732992 7430966 10188025753609170 else
  if i.lo = 6351 then lastBand i 3732992 7406447 10186091944584098 else
  if i.lo = 6369 then lastBand i 3732992 7383271 10181518878155650 else
  if i.lo = 6375 then lastBand i 3732992 7373875 10180271190156146 else
  if i.lo = 6379 then lastBand i 3732992 7394394 10191034378199954 else
  if i.lo = 6394 then lastBand i 3732992 7376088 10188776299144050 else
  if i.lo = 6404 then lastBand i 3732992 7361857 10185209328804706 else
  if i.lo = 6409 then lastBand i 3732992 7382481 10196655416648578 else
  if i.lo = 6415 then lastBand i 3732992 7402061 10207585034675106 else
  if i.lo = 6424 then lastBand i 3732992 7446233 10231554173412322 else
  if i.lo = 6463 then lastBand i 3732992 7395634 10223671834682258 else
  if i.lo = 6554 then lastBand i 3732992 7340130 10236271121244978 else
  if i.lo = 6658 then lastBand i 3732992 7283973 10259052701524690 else
  if i.lo = 6769 then lastBand i 3732992 7133322 10252944184287682 else
  if i.lo = 6883 then lastBand i 3732992 6959226 10245643813625986 else
  if i.lo = 6999 then lastBand i 3732992 6749681 10238669860478690 else
  if i.lo = 7115 then lastBand i 3732992 6490647 10231466126580914 else
  if i.lo = 7240 then lastBand i 3732992 6514837 10253598093057250 else
  if i.lo = 7293 then lastBand i 3732992 6542365 10265346976095522 else
  if i.lo = 7351 then lastBand i 3732992 6567030 10274439421861218 else
  if i.lo = 7411 then lastBand i 3732992 6598124 10289073449180578 else
  if i.lo = 7443 then lastBand i 3732992 6613781 10296426433191362 else
  if i.lo = 7478 then lastBand i 3732992 6632669 10303370321567218 else
  if i.lo = 7507 then lastBand i 3732992 6651664 10313538656640530 else
  if i.lo = 7519 then lastBand i 3732992 6654841 10316301394353682 else
  if i.lo = 7529 then lastBand i 3732992 6664389 10318209433574962 else
  if i.lo = 7537 then lastBand i 3732992 6667578 10320976466255410 else
  if i.lo = 7549 then lastBand i 3732992 6673964 10323319370915394 else
  if i.lo = 7645 then lastBand i 3732992 6735252 10350569864666818 else
  lastBand i 3732992 6851149 10400883259056050

private theorem add_limit {i : Bin} {l : List Bin}
    (h : peakLimitTest 11372577 i Interval.billPeak (atPeak i) = true)
    (t : ∀ j ∈ l, ∃ r, peakLimitTest 11372577 j Interval.billPeak r = true) :
    ∀ j ∈ i::l, ∃ r, peakLimitTest 11372577 j Interval.billPeak r = true := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact ⟨atPeak i,hj.symm ▸ h⟩
  exact t j hj

theorem peak_limits : PeakLimits 11372577 Interval.billPeak := by
  exact
    add_limit (i:=bp0) (by decide +kernel) <|
    add_limit (i:=bp1) (by decide +kernel) <|
    add_limit (i:=bp2) (by decide +kernel) <|
    add_limit (i:=bp3) (by decide +kernel) <|
    add_limit (i:=bp4) (by decide +kernel) <|
    add_limit (i:=bp5) (by decide +kernel) <|
    add_limit (i:=bp6) (by decide +kernel) <|
    add_limit (i:=bp7) (by decide +kernel) <|
    add_limit (i:=bp8) (by decide +kernel) <|
    add_limit (i:=bp9) (by decide +kernel) <|
    add_limit (i:=bp10) (by decide +kernel) <|
    add_limit (i:=bp11) (by decide +kernel) <|
    add_limit (i:=bp12) (by decide +kernel) <|
    add_limit (i:=bp13) (by decide +kernel) <|
    add_limit (i:=bp14) (by decide +kernel) <|
    add_limit (i:=bp15) (by decide +kernel) <|
    add_limit (i:=bp16) (by decide +kernel) <|
    add_limit (i:=bp17) (by decide +kernel) <|
    add_limit (i:=bp18) (by decide +kernel) <|
    add_limit (i:=bp19) (by decide +kernel) <|
    add_limit (i:=bp20) (by decide +kernel) <|
    add_limit (i:=bp21) (by decide +kernel) <|
    add_limit (i:=bp22) (by decide +kernel) <|
    add_limit (i:=bp23) (by decide +kernel) <|
    add_limit (i:=bp24) (by decide +kernel) <|
    add_limit (i:=bp25) (by decide +kernel) <|
    add_limit (i:=bp26) (by decide +kernel) <|
    add_limit (i:=bp27) (by decide +kernel) <|
    add_limit (i:=bp28) (by decide +kernel) <|
    add_limit (i:=bp29) (by decide +kernel) <|
    add_limit (i:=bp30) (by decide +kernel) <|
    add_limit (i:=bp31) (by decide +kernel) <|
    add_limit (i:=bp32) (by decide +kernel) <|
    add_limit (i:=bp33) (by decide +kernel) <|
    add_limit (i:=bp34) (by decide +kernel) <|
    add_limit (i:=bp35) (by decide +kernel) <|
    add_limit (i:=bp36) (by decide +kernel) <|
    add_limit (i:=bp37) (by decide +kernel) <|
    add_limit (i:=bp38) (by decide +kernel) <|
    add_limit (i:=bp39) (by decide +kernel) <|
    add_limit (i:=bp40) (by decide +kernel) <|
    add_limit (i:=bp41) (by decide +kernel) <|
    add_limit (i:=bp42) (by decide +kernel) <|
    add_limit (i:=bp43) (by decide +kernel) <|
    add_limit (i:=bp44) (by decide +kernel) <|
    add_limit (i:=bp45) (by decide +kernel) <|
    add_limit (i:=bp46) (by decide +kernel) <|
    add_limit (i:=bp47) (by decide +kernel) <|
    add_limit (i:=bp48) (by decide +kernel) <|
    add_limit (i:=bp49) (by decide +kernel) <|
    add_limit (i:=bp50) (by decide +kernel) <|
    add_limit (i:=bp51) (by decide +kernel) <|
    add_limit (i:=bp52) (by decide +kernel) <|
    add_limit (i:=bp53) (by decide +kernel) <|
    add_limit (i:=bp54) (by decide +kernel) <|
    add_limit (i:=bp55) (by decide +kernel) <|
    add_limit (i:=bp56) (by decide +kernel) <|
    fun j hj => by simp at hj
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
