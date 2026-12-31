import ProximityPrize.SubmissionLower.PeakRedeem7114
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.CornerJet16
import ProximityPrize.SubmissionLower.CornerWindow16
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

def cornerLimitTest (M : ℕ) (i : Bin) (a : Interval.Terms E) (r : CoarseRows) : Bool :=
  decide (i.hi ≤ 9000 ∧ M ≤ 100000000 ∧ r.w r.last ≤ 149300000000) &&
    r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
      (unbounded 1024 100000000) cumU cumV

def CornerLimits (M : ℕ) (a : Interval.Terms E) : Prop :=
  ∀ i ∈ (cb0 :: cornerLane), ∃ r, cornerLimitTest M i a r = true

theorem CornerLimits.prices (h : CornerLimits M a) (hi : i ∈ (cb0 :: cornerLane)) : rat 200 i.hi ≤ 45 := by
  obtain ⟨_,h⟩ := h i hi
  have u := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  exact ((rat_le (by decide : 0<200)).mpr u).trans (by norm_num [rat])

theorem CornerLimits.bound1493 (h : CornerLimits M a) (hi : i ∈ (cb0 :: cornerLane))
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

theorem CornerLimits.bound (h : CornerLimits M a) (hi : i ∈ (cb0 :: cornerLane))
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1532 := by
  exact (h.bound1493 hi h₀ ht).trans (by norm_num)

def cornerBand (i : Bin) (T r p : ℕ) : CoarseRows :=
  ⟨⟨0,fun _ => 149300000000,fun b => if b=0 then 215000 else i.stop+1⟩,
    fun _ => T,fun _ => r,fun _ => p⟩

def atCorner (i : Bin) : CoarseRows :=
  if i.gap = 5780203 ∧ i.stop = 4918000 then cornerBand i 3681564 12582518 11150398001886610 else
  if i.gap = 5870454 ∧ i.stop = 4918000 then cornerBand i 3681564 11609816 10898197522265042 else
  if i.gap = 5982288 ∧ i.stop = 4918000 then cornerBand i 3681564 10594897 10647465921458562 else
  if i.gap = 6074648 ∧ i.stop = 4918000 then cornerBand i 3681564 9881489 10480138290573186 else
  if i.gap = 6127355 ∧ i.stop = 4918000 then cornerBand i 3681564 9515833 10398668129676882 else
  if i.gap = 6170026 ∧ i.stop = 4918000 then cornerBand i 3681564 9239048 10340125577948498 else
  if i.gap = 6208540 ∧ i.stop = 4918000 then cornerBand i 3681564 9002699 10289403087924338 else
  if i.gap = 6242056 ∧ i.stop = 4918000 then cornerBand i 3681564 8806647 10250700063878050 else
  if i.gap = 6271933 ∧ i.stop = 4918000 then cornerBand i 3681564 8638943 10219498200214242 else
  if i.gap = 6304400 ∧ i.stop = 4940000 then cornerBand i 3681564 8581691 10233498719857314 else
  if i.gap = 6324821 ∧ i.stop = 4940000 then cornerBand i 3681564 8472150 10212819526068770 else
  if i.gap = 6347758 ∧ i.stop = 4940000 then cornerBand i 3681564 8352399 10190529719544210 else
  if i.gap = 6374961 ∧ i.stop = 4940000 then cornerBand i 3681564 8214693 10166351201151202 else
  if i.gap = 6404672 ∧ i.stop = 4940000 then cornerBand i 3681564 8069386 10137959319840818 else
  if i.gap = 6439364 ∧ i.stop = 4940000 then cornerBand i 3681564 7906094 10110384556058450 else
  if i.gap = 6478657 ∧ i.stop = 4940000 then cornerBand i 3681564 7728947 10081741419161170 else
  if i.gap = 6527363 ∧ i.stop = 4940000 then cornerBand i 3681564 7520084 10052936147248386 else
  if i.gap = 6700000 ∧ i.stop = 4940000 then cornerBand i 3681564 6862745 9965867496480898 else
  if i.gap = 6787516 ∧ i.stop = 5025000 then cornerBand i 3681564 6854013 10060065792958578 else
  if i.gap = 6787516 ∧ i.stop = 5035000 then cornerBand i 3681564 6888849 10075997974143154 else
  if i.gap = 6787516 ∧ i.stop = 5041000 then cornerBand i 3681564 6909921 10083711735406818 else
  if i.gap = 6787516 ∧ i.stop = 5046000 then cornerBand i 3681564 6927580 10091752987926786 else
  if i.gap = 6787516 ∧ i.stop = 5050000 then cornerBand i 3681564 6941772 10100108846801170 else
  if i.gap = 7047516 ∧ i.stop = 4940000 then cornerBand i 3681564 5835878 9887209465419586 else
  if i.gap = 7047516 ∧ i.stop = 5050000 then cornerBand i 3681564 6126022 10026090454161954 else
  if i.gap = 7227516 ∧ i.stop = 5050000 then cornerBand i 3681564 5665133 10005175037171042 else
  if i.gap = 7507516 ∧ i.stop = 5050000 then cornerBand i 3681564 5071595 9999544335044194 else
  if i.gap = 7787516 ∧ i.stop = 4940000 then cornerBand i 3681564 4425746 9878766633453090 else
  cornerBand i 0 0 0

theorem corner_limits : CornerLimits 11130545 Interval.billCorner := by
  have h : (cb0::cornerLane).all (fun i => cornerLimitTest 11130545 i Interval.billCorner (atCorner i)) = true := by decide +kernel
  exact fun i hi => ⟨atCorner i,List.all_eq_true.mp h i hi⟩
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

theorem corner_heights (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) :
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1493 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1493 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound1493 s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound1493 s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
      s.survey.right reg.second (fun P hp he => (reg.idle P hp he).2.2)) reg.stop⟩

theorem corner_child_adjustments (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) (hm : E ≤ 20) :
    (∑ A ∈ kids Δ cut, adjustment N C i A) ≤ 2250000000000 +
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) := by
  let R := kids Δ cut
  have hx : q.children.due secondProjection E ≤ 45 := by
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
    (show 50000000000 * q.children.due secondProjection E ≤ 2250000000000 by linarith only [hx]) le_rfl)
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

theorem corner_sum_charged (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) (hm : E ≤ 20) :
    (∑ P ∈ sponsors N C i Δ cut, chargedAt N C i E Δ cut P) ≤
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  unfold chargedAt reserveAt mine
  rw [sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
  obtain ⟨h₁,h₂⟩ := q.corner_heights s h
  unfold Settlement.scale
  linarith only [h₁,h₂,q.corner_child_adjustments s h hm]

theorem corner_net_total (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) (hm : E ≤ 20) (pick : Ideal R → Family) :
    (Δ.card : ℚ) ≤
      (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).N)*Settlement.scale +
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.corner_sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (MultiTable MultiBand)
variable {G C k : ℕ} {E : ℚ} {L : Layers (value 11130545)} {i j : Bin}
variable {F : Motion} {mode d factor : ℕ} {rt pt : ℕ → ℕ} {cut : ℚ} {cfg : DualRate}
variable {ι : Type} {I : Finset ι} {w t N' u : ι → ℚ} {m : MManifest} {g0 : MTrail} {a : Times} {c : MultiTable} {D : MultiBand} {p : Sheet}
variable {W z h : ℕ}

theorem expandedCorner {N : Net Ω (Fin 5)} {cost : ℕ → ℕ → Prop} {l : List Bin}
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : m.clock i = true) : PayTable L 8192 100000000 (maxClock i m.widths) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,hδs⟩ := span_limits loc.valid
  unfold MManifest.clock at hc
  unfold maxClock
  by_cases hlo : i.lo = 0
  · rw [ite_eq_left hlo] at hc ⊢
    have ha : 11130545 ≤ 100000000 := by decide
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  simp only [hlo,if_false] at hc ⊢
  have hc := unpackClock hc
  apply Ribbon.Store.stretch_table
  · simp only [clockTable,Bool.and_eq_true] at hc
    exact hc.1
  intro a ha
  have e := clockTable.sound fourthRoots twoThirdsValid hs hδ hδs
    (by decide) (by decide) hc ha
  have w := hq.width (rat_nonneg _ _) (rat_pos (by decide) hs)
    (rat_pos (by decide) hδ) ((rat_le (by decide)).mpr hδs) (rat_pos (by decide) (by decide))
    (rat_pos (by decide) (Nat.pos_of_ne_zero hlo)) le_rfl (strip_nonneg _ _) e
  rw [add_sub_cancel] at w
  exact w

theorem reduce_coarseCorner {s v : ℚ} (hc : CoarseSource L (value 215000) s v I u t)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ u x) :
    CoarseSource L (value 215000) s v I w t := by
  refine ⟨hn,hc.start,hc.gap,?_⟩
  intro J sub pos i hi hr ht
  obtain ⟨q,hq⟩ := hc.layer J sub (pos.trans_le (sum_le_sum fun x hx => hu x (sub hx))) i hi hr ht
  refine ⟨q,le_trans ?_ hq⟩
  unfold parentDebit
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hu x (sub hx))
    (mul_nonneg (le_max_left ..) (le_max_left ..))

def OuterSourceCorner (L : Layers (value 11130545)) (i : Bin) (I : Finset ι) (w t : ι → ℚ) :=
  CoarseSource L (value 215000) (value i.gap) ((14977/1000)*Dual.V) I w t

theorem StampedCorner.boundary (ok : StampedCorner D m g0 i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSourceCorner L i I w t) (hs : m.outer.has z W 1 h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  rw [one_mul] at hw
  unfold OuterSourceCorner at hc
  rw [←billCorner.hc.heavy,←billCorner.hc.volume] at hc
  have pay := Ribbon.Store.payOuter (F:=mgCorner) hc Ribbon.Store.average hx okgCorner
    (allN_eq.mp ok.outer h hl)
  exact pay.mono (Dual.val_le.mpr hw) (Dual.val_le.mpr hz)

theorem StampedCorner.wide (ok : StampedCorner D m g0 i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSourceCorner L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (hs : m.outer.has z W factor h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  have hf' : 0 < (factor:ℚ) := by exact_mod_cast hf
  apply scaled_limit hf hw
  refine ok.boundary hx (reduce_coarseCorner hc (fun x tx => div_nonneg (hn x tx) hf'.le)
    (fun x tx => (div_le_iff₀ hf').mpr (by rw [mul_comm]; exact hu x tx))) (h:=h) ?_
  simp only [Supply.has,one_mul,decide_eq_true_eq]
  exact ⟨hl,hz,le_rfl⟩

def MCharges (c : MultiTable) (d : DualRate) (I : Finset ι) (w t : ι → ℚ) :=
  ∀ {z W h}, c.supports d z W h = true → AtMass I w t (value W) (value z)

theorem issuedCorner (mass : D.Covers L) (H : F.Timed cut mode L I w t N'
      (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo))
    (hd : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hX : PayTable L 8192 100000000 (maxClock i m.widths))
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (audit : c.validOn D (config i d) rt pt (maxClock i m.widths) = true) :
    MCharges c cfg I w t := by
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  intro z W h hit
  exact MultiTable.pay (m:=config i d) H hd hs hδ hδs hR hX hC mass audit hit

theorem StampedCorner.ranges (ok : StampedCorner D m g0 i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSourceCorner L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (cap : (∑ x ∈ I,u x) ≤ 1532)
    (made : MCharges c cfg I w t) (go : a.goalM i m.outer factor c cfg = true) :
    a.ranges.Ready 100000000 215000 i.stop I w t := by
  apply Rows.ready (by decide) go
  intro j hj hg
  dsimp only at hg
  split at hg
  · rename_i big
    intro J sub _ hw
    have ub : (∑ x ∈ J,w x) ≤ factor*1532 := by
      apply le_trans (sum_le_sum fun x tx => hu x (sub tx))
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg sub (fun x tx _ => hc.nonneg x tx)).trans cap)
        (Nat.cast_nonneg _)
    have lt := rat_lt (by decide : 0 < 100000000) big
    have eq : rat 100000000 (factor*153200000000) = (factor:ℚ)*1532 := by
      norm_num [rat]; ring
    exact (lt.not_ge ((hw.trans ub).trans eq.ge)).elim
  split at hg
  · exact ok.wide hx hc hf hn hu hg
  exact made hg

variable {N : Net Ω (Fin 5)} {pool : Finset (Ideal R)} {r : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {z : Ideal R → ℚ}

def FifthCorner (L : Layers (value 11130545)) (i : Bin) (pool : Finset (Ideal R))
    (r : Ideal R → Dual.Entry) (z : Ideal R → ℚ) :=
  mZCorner.Timed (baseProjection.cutoff mZCorner) 3 L pool z
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem StampedCorner.receipt (ok : StampedCorner D m g0 i p) (mass : D.Covers L)
    (s : Selection N G C (14977/1000) L 3000000 (cb0::cornerLane) i j)
    (src : FourSources billCorner N C L i pool r) (reg : Register N C (14977/1000) i pool b r)
    (fifth : FifthCorner L i pool r z) (hz : ∀ P ∈ pool, z P ≤ 2*(r P).H)
    (a : Lot) (ha : a ∈ p.rate.lots) :
    GridBound pool (fun P => row (r P) (z P) a.slot) a := by
  have sv := s.survey
  have hx := expandedCorner sv s.located ok.clock
  have base := corner_limits.bound s.located.row src.B reg.stop
  have capJ := corner_limits.bound s.located.row src.J reg.stop
  have hg : ∀ P ∈ pool, (r P).g ≤ 2 * (r P).H := by
    intro P hp
    have h₀ : 0 ≤ (r P).H := src.B.nonneg P hp
    unfold Dual.Entry.g
    split
    · rename_i h
      by_cases he : P = ⊥
      · rw [(reg.idle P hp he).1] at h
        contradiction
      have hhalf := first_half P _ sv.scale.large (reg.parent P hp he)
      rw [reg.jet P hp he,reg.first P hp he]
      linarith only [hhalf]
    exact mul_nonneg (by norm_num) h₀
  have hh : ∀ P ∈ pool, (r P).h ≤ (r P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp
  have cg : MCharges m.g.cards dgCorner pool (fun P => (r P).g) (fun P => (r P).t) :=
    issuedCorner mass src.jet rfl Ribbon.Store.cubic hx s.located.valid billCorner.gv ok.baseCards
  have ch : MCharges m.h.cards dhCorner pool (fun P => (r P).h) (fun P => (r P).t) :=
    issuedCorner mass src.plane rfl Ribbon.Store.quartic hx s.located.valid billCorner.hv
      (Bool.and_eq_true_iff.mp ok.front).1
  have cz : MCharges m.z dZCorner pool z (fun P => (r P).t) :=
    issuedCorner mass fifth rfl Ribbon.Store.cubic hx s.located.valid okZCorner ok.fifth
  have rg := ok.ranges hx src.B (by decide : 0 < 2) src.jet.nonneg
    (by simpa only [Nat.cast_ofNat] using hg) base cg ok.g
  have rh := ok.ranges hx src.B (by decide : 0 < 1) src.plane.nonneg
    (by simpa only [Nat.cast_one,one_mul] using hh) base ch ok.h
  have rz := ok.ranges hx src.B (by decide : 0 < 2) fifth.nonneg
    (by simpa only [Nat.cast_ofNat] using hz) base cz ok.z
  have rb := ok.ranges hx src.B (by decide : 0 < 1) src.B.nonneg
    (by simp) base (c:=⟨[]⟩) (cfg:=dgCorner) (by intro _ _ _ h; simp [MultiTable.supports] at h) ok.side
  have rj := ok.ranges hx src.J (by decide : 0 < 1) src.J.nonneg
    (by simp) capJ (c:=⟨[]⟩) (cfg:=dgCorner) (by intro _ _ _ h; simp [MultiTable.supports] at h) ok.side
  obtain ⟨hs,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.fees a ha)
  have lim : a.slot ≤ 4 := of_decide_eq_true hs
  let u := (m.choose a.slot).ranges
  refine ⟨u.last,fun j => value (u.w j), fun j => value (u.z j),
    value 215000,value i.stop,?_,⟨?_,reg.time,reg.stop⟩,Lot.cost good⟩
  · unfold u
    match he : a.slot with
    | 0 => exact rg
    | 1 => exact rh
    | 2 => exact rb
    | 3 => exact rj
    | 4 => exact rz
    | _+5 => omega
  match he : a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | 3 => exact src.J.nonneg
  | 4 => exact fifth.nonneg
  | _+5 => omega
end Iris71.Certificate.Corridor.Auction.Peak
end
end
