import ProximityPrize.SubmissionLower.RevisedCash
import ProximityPrize.SubmissionLower.RevisedRegister
import ProximityPrize.SubmissionLower.RevisedTotals
import ProximityPrize.SubmissionLower.RevisedPartition
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.QuinticSpectrum
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedMaps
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

def nodeDebit (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (a : Ideal R) :=
  firstProjection.payment E (value 170000)
    (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)

def posted (p : Projection) (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else p.actual E (isAxis P) P

def reserveAt (E : ℚ) (P : Ideal R) :=
  586300000000 * posted firstProjection E P + 41700000000 * posted secondProjection E P

def adjustment (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (A : Ideal R) :=
  if rankKid A = 1 then surfaceLoss A else lineError A (closeTime i N C (seating N C i A))

def chargedAt (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K)
    (cut : K → Ideal R) (P : Ideal R) :=
  reserveAt E P + ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A

def netSamples (n : ℕ) (debit : ℚ) :=
  max 0 (((n:ℚ)-max 0 debit)/Settlement.scale)

theorem netSamples_le (n : ℕ) (debit : ℚ) : netSamples n debit ≤ (n:ℚ)/Settlement.scale := by
  have hs := Settlement.Frame.scale_pos
  exact max_le (by positivity)
    (div_le_div_of_nonneg_right (sub_le_self _ (le_max_left ..)) hs.le)

theorem netSamples_paid (n : ℕ) {debit : ℚ} (hd : 0 ≤ debit) :
    (n:ℚ) ≤ netSamples n debit * Settlement.scale + debit := by
  rw [← sub_le_iff_le_add,← div_le_iff₀ Settlement.Frame.scale_pos]
  unfold netSamples
  rw [max_eq_right hd]
  exact le_max_right ..

/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def registerRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K) (cut : K → Ideal R)
    (pick : Ideal R → Family) (P : Ideal R) : Entry where
  family := if P = ⊥ then .base else pick P
  t := closeTime i N C P
  N := netSamples (fiber Δ (home N C i cut) P).card (chargedAt N C i E Δ cut P)
  Q := ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  G := if P = ⊥ then 0 else multiplier (isAxis P) E * degreeG P
  H := if P = ⊥ then 0 else firstProjection.actual E (isAxis P) P
  J := if P = ⊥ then 0 else secondProjection.actual E (isAxis P) P

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem credit_total :
    (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).Q) =
      q.children.due firstProjection E := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  rw [← q.node_paid]
  exact sum_fiberwise_of_maps_to seats (nodeDebit N C i E)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedMaps

section AgMerge_RevisedEnrol
set_option autoImplicit false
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

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem register (gap : i.gap ≤ j.gap) :
    Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
  time := by
    intro P _
    change value 215000 ≤ closeTime i N C P
    unfold closeTime
    split
    · exact (show value 215000 ≤ value 900000 by norm_num [value,rat]).trans q.time.le
    exact le_max_left _ _
  stop := by
    intro P hp
    by_cases hn : P = ⊥
    · change closeTime i N C P ≤ _
      rw [closeTime,ite_eq_left hn]
    exact (q.sponsor hp hn).2.2
  samples := by
    intro P _
    exact le_max_left ..
  idle := by
    intro P _ he
    simp only [registerRow,ite_eq_left he,and_self]
  parent := fun P hp hn => (q.sponsor hp hn).1
  start := by
    intro P hp hn
    obtain ⟨ht,ho⟩ := (q.sponsor hp hn).2.1
    exact ⟨ht,fun A ha hP hd => (add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
  jet := fun _ _ hn => if_neg hn
  first := fun _ _ hn => if_neg hn
  second := fun _ _ hn => if_neg hn

end Regular
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedEnrol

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

theorem sheet_charge (hp : Surface J) (he : 0 < E) (hm : E ≤ 20)
    (ht : value 900000 < τ) :
    surfaceLoss J ≤ 50000000000 * secondProjection.payment E (value 170000)
      (τ-value 215000) J 1 := by
  change surfaceN J + 800000*surfaceJ J ≤ 50000000000 * ((τ-value 215000)*
    ((surfaceJ J+Settlement.A*surfaceN J)/(4*Settlement.A*Dual.V*E)))
  have hv : 0 < Settlement.A := by norm_num [Settlement.A]
  have hw := Dual.V_pos
  have h₂ := surfaceN_nn hp.size.le
  have h₃ := surfaceJ_nn hp.size.le
  have hz : 685/100000 ≤ τ-value 215000 := by norm_num [value,rat] at ht ⊢; linarith
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*Settlement.A*Dual.V by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
    (add_nonneg h₃ (mul_nonneg hv.le h₂))) (by norm_num))
  norm_num [Settlement.A,Dual.V]
  linarith only [h₂,h₃]

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

theorem heights (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) :
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1460 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1460 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
      s.survey.right reg.second (fun P hp he => (reg.idle P hp he).2.2)) reg.stop⟩

theorem charge_nn (he : 0 < E) (P : Ideal R) (hP : P ∈ sponsors N C i Δ cut) : 0 ≤ chargedAt N C i E Δ cut P := by
  have hadj (A) (hA : A ∈ kids Δ cut) : 0 ≤ adjustment N C i A := by
    obtain ⟨hp,h₁,h₂,hc⟩ := q.kid hA
    have ht := (seated N C i A).low q.time hp h₂
    unfold adjustment
    split
    · exact surfaceLoss_nn h₂
    next hf =>
      have hd : dim A ≤ 1 := by unfold rankKid at hf; omega
      have hu : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        unfold timeL lastAt
        norm_num [value,rat] at ht
        linarith only [ht]
      have hR : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd
      have hN := lineN_nn hd
      have hH := lineH_nn hd
      unfold lineError
      positivity
  have hpost (p : Projection) : 0 ≤ posted p E P := by
    unfold posted
    split
    · exact le_rfl
    next hn => exact p.actual_nn he (q.sponsor hP hn).1
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hpost _))
    (mul_nonneg (by norm_num) (hpost _))) (sum_nonneg fun _ h => hadj _ (mem_filter.mp h).1)

theorem child_adjustments (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) :
    (∑ A ∈ kids Δ cut, adjustment N C i A) ≤ 2025000000000 +
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) := by
  let R := kids Δ cut
  have hx := (max_lt_iff.mp (q.children.both s)).2.le.trans (h.prices s.located.row)
  have he := s.survey.scale.large
  have ht (A) (ha : A ∈ R) := (seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
  unfold lineBill curvePart
  rw [sum_filter]
  apply le_trans _ (add_le_add
    (show 50000000000 * q.children.due secondProjection E ≤ 2025000000000 by linarith only [hx]) le_rfl)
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

theorem sum_charged (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) :
    (∑ P ∈ sponsors N C i Δ cut, chargedAt N C i E Δ cut P) ≤
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 945/1000*Settlement.scale := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  unfold chargedAt reserveAt mine
  rw [sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
  obtain ⟨h₁,h₂⟩ := q.heights s h
  unfold Settlement.scale
  linarith only [h₁,h₂,q.child_adjustments s h hm]

theorem net_total (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) (pick : Ideal R → Family) :
    (Δ.card : ℚ) ≤
      (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).N)*Settlement.scale +
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 945/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
