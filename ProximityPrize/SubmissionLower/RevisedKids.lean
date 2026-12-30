import ProximityPrize.SubmissionLower.RevisedSpot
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
