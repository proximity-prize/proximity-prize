import ProximityPrize.SubmissionLower.LegacyPart165
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
open Finset Koala7000.TriNodeRank

private def width (w a : ℕ) := min a (min (w-a) (w/2))
private def entry (S q w t a i : ℕ) : ℤ :=
  let r := width w a
  (((S : ℤ) - q + w - 2 * a + r - 2 * i - max 0 ((w : ℤ) - t - r + i)).toNat : ℤ)

private theorem layer_as_sum (S q w t : ℕ) (ht : t ≤ w) (hq : w ≤ q) :
    (triLayerRank S q w t (w/2) : ℤ) =
      ∑ a ∈ range (t+1), ∑ i ∈ range (width w a + 1), entry S q w t a i := by
  simp only [triLayerRank, min_eq_right (ht.trans hq), min_eq_left ht, Nat.cast_sum, width, entry]

/-- When the derivative degree cap t drops by one, at least this many
independent local conditions disappear from grade q. -/
theorem layer_drop (S q w t : ℕ) (ht : t ≤ w) (hq : w ≤ q) (ht' : w < 2*t)
    (hs : 2*S + 3*w ≤ 4*t + 2*q) :
    ((w : ℤ) - t + 1) * (S - (q : ℤ) + t) ≤
      3 * ((triLayerRank S q w t (w/2) : ℤ) - triLayerRank S q w (t-1) (w/2)) := by
  classical
  let v := w - t
  let m := (S + t + 2 - q) / 3
  let rect := range (v+1) ×ˢ range m
  let allRows : Finset (Σ _a : ℕ, ℕ) := (range t).sigma fun a => range (width w a + 1)
  let inj : ℕ × ℕ → (Σ _a : ℕ, ℕ) := fun z => ⟨z.1 + z.2, z.2⟩
  let diff (a i : ℕ) := entry S q w t a i - entry S q w (t-1) a i
  have hwidth (j i : ℕ) (h : (j,i) ∈ rect) :
      width w (j+i) = j+i ∧ j+i < t ∧ 3*i + q < S + t ∧ j+t ≤ w := by
    simp only [rect, mem_product, mem_range, v, m] at h
    unfold width
    omega
  have hcnt : (∑ _z ∈ rect, (1:ℤ)) ≤ ∑ z ∈ allRows, diff z.1 z.2 := by
    refine Finset.sum_le_sum_of_injOn inj ?_ ?_ ?_ ?_
    · rintro ⟨j,i⟩ _ ⟨j',i'⟩ _ he
      have ha := congrArg Sigma.fst he
      have hb := congrArg (fun z : Σ _a : ℕ, ℕ => z.2) he
      change j+i = j'+i' at ha
      change i = i' at hb
      exact Prod.ext (by omega) hb
    · intro z hz
      obtain ⟨⟨j,i⟩,h,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,ha,_⟩ := hwidth j i h
      simp only [inj, allRows, mem_sigma, mem_range, hw]
      omega
    · rintro ⟨j,i⟩ h
      obtain ⟨hw,ha,hi,hj⟩ := hwidth j i h
      simp only [inj, diff, entry, hw]
      omega
    · rintro ⟨a,i⟩ _ _
      simp only [diff, entry]
      omega
  have hsum : ∑ z ∈ allRows, diff z.1 z.2 =
      (∑ a ∈ range t, ∑ i ∈ range (width w a + 1), entry S q w t a i) -
      ∑ a ∈ range t, ∑ i ∈ range (width w a + 1), entry S q w (t-1) a i := by
    simp only [allRows, sum_sigma, diff, sum_sub_distrib]
  rw [hsum] at hcnt
  simp only [rect, sum_const, nsmul_eq_mul, mul_one, card_product, card_range,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcnt
  have hcnt' : ((w : ℤ) - t + 1) * (S - (q : ℤ) + t) ≤
      3 * (((v : ℤ) + 1) * m) := by
    have hm : (S : ℤ) - q + t ≤ 3 * m := by unfold m; omega
    have hv : (w : ℤ) - t + 1 = v + (1 : ℤ) := by unfold v; omega
    rw [hv]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (v:ℤ)+1 by omega)]
  have htail : 0 ≤ ∑ i ∈ range (width w t + 1), entry S q w t t i :=
    sum_nonneg fun _ _ => by unfold entry; positivity
  rw [layer_as_sum _ _ _ _ ht hq, layer_as_sum _ _ _ _ (by omega) hq,
      show t-1+1 = t by omega, sum_range_succ]
  linarith only [hcnt',hcnt,htail]

/-- Loss from grades d+1 through d+m inclusive, bounding the difference
between the t and t-1 triangular images. -/
theorem rank_drop (S d m w t : ℕ) (ht : t ≤ w) (hq : w ≤ d) (ht' : w < 2*t)
    (hs : 2*S + 3*w ≤ 4*t + 2*d) :
    ((w : ℤ) - t + 1) * m * (2 * (S + (t : ℤ)) - (2 * (d : ℤ) + m + 1)) ≤
    6 * ((triRank S (d+m) w t (w/2) : ℤ) - triRank S (d+m) w (t-1) (w/2) -
          triRank S d w t (w/2) + triRank S d w (t-1) (w/2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := layer_drop S (d+m+1) w t ht (by omega) ht' (by omega)
    have hrec (t' : ℕ) : triRank S (d + (m+1)) w t' (w/2) =
        triRank S (d+m) w t' (w/2) + triLayerRank S (d+m+1) w t' (w/2) := by
      unfold triRank
      rw [show d+(m+1) = d+m+1 by omega, sum_range_succ]
    rw [hrec t, hrec (t-1)]
    push_cast at h ⊢
    linarith only [ih,h]

end Atlas71.Crop
