-- SixLinearRows
import ProximityPrize.SubmissionLower.Slateord5_15
import ProximityPrize.SubmissionLower.MixedTotal
import ProximityPrize.SubmissionLower.BevelMeter
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SixLinearRows
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def lineChain (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a 0 l e i x || nodeTestF b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a 0 l e i x j y &&
      lineChain b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a 0 l e s z ∨ OfferF b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

theorem line_bound (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : lineChain b u a w l e i x xs=true) :
    Mixed b u a 0 l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := line_march he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)


def linearPage (b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain b u z w l e i x xs

theorem linearPage_basic (h : linearPage b u a w l e z i x xs=true) :
    Basics b u a w l e ∧ LinearPermit b u a w z ∧ lineChain b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u z 0 l e t (r t)

theorem lineCardM (h : linearPage b 6 a w l e z i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    LineCardM b 6 a w l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell
end
end SixLinearRows

-- Fast O(|xs|) exact-stride piecewise-cubic quadrature for CardC and LineCardM
-- (eliminates 327k-step rowSeries loops in QuadraticHigh, SeventhCropped, Bentmix6_*).
section FastRowPlan
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner Contact
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

structure ScaledPlan where
  eval : ℕ → ℤ
  scale : ℕ
  stride : ℕ
  num : ℕ
  den : ℕ
  valid : ℕ → ℕ → Bool
  breaks : List ℕ

namespace ScaledPlan
variable {P : ScaledPlan} {g R : ℕ → ℕ} {ks : List ℕ}

structure Sound (P : ScaledPlan) (g : ℕ → ℕ) : Prop where
  scale_pos : 0 < P.scale
  stride_pos : 0 < P.stride
  num_pos : 0 < P.num
  den_pos : 0 < P.den
  divides : P.den ∣ P.stride
  clear : ∀ t, P.eval t = (P.scale : ℤ) * (g t : ℤ)
  series : ∀ i j, P.valid i j = true → Series P.eval P.stride i j

def gridSumScaled (f : ℕ → ℤ) (h p q i j : ℕ) (xc ic dy d : ℤ) : ℤ :=
  iSum (fun r =>
    let t0 := i + r
    let k0 : ℤ := ↑(p * t0 / q)
    let step : ℤ := ↑(p * (h / q))
    let A := xc * d + (k0 - ic) * dy
    let B := step * dy
    quadrature (fun k => f (t0 + h * k) * (A + B * (k : ℤ))) (many (j - i) h r)) h

theorem grid_scaled_eq {f : ℕ → ℤ} (hh : 0 < h) (hq : 0 < q) (hdvd : q ∣ h)
    (hf : Series f h i j) (xc ic dy d : ℤ) :
    120 * (∑ t ∈ Ico i j, f t * (xc * d + (↑(p * t / q) - ic) * dy)) =
      gridSumScaled f h p q i j xc ic dy d := by
  rw [sum_Ico_eq_sum_range, residue_sum _ hh, mul_sum, gridSumScaled, iSum_eq]
  refine sum_congr rfl fun r hr => ?_
  have hmul : h / q * q = h := Nat.div_mul_cancel hdvd
  have hlin : ∀ k : ℕ,
      xc * d + (↑(p * (i + (r + h * k)) / q) - ic) * dy =
        (xc * d + (↑(p * (i + r) / q) - ic) * dy) + ↑(p * (h / q)) * dy * (k : ℤ) := by
    intro k
    have hdiv : p * (i + (r + h * k)) / q = p * (i + r) / q + p * (h / q) * k := by
      have harg : p * (i + (r + h * k)) = p * (i + r) + (p * (h / q) * k) * q := by
        calc p * (i + (r + h * k))
            = p * (i + r) + p * (h * k) := by ring
          _ = p * (i + r) + p * ((h / q * q) * k) := by rw [hmul]
          _ = p * (i + r) + (p * (h / q) * k) * q := by ring
      rw [harg, Nat.add_mul_div_right _ _ hq]
    rw [hdiv]
    push_cast
    ring
  have hv := quadrature_eq (hf r (mem_range.mp hr))
    (xc * d + (↑(p * (i + r) / q) - ic) * dy) (↑(p * (h / q)) * dy)
  dsimp only at hv ⊢
  simp_rw [← add_assoc i r] at hv ⊢
  have hcongr : (∑ k ∈ range (many (j - i) h r),
      f (i + r + h * k) * (xc * d + (↑(p * (i + r + h * k) / q) - ic) * dy)) =
      ∑ k ∈ range (many (j - i) h r),
        f (i + r + h * k) *
          ((xc * d + (↑(p * (i + r) / q) - ic) * dy) + ↑(p * (h / q)) * dy * (k : ℤ)) := by
    refine sum_congr rfl fun k _ => ?_
    rw [add_assoc i r (h * k), hlin k, ← add_assoc i r]
  rw [hcongr]
  exact hv

def leaf (P : ScaledPlan) (i j : ℕ) (xc ic dy : ℤ) (d : ℕ) : ℕ :=
  (gridSumScaled P.eval P.stride P.num P.den i j xc ic dy d).toNat / (120 * P.scale * d)

theorem leaf_sound (h : P.Sound g) (hc : P.valid i j = true) (hd : 0 < d) (xc ic dy : ℤ)
    (ht : ∀ t ∈ Ico i j, (R t : ℤ) * d ≤ xc * d + (↑(P.num * t / P.den) - ic) * dy) :
    (∑ t ∈ Ico i j, g t * R t) ≤ P.leaf i j xc ic dy d := by
  have hden : 0 < 120 * P.scale * d := by
    have := h.scale_pos
    positivity
  apply (Nat.le_div_iff_mul_le hden).mpr
  apply Int.ofNat_le.mp
  rw [Int.toNat_of_nonneg] <;>
    rw [← grid_scaled_eq h.stride_pos h.den_pos h.divides (h.series i j hc)]
  · rw [Nat.cast_mul, Nat.cast_sum, sum_mul, mul_sum]
    refine sum_le_sum fun t ht' => ?_
    rw [h.clear, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hx := mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α := ℤ) (g t))
    have hsp : (0 : ℤ) ≤ 120 * (P.scale : ℤ) := by positivity
    have hx2 := mul_le_mul_of_nonneg_left hx hsp
    linarith only [hx2]
  · refine mul_nonneg (by decide) (sum_nonneg fun t ht' => ?_)
    rw [h.clear]
    exact mul_nonneg (by positivity)
      ((by positivity : (0 : ℤ) ≤ (R t : ℤ) * d).trans (ht t ht'))

def splitSum (P : ScaledPlan) (j : ℕ) (xc ic dy : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i = j then some 0 else if P.valid i j then some (P.leaf i j xc ic dy d) else none
  | i, k :: ks =>
    if i = j then some 0 else
    if P.valid i j then some (P.leaf i j xc ic dy d) else
    if i < k ∧ k < j then
      if P.valid i k then (P.splitSum j xc ic dy d k ks).map (P.leaf i k xc ic dy d + ·) else none
    else P.splitSum j xc ic dy d i ks

theorem split_sound (h : P.Sound g) (hd : 0 < d) (xc ic dy : ℤ)
    (hh : P.splitSum j xc ic dy d i ks = some c)
    (ht : ∀ t ∈ Ico i j, (R t : ℤ) * d ≤ xc * d + (↑(P.num * t / P.den) - ic) * dy) :
    (∑ t ∈ Ico i j, g t * R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i; simp
    split at hh
    · cases hh; exact leaf_sound h ‹_› hd xc ic dy ht
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i; simp
    split at hh
    · cases hh; exact leaf_sound h ‹_› hd xc ic dy ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [← sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (leaf_sound h hk hd xc ic dy ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht

def constantSum (P : ScaledPlan) (s t x : ℕ) : Option ℕ :=
  P.splitSum t (x : ℤ) 0 0 1 s P.breaks

theorem constant_sound (h : P.Sound g) (hh : P.constantSum s t x = some c) :
    (∑ k ∈ Ico s t, g k * x) ≤ c := by
  refine split_sound h (by decide : 0 < 1) (x : ℤ) 0 0 hh (R := fun _ => x) ?_
  intro k _
  simp

private theorem ceil_div_iff (hp : 0 < p) (hq : 0 < q) (m t : ℕ) :
    t < (q * m + p - 1) / p ↔ p * t / q < m := by
  rw [Nat.div_lt_iff_lt_mul hq, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp,
    Nat.succ_mul, Nat.mul_comm t p, Nat.mul_comm m q]
  omega

def chordSum (P : ScaledPlan) (s t i x j y : ℕ) : Option ℕ :=
  let a := min t (max s ((P.den * i + P.num - 1) / P.num))
  let d := j - i
  let dy : ℤ := (y : ℤ) - (x : ℤ)
  RowPlan.add (P.constantSum s a x) (P.splitSum t (x : ℤ) (i : ℤ) dy d a P.breaks)

theorem chord_sound (h : P.Sound g) (hs : s ≤ t) (hi : i < j) (hx : x ≤ y)
    (hh : P.chordSum s t i x j y = some c) :
    (∑ k ∈ Ico s t, g k * (x + (P.num * k / P.den - i) * (y - x) / (j - i))) ≤ c := by
  let a := min t (max s ((P.den * i + P.num - 1) / P.num))
  obtain ⟨m, n, hm, hn, rfl⟩ := RowPlan.add_some hh
  have ha : s ≤ a := le_min hs (le_max_left ..)
  have ht : a ≤ t := min_le_left ..
  rw [← sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (by omega : 0 < j - i) (x : ℤ) (i : ℤ) ((y : ℤ) - (x : ℤ)) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hlt : k < (P.den * i + P.num - 1) / P.num := by
      try dsimp only [a] at hk
      omega
    have hlt' : P.num * k / P.den < i := (ceil_div_iff h.num_pos h.den_pos i k).mp hlt
    simp [show P.num * k / P.den - i = 0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hge : (P.den * i + P.num - 1) / P.num ≤ k := by
    try dsimp only [a] at hk
    omega
  have hi' : i ≤ P.num * k / P.den :=
    not_lt.mp ((ceil_div_iff h.num_pos h.den_pos i k).not.mp (not_lt.mpr hge))
  have hb : (↑((P.num * k / P.den - i) * (y - x) / (j - i)) : ℤ) * ↑(j - i) ≤
      (↑(P.num * k / P.den - i) : ℤ) * ↑(y - x) := by
    exact_mod_cast Nat.div_mul_le_self ((P.num * k / P.den - i) * (y - x)) (j - i)
  rw [Nat.cast_sub hi', Nat.cast_sub hx] at hb
  rw [Nat.cast_add]
  linear_combination hb

def full (P : ScaledPlan) (w s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w + 1) x
  | ⟨j, y⟩ :: xs =>
    let r := max s (min (w + 1) ((P.den * (j + 1) + P.num - 1) / P.num))
    if i < j ∧ x ≤ y then RowPlan.add (P.chordSum s r i x j y) (P.full w r j y xs) else none

theorem full_sound (h : P.Sound g) (hs : s ≤ w + 1) (hh : P.full w s i x xs = some c) :
    (∑ t ∈ Ico s (w + 1), g t * march (P.num * t / P.den) i x xs) ≤ c := by
  induction xs generalizing s i x c with
  | nil =>
    rw [full] at hh
    simpa [march] using constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    rw [full] at hh
    split at hh
    · rename_i hij
      obtain ⟨m, n, hm, hn, rfl⟩ := RowPlan.add_some hh
      let r := max s (min (w + 1) ((P.den * (j + 1) + P.num - 1) / P.num))
      have hsr : s ≤ r := le_max_left ..
      have hrw : r ≤ w + 1 := max_le hs (min_le_left ..)
      rw [← sum_Ico_consecutive _ hsr hrw]
      refine add_le_add ?_ ?_
      · have h1 := chord_sound h hsr hij.1 hij.2 hm
        refine le_trans (le_of_eq ?_) h1
        refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have hlt : t < (P.den * (j + 1) + P.num - 1) / P.num := by
          try dsimp only [r] at ht
          omega
        have hle : P.num * t / P.den ≤ j :=
          Nat.lt_succ_iff.mp ((ceil_div_iff h.num_pos h.den_pos (j + 1) t).mp hlt)
        simp [march, hle]
      · have h2 := ih hrw hn
        refine le_trans (le_of_eq ?_) h2
        refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have hge : (P.den * (j + 1) + P.num - 1) / P.num ≤ t := by
          try dsimp only [r] at ht
          omega
        have hgt : ¬ (P.num * t / P.den ≤ j) := by
          have := (ceil_div_iff h.num_pos h.den_pos (j + 1) t).not.mp (not_lt.mpr hge)
          omega
        simp [march, hgt]
    · contradiction

end ScaledPlan

-- Monotonicity and cubic series for CardC (u = 6 and u = 7)
private theorem vol_two_mul (a w t : ℕ) :
    2 * vol a w t = (w + 1 - t) * ((t + 6 - 3 * (t % 2)) / 6) *
      (2 * a + 1 + t % 2 + (t + 6 - 3 * (t % 2)) / 6 - w) := by
  unfold vol
  dsimp only
  set r := t % 2
  set m := (t + 6 - 3 * r) / 6
  have heven : 2 ∣ (w + 1 - t) * m * (2 * a + 1 + r + m - w) := by
    by_cases htw : w + 1 ≤ t
    · rw [Nat.sub_eq_zero_of_le htw]; simp
    by_cases hwa : 2 * a + 1 + r + m ≤ w
    · rw [Nat.sub_eq_zero_of_le hwa]; simp
    have hpar : (w + 1 - t) % 2 = 0 ∨ m % 2 = 0 ∨ (2 * a + 1 + r + m - w) % 2 = 0 := by
      have : r = t % 2 := rfl
      omega
    rcases hpar with h1 | h2 | h3
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  exact Nat.mul_div_cancel' heven

def volShift2 (a w q t : ℕ) : ℤ :=
  if q ≤ t then 2 * (vol a w (t - q) : ℤ) else 0

def volInterval (w q i j : ℕ) : Bool :=
  decide (j ≤ q ∨ q + w < i ∨ (q ≤ i ∧ j ≤ q + w + 1))

theorem volShift2_series (ha : w ≤ a) (hc : volInterval w q i j = true) :
    Series (volShift2 a w q) 6 i j := by
  intro r hr
  let n := many (j - i) 6 r
  have reach (k : ℕ) (hk : k < n) : i + r + 6 * k < j := by
    have := (within (by decide : 0 < 6) hr).mp hk
    omega
  rw [volInterval, decide_eq_true_eq] at hc
  rcases hc with h | h | ⟨h1, h2⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [volShift2, show ¬ q ≤ i + r + 6 * k by omega]
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [volShift2, ite_eq_left (by omega : q ≤ i + r + 6 * k)]
    have : vol a w (i + r + 6 * k - q) = 0 := by
      unfold vol
      simp [show w + 1 - (i + r + 6 * k - q) = 0 by omega]
    simp [this]
  · let r0 : ℕ := (i + r - q) % 2
    let m0 : ℕ := (i + r - q + 6 - 3 * r0) / 6
    let A0 : ℤ := (w : ℤ) + 1 - ↑(i + r - q)
    let M0 : ℤ := (m0 : ℤ)
    let C0 : ℤ := 2 * (a : ℤ) + 1 + (r0 : ℤ) + (m0 : ℤ) - (w : ℤ)
    refine ⟨A0 * M0 * C0,
      A0 * M0 + A0 * C0 - 6 * M0 * C0,
      A0 - 6 * M0 - 6 * C0,
      -6, fun k hk => ?_⟩
    have hlt := reach k hk
    simp only [volShift2, ite_eq_left (by omega : q ≤ i + r + 6 * k)]
    have hmul : (2 : ℤ) * (vol a w (i + r + 6 * k - q) : ℤ) =
        ↑(2 * vol a w (i + r + 6 * k - q)) := by push_cast; rfl
    rw [hmul, vol_two_mul]
    have hsub : i + r + 6 * k - q = (i + r - q) + 6 * k := by omega
    have hmod : (i + r + 6 * k - q) % 2 = r0 := by
      rw [hsub]; dsimp only [r0]; omega
    have hm : (i + r + 6 * k - q + 6 - 3 * ((i + r + 6 * k - q) % 2)) / 6 = m0 + k := by
      rw [hmod, hsub]; dsimp only [m0, r0]; omega
    rw [hm, hmod]
    have hwle : i + r + 6 * k - q ≤ w + 1 := by omega
    have hcle : w ≤ 2 * a + 1 + r0 + (m0 + k) := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwle, Nat.cast_sub hcle]
    push_cast
    rw [show ((i + r + 6 * k - q : ℕ) : ℤ) = ↑(i + r - q) + 6 * (k : ℤ) by omega]
    dsimp only [A0, M0, C0]
    ring

private theorem rowC_card_mono_6 (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w) (hz : 2 ≤ z) (t : ℕ) :
    (Clipped.rowC (a - b) (w - 6) (z - 2) 6 t).card ≤ (Clipped.rowC a w z 0 t).card := by
  let shift : Shape → Shape := fun x => x + Finsupp.single 3 2
  refine Finset.card_le_card_of_injOn shift ?_ ?_
  · intro x hx
    simp only [Clipped.rowC, Finset.mem_coe, Finset.mem_filter, Contact.entry] at hx ⊢
    obtain ⟨⟨hdeg, hord, hx3⟩, htail⟩ := hx
    rw [Contact.deg_eq] at hdeg ⊢
    rw [Contact.ord_eq] at hord ⊢
    rw [Banner.tail_eq] at htail ⊢
    have h0 : shift x 0 = x 0 := by simp [shift]
    have h1 : shift x 1 = x 1 := by simp [shift]
    have h2 : shift x 2 = x 2 := by simp [shift]
    have h3 : shift x 3 = x 3 + 2 := by simp [shift]
    rw [h0, h1, h2, h3]
    omega
  · intro x _ y _ hxy
    exact add_right_cancel hxy

private theorem rowC_card_mono_7 (hb : 3 ≤ b) (hba : b ≤ a) (hw : 7 ≤ w) (hz : 2 ≤ z) (t : ℕ) :
    (Clipped.rowC (a - b) (w - 7) (z - 2) 7 t).card ≤ (Clipped.rowC a w z 0 t).card := by
  let shift : Shape → Shape := fun x => x + (Finsupp.single 2 2 + Finsupp.single 3 1)
  refine Finset.card_le_card_of_injOn shift ?_ ?_
  · intro x hx
    simp only [Clipped.rowC, Finset.mem_coe, Finset.mem_filter, Contact.entry] at hx ⊢
    obtain ⟨⟨hdeg, hord, hx3⟩, htail⟩ := hx
    rw [Contact.deg_eq] at hdeg ⊢
    rw [Contact.ord_eq] at hord ⊢
    rw [Banner.tail_eq] at htail ⊢
    have h0 : shift x 0 = x 0 := by simp [shift]
    have h1 : shift x 1 = x 1 := by simp [shift]
    have h2 : shift x 2 = x 2 + 2 := by simp [shift]
    have h3 : shift x 3 = x 3 + 1 := by simp [shift]
    rw [h0, h1, h2, h3]
    omega
  · intro x _ y _ hxy
    exact add_right_cancel hxy

def volumeC2 (a w z q t : ℕ) : ℤ :=
  volShift2 a w q t - volShift2 (a - (z + 1)) (w - 3 * (z + 1)) (q + 3 * (z + 1)) t

theorem volumeC2_eq (h : Clipped.Fits a w z) (q t : ℕ) :
    volumeC2 a w z q t = 2 * (volumeC a w z q t : ℤ) := by
  have hle : (if q + 3 * (z + 1) ≤ t then vol (a - (z + 1)) (w - 3 * (z + 1)) (t - (q + 3 * (z + 1))) else 0) ≤
      (if q ≤ t then vol a w (t - q) else 0) := by
    have hs := row_size h q t
    rw [← volume h.tall, ← volume h.small, ← slices, ← slices]
    omega
  unfold volumeC2 volShift2 volumeC
  rw [Nat.cast_sub hle]
  split_ifs <;> push_cast <;> ring

def planC (b u a w z : ℕ) (cuts : List ℕ) : ScaledPlan where
  eval := fun t => volumeC2 a w z 0 t - volumeC2 (a - b) (w - u) (z - 2) u t
  scale := 2
  stride := 6
  num := u
  den := 6
  valid := fun i j =>
    volInterval w 0 i j &&
    volInterval (w - 3 * (z + 1)) (3 * (z + 1)) i j &&
    volInterval (w - u) u i j &&
    volInterval (w - u - 3 * (z - 2 + 1)) (u + 3 * (z - 2 + 1)) i j
  breaks := cuts

theorem planC_sound (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a - b) (w - u) (z - 2))
    (hu : (u = 6 ∧ 2 ≤ b) ∨ (u = 7 ∧ 3 ≤ b)) (hba : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z)
    (cuts : List ℕ) :
    (planC b u a w z cuts).Sound (Clipped.incrementC a w z b u u) := by
  constructor
  · dsimp [planC]; decide
  · dsimp [planC]; decide
  · dsimp [planC]; rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · dsimp [planC]; decide
  · dsimp [planC]; exact dvd_refl 6
  · intro t
    simp only [planC, Clipped.incrementC]
    have hmono : (Clipped.rowC (a - b) (w - u) (z - 2) u t).card ≤ (Clipped.rowC a w z 0 t).card := by
      rcases hu with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact rowC_card_mono_6 hb hba hw hz t
      · exact rowC_card_mono_7 hb hba hw hz t
    rw [Nat.cast_sub hmono, volumeC2_eq ha, volumeC2_eq ht, ← vol_eqC ha, ← vol_eqC ht]
    ring
  · intro i j hv
    simp only [planC, Bool.and_eq_true, volumeC2, Nat.zero_add] at hv ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
    exact ((volShift2_series ha.tall h1).sub (volShift2_series ha.small h2)).sub
      ((volShift2_series ht.tall h3).sub (volShift2_series ht.small h4))

theorem bankC (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a - b) (w - u) (z - 2))
    (hu : (u = 6 ∧ 2 ≤ b) ∨ (u = 7 ∧ 3 ≤ b)) (hba : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z)
    (cuts : List ℕ)
    (hs : (planC b u a w z cuts).full w 0 i x xs = some c) :
    (∑ t ∈ range (w + 1), Clipped.incrementC a w z b u u t * bdr u u i x xs t) ≤ c := by
  have he := ScaledPlan.full_sound (planC_sound ha ht hu hba hw hz cuts) (Nat.zero_le _) hs
  rw [← range_eq_Ico] at he
  have hr : 6 * radius u = 6 := by
    rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  simpa only [bdr, hr, planC] using he

-- Monotonicity and cubic series for LineCardM (u = 6, q = 3, stride = 4, scale = 12)
private theorem rowLin_card_mono (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w) (t : ℕ) :
    (Banner.rowLin (a - b) (w - 6) 3 t).card ≤ (Banner.rowLin a w 0 t).card := by
  let shift : Shape → Shape := fun x => x + (Finsupp.single 2 1 + Finsupp.single 3 1)
  refine Finset.card_le_card_of_injOn shift ?_ ?_
  · intro x hx
    simp only [Banner.rowLin, Finset.mem_coe, Finset.mem_filter, Contact.entry] at hx ⊢
    obtain ⟨⟨hdeg, hord, hx3⟩, htail⟩ := hx
    rw [Contact.deg_eq] at hdeg ⊢
    rw [Contact.ord_eq] at hord ⊢
    rw [Banner.tail_eqLin] at htail ⊢
    have h0 : shift x 0 = x 0 := by simp [shift]
    have h1 : shift x 1 = x 1 := by simp [shift]
    have h2 : shift x 2 = x 2 + 1 := by simp [shift]
    have h3 : shift x 3 = x 3 + 1 := by simp [shift]
    rw [h0, h1, h2, h3]
    omega
  · intro x _ y _ hxy
    exact add_right_cancel hxy

def plainShift12 (a w q t : ℕ) : ℤ :=
  if q ≤ t then 12 * (LinearRows.plain a w (t - q) : ℤ) else 0

def plainInterval (w q i j : ℕ) : Bool :=
  decide (j ≤ q ∨ q + 2 * w / 3 < i ∨
    (q ≤ i ∧ j ≤ q + w / 2 + 1) ∨
    (q + w / 2 < i ∧ j ≤ q + 2 * w / 3 + 1))

theorem plainShift12_series (ha : w ≤ a) (hc : plainInterval w q i j = true) :
    Series (plainShift12 a w q) 4 i j := by
  intro r hr
  let n := many (j - i) 4 r
  have reach (k : ℕ) (hk : k < n) : i + r + 4 * k < j := by
    have := (within (by decide : 0 < 4) hr).mp hk
    omega
  rw [plainInterval, decide_eq_true_eq] at hc
  rcases hc with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [plainShift12, show ¬ q ≤ i + r + 4 * k by omega]
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [plainShift12, ite_eq_left (by omega : q ≤ i + r + 4 * k)]
    have : LinearRows.plain a w (i + r + 4 * k - q) = 0 := by
      unfold LinearRows.plain
      simp [show w + (i + r + 4 * k - q) / 2 + 1 - 2 * (i + r + 4 * k - q) = 0 by omega]
    simp [this]
  · -- Branch 1: t - q ≤ w / 2, so length = (t - q)/2 + 1
    let t0 := i + r - q
    let Z0 : ℤ := (w : ℤ) + ↑(t0 / 2) - 2 * (t0 : ℤ)
    let H0 : ℤ := 2 * (a : ℤ) - 2 * ↑(t0 - t0 / 2) + 2 - Z0
    let N0 : ℤ := ↑(t0 / 2) + 1
    have hZ : ∀ k < n, ((LinearRows.rem w (i + r + 4 * k - q) : ℕ) : ℤ) = Z0 - 6 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.rem, Z0, t0]
      omega
    have hH : ∀ k < n, (2 : ℤ) * ↑(a - LinearRows.cut (i + r + 4 * k - q)) + 2 -
        (LinearRows.rem w (i + r + 4 * k - q) : ℤ) = H0 + 2 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      have hzk := hZ k hk
      dsimp only [LinearRows.cut, H0, t0] at hzk ⊢
      omega
    have hN : ∀ k < n, ((LinearRows.length w (i + r + 4 * k - q) : ℕ) : ℤ) = N0 + 2 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.length, N0, t0]
      omega
    let P0 := 6 * N0 * (Z0 + 1) * H0 - 3 * (Z0 + 1 + H0) * N0 * (N0 - 1) + N0 * (N0 - 1) * (2 * N0 - 1)
    refine ⟨P0,
      12 * (Z0 + 1) * H0 - 36 * N0 * H0 + 12 * N0 * (Z0 + 1) +
        12 * N0 * (N0 - 1) - 6 * (Z0 + 1 + H0) * (2 * N0 - 1) +
        2 * (6 * N0 ^ 2 - 6 * N0 + 1),
      -72 * H0 + 24 * (Z0 + 1) - 72 * N0 + 24 * (2 * N0 - 1) - 12 * (Z0 + 1 + H0) +
        4 * (6 * N0 - 3),
      -144 + 48 + 16, fun k hk => ?_⟩
    have hlt := reach k hk
    simp only [plainShift12, ite_eq_left (by omega : q ≤ i + r + 4 * k)]
    rw [LinearRows.plain_eq ha, ← LinearRows.volume ha, LinearRows.slices_sum,
      LinearRows.families ha le_rfl]
    unfold LinearRows.integrated
    rw [hH k hk, hZ k hk, hN k hk]
    dsimp only [P0]
    ring
  · -- Branch 2: w / 2 < t - q ≤ 2 * w / 3, so length = w + (t - q)/2 + 1 - 2*(t - q)
    let t0 := i + r - q
    let Z0 : ℤ := (w : ℤ) + ↑(t0 / 2) - 2 * (t0 : ℤ)
    let H0 : ℤ := 2 * (a : ℤ) - 2 * ↑(t0 - t0 / 2) + 2 - Z0
    let N0 : ℤ := Z0 + 1
    have hZ : ∀ k < n, ((LinearRows.rem w (i + r + 4 * k - q) : ℕ) : ℤ) = Z0 - 6 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.rem, Z0, t0]
      omega
    have hH : ∀ k < n, (2 : ℤ) * ↑(a - LinearRows.cut (i + r + 4 * k - q)) + 2 -
        (LinearRows.rem w (i + r + 4 * k - q) : ℤ) = H0 + 2 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      have hzk := hZ k hk
      dsimp only [LinearRows.cut, H0, t0] at hzk ⊢
      omega
    have hN : ∀ k < n, ((LinearRows.length w (i + r + 4 * k - q) : ℕ) : ℤ) = N0 - 6 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.length, N0, Z0, t0]
      omega
    let P0 := 6 * N0 * (Z0 + 1) * H0 - 3 * (Z0 + 1 + H0) * N0 * (N0 - 1) + N0 * (N0 - 1) * (2 * N0 - 1)
    refine ⟨P0,
      -36 * (Z0 + 1) * H0 - 36 * N0 * H0 + 12 * N0 * (Z0 + 1) +
        12 * N0 * (N0 - 1) + 18 * (Z0 + 1 + H0) * (2 * N0 - 1) -
        6 * (6 * N0 ^ 2 - 6 * N0 + 1),
      216 * H0 - 72 * (Z0 + 1) - 72 * N0 - 72 * (2 * N0 - 1) - 108 * (Z0 + 1 + H0) +
        36 * (6 * N0 - 3),
      432 + 432 - 432, fun k hk => ?_⟩
    have hlt := reach k hk
    simp only [plainShift12, ite_eq_left (by omega : q ≤ i + r + 4 * k)]
    rw [LinearRows.plain_eq ha, ← LinearRows.volume ha, LinearRows.slices_sum,
      LinearRows.families ha le_rfl]
    unfold LinearRows.integrated
    rw [hH k hk, hZ k hk, hN k hk]
    dsimp only [P0]
    ring

def planM (b a w : ℕ) (cuts : List ℕ) : ScaledPlan where
  eval := fun t => plainShift12 a w 0 t - plainShift12 (a - b) (w - 6) 3 t
  scale := 12
  stride := 4
  num := 3
  den := 4
  valid := fun i j => plainInterval w 0 i j && plainInterval (w - 6) 3 i j
  breaks := cuts

theorem planM_sound (ha : w ≤ a) (ht : w - 6 ≤ a - b) (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w)
    (cuts : List ℕ) :
    (planM b a w cuts).Sound (Banner.incrementLin a w b 6 3) := by
  constructor
  · dsimp [planM]; decide
  · dsimp [planM]; decide
  · dsimp [planM]; decide
  · dsimp [planM]; decide
  · dsimp [planM]; exact dvd_refl 4
  · intro t
    simp only [planM, Banner.incrementLin]
    have hmono := rowLin_card_mono hb hba hw t
    rw [Nat.cast_sub hmono, Banner.rowLin, Banner.rowLin]
    have h1 : ((Contact.entries a w w).filter (fun x => Banner.tailLin x + 0 = t)).card =
        LinearRows.plain a w t := by
      have := LinearRows.slices a w 0 t
      rw [Banner.rowLin] at this
      rw [this, ite_eq_left (Nat.zero_le _), Nat.sub_zero, LinearRows.volume ha, LinearRows.plain_eq ha]
    have h2 : ((Contact.entries (a - b) (w - 6) (w - 6)).filter (fun x => Banner.tailLin x + 3 = t)).card =
        if 3 ≤ t then LinearRows.plain (a - b) (w - 6) (t - 3) else 0 := by
      have := LinearRows.slices (a - b) (w - 6) 3 t
      rw [Banner.rowLin] at this
      rw [this]
      split_ifs with h3
      · rw [LinearRows.volume ht, LinearRows.plain_eq ht]
      · rfl
    rw [h1, h2]
    unfold plainShift12
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    split_ifs <;> push_cast <;> ring
  · intro i j hv
    simp only [planM, Bool.and_eq_true] at hv ⊢
    exact (plainShift12_series ha hv.1).sub (plainShift12_series ht hv.2)

theorem bankM (ha : w ≤ a) (ht : w - 6 ≤ a - b) (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w)
    (cuts : List ℕ)
    (hs : (planM b a w cuts).full (2 * w / 3) 0 i x xs = some c) :
    (∑ t ∈ range (w + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t) ≤ c := by
  have he := ScaledPlan.full_sound (planM_sound ha ht hb hba hw cuts) (Nat.zero_le _) hs
  rw [← range_eq_Ico] at he
  have hcrop : (∑ t ∈ range (w + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t) =
      ∑ t ∈ range (2 * w / 3 + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t := by
    have h1 := cropRow i x xs a w b 6
    rw [rowSeries_eq _ (by decide) (Nat.zero_le _), rowSeries_eq _ (by decide) (Nat.zero_le _),
      ← range_eq_Ico, ← range_eq_Ico] at h1
    simp_rw [LinearRows.simple_eq ha ht, ← LinearRows.count_eq ha ht] at h1
    exact h1
  rw [hcrop]
  have hbdr : ∀ t, bdr 5 9 i x xs t = march (3 * t / 4) i x xs := by
    intro t
    rw [bdr, show 6 * radius 5 = 12 by decide, show 9 * t / 12 = 3 * t / 4 by omega]
  simpa only [hbdr, planM] using he

theorem lineCardMFast (h : linearPage b 6 a w l e z i x xs = true)
    (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w) (cuts : List ℕ)
    (hs : withinCardCost c ((planM b a w cuts).full (2 * w / 3) 0 i x xs) = true) :
    LineCardM b 6 a w l e c := by
  obtain ⟨ha, hp, hc⟩ := linearPage_basic h
  obtain ⟨c0, hc0, hcost⟩ := withinCardCost_sound hs
  refine ⟨ha, z, hp, bdr 5 9 i x xs, (bankM ha.large ha.residual hb hba hw cuts hc0).trans hcost, ?_⟩
  intro t ht
  have hk : 3 * t / 4 ≤ 6 * w / (6 * radius 6) := by rw [show 6 * radius 6 = 6 by decide]; omega
  obtain ⟨s, y, hs', hy, hO⟩ := line_march ha.positive hk hc
  rw [bdr, show 6 * radius 5 = 12 by decide, show 9 * t / 12 = 3 * t / 4 by omega]
  exact ⟨s, y, by omega, hy, hO⟩

end Aster71.Swell
end
end FastRowPlan


section BevelPlans
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
def PlanB (b u : ℕ) := ∃ a w l d c,Card b u a w l d c ∧ MapReady b u a w w w u u l d c

def PlanC (b u : ℕ) := ∃ a w z l d c,CardC b u a w z l d c ∧ MapReady b u a w z w 2 u l d c

def PlanD (b u r : ℕ) := ∃ a w z p l d c,CardD b u a w z p r l d c ∧ MapReady b u a w z p 2 r l d c

def PlanM (b u : ℕ) := ∃ a w l d c,LineCardM b u a w l d c ∧ MapReady b u a w w w u u l d c

end Aster71.Bevel
end BevelPlans
