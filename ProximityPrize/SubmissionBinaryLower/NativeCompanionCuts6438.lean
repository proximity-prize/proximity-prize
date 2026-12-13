import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotientScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

/-- Stronger P=0 product local inequality using T + k + 3*i ≥ 0. -/
theorem cutProduct38 (p : Rows)
    (g0 : 0 ≤ g) (gg : g = G) (yy : y = j) (z0 : 0 ≤ Z)
    (ke : k % 2 = 0) (te : T + k + 3 * i ≥ 0) (v : ℤ) (prod : R + T - (R + T) % 2 ≤ v) :
    0 ≤ 3 * k - 2 * Z + a - a % 2 + 10 * i + v := by
  subst G j
  have mlo : m ≤ 2*((m+1)/2) := by clear * - m; omega
  have mhi : 2*((m+1)/2) ≤ m+1 := by clear * - m; omega
  have alo : 0 ≤ a % 2 := by clear * - a; omega
  have ahi : a % 2 ≤ 1 := by clear * - a; omega
  set v0 := R + T - (R + T) % 2 with hv0_def
  suffices hv0 : 0 ≤ 3 * k - 2 * Z + a - a % 2 + 10 * i + v0 by
    clear * - hv0 prod; omega
  by_contra! bad
  have neg : 3 * k - 2 * Z + a - a % 2 + 10 * i + v0 ≤ -2 := by
    clear * - bad ke hv0_def; omega
  have v0lo : R + T - 1 ≤ v0 := by clear * - hv0_def; omega
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have ha := p.leading
  have hh := p.middle
  have hy : 0 ≤ y ∧ y ≤ 1 := by have := p.source; clear * - this; omega
  have hi : 0 ≤ i ∧ i ≤ 1 := by have := p.site; clear * - this; omega
  have he : i ≤ e ∧ e ≤ 1 := by have := p.site; clear * - this; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have ft := p.fourth
  have dd : -i ≤ d := by clear * - hf ho hh ha hi hy; omega
  have hpol : ((m + 1) / 2 ≤ θ - m ∧ (m + 1) / 2 - i ≤ a + 2 * R) ∨
      (θ - m < (m + 1) / 2 ∧ θ - m - i - a = 2 * R) := by
    by_cases hv : θ - m < (m + 1) / 2
    · exact Or.inr ⟨hv, p.polar hv⟩
    · left; refine ⟨le_of_not_gt hv, ?_⟩
      have pl := p.polar_lower
      rw [min_eq_left (le_of_not_gt hv)] at pl
      exact pl
  by_cases hz0 : 0 < Z
  · obtain ⟨uZ, wZ⟩ := p.second_companion hz0
    have hZr : Z ≤ -(zd + R) ∨ Z ≤ -(g + T) := le_max_iff.mp uZ
    have hZw : 4 * Z ≤ π₀ - 4 * zd ∨ 4 * Z ≤ -y - 4 * T := le_max_iff.mp wZ
    have hZ4 : 4 * Z ≤ π₀ + 1 - y := by clear * - hZw ft hz hy; omega
    have hlead : (θ - (m + 1) / 2 - a ≤ 0 ∧ o + g - a - R ≤ Q) ∨
        (0 < θ - (m + 1) / 2 - a ∧ 2 * (o + g - a - R - Q) ≤ θ - (m + 1) / 2 - a + 1) := by
      have lead := p.leading_odd
      by_cases h0 : θ - (m + 1) / 2 - a ≤ 0
      · left; refine ⟨h0, ?_⟩
        have c : (max 0 (θ - (m + 1) / 2 - a) + 1) / 2 = 0 := by rw [max_eq_left h0]; decide
        rw [c] at lead; clear * - lead; omega
      · right; refine ⟨lt_of_not_ge h0, ?_⟩
        have c : 2 * ((max 0 (θ - (m + 1) / 2 - a) + 1) / 2) ≤ θ - (m + 1) / 2 - a + 1 := by
          rw [max_eq_right (le_of_not_ge h0)]; clear * - h0; omega
        clear * - lead c; omega
    have hpi : π₀ = a + 3 * i ∨ π₀ = 4 * m + 4 * i - e ∨ π₀ = 2 * m + a + 2 * i - h := by
      have hp := p.quartic
      rcases max_choice (a + 3 * i) (max (4 * m + 4 * i - e) (2 * m + a + 2 * i - h)) with h1 | h1
      · exact Or.inl (hp.trans h1)
      · rcases max_choice (4 * m + 4 * i - e) (2 * m + a + 2 * i - h) with h2 | h2
        · exact Or.inr (Or.inl (hp.trans (h1.trans h2)))
        · exact Or.inr (Or.inr (hp.trans (h1.trans h2)))
    have hpi_lo : a + 3 * i ≤ π₀ ∧ 4 * m + 4 * i - e ≤ π₀ ∧ 2 * m + a + 2 * i - h ≤ π₀ := by
      have hp := p.quartic
      refine ⟨?_, ?_, ?_⟩
      · rw [hp]; exact le_max_left _ _
      · rw [hp]; exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [hp]; exact (le_max_right _ _).trans (le_max_right _ _)
    rcases hZr with hZR | hZGT
    · rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
      · rcases hpi with hP1 | hP2 | hP3
        · rcases hZw with hZpi | hZT
          · by_cases hi0 : i = 0
            · by_cases ha1 : a % 2 = 1
              · have hRpar : 1 ≤ a + 2 * R := by clear * - hRL hm hi0 ha1; omega
                by_cases hrt : (R + T) % 2 = 0
                · have hv0e : R + T ≤ v0 := by clear * - hrt hv0_def; omega
                  rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                  · linarith only [ahi, hP1, hRpar, hZpi, hi, hm, hv0e, hz, kd, mlo, neg, te]
                  · linarith only [ahi, hP1, hRpar, hZpi, hi, hm, hv0e, hz, kd, mlo, neg, te]
                · by_cases hk2 : 2 ≤ k
                  · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                    · linarith only [ahi, hP1, hRpar, hZpi, hi, hk2, hz, neg, te, v0lo]
                    · linarith only [ahi, hP1, hRpar, hZpi, hi, hk2, hz, neg, te, v0lo]
                  · have hk0 : k = 0 := by clear * - kd hi0 hm ke hk2; omega
                    by_cases hR1 : -1 ≤ R
                    · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                      · linarith only [ahi, hP1, hR1, hZpi, hi, hk0, hz, hz0, neg, te, v0lo]
                      · linarith only [ahi, hP1, hR1, hZpi, hi, hk0, hz, hz0, neg, te, v0lo]
                    · by_cases hR2 : R = -2
                      · have hT1 : 1 ≤ T := by clear * - te hk0 hi0 hR2 hrt; omega
                        rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                        · linarith only [ahi, hP1, hRpar, hT1, hZpi, hi, hk0, hz, neg, v0lo]
                        · linarith only [ahi, hP1, hRpar, hT1, hZpi, hi, hk0, hz, neg, v0lo]
                      · have hR3 : R ≤ -3 := by clear * - hR1 hR2; omega
                        rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                        · linarith only [ahi, hP1, hRpar, hZpi, hi, hk0, hz, neg, te, v0lo]
                        · linarith only [ahi, hP1, hRpar, hZpi, hi, hk0, hz, neg, te, v0lo]
              · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                · linarith only [hP1, hRL, hZpi, (show a % 2 = 0 by clear * - ha1; omega), hi, hm, hz, kd, mlo, neg, te, v0lo]
                · linarith only [hP1, hRL, hZpi, (show a % 2 = 0 by clear * - ha1; omega), hi, hm, hz, kd, mlo, neg, te, v0lo]
            · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
              · linarith only [ahi, hP1, hRL, hZpi, (show 1 ≤ i by clear * - hi hi0; omega), hm, hz, kd, mlo, neg, te, v0lo]
              · linarith only [ahi, hP1, hRL, hZpi, (show 1 ≤ i by clear * - hi hi0; omega), hm, hz, kd, mlo, neg, te, v0lo]
          · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
            · linarith only [ahi, hRL, hZR, hZT, hm, hy, hz, hz0, mlo, neg, te, v0lo]
            · linarith only [ahi, hRL, hZR, hZT, hm, hy, hz, hz0, mlo, neg, te, v0lo]
        · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
          · linarith only [ahi, hP2, hRL, hZ4, hZR, he, hi, hy, hz, hz0, kd, mlo, neg, te, v0lo]
          · linarith only [ahi, hP2, hRL, hZ4, hZR, he, hi, hy, hz, hz0, kd, mlo, neg, te, v0lo]
        · rcases hZw with hZpi | hZT
          · by_cases hi0 : i = 0
            · by_cases ha1 : a % 2 = 1
              · have hRpar : 1 ≤ a + 2 * R := by clear * - hRL hm hi0 ha1; omega
                by_cases hrt : (R + T) % 2 = 0
                · have hv0e : R + T ≤ v0 := by clear * - hrt hv0_def; omega
                  rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                  · linarith only [ahi, hP3, hRpar, hZpi, hh, hi, hm, hv0e, hz, kd, mlo, neg, te]
                  · linarith only [ahi, hP3, hRpar, hZpi, hh, hi, hm, hv0e, hz, kd, mlo, neg, te]
                · by_cases hk2 : 2 ≤ k
                  · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                    · linarith only [ahi, hP3, hRpar, hZpi, hh, hi, hk2, hz, kd, mlo, neg, te, v0lo]
                    · linarith only [ahi, hP3, hRpar, hZpi, hh, hi, hk2, hz, kd, mlo, neg, te, v0lo]
                  · have hk0 : k = 0 := by clear * - kd hi0 hm ke hk2; omega
                    by_cases hR1 : -1 ≤ R
                    · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                      · linarith only [ahi, hP3, hR1, hZpi, hh, hz, hz0, kd, mlo, neg, te, v0lo]
                      · linarith only [ahi, hP3, hR1, hZpi, hh, hz, hz0, kd, mlo, neg, te, v0lo]
                    · by_cases hR2 : R = -2
                      · have hT1 : 1 ≤ T := by clear * - te hk0 hi0 hR2 hrt; omega
                        rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                        · linarith only [ahi, hP3, hRpar, hT1, hZpi, hh, hi, hk0, hz, kd, mlo, neg, v0lo]
                        · linarith only [ahi, hP3, hRpar, hT1, hZpi, hh, hi, hk0, hz, kd, mlo, neg, v0lo]
                      · have hR3 : R ≤ -3 := by clear * - hR1 hR2; omega
                        rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                        · linarith only [ahi, hP3, hRpar, hZpi, hh, hi, hm, hz, kd, mlo, neg, te, v0lo]
                        · linarith only [ahi, hP3, hRpar, hZpi, hh, hi, hm, hz, kd, mlo, neg, te, v0lo]
              · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
                · linarith only [hP3, hRL, hZpi, (show a % 2 = 0 by clear * - ha1; omega), hh, hi, hm, hz, kd, mlo, neg, te, v0lo]
                · linarith only [hP3, hRL, hZpi, (show a % 2 = 0 by clear * - ha1; omega), hh, hi, hm, hz, kd, mlo, neg, te, v0lo]
            · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
              · linarith only [ahi, hP3, hRL, hZpi, hh, (show 1 ≤ i by clear * - hi hi0; omega), hm, hz, kd, mlo, neg, te, v0lo]
              · linarith only [ahi, hP3, hRL, hZpi, hh, (show 1 ≤ i by clear * - hi hi0; omega), hm, hz, kd, mlo, neg, te, v0lo]
          · rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
            · linarith only [ahi, hRL, hZR, hZT, hm, hy, hz, hz0, mlo, neg, te, v0lo]
            · linarith only [ahi, hRL, hZR, hZT, hm, hy, hz, hz0, mlo, neg, te, v0lo]
      · rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
        · linarith only [ahi, ft, g0, hH, hP1, hZ4, he, hf, hl0, ho, hpi_lo, hq, hu, hz0, hθ, kd, neg, te, v0lo]
        · linarith only [ahi, ft, g0, hH, hP1, hZ4, he, hf, hl1, ho, hpi_lo, hq, hu, hy, hz0, hθ, kd, neg, v0lo]
        · linarith only [ahi, g0, hH, hP2, hRH, hZ4, hZR, he, hf, hh, hi, hu, hz, hθ, kd, mlo, neg, te, v0lo]
        · linarith only [ahi, hH, hRH, hZR, hf, hh, hi, hl1, ho, hq, hz, hz0, hθ, kd, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hH, hP3, hRH, hZ4, hZR, hf, hh, hi, hu, hz, hθ, kd, mlo, neg, te, v0lo]
        · linarith only [ahi, hH, hRH, hZR, hf, hh, hi, hl1, ho, hq, hz, hz0, hθ, kd, mlo, neg, te, v0lo]
    · rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
      · rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
        · linarith only [ahi, g0, hP1, hRL, hZ4, hZGT, hl0, hm, ho, hq, hu, hy, hz0, hθ, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hP1, hRL, hZ4, hZGT, ha, hm, hy, hz0, mlo, neg, te, v0lo]
        · linarith only [ahi, hL, hP2, hZ4, hZGT, he, hi, hl0, ho, hq, hy, hz0, hθ, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hP2, hRL, hZ4, hZGT, ha, he, hi, hy, hz0, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hP3, hRL, hZ4, hZGT, hf, hu, hy, hz0, hθ, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hP3, hRL, hZ4, hZGT, hf, hu, hy, hz0, hθ, mlo, neg, te, v0lo]
      · rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
        · linarith only [ahi, ft, g0, hH, hP1, hZ4, he, hf, hl0, ho, hpi_lo, hq, hu, hz0, hθ, kd, neg, te, v0lo]
        · linarith only [ahi, ft, g0, hH, hP1, hZ4, he, hf, hl1, ho, hpi_lo, hq, hu, hy, hz0, hθ, kd, neg, v0lo]
        · linarith only [ahi, ft, hH, hP2, hZGT, he, hi, hl0, ho, hq, hu, hy, hθ, kd, neg, te, v0lo]
        · linarith only [ahi, (show a % 2 ≤ a by clear * - ha; omega), g0, hRH, hZGT, hi, hl1, ho, hq, hu, hy, hθ, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hP3, hRH, hZ4, hZGT, hf, hi, hu, hy, hz0, hθ, kd, mlo, neg, te, v0lo]
        · linarith only [ahi, g0, hP3, hRH, hZ4, hZGT, hf, hi, hu, hy, hz0, hθ, kd, mlo, neg, te, v0lo]
  · have hZ0 : Z = 0 := by clear * - z0 hz0; omega
    rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
    · linarith only [ahi, (show a % 2 ≤ a by clear * - ha; omega), hRL, hZ0, hi, hm, kd, mlo, neg, te, v0lo]
    · linarith only [ahi, hH, hRH, hZ0, ha, hi, hu, kd, mlo, neg, te, v0lo]

/-- Stronger P=0 quotient-flat local inequality when ∂(q*T/a) = 0 (hence ∂w = ∂y). -/
theorem cutQuotient38Flat (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g = G) (yy : y = j)
    (at_node : e = 1 → y = (if 0 < g then 1 else 0) ∧ j = (if 0 < G then 1 else 0))
    (rel : l ≤ 2 * Z - o) (par : l % 2 = y) (z0 : 0 ≤ Z)
    (boost : b = 1 → a = 0 → m + 1 ≤ k + 2 * i)
    (tiny : i = 0 → m = 0 → a = 3 → h = 1 → Z = 1 → 2 ≤ k)
    (ke : k % 2 = 0) (te : T + k + 3 * i ≥ 0)
    (v : ℤ) (prod : (R + T) % 2 = 0) (gd : g - zd - (g - zd) % 2 ≤ v)
    (du : (θ + T - a) % 2 = 0)
    (dw_dy : (θ + R - a - g + zd) % 2 = 1 → (k / 2 - a) - (k / 2 - a) % 2 ≤ θ + R - a - g + zd - 1) :
    0 ≤ 2 * k - 8 * l + 12 * Z + a + 4 * d - 8 * o + a % 2 + 12 * i - 4 * b + 8 * zd + 4 * v := by
  have sb : 0 ≤ k - 2 * Z + a + 2 * d - a % 2 + 6 * i - 2 * b + 4 * zd + 2 * v :=
    shortBound p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
  subst G j
  have mlo : m ≤ 2*((m+1)/2) := by clear * - m; omega
  have mhi : 2*((m+1)/2) ≤ m+1 := by clear * - m; omega
  have alo : 0 ≤ a % 2 := by clear * - a; omega
  have ahi : a % 2 ≤ 1 := by clear * - a; omega
  by_contra! bad
  have neg : 2 * k - 8 * l + 12 * Z + a + 4 * d - 8 * o + a % 2 + 12 * i - 4 * b + 8 * zd + 4 * v ≤ -2 := by
    clear * - bad; omega
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have ha := p.leading
  have hh := p.middle
  have hy : 0 ≤ y ∧ y ≤ 1 := by have := p.source; clear * - this; omega
  have hi : 0 ≤ i ∧ i ≤ 1 := by have := p.site; clear * - this; omega
  have he : i ≤ e ∧ e ≤ 1 := by have := p.site; clear * - this; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have ft := p.fourth
  have dd : -i ≤ d := by clear * - hf ho hh ha hi hy; omega
  have hcomp : l ≤ 2 * i ∨ l ≤ 2 * m - θ + 2 * i := by
    have hl := p.companion
    rcases max_choice (0 : ℤ) (2 * m - θ) with h1 | h1 <;> rw [h1] at hl
    · exact Or.inl (by clear * - hl; omega)
    · exact Or.inr hl
  have hpol : ((m + 1) / 2 ≤ θ - m ∧ (m + 1) / 2 - i ≤ a + 2 * R) ∨
      (θ - m < (m + 1) / 2 ∧ θ - m - i - a = 2 * R) := by
    by_cases hv : θ - m < (m + 1) / 2
    · exact Or.inr ⟨hv, p.polar hv⟩
    · left; refine ⟨le_of_not_gt hv, ?_⟩
      have pl := p.polar_lower
      rw [min_eq_left (le_of_not_gt hv)] at pl
      exact pl
  have hgz : (g - zd ≤ v) ∨ (g - zd - 1 ≤ v ∧ 1 ≤ g + zd ∧ k ≤ 2 * (θ + R - g + zd)) := by
    by_cases h0 : (g - zd) % 2 = 0
    · left; clear * - gd h0; omega
    · right
      have h1 : (g - zd) % 2 = 1 := by clear * - h0; omega
      have hy_odd : (θ + R - a - g + zd) % 2 = 1 := by clear * - du prod h1; omega
      have hwy := dw_dy hy_odd
      exact ⟨by clear * - gd h1; omega, by clear * - g0 hz h1; omega, by clear * - hwy ke; omega⟩
  by_cases hz0 : 0 < Z
  · obtain ⟨uZ, wZ⟩ := p.second_companion hz0
    have hZr : Z ≤ -(zd + R) ∨ Z ≤ -(g + T) := le_max_iff.mp uZ
    have hZ4 : 4 * Z ≤ π₀ + 1 - y := by
      have hZw : 4 * Z ≤ π₀ - 4 * zd ∨ 4 * Z ≤ -y - 4 * T := le_max_iff.mp wZ
      clear * - hZw ft hz hy; omega
    rcases hZr with hZR | hZGT
    · rcases hgz with hG0 | ⟨hG1, hGpos, hGwy⟩ <;> rcases hcomp with hLs | hLb <;> rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
      · linarith only [alo, bs, g0, hG0, hLs, hm, ho, hy, hz, kd, mlo, neg, rel, sb]
      · linarith only [alo, bs, g0, hG0, hH, hLs, ho, hu, hy, hz, kd, mlo, neg, rel, sb]
      · linarith only [alo, bs, g0, hG0, hL, hLb, ho, hu, hy, hz, kd, mlo, neg, rel, sb]
      · linarith only [alo, bs, dd, g0, hG0, hLb, hRH, hZR, ho, hu, hy, hz, hθ, kd, mlo, neg, rel, sb]
      · linarith only [alo, bs, hG1, hGpos, hLs, hm, ho, hy, kd, mlo, neg, rel, sb]
      · linarith only [alo, bs, hG1, hGpos, hGwy, hH, hLs, hRH, hZR, hi, ho, hu, hy, hz0, kd, mlo, neg, rel]
      · linarith only [alo, bs, hG1, hGpos, hLb, hRL, hZR, hf, hh, hi, ho, hy, hz0, hθ, kd, mlo, neg, rel, sb]
      · linarith only [alo, bs, hG1, hGpos, hGwy, hH, hRH, hZR, hi, ho, hy, hz0, hθ, kd, mlo, neg, rel, sb]
    · rcases hcomp with hLs | hLb
      · rcases hgz with hG0 | ⟨hG1, hGpos, hGwy⟩ <;> rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
        · linarith only [alo, bs, g0, hG0, hLs, hZGT, hm, ho, hu, hy, hz, hθ, neg, rel, sb, te]
        · linarith only [alo, bs, g0, hG0, hH, hLs, ho, hu, hy, hz, kd, mlo, neg, rel, sb]
        · linarith only [alo, bs, hG1, hGpos, hLs, hZGT, hm, ho, hu, hy, hθ, neg, rel, sb, te]
        · linarith only [alo, bs, hG1, hGpos, hH, hLs, ho, hu, hy, kd, mlo, neg, rel, sb]
      · rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
        · rcases hgz with hG0 | ⟨hG1, hGpos, hGwy⟩
          · linarith only [alo, bs, g0, hG0, hL, hLb, ho, hu, hy, hz, kd, mlo, neg, rel, sb]
          · linarith only [alo, bs, hG1, hGpos, hL, hLb, ho, hu, hy, kd, mlo, neg, rel, sb]
        · have hlead : (θ - (m + 1) / 2 - a ≤ 0 ∧ o + g - a - R ≤ Q) ∨
              (0 < θ - (m + 1) / 2 - a ∧ 2 * (o + g - a - R - Q) ≤ θ - (m + 1) / 2 - a + 1) := by
            have lead := p.leading_odd
            by_cases h0 : θ - (m + 1) / 2 - a ≤ 0
            · left; refine ⟨h0, ?_⟩
              have c : (max 0 (θ - (m + 1) / 2 - a) + 1) / 2 = 0 := by rw [max_eq_left h0]; decide
              rw [c] at lead; clear * - lead; omega
            · right; refine ⟨lt_of_not_ge h0, ?_⟩
              have c : 2 * ((max 0 (θ - (m + 1) / 2 - a) + 1) / 2) ≤ θ - (m + 1) / 2 - a + 1 := by
                rw [max_eq_right (le_of_not_ge h0)]; clear * - h0; omega
              clear * - lead c; omega
          have hpi : π₀ = a + 3 * i ∨ π₀ = 4 * m + 4 * i - e ∨ π₀ = 2 * m + a + 2 * i - h := by
            have hp := p.quartic
            rcases max_choice (a + 3 * i) (max (4 * m + 4 * i - e) (2 * m + a + 2 * i - h)) with h1 | h1
            · exact Or.inl (hp.trans h1)
            · rcases max_choice (4 * m + 4 * i - e) (2 * m + a + 2 * i - h) with h2 | h2
              · exact Or.inr (Or.inl (hp.trans (h1.trans h2)))
              · exact Or.inr (Or.inr (hp.trans (h1.trans h2)))
          have hpi_lo : a + 3 * i ≤ π₀ ∧ 4 * m + 4 * i - e ≤ π₀ ∧ 2 * m + a + 2 * i - h ≤ π₀ := by
            have hp := p.quartic
            refine ⟨?_, ?_, ?_⟩
            · rw [hp]; exact le_max_left _ _
            · rw [hp]; exact (le_max_left _ _).trans (le_max_right _ _)
            · rw [hp]; exact (le_max_right _ _).trans (le_max_right _ _)
          rcases hgz with hG0 | ⟨hG1, hGpos, hGwy⟩
          · rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
            · linarith only [alo, bs, g0, hG0, hH, hLb, hP1, hRH, hZ4, hf, hl0, ho, hpi_lo, hq, hu, hy, hz, hz0, kd, neg, rel]
            · linarith only [alo, bs, hG0, hH, hLb, hP1, hRH, hZ4, he, hf, hl1, hpi_lo, hq, hu, hy, hz, hz0, kd, neg, rel]
            · have hzm : Z ≤ m + i := by clear * - hZ4 hP2 he hi hy; omega
              have htm : -m - i ≤ T := by clear * - ft hP2 he hi; omega
              linarith only [alo, bs, hG0, hLb, hRH, hi, hl0, ho, hq, hu, hy, hz, hθ, kd, mlo, neg, rel]
            · have hzm : Z ≤ m + i := by clear * - hZ4 hP2 he hi hy; omega
              have htm : -m - i ≤ T := by clear * - ft hP2 he hi; omega
              linarith only [alo, bs, dd, hG0, hLb, hRH, hl1, hq, hz, hθ, kd, mlo, neg, rel, sb]
            · linarith only [alo, bs, dd, g0, hG0, hH, hLb, hP3, hZ4, hf, ho, hu, hy, hz, hθ, kd, mlo, neg, rel]
            · linarith only [alo, bs, dd, hG0, hLb, hRH, hl1, hq, hz, hθ, kd, mlo, neg, rel, sb]
          · rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
            · linarith only [alo, bs, hG1, hGpos, hGwy, hH, hP1, hRH, hZ4, he, hf, hl0, hpi_lo, hq, hu, hz0, hθ, kd, mhi, neg, rel]
            · linarith only [alo, bs, hG1, hGpos, hGwy, hH, hLb, hP1, hRH, he, hf, hl1, ho, hpi_lo, hq, hu, hz0, kd, mhi, neg, rel]
            · have hzm : Z ≤ m + i := by clear * - hZ4 hP2 he hi hy; omega
              have htm : -m - i ≤ T := by clear * - ft hP2 he hi; omega
              linarith only [alo, bs, hG1, hGpos, hGwy, hLb, hRH, hl0, ho, hq, hy, hθ, kd, mlo, neg, rel, sb]
            · have hzm : Z ≤ m + i := by clear * - hZ4 hP2 he hi hy; omega
              have htm : -m - i ≤ T := by clear * - ft hP2 he hi; omega
              linarith only [alo, bs, hG1, hGpos, hGwy, hLb, hRH, hi, hl1, ho, hq, hy, hz, hθ, kd, mlo, neg, rel, sb]
            · linarith only [alo, bs, hG1, hGwy, hH, hP3, hRH, hZ4, hf, ho, hu, hθ, kd, mlo, neg, rel, sb]
            · linarith only [alo, bs, dd, hG1, hGpos, hGwy, hH, hLb, hP3, hRH, he, hf, hl1, ho, hpi_lo, hq, hθ, kd, mlo, neg, rel, sb]
  · have hZ0 : Z = 0 := by clear * - z0 hz0; omega
    rcases hgz with hG0 | ⟨hG1, hGpos, hGwy⟩ <;> rcases hcomp with hLs | hLb <;> rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩
    · linarith only [alo, bs, dd, g0, hG0, hZ0, hm, hz, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, g0, hG0, hH, hZ0, hu, hz, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, g0, hG0, hZ0, hm, hz, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, g0, hG0, hH, hZ0, hu, hz, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, hG1, hGpos, hZ0, hm, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, hG1, hGpos, hH, hZ0, hu, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, hG1, hGpos, hZ0, hm, kd, mlo, neg, rel, sb]
    · linarith only [alo, bs, dd, hG1, hGpos, hH, hZ0, hu, kd, mlo, neg, rel, sb]

/-- Tightened auxiliary P=0 even inequality (strengthens rowAux6436 by 2*d + 2*i - 2*b). -/
theorem rowAux6438 (p : Rows)
    (g0 : 0 ≤ g) (gg : g = G) (yy : y = j) (z0 : 0 ≤ Z)
    (even : (k + 2 * a) % 4 = 0) :
    0 ≤ 9 * k - 12 * Z + 2 * a + 4 * d + 28 * i := by
  subst G j
  by_contra! bad
  have neg : 9 * k - 12 * Z + 2 * a + 4 * d + 28 * i ≤ -4 := by
    clear * - bad even; omega
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have ha := p.leading
  have hh := p.middle
  have hy : 0 ≤ y ∧ y ≤ 1 := by have := p.source; omega
  have hi : 0 ≤ i ∧ i ≤ 1 := by have := p.site; omega
  have he : i ≤ e ∧ e ≤ 1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have ft := p.fourth
  have dd : -i ≤ d := by clear * - hf ho hh ha hi hy; omega
  have hpol : ((m + 1) / 2 ≤ θ - m ∧ (m + 1) / 2 - i ≤ a + 2 * R) ∨
      (θ - m < (m + 1) / 2 ∧ θ - m - i - a = 2 * R) := by
    by_cases hv : θ - m < (m + 1) / 2
    · exact Or.inr ⟨hv, p.polar hv⟩
    · left; refine ⟨by omega, ?_⟩
      have pl := p.polar_lower
      rw [min_eq_left (by omega)] at pl
      exact pl
  by_cases hz0 : 0 < Z
  · obtain ⟨uZ, wZ⟩ := p.second_companion hz0
    have hZr : Z ≤ -(zd + R) ∨ Z ≤ -(g + T) := le_max_iff.mp uZ
    have hZ4 : 4 * Z ≤ π₀ + 1 - y := by
      have hZw : 4 * Z ≤ π₀ - 4 * zd ∨ 4 * Z ≤ -y - 4 * T := le_max_iff.mp wZ
      clear * - hZw ft hz hy; omega
    have hlead : (θ - (m + 1) / 2 - a ≤ 0 ∧ o + g - a - R ≤ Q) ∨
        (0 < θ - (m + 1) / 2 - a ∧ 2 * (o + g - a - R - Q) ≤ θ - (m + 1) / 2 - a + 1) := by
      have lead := p.leading_odd
      by_cases h0 : θ - (m + 1) / 2 - a ≤ 0
      · left; refine ⟨h0, ?_⟩
        have c : (max 0 (θ - (m + 1) / 2 - a) + 1) / 2 = 0 := by rw [max_eq_left h0]; decide
        rw [c] at lead; omega
      · right; refine ⟨by omega, ?_⟩
        have c : 2 * ((max 0 (θ - (m + 1) / 2 - a) + 1) / 2) ≤ θ - (m + 1) / 2 - a + 1 := by
          rw [max_eq_right (by omega)]; omega
        omega
    have hpi : π₀ = a + 3 * i ∨ π₀ = 4 * m + 4 * i - e ∨ π₀ = 2 * m + a + 2 * i - h := by
      have hp := p.quartic
      rcases max_choice (a + 3 * i) (max (4 * m + 4 * i - e) (2 * m + a + 2 * i - h)) with h1 | h1
      · exact Or.inl (by omega)
      · rcases max_choice (4 * m + 4 * i - e) (2 * m + a + 2 * i - h) with h2 | h2
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
    have hpi_lo : a + 3 * i ≤ π₀ ∧ 4 * m + 4 * i - e ≤ π₀ ∧ 2 * m + a + 2 * i - h ≤ π₀ := by
      have hp := p.quartic
      refine ⟨?_, ?_, ?_⟩
      · rw [hp]; exact le_max_left _ _
      · rw [hp]; exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [hp]; exact (le_max_right _ _).trans (le_max_right _ _)
    rcases hZr with hZR | hZGT <;> rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩ <;>
      rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZR hZ4 hP1 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZR hZ4 hP1 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZR hZ4 hP2 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZR hZ4 hP2 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZR hZ4 hP3 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZR hZ4 hP3 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZR hZ4 hP1 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZR hZ4 hP1 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZR hZ4 hP2 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZR hZ4 hP2 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZR hZ4 hP3 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZR hZ4 hP3 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZGT hZ4 hP1 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZGT hZ4 hP1 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZGT hZ4 hP2 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZGT hZ4 hP2 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZGT hZ4 hP3 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hL hRL hz0 hZGT hZ4 hP3 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZGT hZ4 hP1 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZGT hZ4 hP1 hpi_lo hl1; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZGT hZ4 hP2 hpi_lo hl0; omega
    · have hzm : Z ≤ m + i := by clear * - hZ4 hP2 he hi hy; omega
      have htm : -m - i ≤ T := by clear * - ft hP2 he hi; omega
      clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZGT hZ4 hP2 hpi_lo hl1 hzm htm; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZGT hZ4 hP3 hpi_lo hl0; omega
    · clear * - neg hm hu kd ha hh hy hi he ho hf hθ hq hz ft dd g0 hH hRH hz0 hZGT hZ4 hP3 hpi_lo hl1; omega
  · have hZ0 : Z = 0 := by clear * - z0 hz0; omega
    clear * - neg hm kd ha hi dd hZ0; omega

/-- Second verified P=0 even local cut using T + k + 3*i ≥ 0. -/
theorem cutEven38B (p : Rows)
    (g0 : 0 ≤ g) (gg : g = G) (yy : y = j) (z0 : 0 ≤ Z)
    (even : (k + 2 * a) % 4 = 0) (te : T + k + 3 * i ≥ 0) :
    0 ≤ 3 * k - 4 * Z + 2 * a + 4 * d - 4 * (a % 2) + 12 * i := by
  subst G j
  have mlo : m ≤ 2*((m+1)/2) := by clear * - m; omega
  have mhi : 2*((m+1)/2) ≤ m+1 := by clear * - m; omega
  have alo : 0 ≤ a % 2 := by clear * - a; omega
  have ahi : a % 2 ≤ 1 := by clear * - a; omega
  by_contra! bad
  have neg : 3 * k - 4 * Z + 2 * a + 4 * d - 4 * (a % 2) + 12 * i ≤ -4 := by
    clear * - bad even; omega
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have ha := p.leading
  have hh := p.middle
  have hy : 0 ≤ y ∧ y ≤ 1 := by have := p.source; clear * - this; omega
  have hi : 0 ≤ i ∧ i ≤ 1 := by have := p.site; clear * - this; omega
  have he : i ≤ e ∧ e ≤ 1 := by have := p.site; clear * - this; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have ft := p.fourth
  have dd : -i ≤ d := by clear * - hf ho hh ha hi hy; omega
  have hpol : ((m + 1) / 2 ≤ θ - m ∧ (m + 1) / 2 - i ≤ a + 2 * R) ∨
      (θ - m < (m + 1) / 2 ∧ θ - m - i - a = 2 * R) := by
    by_cases hv : θ - m < (m + 1) / 2
    · exact Or.inr ⟨hv, p.polar hv⟩
    · left; refine ⟨le_of_not_gt hv, ?_⟩
      have pl := p.polar_lower
      rw [min_eq_left (le_of_not_gt hv)] at pl
      exact pl
  by_cases hz0 : 0 < Z
  · obtain ⟨uZ, wZ⟩ := p.second_companion hz0
    have hZr : Z ≤ -(zd + R) ∨ Z ≤ -(g + T) := le_max_iff.mp uZ
    have hZ4 : 4 * Z ≤ π₀ + 1 - y := by
      have hZw : 4 * Z ≤ π₀ - 4 * zd ∨ 4 * Z ≤ -y - 4 * T := le_max_iff.mp wZ
      clear * - hZw ft hz hy; omega
    have hlead : (θ - (m + 1) / 2 - a ≤ 0 ∧ o + g - a - R ≤ Q) ∨
        (0 < θ - (m + 1) / 2 - a ∧ 2 * (o + g - a - R - Q) ≤ θ - (m + 1) / 2 - a + 1) := by
      have lead := p.leading_odd
      by_cases h0 : θ - (m + 1) / 2 - a ≤ 0
      · left; refine ⟨h0, ?_⟩
        have c : (max 0 (θ - (m + 1) / 2 - a) + 1) / 2 = 0 := by rw [max_eq_left h0]; decide
        rw [c] at lead; clear * - lead; omega
      · right; refine ⟨lt_of_not_ge h0, ?_⟩
        have c : 2 * ((max 0 (θ - (m + 1) / 2 - a) + 1) / 2) ≤ θ - (m + 1) / 2 - a + 1 := by
          rw [max_eq_right (le_of_not_ge h0)]; clear * - h0; omega
        clear * - lead c; omega
    have hpi : π₀ = a + 3 * i ∨ π₀ = 4 * m + 4 * i - e ∨ π₀ = 2 * m + a + 2 * i - h := by
      have hp := p.quartic
      rcases max_choice (a + 3 * i) (max (4 * m + 4 * i - e) (2 * m + a + 2 * i - h)) with h1 | h1
      · exact Or.inl (hp.trans h1)
      · rcases max_choice (4 * m + 4 * i - e) (2 * m + a + 2 * i - h) with h2 | h2
        · exact Or.inr (Or.inl (hp.trans (h1.trans h2)))
        · exact Or.inr (Or.inr (hp.trans (h1.trans h2)))
    have hpi_lo : a + 3 * i ≤ π₀ ∧ 4 * m + 4 * i - e ≤ π₀ ∧ 2 * m + a + 2 * i - h ≤ π₀ := by
      have hp := p.quartic
      refine ⟨?_, ?_, ?_⟩
      · rw [hp]; exact le_max_left _ _
      · rw [hp]; exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [hp]; exact (le_max_right _ _).trans (le_max_right _ _)
    rcases hZr with hZR | hZGT <;> rcases hpol with ⟨hL, hRL⟩ | ⟨hH, hRH⟩ <;>
      rcases hpi with hP1 | hP2 | hP3 <;> rcases hlead with ⟨_, hl0⟩ | ⟨_, hl1⟩
    · linarith only [ahi, hP1, hZ4, hf, hh, hi, hm, ho, hz0, kd, mlo, neg]
    · linarith only [ahi, hP1, hZ4, hf, hh, hi, hm, ho, hz0, kd, mlo, neg]
    · linarith only [ahi, hP2, hRL, hZ4, hZR, he, hf, hi, ho, hpi_lo, hy, hz, hz0, kd, mlo, neg]
    · linarith only [ahi, hP2, hRL, hZ4, hZR, he, hf, hi, ho, hpi_lo, hy, hz, hz0, kd, mlo, neg]
    · linarith only [ahi, hP3, hRL, hZ4, hZR, hf, hh, hi, ho, hy, hz, hz0, kd, mlo, neg]
    · linarith only [ahi, hP3, hRL, hZ4, hZR, hf, hh, hi, ho, hy, hz, hz0, kd, mlo, neg]
    · linarith only [ahi, dd, hH, hP1, hZ4, he, hf, ho, hpi_lo, hu, hz0, kd, mhi, neg]
    · linarith only [ahi, dd, hH, hP1, hZ4, he, hf, ho, hpi_lo, hu, hz0, kd, mhi, neg]
    · linarith only [ahi, dd, hH, hRH, hZR, hu, hz, kd, mlo, neg]
    · linarith only [ahi, dd, hH, hRH, hZR, hu, hz, kd, mlo, neg]
    · linarith only [ahi, dd, hH, hRH, hZR, hu, hz, kd, mlo, neg]
    · linarith only [ahi, dd, hH, hRH, hZR, hu, hz, kd, mlo, neg]
    · linarith only [ahi, ft, hP1, hZ4, hZGT, hi, hm, ho, hu, hy, hz0, hθ, neg, te]
    · linarith only [ahi, ft, hP1, hZ4, hZGT, hi, hm, ho, hu, hy, hz0, hθ, neg, te]
    · linarith only [ahi, (show a % 2 ≤ a by clear * - ha; omega), dd, hL, hP2, hZ4, hZGT, he, hi, ho, hy, hz0, hθ, mlo, neg, te]
    · linarith only [ahi, (show a % 2 ≤ a by clear * - ha; omega), dd, hL, hP2, hZ4, hZGT, he, hi, ho, hy, hz0, hθ, mlo, neg, te]
    · linarith only [ahi, ft, hL, hP3, hZ4, hZGT, hf, hh, ho, hu, hy, hz0, hθ, mlo, neg, te]
    · linarith only [ahi, ft, hL, hP3, hZ4, hZGT, hf, hh, ho, hu, hy, hz0, hθ, mlo, neg, te]
    · linarith only [ahi, dd, ft, hH, hP1, hZ4, hZGT, he, hf, ho, hpi_lo, hu, hz0, hθ, kd, neg]
    · linarith only [ahi, dd, ft, hH, hP1, hZ4, hZGT, he, hf, ho, hpi_lo, hu, hz0, hθ, kd, neg]
    · linarith only [ahi, (show a % 2 ≤ a by clear * - ha; omega), dd, hRH, hZGT, hl0, hq, hu, hθ, neg, te, (show -m-i ≤ T by clear * - ft hP2 hi he; omega)]
    · linarith only [ahi, (show a % 2 ≤ a by clear * - ha; omega), dd, hRH, hZGT, hl1, hq, hθ, mlo, neg, te, (show -m-i ≤ T by clear * - ft hP2 hi he; omega)]
    · linarith only [ahi, dd, hH, hP3, hZ4, hZGT, he, hf, hh, ho, hpi_lo, hu, hz0, hθ, kd, neg, te]
    · linarith only [ahi, dd, hH, hP3, hZ4, hZGT, he, hf, hh, ho, hpi_lo, hu, hz0, hθ, kd, neg, te]
  · have hZ0 : Z = 0 := by clear * - z0 hz0; omega
    clear * - neg hm kd ha hi dd hZ0; omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
