import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200

variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b P V : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

/-- Local cut on the `A.P ≠ 0` logarithm branch when `∂(A.secondG B / B.den) ≠ 0`
(equivalently `(A.secondG B * B.den).derivative ≠ 0`). Summed globally using
`NativeAlphaData.second_ratio_even_root_cap` at level `0`, this completely eliminates
the `∂ g₁ ≠ 0` regime at existing 64.38 prices. -/
theorem dg1_nonzero_cut6438 (p : Rows) (g0 : 0 ≤ g) (gp : 0 ≤ G)
    (ke : k % 2 = 0) (te : T + k + 3 * i ≥ 0)
    (par : l % 2 = j) (flat : (R + T) % 2 = 0)
    (phi0 : l + o + 2 * min R (g + T) ≤ 0) :
    0 ≤ k - l + a - a % 2 + 5 * i + 2 * (G - G % 2) := by
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have hg := p.wronskian
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hl := p.companion
  have hy := p.source
  have hj := p.second_source
  have hd := p.second_factor
  have hsw := p.second_wronskian
  have hs := p.site
  have hpi := p.quartic
  have hft := p.fourth
  have hi : 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 := by clear * - hs; omega
  have ho : -i ≤ o := by clear * - ha hh hf hy hi; omega
  have ht : θ % 2 = j := by clear * - hg hd hj; omega
  by_cases light : l ≤ m + 2 * i
  · clear * - light hk ha gp hi; omega
  have strong : l ≤ 2 * m - θ + 2 * i ∧ θ < m := by clear * - light hl hm mt hi; omega
  have pol : θ - m - i - a = 2 * R := p.polar (by clear * - strong hm; omega)
  have lead := p.leading_odd
  have g4 : m + i + j - a - 2 * ((max 0 (θ - (m + 1) / 2 - a) + 1) / 2) ≤ 4 * G := by
    clear * - lead hsw hd hg pol; omega
  rcases le_total R (g + T) with hR | hT
  · rw [min_eq_left hR] at phi0
    clear * - phi0 pol hk ha ho strong mt gp hi; omega
  · rw [min_eq_right hT] at phi0
    have phiT : l + θ + 2 * T ≤ 0 := by clear * - phi0 hg; omega
    by_cases gEven : G % 2 = 0
    · by_cases pa0 : θ - (m + 1) / 2 ≤ a
      · rw [max_eq_left (by clear * - pa0; omega)] at g4
        clear * - g4 gEven hk strong mt ha hi ht; omega
      · rw [max_eq_right (by clear * - pa0; omega)] at g4
        clear * - g4 gEven hk strong pa0 ha hi hj; omega
    · have piSplit :
          (4 * m + 4 * i - e ≤ a + 3 * i ∧ -(a + 3 * i + 1) ≤ 4 * T) ∨
          (-(4 * m + 4 * i - e + 1) ≤ 4 * T) ∨
          (4 * m + 4 * i - e ≤ 2 * m + a + 2 * i - h ∧ -(2 * m + a + 2 * i - h + 1) ≤ 4 * T) := by
        clear * - hpi hft; omega
      by_cases pa0 : θ - (m + 1) / 2 ≤ a
      · rw [max_eq_left (by clear * - pa0; omega)] at g4
        rcases piSplit with ⟨hA, hTA⟩ | hTB | ⟨hC, hTC⟩
        · clear * - hk strong mt hi hA gp; omega
        · have tlo : -m - i ≤ T := by clear * - hTB hi; omega
          clear * - g4 hk mt ha hi ht pol flat phiT tlo; grind -ring
        · clear * - strong mt hh hi phiT hC gp te; omega
      · rw [max_eq_right (by clear * - pa0; omega)] at g4
        rcases piSplit with ⟨hA, hTA⟩ | hTB | ⟨hC, hTC⟩
        · clear * - strong pa0 mt hi hA; omega
        · have tlo : -m - i ≤ T := by clear * - hTB hi; omega
          clear * - g4 hk pa0 ha hi ht pol flat phiT tlo; omega
        · clear * - strong pa0 mt hh hi hC; omega

/-- Local cut on the `A.P ≠ 0` logarithm branch when `∂(A.G / A.layer.den) = 0`
(so `g % 2 = 0` and `V = ord(∂ J / J)` satisfies `deg V ≤ 0`). Combined with the
unconditional cross-phi infinity split, this completely eliminates the `∂ g₀ = 0`
regime at existing 64.38 prices. -/
theorem dg0_zero_cut6438 (p : Rows) (g0 : 0 ≤ g) (gEven : g % 2 = 0)
    (ke : k % 2 = 0) (te : T + k + 3 * i ≥ 0)
    (bs : 0 ≤ b ∧ b ≤ i) (boost : b = 1 → a = 0 → m + 1 ≤ k + 2 * i)
    (par : l % 2 = j) (flat : (R + T) % 2 = 0)
    (phi0 : l + o + 2 * min R (g + T) ≤ 0)
    (v1 : -2 * (((o - l) / 2 - a) % 2) ≤ 2 * V)
    (v2 : k + l - θ - 2 * ((k / 2 - a) % 2) ≤ 2 * V) :
    0 ≤ k - 2 * l + 2 * a - 2 * d + 2 * o + 8 * i - 2 * b + 2 * V := by
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have hg := p.wronskian
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hl := p.companion
  have hy := p.source
  have hj := p.second_source
  have hd := p.second_factor
  have hs := p.site
  have hpi := p.quartic
  have hft := p.fourth
  have hi : 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 := by clear * - hs; omega
  have ho : -i ≤ o := by clear * - ha hh hf hy hi; omega
  have oj : 0 ≤ o + j := by clear * - ho hd hj hi; omega
  by_cases light : l ≤ 2 * i
  · by_cases hba : b = 1 ∧ a = 0
    · have bk := boost hba.1 hba.2
      clear * - light hba bk ke hk par hi hd hj ha ho oj bs v1 hg g0 gEven v2 mt hm hl te phi0; omega
    · clear * - light hba ke hk par hi hd hj ha ho oj bs v1 hg g0 gEven v2 mt hm hl te phi0; omega
  have strong : l ≤ 2 * m - θ + 2 * i := by clear * - light hl; omega
  have from_v2 :
      2 * (m % 2) + 2 * a + (o + j) + 2 * i - 2 * b - 2 * ((k / 2 - a) % 2) ≤
      k - 2 * l + 2 * a - 2 * d + 2 * o + 8 * i - 2 * b + 2 * V := by
    clear * - hk strong hd v2; omega
  by_contra bad
  by_cases hba : b = 1 ∧ a = 0
  · have bk := boost hba.1 hba.2
    clear * - bad hba bk ke hk strong hd hj ho oj hi bs v2; omega
  have force :
      i = 0 ∧ b = 0 ∧ a = 0 ∧ o = 0 ∧ j = 0 ∧ d = 0 ∧
      m % 2 = 0 ∧ k = m ∧ l = 2 * m - θ ∧ (k / 2) % 2 = 1 := by
    clear * - bad from_v2 hk strong hd hj ho oj ha hi bs ke par hg v2 hba; omega
  by_cases hpol : θ - m < (m + 1) / 2
  · have pol := p.polar hpol
    rcases le_total R (g + T) with hR | hT
    · rw [min_eq_left hR] at phi0
      clear * - force phi0 pol hm; omega
    · rw [min_eq_right hT] at phi0
      have phiT : l + θ + 2 * T ≤ 0 := by clear * - phi0 hg; omega
      have h4T : -(4 * m - e + 1) ≤ 4 * T := by clear * - force hpi hft hf hy hi hh hm; omega
      clear * - force phiT pol flat hg gEven h4T hi hm; omega
  · clear * - bad force hpol hg gEven v1; omega

set_option maxHeartbeats 9000000
/-- Local cut on the `A.P ≠ 0` logarithm branch when `∂ w = 0` (where `Kd = w^2 * a^2`,
so `(k - 2*a) % 4 = 0` and `∂ u = ∂ y`). Summed globally using `deg(∂ u / u) ≤ 0`,
this completely eliminates the `∂ w = 0` subcase at existing 64.38 prices. -/
theorem dw_zero_cut6438 (p : Rows) (g0 : 0 ≤ g)
    (kw : (k - 2 * a) % 4 = 0) (te : T + k + 3 * i ≥ 0)
    (par : l % 2 = j) (flat : (R + T) % 2 = 0)
    (phi0 : l + o + 2 * min R (g + T) ≤ 0)
    (Pge : d ≤ P) (Ppar : (P - d) % 2 = 0)
    (payer : g - i - R - (max 0 (θ - (m + 1) / 2 - h - i) + 1) / 2 ≤ P)
    (v1 : -((θ + T - a) % 2) ≤ V)
    (v2 : (θ + R - a - g) - (θ + R - a - g) % 2 - (θ + T - a) ≤ V) :
    0 ≤ 2 * k - 2 * l - 2 * d + 2 * o - 2 * (a % 2) + 10 * i + 2 * P + 2 * V := by
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have hg := p.wronskian
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hy := p.source
  have hj := p.second_source
  have hd := p.second_factor
  have hs := p.site
  have hpi := p.quartic
  have hft := p.fourth
  have hi : 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 := by clear * - hs; omega
  have payer' :
      (θ - (m + 1) / 2 - h - i ≤ 0 ∧ g - i - R ≤ P) ∨
      (0 < θ - (m + 1) / 2 - h - i ∧ g - i - R - (θ - (m + 1) / 2 - h - i + 1) / 2 ≤ P) := by
    by_cases hpb : θ - (m + 1) / 2 - h - i ≤ 0
    · rw [max_eq_left hpb] at payer
      exact Or.inl ⟨hpb, by clear * - payer; omega⟩
    · rw [max_eq_right (by clear * - hpb; omega)] at payer
      exact Or.inr ⟨by clear * - hpb; omega, payer⟩
  rcases le_total R (g + T) with hR | hT
  · rw [min_eq_left hR] at phi0
    by_cases hpol : θ - m < (m + 1) / 2
    · have pol := p.polar hpol
      have crude : θ+i-3 ≤ k-l-d+o-a%2+5*i+P+V := by
        clear * - phi0 pol hk hh hf hy Pge v1; omega
      by_cases ok : 3 ≤ θ+i
      · clear * - crude ok; omega
      have small : 0 ≤ θ ∧ θ ≤ 2 ∧ 0 ≤ m ∧ m ≤ 4 := by clear * - ok hi mt hm; omega
      have pb : θ - (m + 1) / 2 - h - i ≤ 2 := by clear * - small hh; omega
      have bd : a ≤ 2*o+1+i := by clear * - hh hf hy; omega
      have vlow : -1 ≤ V := by clear * - v1; omega
      have pay : g-i-R-1 ≤ P := by clear * - payer' pb; omega
      by_contra bad
      have limited : -1 ≤ o ∧ o ≤ 2 ∧ 0 ≤ a ∧ a ≤ 6 ∧ 0 ≤ g ∧ g ≤ 1 ∧ 0 ≤ P-d ∧ P-d ≤ 2 := by
        clear * - bad small bd vlow hk phi0 pol hi ha hg g0 Pge; omega
      clear * - bad small limited phi0 pol hk kw hh hf hg hy hj hd hi Ppar pay v1 flat par payer' ok mt hpol
      grind -ring
    · have pl := p.polar_lower
      have pl' : (m + 1) / 2 - i ≤ a + 2 * R := by clear * - pl hpol; omega
      rcases payer' with ⟨_, hP⟩ | ⟨_, hP⟩ <;>
        (clear * - phi0 pl' hk kw hh hf hg hm hy hi Pge v1 flat; grind -ring)
  · rw [min_eq_right hT] at phi0
    have phiT : l + θ + 2 * T ≤ 0 := by clear * - phi0 hg; grind -ring
    have od : 0 ≤ o-d := by clear * - hj hd ha hh hf hy hi; omega
    have pb : θ - (m + 1) / 2 - h - i ≤ θ := by clear * - hm hh; omega
    have pay : g-i-R-(θ+1)/2 ≤ P := by clear * - payer' pb hm mt; omega
    have both : -i-T-1-(θ+1)/2 ≤ P+V := by clear * - v2 pay; omega
    by_contra bad
    have small : 0 ≤ θ ∧ θ ≤ 3 ∧ 0 ≤ m ∧ m ≤ 6 := by
      clear * - bad both phiT te od hi hm mt; omega
    have lim : -1 ≤ o ∧ o ≤ 3 ∧ 0 ≤ a ∧ a ≤ 8 ∧ 0 ≤ g ∧ g ≤ 2 := by
      clear * - small ha hh hf hg g0 hy hi; omega
    have odd : o-d+i+θ-(θ+1)/2 ≤ 1 := by clear * - bad both phiT te; omega
    have tight : o ≤ 1 ∧ a ≤ 4 ∧ g ≤ 1 := by
      clear * - odd lim small hh hf hg hy hd hj hi; omega
    have vl : -1 ≤ V := by clear * - v1; omega
    have al : 0 ≤ a%2 ∧ a%2 ≤ 1 := by omega
    have tu : T ≤ 1 := by clear * - vl al small hi hk phiT od lim hd hj Pge bad; omega
    have tl : -8 ≤ T := by clear * - hpi hft small tight hi hh; omega
    have bound : -2 ≤ k ∧ k ≤ 18 ∧ -1 ≤ V ∧ V ≤ 18 ∧ 0 ≤ P-d ∧ P-d ≤ 18 := by
      clear * - vl al small hi hk phiT od lim hd hj Pge bad tl; omega
    have ht3 : θ ≤ 2 := by clear * - odd small tight lim hi hd hj hg hh hf hy; omega
    obtain ⟨ht0,_,_,_⟩ := small
    have slack : o-d+i+θ-(θ+1)/2 + (T+k+3*i) + (-l-θ-2*T) + (1-a%2) ≤ 1 := by clear * - bad both; omega
    clear * - slack ht0 ht3 bound vl al tu tl bad tight lim odd phiT hT payer' te hk kw ha hh hf hg hm mt hy hj hd hi Pge Ppar v1 v2 flat par hpi hft
    have split : θ = 0 ∨ θ = 1 ∨ θ = 2 := by omega
    rcases split with ht | ht | ht
    · grind -ring (liaSteps := 50000)
    · have force : a%2 = 1 ∧ T+k+3*i=0 ∧ l+θ+2*T=0 := by clear * - slack ht hg hd hj hi lim hh hf ha hy te phiT; omega
      rcases payer' with ⟨r1,r2⟩|⟨r1,r2⟩
      · omega
      · have force2 : m=0 ∧ h = -i := by clear * - ht r1 hh hm; omega
        grind -ring (liaSteps := 50000)
    · grind -ring (liaSteps := 50000)

/-- Local parity identity when `∂(A.layer.next / planeMap (D.gj 2)) = 0`:
`(o - a) % 2 = 0` forces `a % 2 = o - 2 * d`, which sums globally to `z = j - 2 * d`. -/
theorem dfa_zero_parity6438 (o a d j : ℤ)
    (even : (o - a) % 2 = 0) (sf : o = 2 * d + j) (hj : j = 0 ∨ j = 1) :
    a % 2 = o - 2 * d := by
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
