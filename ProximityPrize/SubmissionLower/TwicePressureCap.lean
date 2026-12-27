import ProximityPrize.SubmissionLower.TwiceSky002
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

namespace Iris71.Residual4
variable {R u s b Q q ρ x p p₂ p₃ : ℚ} (P : Residual4 R)

/-- Keep the residual explicit so that pressure and motion can be applied
to the same row of the filtration. -/
def pressureAt (u s b Q : ℚ) : Prop :=
  Q * u * min u s * min u (childCap s) / childCap s ≤
    if u ≤ s then P.pre (b / (u+b))
    else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))

def postBound (a d y p p₂ p₃ ρ : ℚ) : ℚ :=
  1 - (1-a)*p - a*(1-d)*p₂ - a*d*(1-y)*p₃ - a*d*y*ρ

theorem post_bound {a d y : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hp : 0 ≤ p) (ht : p ≤ P.r₁) (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.post a d y ≤ postBound a d y p p₂ p₃ ρ := by
  have hr := hρ.trans_lt hR
  have hr₂ : p₂ ≤ P.r₂ := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (P.toResidual3.pos₂ hr).le
    exact h₂.trans ((mul_le_mul (pow_le_pow_left₀ hp ht 2) hR.le hρ
      (sq_nonneg _)).trans (P.rank₂ hr))
  have hr₃ : p₃ ≤ P.r₃ := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (P.toResidual3.pos₃ hr).le
    exact h₃.trans ((mul_le_mul ht (pow_le_pow_left₀ hρ hR.le 2) (sq_nonneg _)
      (hp.trans ht)).trans (P.rank₃ hr))
  have u₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')
  have u₂ := mul_le_mul_of_nonneg_left hr₂ (mul_nonneg ha (sub_nonneg.mpr hd'))
  have u₃ := mul_le_mul_of_nonneg_left hr₃ (mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr hy'))
  have u₄ := mul_le_mul_of_nonneg_left (hR.le.trans P.rank₄) (mul_nonneg (mul_nonneg ha hd) hy)
  unfold post postBound
  linarith only [u₁,u₂,u₃,u₄]

theorem pressure_cap (hP : P.pressureAt u s b Q) (hs : 0 < s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hx : s ≤ x) (hu : x < u) (hp : 0 ≤ p)
    (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ht : postBound ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
      q*x*s) : P.r₁ < p := by
  by_contra! hle
  have hsu := hx.trans_lt hu
  have hx' := hs.trans_le hx
  have hu' := hx'.trans hu
  have hc := childCap_pos hs
  have hd := (childCap_le s).trans hx
  unfold pressureAt at hP
  rw [min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
  have hxb : 0 < x+b := by positivity
  have ha : (s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hd' : (childCap s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hy : b/(x+b) ≤ 1 := (div_le_one hxb).mpr (by linarith)
  have hra := P.post_bound (a:=(s+b)/(x+b)) (d:=(childCap s+b)/(x+b)) (y:=b/(x+b))
    hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
    (by positivity) hy
  have hm : P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b)) ≤
      P.post ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) := by
    have h₁ := sub_nonneg.mpr P.step₂
    have h₂' := sub_nonneg.mpr P.step₃
    have h₃' := sub_nonneg.mpr P.step₄
    unfold post
    gcongr
  apply (hP.trans (hm.trans (hra.trans ht))).not_gt
  calc
    q * x * s < q * u * s := by gcongr
    _ ≤ Q * u * s := by gcongr
    _ = Q * u * s * childCap s / childCap s := by field_simp
end Iris71.Residual4

namespace Iris71.Certificate
open Residual4

variable {n S s b v r x p p₂ p₃ i : ℕ} {R u Q : ℚ}

/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def capTest (n S s b v r x p p₂ p₃ i : ℕ) : Prop :=
  let D := x+b
  let A := s+b
  let E := childCapN s+b
  s ≤ x ∧ p₂^3*n ≤ p^2*i*S ∧ p₃^3*n^2 ≤ p*i^2*S^2 ∧
    r*S^2*n*D^3 ≤ v*x*s*n*D^3 + r*S*n*((x-s)*p*D^2 + A*(x-childCapN s)*p₂*D +
      A*E*x*p₃) + r*S^2*A*E*b*i

instance : Decidable (capTest n S s b v r x p p₂ p₃ i) := by
  unfold capTest
  infer_instance

private theorem cap_algebra {n S s b v r x p p₂ p₃ i d : ℚ}
    (hn : 0 < n) (hS : 0 < S) (hr : 0 < r) (hD : 0 < x+b)
    (h : r*S^2*n*(x+b)^3 ≤ v*x*s*n*(x+b)^3 +
      r*S*n*((x-s)*p*(x+b)^2 + (s+b)*(x-d)*p₂*(x+b) + (s+b)*(d+b)*x*p₃) +
      r*S^2*(s+b)*(d+b)*b*i) :
    postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
      v/r*(x/S)*(s/S) := by
  unfold postBound
  field_simp
  linarith only [h]

theorem capTest.bound (hn : 0 < n) (hS : S = 100000000) (hr : 0 < r) (hb : 0 < b)
    (h : capTest n S s b v r x p p₂ p₃ i) :
    rat S s ≤ rat S x ∧
    rat S p₂ ^ 3 ≤ rat S p ^ 2 * strip n i ∧
    rat S p₃ ^ 3 ≤ rat S p * strip n i ^ 2 ∧
    postBound ((rat S s+rat S b)/(rat S x+rat S b))
      ((childCap (rat S s)+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
      (rat S p) (rat S p₂) (rat S p₃) (strip n i) ≤ rat r v*rat S x*rat S s := by
  obtain ⟨hx,h₂,h₃,ht⟩ := h
  have hS₀ : 0 < S := by omega
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS₀
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  refine ⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
  · have ht' : (p₂:ℚ)^3*n ≤ (p:ℚ)^2*i*S := by exact_mod_cast h₂
    unfold rat strip
    field_simp
    linarith only [ht']
  · have ht' : (p₃:ℚ)^3*n^2 ≤ (p:ℚ)*i^2*S^2 := by exact_mod_cast h₃
    unfold rat strip
    field_simp
    linarith only [ht']
  · have hd : childCapN s ≤ x := (min_le_left _ _).trans hx
    rw [←capN_rat hS]
    unfold rat strip
    rw [←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
      div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
    apply cap_algebra hn' hS' hr' (by positivity)
    rw [←Nat.cast_sub hx,←Nat.cast_sub hd]
    exact_mod_cast ht

theorem capTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : capTest n S s b v r x p p₂ p₃ i)
    {P : Residual4 R} (hP : P.pressureAt u (rat S s) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hu : rat S x < u) :
    P.r₁ < rat S p := by
  have hS₀ : 0 < S := by omega
  obtain ⟨hx,h₂,h₃,ht⟩ := capTest.bound hn hS hr hb h
  exact P.pressure_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hb) (rat_pos hr hv)
    hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht

end Iris71.Certificate
end Twice
