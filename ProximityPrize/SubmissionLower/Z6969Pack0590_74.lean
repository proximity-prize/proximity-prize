import ProximityPrize.SubmissionLower.Z6969Pack0589_74
import ProximityPrize.SubmissionLower.Z6969Pack0558_74
import ProximityPrize.SubmissionLower.Z6969Pack0559_74
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.R6966ProofNativeAffineTariff_74
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.Z6969Pack0560_74
import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969FastHist_74
import ProximityPrize.SubmissionLower.Z6969FastPrice_74

set_option Elab.async false


namespace Lower6960.Prefix6969MiddleTransfer
noncomputable section
open K1_14 (Jet Equation Seeds)

theorem prime_of_irred {G : Jet} (irr : Irreducible G) : Prime G := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  exact irr.prime

end
end Lower6960.Prefix6969MiddleTransfer

section Z6969Source0688
set_option autoImplicit true
set_option Elab.async false
namespace Lower6960.Prefix6969Early
abbrev lowFee : ℕ := 21000000000000000
abbrev seed (i : Fin 56) : ℕ := i.val + 1
def threshold (i : Fin 56) : ℕ :=
  ![307895,307886,307872,307852,307827,307796,307759,307717,307669,307615,307556,307491,307420,307344,307262,307172,307074,306970,306861,306745,306624,306497,306363,306224,306079,305928,305771,305608,305440,305265,305084,304898,304705,304507,304303,304093,303876,303654,303426,303192,302953,302707,302455,302198,301934,301665,301389,301108,300821,300528,300229,299924,299613,299296,298974,298645] i
end Lower6960.Prefix6969Early
end Z6969Source0688

section Z6969Source0690
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Prefix6969Main.Pricing
noncomputable section

open K1 (p)

private def ratio (a : ℕ) : ℚ := (a : ℚ) / ((p+1 : ℕ) : ℚ)
private def slope (b : Band) : ℚ := 2*(1+2*b.lambda)
private def constant (b : Band) : ℚ := b.mu-(1+2*b.lambda)

def quadratic (b : Band) (a : ℕ) : ℚ := ratio a * slope b
def linear (b : Band) (a : ℕ) : ℚ := slope b - ratio a * constant b

private def raw (b : Band) (a : ℕ) (g : ℚ) : ℚ :=
  (1-ratio a*g)*(slope b*g+constant b)

private theorem unit_eq (b : Band) (g : ℕ) :
    b.curveUnit g = slope b*(g : ℚ)+constant b := by
  cases b
  · change (2*(g:ℚ)-1)*(1+2*Prefix6969Rates.density*Prefix6969Rates.endpointDegree)+
      Prefix6969Wide.mu = _
    unfold slope constant Band.lambda Band.mu Prefix6969Rates.density
    norm_num [Band.last, Prefix6969Rates.endpointDegree, Prefix6969Wide.mu, Prefix6969Rates.siteRatio]; ring
  · change (2*(g:ℚ)-1)*(1+2*Prefix6969MiddleRates.density*Prefix6969MiddleRates.endpointDegree)+
      Prefix6969Middle.mu = _
    unfold slope constant Band.lambda Band.mu Prefix6969MiddleRates.density
    norm_num [Band.last, Prefix6969MiddleRates.endpointDegree, Prefix6969Middle.mu, Prefix6969MiddleRates.siteRatio]; ring

private theorem unit_nonneg (b : Band) {g : ℕ} (pg : 0 < g) :
    0 ≤ b.curveUnit g := by
  rw [unit_eq]
  have h : (1 : ℚ) ≤ g := by exact_mod_cast pg
  have l : 0 ≤ 1 + 2*b.lambda := by linarith [b.lambda_nonneg]
  unfold slope constant
  have m : 0 ≤ (2*(g:ℚ)-1)*(1+2*b.lambda) :=
    mul_nonneg (by linarith only [h]) l
  linarith only [m, b.mu_nonneg]

private theorem raw_difference (b : Band) (a : ℕ) (g k : ℚ) :
    raw b a g - raw b a k = (g-k)*(linear b a - quadratic b a*(g+k)) := by
  unfold raw linear quadratic
  ring

private theorem fold_bound {r : ℚ} (hr : 0 ≤ r) (l : List ℚ) (h : ∀ z∈l,z ≤ r) :
    l.foldr max 0 ≤ r := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    exact max_le (h _ (List.mem_cons_self ..)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Three scalar inequalities at the discrete maximum bound all 80 rates. -/
theorem height_from_critical (b : Band) (a k h : ℕ)
    (pk : 0 < k) (_kl : k ≤ 80)
    (left : k=1 ∨ 0 ≤ linear b a - quadratic b a*(2*(k:ℚ)-1))
    (right : k=80 ∨ linear b a - quadratic b a*(2*(k:ℚ)+1) ≤ 0)
    (top : max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h) :
    heightBound b a ≤ h := by
  have qa : 0 ≤ quadratic b a := by
    unfold quadratic ratio slope
    have l := b.lambda_nonneg
    positivity
  have rawTop : raw b a k ≤ h := by
    have q := mul_le_mul_of_nonneg_right
      (le_max_right 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ))) (unit_nonneg b pk)
    rw [unit_eq] at q
    apply le_trans _ (q.trans (by simpa only [unit_eq] using top))
    unfold raw ratio
    rw [div_mul_eq_mul_div]
  have point (g : ℕ) (pg : 0 < g) (hg : g ≤ 80) : raw b a g ≤ raw b a k := by
    have nd : raw b a g - raw b a k ≤ 0 := by
      rw [raw_difference]
      rcases lt_trichotomy g k with gl | eq | gr
      · have glq : (g:ℚ) ≤ (k:ℚ)-1 := by
          have gnext : g+1 ≤ k := gl
          have gn : (g:ℚ)+1 ≤ k := by exact_mod_cast gnext
          linarith
        have before := left.resolve_left (by omega)
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show (g:ℚ)+k ≤ 2*(k:ℚ)-1 by linarith) qa
        linarith only [m, before]
      · rw [eq, sub_self, zero_mul]
      · have grq : (k:ℚ)+1 ≤ (g:ℚ) := by exact_mod_cast (show k+1 ≤ g from gr)
        have after := right.resolve_left (by omega)
        refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show 2*(k:ℚ)+1 ≤ (g:ℚ)+k by linarith) qa
        linarith only [m, after]
    linarith only [nd]
  unfold heightBound
  refine fold_bound (Nat.cast_nonneg _) _ ?_
  intro g mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  have ip : 0 < i+1 := Nat.succ_pos _
  have il : i+1 ≤ 80 := List.mem_range.mp hi
  have nonneg := unit_nonneg b ip
  change max 0 (1-(a:ℚ)*(i+1:ℕ)/((p+1:ℕ):ℚ)) * b.curveUnit (i+1) ≤ h
  rw [max_mul_of_nonneg _ _ nonneg, zero_mul]
  apply max_le (Nat.cast_nonneg _)
  have cmp := (point _ ip il).trans rawTop
  unfold raw ratio at cmp
  rw [div_mul_eq_mul_div] at cmp
  simpa only [unit_eq] using cmp


def CriticalHeight (b : Band) (a k h : ℕ) : Prop :=
  0 < k ∧ k ≤ 80 ∧
    (k = 1 ∨ 0 ≤ linear b a - quadratic b a * (2*(k:ℚ)-1)) ∧
    (k = 80 ∨ linear b a - quadratic b a * (2*(k:ℚ)+1) ≤ 0) ∧
    max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h

instance (b : Band) (a k h : ℕ) : Decidable (CriticalHeight b a k h) := by
  unfold CriticalHeight
  infer_instance

def CriticalTable (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) : Prop :=
  ∀ i : Fin s.count, CriticalHeight b (x.degreeRate i) (ks.getD i 0) (x.heightRate i)

instance (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) :
    Decidable (CriticalTable b x s ks) := by
  unfold CriticalTable
  infer_instance

theorem height_from_table (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ)
    (h : CriticalTable b x s ks) (i : Fin s.count) :
    heightBound b (x.degreeRate i) ≤ (x.heightRate i : ℚ) := by
  obtain ⟨lo, hi, left, right, top⟩ := h i
  exact height_from_critical _ _ _ _ lo hi left right top

end
end Lower6960.Prefix6969Main.Pricing
end Z6969Source0690
