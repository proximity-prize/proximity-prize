import ProximityPrize.Benchmark.TargetLower
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.Tactic.Linarith

/-!
Two radii in the same discrete Hamming interval induce the same certified
combination error. The spot-check term continues to improve throughout it.
This proof handles the MCA event and the two-row list separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RadiusInterval
open Code CoreDefinitions LinearCode ToyProblem ProximityPrize.Benchmark
open scoped NNReal
noncomputable section

/-- Agreement sets have integral size. -/
def SameTests (n : ℕ) (r s : ℝ) : Prop :=
  ∀ a : ℕ, (n : ℝ) * (1 - r) ≤ a ↔ (n : ℝ) * (1 - s) ≤ a

theorem sameTests_of_counts {n k : ℕ} {r s : ℝ}
    (rlo : (k : ℝ) < n * (1 - r)) (rhi : (n : ℝ) * (1 - r) ≤ k + 1)
    (slo : (k : ℝ) < n * (1 - s)) (shi : (n : ℝ) * (1 - s) ≤ k + 1) :
    SameTests n r s := by
  intro a
  have aux {x : ℝ} (hl : (k : ℝ) < x) (hu : x ≤ k + 1) :
      x ≤ a ↔ k < a := by
    constructor
    · intro he
      exact_mod_cast hl.trans_le he
    · intro hk
      exact hu.trans (by exact_mod_cast Nat.succ_le_of_lt hk)
  exact (aux rlo rhi).trans (aux slo shi).symm

section
variable {ι F A : Type} [Fintype ι] [Field F] [Fintype F] [SampleableType F]
  [AddCommGroup A] [Module F A] {r s : ℝ}

theorem mca_congr (C : ModuleCode ι F A) (h : SameTests (Fintype.card ι) r s) :
    mcaError (AffineLineGenerator F) C r = mcaError (AffineLineGenerator F) C s := by
  have ev (x : F) (U : Fin 2 → ι → A) :
      IsMCA (AffineLineGenerator F) C x U r =
      IsMCA (AffineLineGenerator F) C x U s := by
    unfold SameTests at h
    simp only [IsMCA, ge_iff_le, h]
  simp only [mcaError, ev]

theorem list_congr {B : Type} (C : Set (ι → B)) (hn : 0 < Fintype.card ι)
    (h : SameTests (Fintype.card ι) r s) :
    Code.Lambda C r = Code.Lambda C s := by
  classical
  have ball (y c : ι → B) (z : ℝ) :
      c ∈ Code.relHammingBall y z ↔
        (Fintype.card ι : ℝ) * (1 - z) ≤ Code.agree c y := by
    have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    have hz : 1 - (Fintype.card ι : ℝ) * (1 - z) / Fintype.card ι = z := by
      rw [mul_comm, mul_div_cancel_right₀ _ hp.ne']
      ring
    have he := Code.relHammingDist_le_one_sub_div_iff (c:=c) (y:=y)
      (x:=(Fintype.card ι : ℝ) * (1-z)) hn
    rw [hz] at he
    exact he
  have point (y : ι → B) : Code.closeCodewordsRel C y r = Code.closeCodewordsRel C y s := by
    ext c
    exact and_congr_right fun _ => (ball y c r).trans ((h _).trans (ball y c s).symm)
  simp only [Code.Lambda, point]

theorem certified_congr (C : ModuleCode ι F A) (hn : 0 < Fintype.card ι)
    {x y : ℝ≥0} (h : SameTests (Fintype.card ι) x y) :
    ToyProblem.certifiedGammaError C x = ToyProblem.certifiedGammaError C y := by
  unfold ToyProblem.certifiedGammaError
  rw [mca_congr C h, list_congr _ hn h]
end
end
end RadiusInterval

namespace RadiusInterval
open Code CoreDefinitions LinearCode ToyProblem ProximityPrize.Benchmark
open scoped NNReal
noncomputable section

/-- Transfer a complete claim to a larger admissible radius, provided the
integral agreement tests are unchanged. -/
theorem transfer {bits a b p q : ℕ} (base : ProtocolClaim bits a b)
    (inc : claimedRadius a b ≤ claimedRadius p q)
    (adm : claimedRadius p q < IRSProfile.minRelativeDistance)
    (tests : SameTests 262144 (claimedRadius a b) (claimedRadius p q)) :
    ProtocolClaim bits p q := by
  refine ⟨⟨base.admissible.1.trans_le inc, adm⟩, ?_, ?_⟩
  · change ToyProblem.certifiedGammaError IRSProfile.code (claimedRadius p q) ≤ reductionTarget
    rw [← IRSProfile.card_index] at tests
    rw [← certified_congr IRSProfile.code (by rw [IRSProfile.card_index]; decide) tests]
    exact base.reduction
  · exact (pow_le_pow_left' (tsub_le_tsub_left inc 1) _).trans base.score

/-- The lower endpoint still requires 178295 agreements. The interval is
open on the right because 83850 errors would permit one fewer agreement. -/
theorem interval (base : ProtocolClaim 7118 182 569) {p q : ℕ}
    (lo : claimedRadius 182 569 ≤ claimedRadius p q)
    (hi : claimedRadius p q < claimedRadius 41925 131072) :
    ProtocolClaim 7118 p q := by
  apply transfer base lo (hi.trans (by norm_num [claimedRadius, IRSProfile.minRelativeDistance]))
  have hl := NNReal.coe_le_coe.mpr lo
  have hu := NNReal.coe_lt_coe.mpr hi
  have hr : ((claimedRadius 182 569 : ℝ≥0) : ℝ) = 182 / 569 := by norm_num [claimedRadius]
  have hs : ((claimedRadius 41925 131072 : ℝ≥0) : ℝ) = 41925 / 131072 := by norm_num [claimedRadius]
  rw [hr] at hl
  rw [hs] at hu
  rw [hr]
  apply sameTests_of_counts (k:=178294)
  · norm_num
  · norm_num
  · push_cast
    linarith only [hu]
  · push_cast
    linarith only [hl]

/-- The left Farey neighbour of 41925/131072 at order 2^63 - 1. -/
def num : ℕ := 2950209599648539867
def den : ℕ := 9223372036854702861

theorem adjacent : 41925 * den = 131072 * num + 1 := by decide +kernel

/-- Optimal among the radii below the next Hamming breakpoint with a
denominator allowed by the benchmark's positive signed 64-bit format. -/
theorem maximal {p q : ℕ} (size : q ≤ 2^63 - 1)
    (below : 131072 * p < 41925 * q) : den * p ≤ num * q := by
  by_contra! bad
  have h₁ := Nat.mul_le_mul_left 131072 (Nat.succ_le_of_lt bad)
  have h₂ := Nat.mul_le_mul_left den (Nat.succ_le_of_lt below)
  unfold den num at *
  norm_num only [Nat.succ_eq_add_one, Nat.reducePow, Nat.reduceSub] at *
  linarith only [h₁, h₂, size]

theorem right_open : claimedRadius num den < claimedRadius 41925 131072 := by
  unfold num den claimedRadius
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num

theorem anchor_le : claimedRadius 182 569 ≤ claimedRadius num den := by
  unfold num den claimedRadius
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

theorem endpoint (base : ProtocolClaim 7118 182 569) :
    ProtocolClaim 7118 2950209599648539867 9223372036854702861 :=
  interval base anchor_le right_open

end
end RadiusInterval
