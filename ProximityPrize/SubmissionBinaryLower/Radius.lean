import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402Radius
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped NNReal
set_option maxRecDepth 65536
set_option exponentiation.threshold 14000

abbrev numerator : ℕ := 78643482
abbrev denominator : ℕ := 268435456
abbrev agreement : ℕ := 1482750
noncomputable abbrev radius := claimedRadius numerator denominator

theorem admissible : radius ∈ Set.Ioo (0 : ℝ≥0) BinaryIRSProfile.minRelativeDistance := by
  norm_num [radius,claimedRadius,BinaryIRSProfile.minRelativeDistance]





end ProximityPrize.SubmissionBinaryLower.B6402Radius
