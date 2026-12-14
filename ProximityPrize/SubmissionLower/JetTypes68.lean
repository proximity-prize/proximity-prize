import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/Types.lean for the lower benchmark.

namespace PolynomialDifferential

/-- Variables `X, Y₀, ..., Y_d`. `none` denotes `X`; `some j` denotes `Y_j`. -/
abbrev JetVariable (d : ℕ) := Option (Fin (d + 1))

/-- A polynomial in `X, Y₀, ..., Y_d` over `F`. -/
abbrev DifferentialPolynomial (F : Type*) [CommSemiring F] (d : ℕ) :=
  MvPolynomial (JetVariable d) F

end PolynomialDifferential

/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- From ArkLib/Data/Polynomial/Differential/JetDegree.lean
namespace PolynomialDifferential
variable {d : ℕ}
def jetDegreeWeight : JetVariable d → ℕ
  | none => 0
  | some _ => 1

/-- The distinguished variable `X` has jet-degree weight zero. -/
@[simp]
theorem jetDegreeWeight_none : jetDegreeWeight (d := d) none = 0 :=
  rfl

/-- Every jet variable `Y_j` has jet-degree weight one. -/
@[simp]
theorem jetDegreeWeight_some (j : Fin (d + 1)) : jetDegreeWeight (some j) = 1 :=
  rfl

end PolynomialDifferential
