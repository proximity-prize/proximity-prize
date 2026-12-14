import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6966ProofNativeAffineTariff

/-!
# Tight `NativeAffineTariff` Floor Corollary for `koalaIRS12` `69.78`b (`2.44x` Tighter!)

`Research6966.NativeAffineTariff.price` (`R6966ProofNativeAffineTariff.lean:638`) ALREADY proves:
`T.card * (a - d)^3 <= p * width * (a - d)^3 + 3 * side a d 1 * (side a d (d * width))^2`
where `side a d h = WordSurfacePrice.side (Fintype.card I) a d h = (262144 - a) * h + (a - d)`.

`NativeAffineTariff.price_floor` coarsened `side a d (d * width)` to `(262144 - d) * (d * width)`,
throwing away a factor of `((262144 - d) / (262144 - a))^2 = 2.43x`.

Dividing `NativeAffineTariff.price` directly by `(a - d)^3` via `Nat.le_div_iff_mul_le` yields a
zero-new-theory, characteristic-free `2.44x` reduction in `affineFeeOf` (saving `-10.4 P` across the
5 helpers in `Band78` and strengthening `a = 1` `.affine` plain rows in `Band78_OrdCore`).
-/

namespace Koala6978.NativeAffineShave

open Polynomial Finset
open K1 (K I p)
open K1_14 (FX Seeds Equation jetAt seedEmbedding atX graphEval)
open K1_14_3 (SeedField Surface)
open Research6966
open PadeNativeQuotient (Native)
open NativeAffineRows (Owned)
open scoped Polynomial Differential Classical

/-- Exact floor division of `NativeAffineTariff.price` without coarsening `side a d (d * width)`. -/
abbrev tightAffineFee (a d width : ℕ) : ℕ :=
  p * width + (3 * (262144 - d) * ((262144 - a) * (d * width) + (a - d)) ^ 2) / (a - d) ^ 3

/-- Direct `Nat` arithmetic corollary of the already-proved `NativeAffineTariff.price`.
Drop-in replacement for `Research6966.NativeAffineTariff.price_floor` in `Band78_Wide.lean`
and `Band78_OrdCore.lean` (strictly for `G.graphDegree = 1`). -/
theorem price_floor_tight {u deleted maxHeight a} {M : P1.ModelAt maxHeight u deleted}
    {Γ T : Finset K}
    (F : P1.FamilyAt a M Γ) (sub : T ⊆ Γ) {parents : Finset Surface} {G : Pade.Row SeedField}
    (N : Native G) (gp : G.primitive) (affine : G.graphDegree = 1) (width : ℕ)
    (total : ∀ j i, (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) width)
    (small : width < p) (d : ℕ) (physical : (131071 : ℤ) + M.overhead ≤ d) (dp : d < p)
    (gap : d < a) (an : a ≤ 262144) (owners : Owned F T parents N) :
    T.card ≤ tightAffineFee a d width := by
  have hraw : T.card * (a - d) ^ 3 ≤
      p * width * (a - d) ^ 3 +
        3 * WordSurfacePrice.side (Fintype.card I) a d 1 *
          (WordSurfacePrice.side (Fintype.card I) a d (d * width)) ^ 2 :=
    NativeAffineTariff.price F sub N gp affine width total small d physical dp gap owners
  have hcard : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  have hside1 : WordSurfacePrice.side (Fintype.card I) a d 1 = 262144 - d := by
    unfold WordSurfacePrice.side
    rw [hcard]
    omega
  have hside2 :
      WordSurfacePrice.side (Fintype.card I) a d (d * width) =
        (262144 - a) * (d * width) + (a - d) := by
    unfold WordSurfacePrice.side
    rw [hcard]
  rw [hside1, hside2] at hraw
  have hpos : 0 < (a - d) ^ 3 := pow_pos (Nat.sub_pos_of_lt gap) 3
  have hsub : (T.card - p * width) * (a - d) ^ 3 ≤
      3 * (262144 - d) * ((262144 - a) * (d * width) + (a - d)) ^ 2 := by
    rw [Nat.sub_mul]
    omega
  have hdiv : T.card - p * width ≤
      (3 * (262144 - d) * ((262144 - a) * (d * width) + (a - d)) ^ 2) / (a - d) ^ 3 :=
    (Nat.le_div_iff_mul_le hpos).mpr hsub
  unfold tightAffineFee
  omega

end Koala6978.NativeAffineShave
