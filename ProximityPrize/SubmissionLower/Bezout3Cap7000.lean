import ProximityPrize.SubmissionLower.IsolatedJet22JSpec
import ProximityPrize.SubmissionLower.Low48BentCycle
import ProximityPrize.SubmissionLower.Anchor25QLocal
import ProximityPrize.SubmissionLower.Plucker25P
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

/-!
# Three-Cap Unclipped Multigraded Intersection Engine (`Bezout3Cap7000.lean`)

Formalizes the unclipped 3-cap toric/multigraded intersection theory over
`Poly4 = MvPolynomial (Fin 4) BaseField` (`0 = Y, 1 = Z, 2 = E, 3 = z`):

1. Computable 3-cap combinatorics (`Cap3`, `Class3`, `Chamber3`, `J3`, `M3`, `I3`, `env3`,
   `maxClass3`), symmetry, multilinearity, coordinate-axis nonnegativity `M3 x y e_r ≥ 0`,
   and coordinatewise monotonicity on `Chamber3`.
2. Minkowski additivity (`support3Cap5_add`) and exact closed-form lattice count polynomial
   (`card_support3Cap5_eq`) for `Support3Cap5`.
3. Flat base change `toGeo5 : Poly4 →+* GeoJets5` and `ext5 : Ideal Poly4 → Ideal GeoJets5`,
   preserving membership, colons/annihilators, regularity, and affine Hilbert functions.
4. Exact bridge to `Low48BentCycle`:
   - `mixedDeg3_bot_eq_I3`: ambient 4-fold intersection equals `I3 (cs 0) (cs 1) (cs 2) (cs 3)`,
   - `properCut_poly4`, `cycleComparison_poly4`, `divisorBound_poly4`, `mixedDeg3_point_eq_one`,
   - `curveDeg`, `curveDeg_eq_mixedDeg3`, `deg3Cap_eq_curveDeg`, `curveDeg_add`, `curveDeg_scale`,
     `curveDeg_mono`, giving the Improved Envelope inequality on curves with zero non-nef subtraction.
5. Support bridge from `TriRectAmbient` / `TriWeightedAmbient` / `Source2` (`toPoly4`) to
   `Support3Cap` and `jetPoint` evaluation compatibility.
-/

namespace Koala7000.Bezout3Cap

open Polynomial MvPolynomial Finset
open K1 (K)
open K1_14 (L liftPoly)
open K1_13_6 (GenericField GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts line line_eval squarefree_degree)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le line_of_diagonal_agreement)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z jetPoint
  Support3Cap Support3Cap3 deg3Cap)
open scoped BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

/-! ### 1. Computable Three-Cap Combinatorics -/

abbrev Cap3 := ℕ × ℕ × ℕ
abbrev Class3 := Cap3 × ℕ

def Chamber3 (s : Cap3) : Prop := s.2.2 ≤ s.2.1 ∧ s.2.1 ≤ s.1

def addCap3 (x y : Cap3) : Cap3 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def scaleCap3 (n : ℕ) (x : Cap3) : Cap3 := (n * x.1, n * x.2.1, n * x.2.2)

def addClass3 (x y : Class3) : Class3 := (addCap3 x.1 y.1, x.2 + y.2)
def scaleClass3 (n : ℕ) (x : Class3) : Class3 := (scaleCap3 n x.1, n * x.2)

def zeroCap3 : Cap3 := (0, 0, 0)
def unitCap3 : Cap3 := (1, 1, 1)
def zeroClass3 : Class3 := (zeroCap3, 0)
def unitClass3 : Class3 := (unitCap3, 1)

def UClass : Class3 := ((0, 0, 0), 1)
def J0Class : Class3 := ((1, 1, 1), 0)
def Y0Class : Class3 := ((1, 0, 0), 0)

def leCap3 (x y : Cap3) : Prop := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2
def leClass3 (x y : Class3) : Prop := leCap3 x.1 y.1 ∧ x.2 ≤ y.2

def maxCap3 (x y : Cap3) : Cap3 := (max x.1 y.1, max x.2.1 y.2.1, max x.2.2 y.2.2)
def maxClass3 (x y : Class3) : Class3 := (maxCap3 x.1 y.1, max x.2 y.2)

def env3 (d t u : ℤ) : Cap3 :=
  let u' := u.toNat
  let t' := max t.toNat u'
  (max d.toNat t', t', u')

def J3Z (d t u : ℤ) : ℤ :=
  u * (6 * d * t - 3 * d * u - 3 * t * t + u * u)

def M3Z (x y z : ℤ × ℤ × ℤ) : ℤ :=
  let ax := x.1 - x.2.1; let bx := x.2.1 - x.2.2; let cx := x.2.2
  let ay := y.1 - y.2.1; let by_ := y.2.1 - y.2.2; let cy := y.2.2
  let az := z.1 - z.2.1; let bz := z.2.1 - z.2.2; let cz := z.2.2
  ax * by_ * cz + ax * bz * cy + ay * bx * cz + ay * bz * cx + az * bx * cy + az * by_ * cx +
  ax * cy * cz + ay * cx * cz + az * cx * cy +
  bx * by_ * cz + bx * bz * cy + by_ * bz * cx +
  bx * cy * cz + by_ * cx * cz + bz * cx * cy +
  cx * cy * cz

def cap3Z (s : Cap3) : ℤ × ℤ × ℤ := (s.1, s.2.1, s.2.2)

def J3 (s : Cap3) : ℤ := J3Z s.1 s.2.1 s.2.2

def M3 (x y z : Cap3) : ℤ := M3Z (cap3Z x) (cap3Z y) (cap3Z z)

def I3 (c0 c1 c2 c3 : Class3) : ℤ :=
  (c0.2 : ℤ) * M3 c1.1 c2.1 c3.1 +
  (c1.2 : ℤ) * M3 c0.1 c2.1 c3.1 +
  (c2.2 : ℤ) * M3 c0.1 c1.1 c3.1 +
  (c3.2 : ℤ) * M3 c0.1 c1.1 c2.1

theorem chamber3_zero : Chamber3 zeroCap3 := by simp [Chamber3, zeroCap3]
theorem chamber3_unit : Chamber3 unitCap3 := by simp [Chamber3, unitCap3]
theorem chamber3_U : Chamber3 UClass.1 := by simp [Chamber3, UClass]
theorem chamber3_J0 : Chamber3 J0Class.1 := by simp [Chamber3, J0Class]
theorem chamber3_Y0 : Chamber3 Y0Class.1 := by simp [Chamber3, Y0Class]

theorem chamber3_add {x y : Cap3} (hx : Chamber3 x) (hy : Chamber3 y) :
    Chamber3 (addCap3 x y) := by
  exact ⟨Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩

theorem chamber3_scale {x : Cap3} (hx : Chamber3 x) (n : ℕ) :
    Chamber3 (scaleCap3 n x) := by
  exact ⟨Nat.mul_le_mul_left n hx.1, Nat.mul_le_mul_left n hx.2⟩

theorem chamber3_max {x y : Cap3} (hx : Chamber3 x) (hy : Chamber3 y) :
    Chamber3 (maxCap3 x y) := by
  rcases x with ⟨dx, tx, ux⟩; rcases y with ⟨dy, ty, uy⟩
  unfold Chamber3 maxCap3 at *
  dsimp only at *
  omega

theorem chamber3_env3 (d t u : ℤ) : Chamber3 (env3 d t u) := by
  unfold Chamber3 env3
  dsimp only
  omega

theorem env3_ge (d t u : ℤ) :
    d ≤ (env3 d t u).1 ∧ t ≤ (env3 d t u).2.1 ∧ u ≤ (env3 d t u).2.2 := by
  unfold env3
  dsimp only
  omega

theorem leClass3_max_left (x y : Class3) : leClass3 x (maxClass3 x y) := by
  rcases x with ⟨⟨dx, tx, ux⟩, ax⟩; rcases y with ⟨⟨dy, ty, uy⟩, ay⟩
  unfold leClass3 leCap3 maxClass3 maxCap3
  dsimp only
  omega

theorem leClass3_max_right (x y : Class3) : leClass3 y (maxClass3 x y) := by
  rcases x with ⟨⟨dx, tx, ux⟩, ax⟩; rcases y with ⟨⟨dy, ty, uy⟩, ay⟩
  unfold leClass3 leCap3 maxClass3 maxCap3
  dsimp only
  omega

theorem M3Z_diag (x : ℤ × ℤ × ℤ) : M3Z x x x = J3Z x.1 x.2.1 x.2.2 := by
  unfold M3Z J3Z; ring

theorem M3_diag (x : Cap3) : M3 x x x = J3 x := M3Z_diag (cap3Z x)

theorem M3Z_symm12 (x y z : ℤ × ℤ × ℤ) : M3Z x y z = M3Z y x z := by
  unfold M3Z; ring

theorem M3Z_symm23 (x y z : ℤ × ℤ × ℤ) : M3Z x y z = M3Z x z y := by
  unfold M3Z; ring

theorem M3Z_add_left (x1 x2 y z : ℤ × ℤ × ℤ) :
    M3Z (x1.1 + x2.1, x1.2.1 + x2.2.1, x1.2.2 + x2.2.2) y z = M3Z x1 y z + M3Z x2 y z := by
  unfold M3Z; ring

theorem M3Z_smul_left (k : ℤ) (x y z : ℤ × ℤ × ℤ) :
    M3Z (k * x.1, k * x.2.1, k * x.2.2) y z = k * M3Z x y z := by
  unfold M3Z; ring

theorem M3_symm12 (x y z : Cap3) : M3 x y z = M3 y x z := M3Z_symm12 _ _ _
theorem M3_symm23 (x y z : Cap3) : M3 x y z = M3 x z y := M3Z_symm23 _ _ _

theorem M3_add_left (x1 x2 y z : Cap3) : M3 (addCap3 x1 x2) y z = M3 x1 y z + M3 x2 y z := by
  have h : cap3Z (addCap3 x1 x2) = ((cap3Z x1).1 + (cap3Z x2).1,
      (cap3Z x1).2.1 + (cap3Z x2).2.1, (cap3Z x1).2.2 + (cap3Z x2).2.2) := by
    simp [cap3Z, addCap3]
  unfold M3
  rw [h]
  exact M3Z_add_left (cap3Z x1) (cap3Z x2) (cap3Z y) (cap3Z z)

theorem M3_scale_left (n : ℕ) (x y z : Cap3) : M3 (scaleCap3 n x) y z = (n : ℤ) * M3 x y z := by
  have h : cap3Z (scaleCap3 n x) = ((n : ℤ) * (cap3Z x).1,
      (n : ℤ) * (cap3Z x).2.1, (n : ℤ) * (cap3Z x).2.2) := by
    simp [cap3Z, scaleCap3]
  unfold M3
  rw [h]
  exact M3Z_smul_left (n : ℤ) (cap3Z x) (cap3Z y) (cap3Z z)

theorem M3Z_axis_nonneg {x y : Cap3} (hx : Chamber3 x) (hy : Chamber3 y) :
    0 ≤ M3Z (cap3Z x) (cap3Z y) (1, 0, 0) ∧
    0 ≤ M3Z (cap3Z x) (cap3Z y) (0, 1, 0) ∧
    0 ≤ M3Z (cap3Z x) (cap3Z y) (0, 0, 1) := by
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  have h1 : (0 : ℤ) ≤ (x.1 : ℤ) - x.2.1 := by omega
  have h2 : (0 : ℤ) ≤ (x.2.1 : ℤ) - x.2.2 := by omega
  have h3 : (0 : ℤ) ≤ (x.2.2 : ℤ) := by omega
  have h4 : (0 : ℤ) ≤ (y.1 : ℤ) - y.2.1 := by omega
  have h5 : (0 : ℤ) ≤ (y.2.1 : ℤ) - y.2.2 := by omega
  have h6 : (0 : ℤ) ≤ (y.2.2 : ℤ) := by omega
  have he1 : M3Z (cap3Z x) (cap3Z y) (1, 0, 0) =
      ((x.2.1 : ℤ) - x.2.2) * y.2.2 + ((y.2.1 : ℤ) - y.2.2) * x.2.2 + (x.2.2 : ℤ) * y.2.2 := by
    unfold M3Z cap3Z; ring
  have he2 : M3Z (cap3Z x) (cap3Z y) (0, 1, 0) =
      ((x.1 : ℤ) - x.2.1) * y.2.2 + ((y.1 : ℤ) - y.2.1) * x.2.2 := by
    unfold M3Z cap3Z; ring
  have he3 : M3Z (cap3Z x) (cap3Z y) (0, 0, 1) =
      ((x.1 : ℤ) - x.2.1) * ((y.2.1 : ℤ) - y.2.2) + ((y.1 : ℤ) - y.2.1) * ((x.2.1 : ℤ) - x.2.2) +
      ((x.2.1 : ℤ) - x.2.2) * ((y.2.1 : ℤ) - y.2.2) := by
    unfold M3Z cap3Z; ring
  rw [he1, he2, he3]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem M3_nonneg {x y z : Cap3} (hx : Chamber3 x) (hy : Chamber3 y) (_hz : Chamber3 z) :
    0 ≤ M3 x y z := by
  have hax := M3Z_axis_nonneg hx hy
  have hdecomp : M3 x y z =
      (z.1 : ℤ) * M3Z (cap3Z x) (cap3Z y) (1, 0, 0) +
      (z.2.1 : ℤ) * M3Z (cap3Z x) (cap3Z y) (0, 1, 0) +
      (z.2.2 : ℤ) * M3Z (cap3Z x) (cap3Z y) (0, 0, 1) := by
    unfold M3 M3Z cap3Z; ring
  rw [hdecomp]
  have hz1 : (0 : ℤ) ≤ z.1 := by omega
  have hz2 : (0 : ℤ) ≤ z.2.1 := by omega
  have hz3 : (0 : ℤ) ≤ z.2.2 := by omega
  nlinarith

theorem M3_mono_right {x y z1 z2 : Cap3} (hx : Chamber3 x) (hy : Chamber3 y)
    (hle : leCap3 z1 z2) : M3 x y z1 ≤ M3 x y z2 := by
  have hax := M3Z_axis_nonneg hx hy
  have hdiff : M3 x y z2 - M3 x y z1 =
      ((z2.1 : ℤ) - z1.1) * M3Z (cap3Z x) (cap3Z y) (1, 0, 0) +
      ((z2.2.1 : ℤ) - z1.2.1) * M3Z (cap3Z x) (cap3Z y) (0, 1, 0) +
      ((z2.2.2 : ℤ) - z1.2.2) * M3Z (cap3Z x) (cap3Z y) (0, 0, 1) := by
    unfold M3 M3Z cap3Z; ring
  have hd1 : (0 : ℤ) ≤ (z2.1 : ℤ) - z1.1 := by have := hle.1; omega
  have hd2 : (0 : ℤ) ≤ (z2.2.1 : ℤ) - z1.2.1 := by have := hle.2.1; omega
  have hd3 : (0 : ℤ) ≤ (z2.2.2 : ℤ) - z1.2.2 := by have := hle.2.2; omega
  linarith [mul_nonneg hd1 hax.1, mul_nonneg hd2 hax.2.1, mul_nonneg hd3 hax.2.2]

theorem J3_nonneg {x : Cap3} (hx : Chamber3 x) : 0 ≤ J3 x := by
  rw [← M3_diag]; exact M3_nonneg hx hx hx

theorem J3_superadd {x y : Cap3} (hx : Chamber3 x) (hy : Chamber3 y) :
    J3 x + J3 y ≤ J3 (addCap3 x y) := by
  rw [← M3_diag, ← M3_diag, ← M3_diag]
  have hexp : M3 (addCap3 x y) (addCap3 x y) (addCap3 x y) =
      M3 x x x + 3 * M3 x x y + 3 * M3 x y y + M3 y y y := by
    unfold M3 M3Z cap3Z addCap3; push_cast; ring
  rw [hexp]
  have h1 := M3_nonneg hx hx hy
  have h2 := M3_nonneg hx hy hy
  linarith

theorem J3_mono {x y : Cap3} (hx : Chamber3 x) (hy : Chamber3 y) (hle : leCap3 x y) :
    J3 x ≤ J3 y := by
  rw [← M3_diag, ← M3_diag]
  calc M3 x x x ≤ M3 x x y := M3_mono_right hx hx hle
    _ = M3 x y x := M3_symm23 _ _ _
    _ ≤ M3 x y y := M3_mono_right hx hy hle
    _ = M3 y y x := by rw [M3_symm12, M3_symm23]
    _ ≤ M3 y y y := M3_mono_right hy hy hle

theorem I3_nonneg {c0 c1 c2 c3 : Class3}
    (h0 : Chamber3 c0.1) (h1 : Chamber3 c1.1) (h2 : Chamber3 c2.1) (h3 : Chamber3 c3.1) :
    0 ≤ I3 c0 c1 c2 c3 := by
  unfold I3
  have m0 := M3_nonneg h1 h2 h3
  have m1 := M3_nonneg h0 h2 h3
  have m2 := M3_nonneg h0 h1 h3
  have m3 := M3_nonneg h0 h1 h2
  have a0 : (0 : ℤ) ≤ c0.2 := Nat.cast_nonneg _
  have a1 : (0 : ℤ) ≤ c1.2 := Nat.cast_nonneg _
  have a2 : (0 : ℤ) ≤ c2.2 := Nat.cast_nonneg _
  have a3 : (0 : ℤ) ≤ c3.2 := Nat.cast_nonneg _
  nlinarith

theorem I3_symm01 (c0 c1 c2 c3 : Class3) : I3 c0 c1 c2 c3 = I3 c1 c0 c2 c3 := by
  unfold I3 M3 M3Z cap3Z; ring

theorem I3_symm12 (c0 c1 c2 c3 : Class3) : I3 c0 c1 c2 c3 = I3 c0 c2 c1 c3 := by
  unfold I3 M3 M3Z cap3Z; ring

theorem I3_symm23 (c0 c1 c2 c3 : Class3) : I3 c0 c1 c2 c3 = I3 c0 c1 c3 c2 := by
  unfold I3 M3 M3Z cap3Z; ring

theorem I3_add_left (c0 c0' c1 c2 c3 : Class3) :
    I3 (addClass3 c0 c0') c1 c2 c3 = I3 c0 c1 c2 c3 + I3 c0' c1 c2 c3 := by
  unfold I3 addClass3 addCap3 M3 M3Z cap3Z; push_cast; ring

theorem I3_scale_left (n : ℕ) (c0 c1 c2 c3 : Class3) :
    I3 (scaleClass3 n c0) c1 c2 c3 = (n : ℤ) * I3 c0 c1 c2 c3 := by
  unfold I3 scaleClass3 scaleCap3 M3 M3Z cap3Z; push_cast; ring

theorem I3_mono_left {c0 c0' c1 c2 c3 : Class3}
    (h1 : Chamber3 c1.1) (h2 : Chamber3 c2.1) (h3 : Chamber3 c3.1) (hle : leClass3 c0 c0') :
    I3 c0 c1 c2 c3 ≤ I3 c0' c1 c2 c3 := by
  unfold I3
  have ha : (c0.2 : ℤ) ≤ c0'.2 := by exact_mod_cast hle.2
  have hm0 := M3_nonneg h1 h2 h3
  have hm1 : M3 c0.1 c2.1 c3.1 ≤ M3 c0'.1 c2.1 c3.1 := by
    rw [M3_symm12 c0.1 c2.1 c3.1, M3_symm23 c2.1 c0.1 c3.1,
      M3_symm12 c0'.1 c2.1 c3.1, M3_symm23 c2.1 c0'.1 c3.1]
    exact M3_mono_right h2 h3 hle.1
  have hm2 : M3 c0.1 c1.1 c3.1 ≤ M3 c0'.1 c1.1 c3.1 := by
    rw [M3_symm12 c0.1 c1.1 c3.1, M3_symm23 c1.1 c0.1 c3.1,
      M3_symm12 c0'.1 c1.1 c3.1, M3_symm23 c1.1 c0'.1 c3.1]
    exact M3_mono_right h1 h3 hle.1
  have hm3 : M3 c0.1 c1.1 c2.1 ≤ M3 c0'.1 c1.1 c2.1 := by
    rw [M3_symm12 c0.1 c1.1 c2.1, M3_symm23 c1.1 c0.1 c2.1,
      M3_symm12 c0'.1 c1.1 c2.1, M3_symm23 c1.1 c0'.1 c2.1]
    exact M3_mono_right h1 h2 hle.1
  nlinarith [Nat.cast_nonneg (α := ℤ) c1.2, Nat.cast_nonneg (α := ℤ) c2.2,
    Nat.cast_nonneg (α := ℤ) c3.2]

/-! ### 2. Embedded 5-Variable 3-Cap Supports, Minkowski Additivity, and Exact Volume -/

noncomputable section

private lemma mapDomain_castSucc_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    Finsupp.mapDomain Fin.castSucc m i.castSucc = m i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hi : i ∈ m.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h).symm)
    · intro hnot; exact (hnot hi).elim
  · have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [h0]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h).symm)

/-- Embed 4-variable exponents into 5-variable exponents (`m 4 = 0`). -/
def emb45Exp : (Fin 4 →₀ ℕ) ↪ Exponent where
  toFun m := Finsupp.mapDomain Fin.castSucc m
  inj' := by
    intro a b h
    ext i
    have hi := congrArg (fun f : Exponent => f i.castSucc) h
    simpa only [mapDomain_castSucc_apply] using hi

lemma emb45Exp_apply_castSucc (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    emb45Exp m i.castSucc = m i :=
  mapDomain_castSucc_apply m i

lemma emb45Exp_apply_last (m : Fin 4 →₀ ℕ) : emb45Exp m 4 = 0 := by
  change Finsupp.mapDomain Fin.castSucc m (Fin.last 4) = 0
  exact Finsupp.mapDomain_of_notMem_range m (Fin.last 4) (by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega)

lemma emb45Exp_zero : emb45Exp 0 = 0 := Finsupp.mapDomain_zero (f := Fin.castSucc)

lemma emb45Exp_add (m n : Fin 4 →₀ ℕ) : emb45Exp (m + n) = emb45Exp m + emb45Exp n :=
  Finsupp.mapDomain_add

lemma emb45Exp_single (i : Fin 4) (k : ℕ) :
    emb45Exp (Finsupp.single i k) = Finsupp.single i.castSucc k :=
  Finsupp.mapDomain_single

/-- 3-cap support embedded in `Fin 5 →₀ ℕ` (`m 4 = 0`). -/
def Support3Cap5 (c : Class3) : Set Exponent :=
  {m | m 0 + m 1 + m 2 ≤ c.1.1 ∧ m 1 + m 2 ≤ c.1.2.1 ∧ m 2 ≤ c.1.2.2 ∧ m 3 ≤ c.2 ∧ m 4 = 0}

lemma support3Cap5_eq_image (c : Class3) :
    Support3Cap5 c = emb45Exp '' Support3Cap c.1.1 c.1.2.1 c.1.2.2 c.2 := by
  ext m
  constructor
  · intro hm
    let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    refine ⟨m4, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      · exact hm.2.2.2.1
    · ext i
      fin_cases i
      · exact emb45Exp_apply_castSucc m4 0
      · exact emb45Exp_apply_castSucc m4 1
      · exact emb45Exp_apply_castSucc m4 2
      · exact emb45Exp_apply_castSucc m4 3
      · change emb45Exp m4 4 = m 4
        rw [emb45Exp_apply_last]; exact hm.2.2.2.2.symm
  · rintro ⟨m4, hm4, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, emb45Exp_apply_last m4⟩
    · change emb45Exp m4 (0 : Fin 4).castSucc + emb45Exp m4 (1 : Fin 4).castSucc +
        emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.1
      simp only [emb45Exp_apply_castSucc]; exact hm4.1
    · change emb45Exp m4 (1 : Fin 4).castSucc + emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.2.1
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.1
    · change emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.2.2
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.2.1
    · change emb45Exp m4 (3 : Fin 4).castSucc ≤ c.2
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.2.2

theorem support3Cap5_finite (c : Class3) : (Support3Cap5 c).Finite := by
  rw [support3Cap5_eq_image]
  exact (Koala7000.IsolatedJet22J.support3Cap_finite _ _ _ _).image _

instance instFiniteSupport3Cap5 (c : Class3) : Finite (Support3Cap5 c) :=
  (support3Cap5_finite c).to_subtype

theorem zero_mem_support3Cap5 (c : Class3) : (0 : Exponent) ∈ Support3Cap5 c := by
  simp [Support3Cap5]

theorem support3Cap5_mono {c1 c2 : Class3} (h : leClass3 c1 c2) :
    Support3Cap5 c1 ⊆ Support3Cap5 c2 := by
  intro m hm
  refine ⟨hm.1.trans h.1.1, hm.2.1.trans h.1.2.1, hm.2.2.1.trans h.1.2.2,
    hm.2.2.2.1.trans h.2, hm.2.2.2.2⟩

theorem support3Cap5_zero : Support3Cap5 zeroClass3 = 0 := by
  ext m
  simp only [Support3Cap5, zeroClass3, zeroCap3, Set.mem_ofPred_eq, Set.mem_zero]
  constructor
  · rintro ⟨h1, _, _, h3, h4⟩
    ext i
    fin_cases i
    · change m 0 = 0; omega
    · change m 1 = 0; omega
    · change m 2 = 0; omega
    · change m 3 = 0; omega
    · change m 4 = 0; omega
  · rintro rfl; simp

/-- Minkowski additivity on the 3-cap chamber cone. -/
theorem support3Cap5_add {c1 c2 : Class3} (h1 : Chamber3 c1.1) (h2 : Chamber3 c2.1) :
    Support3Cap5 c1 + Support3Cap5 c2 = Support3Cap5 (addClass3 c1 c2) := by
  ext m
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [Support3Cap5, addClass3, addCap3, Set.mem_ofPred_eq, Finsupp.add_apply] at ha hb ⊢
    omega
  · intro hm
    simp only [Support3Cap5, addClass3, addCap3, Set.mem_ofPred_eq] at hm
    obtain ⟨h1t, h1d⟩ := h1
    obtain ⟨h2t, h2d⟩ := h2
    let e1 := min (m 2) c1.1.2.2
    let e2 := m 2 - e1
    have he : e1 + e2 = m 2 ∧ e1 ≤ c1.1.2.2 ∧ e2 ≤ c2.1.2.2 := by dsimp [e1, e2]; omega
    let z1 := min (m 1) (c1.1.2.1 - e1)
    let z2 := m 1 - z1
    have hz : z1 + z2 = m 1 ∧ z1 + e1 ≤ c1.1.2.1 ∧ z2 + e2 ≤ c2.1.2.1 := by dsimp [z1, z2]; omega
    let y1 := min (m 0) (c1.1.1 - (z1 + e1))
    let y2 := m 0 - y1
    have hy : y1 + y2 = m 0 ∧ y1 + z1 + e1 ≤ c1.1.1 ∧ y2 + z2 + e2 ≤ c2.1.1 := by
      dsimp [y1, y2]; omega
    let x1 := min (m 3) c1.2
    let x2 := m 3 - x1
    have hx : x1 + x2 = m 3 ∧ x1 ≤ c1.2 ∧ x2 ≤ c2.2 := by dsimp [x1, x2]; omega
    let v1 : Exponent := Finsupp.equivFunOnFinite.symm ![y1, z1, e1, x1, 0]
    let v2 : Exponent := Finsupp.equivFunOnFinite.symm ![y2, z2, e2, x2, 0]
    refine ⟨v1, ?_, v2, ?_, ?_⟩
    · change y1 + z1 + e1 ≤ c1.1.1 ∧ z1 + e1 ≤ c1.1.2.1 ∧ e1 ≤ c1.1.2.2 ∧ x1 ≤ c1.2 ∧ 0 = 0
      omega
    · change y2 + z2 + e2 ≤ c2.1.1 ∧ z2 + e2 ≤ c2.1.2.1 ∧ e2 ≤ c2.1.2.2 ∧ x2 ≤ c2.2 ∧ 0 = 0
      omega
    · ext i
      fin_cases i
      · exact hy.1
      · exact hz.1
      · exact he.1
      · exact hx.1
      · exact hm.2.2.2.2.symm

theorem support3Cap5_nsmul {c : Class3} (hc : Chamber3 c.1) (n : ℕ) :
    n • Support3Cap5 c = Support3Cap5 (scaleClass3 n c) := by
  induction n with
  | zero => simpa [scaleClass3, scaleCap3, zeroClass3, zeroCap3] using support3Cap5_zero.symm
  | succ n ih =>
    rw [succ_nsmul, ih, support3Cap5_add (chamber3_scale hc n) hc]
    rcases c with ⟨⟨d, t, u⟩, a⟩
    simp [addClass3, addCap3, scaleClass3, scaleCap3, Nat.succ_mul]

private def jetFinset3 (d t u : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (u + 1)).biUnion fun e =>
    (Finset.Icc e t).biUnion fun s =>
      (Finset.range (d - s + 1)).image fun y => (y, s - e, e)

private lemma card_jetFinset3 {d t u : ℕ} (ht : u ≤ t) (hd : t ≤ d) :
    6 * ((jetFinset3 d t u).card : ℤ) =
      ((u : ℤ) + 1) * (6 * d * t - 3 * d * u - 3 * t * t + u * u + 6 * d + 3 * t - 4 * u + 6) := by
  have hdisj1 : Set.PairwiseDisjoint (Finset.range (u + 1) : Set ℕ) fun e =>
      (Finset.Icc e t).biUnion fun s => (Finset.range (d - s + 1)).image fun y => (y, s - e, e) := by
    intro e1 _ e2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hp1 hp2
    rcases hp1 with ⟨_, _, _, _, rfl⟩
    rcases hp2 with ⟨_, _, _, _, hEq⟩
    exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
  unfold jetFinset3
  rw [Finset.card_biUnion hdisj1]
  have hinner : ∀ e ∈ Finset.range (u + 1),
      ((Finset.Icc e t).biUnion fun s => (Finset.range (d - s + 1)).image fun y => (y, s - e, e)).card =
        ∑ s ∈ Finset.Icc e t, (d - s + 1) := by
    intro e he
    have hdisj2 : Set.PairwiseDisjoint (Finset.Icc e t : Set ℕ) fun s =>
        (Finset.range (d - s + 1)).image fun y => (y, s - e, e) := by
      intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_range] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, hEq⟩
      have hsub := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      simp only [Finset.mem_coe, Finset.mem_Icc] at hs1 hs2
      exact hne (by omega)
    rw [Finset.card_biUnion hdisj2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
  rw [Finset.sum_congr rfl hinner]
  have hsum_s : ∀ t' e : ℕ, e ≤ t' → t' ≤ d →
      2 * ((∑ s ∈ Finset.Icc e t', (d - s + 1) : ℕ) : ℤ) =
        ((t' : ℤ) - e + 1) * (2 * d + 2 - t' - e) := by
    intro t' e het htd
    induction t', het using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hcast : ((d - e + 1 : ℕ) : ℤ) = (d : ℤ) - e + 1 := by omega
      rw [hcast]; ring
    | succ t0 het0 ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, mul_add, ih (by omega)]
      have hcast : ((d - (t0 + 1) + 1 : ℕ) : ℤ) = (d : ℤ) - (t0 + 1) + 1 := by omega
      rw [hcast]; push_cast; ring
  have hsum_e : ∀ u' : ℕ, u' ≤ t →
      6 * ((∑ e ∈ Finset.range (u' + 1), ∑ s ∈ Finset.Icc e t, (d - s + 1) : ℕ) : ℤ) =
        ((u' : ℤ) + 1) * (6 * d * t - 3 * d * u' - 3 * t * t + u' * u' + 6 * d + 3 * t - 4 * u' + 6) := by
    intro u' hu'
    induction u' with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      have h0 := hsum_s t 0 (Nat.zero_le t) hd
      push_cast at h0 ⊢; linarith
    | succ u0 ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
      have hstep := hsum_s t (u0 + 1) hu' hd
      push_cast at hstep ⊢; linarith
  exact hsum_e u ht

theorem card_support3Cap5_eq (c : Class3) (hc : Chamber3 c.1) :
    6 * ((Support3Cap5 c).ncard : ℤ) =
      ((c.2 : ℤ) + 1) * ((c.1.2.2 : ℤ) + 1) *
        (6 * c.1.1 * c.1.2.1 - 3 * c.1.1 * c.1.2.2 - 3 * c.1.2.1 * c.1.2.1 + c.1.2.2 * c.1.2.2 +
          6 * c.1.1 + 3 * c.1.2.1 - 4 * c.1.2.2 + 6) := by
  classical
  have hbij : (Support3Cap5 c).ncard = (jetFinset3 c.1.1 c.1.2.1 c.1.2.2).card * (c.2 + 1) := by
    let e : Support3Cap5 c ≃ jetFinset3 c.1.1 c.1.2.1 c.1.2.2 × Fin (c.2 + 1) :=
      { toFun := fun m =>
          ⟨⟨(m.1 0, m.1 1, m.1 2), by
              unfold jetFinset3
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, Finset.mem_image]
              refine ⟨m.1 2, Nat.lt_succ_of_le m.2.2.2.1, m.1 1 + m.1 2,
                ⟨Nat.le_add_left _ _, m.2.2.1⟩, m.1 0, ?_, ?_⟩
              · have := m.2.1; omega
              · simp⟩,
           ⟨m.1 3, Nat.lt_succ_of_le m.2.2.2.2.1⟩⟩
        invFun := fun p =>
          ⟨Finsupp.equivFunOnFinite.symm ![p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.2.1, 0], by
            have hp := p.1.2
            unfold jetFinset3 at hp
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, Finset.mem_image] at hp
            rcases hp with ⟨e0, he0, s0, hs0, y0, hy0, hEq⟩
            have hy : p.1.1.1 = y0 := (Prod.mk.inj hEq).1.symm
            have hz : p.1.1.2.1 = s0 - e0 := (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
            have he : p.1.1.2.2 = e0 := (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
            change p.1.1.1 + p.1.1.2.1 + p.1.1.2.2 ≤ c.1.1 ∧
              p.1.1.2.1 + p.1.1.2.2 ≤ c.1.2.1 ∧ p.1.1.2.2 ≤ c.1.2.2 ∧ p.2.1 ≤ c.2 ∧ 0 = 0
            have hx := p.2.2
            have he0' : e0 ≤ c.1.2.2 := by omega
            have hs0_lo : e0 ≤ s0 := hs0.1
            have hs0_hi : s0 ≤ c.1.2.1 := hs0.2
            have hy0' : y0 ≤ c.1.1 - s0 := by omega
            have hs0_d : s0 ≤ c.1.1 := le_trans hs0_hi hc.2
            omega⟩
        left_inv := fun m => by
          apply Subtype.ext; ext i; fin_cases i
          · rfl
          · rfl
          · rfl
          · rfl
          · exact m.2.2.2.2.2.symm
        right_inv := fun p => by
          apply Prod.ext
          · apply Subtype.ext; rfl
          · apply Fin.ext; rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_coe, Nat.card_fin]
  rw [hbij, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj := card_jetFinset3 hc.1 hc.2
  linear_combination ((c.2 : ℤ) + 1) * hj

/-! ### 3. Flat Base Change `Poly4 →+* GeoJets5` and `ext5` -/

/-- Ring homomorphism `K_X[Y, Z, E, z] →+* K_Xbar[Y, Z, E, z, w]` (`0..3 ↦ 0..3`). -/
def toGeo5 : Poly4 →+* GeoJets5 :=
  (MvPolynomial.rename Fin.castSucc).toRingHom.comp
    (MvPolynomial.map (algebraMap BaseField GeoField))

/-- Algebra projection `GeoJets5 →ₐ[GeoField] MvPolynomial (Fin 4) GeoField` sending `X 4 ↦ 0`. -/
def proj54 : GeoJets5 →ₐ[GeoField] MvPolynomial (Fin 4) GeoField :=
  MvPolynomial.aeval (Fin.lastCases 0 MvPolynomial.X)

/-- Lift an ideal of `Poly4` to `GeoJets5` by base change plus `X 4 = 0`. -/
def ext5 (I : Ideal Poly4) : Ideal GeoJets5 :=
  I.map toGeo5 ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)}

lemma proj54_toGeo5 (f : Poly4) :
    proj54 (toGeo5 f) = MvPolynomial.map (algebraMap BaseField GeoField) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [proj54, toGeo5]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [toGeo5, proj54, Fin.lastCases_castSucc]

lemma proj54_X_last : proj54 (MvPolynomial.X (4 : Fin 5)) = 0 := by
  change proj54 (MvPolynomial.X (Fin.last 4)) = 0
  rw [proj54, MvPolynomial.aeval_X, Fin.lastCases_last]

lemma proj54_rename (g : MvPolynomial (Fin 4) GeoField) :
    proj54 (MvPolynomial.rename Fin.castSucc g) = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [proj54]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    simp [proj54, Fin.lastCases_castSucc]

private lemma proj54_monomial_emb45 (m4 : Fin 4 →₀ ℕ) (c : GeoField) :
    proj54 (MvPolynomial.monomial (emb45Exp m4) c) = MvPolynomial.monomial m4 c := by
  have hren : MvPolynomial.monomial (emb45Exp m4) c =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m4 c) := by
    rw [MvPolynomial.rename_monomial]; rfl
  rw [hren, proj54_rename]

private lemma proj54_monomial_of_last_ne_zero {m : Exponent} (hm4 : m 4 ≠ 0) (c : GeoField) :
    proj54 (MvPolynomial.monomial m c) = 0 := by
  have hsplit : m = (m - Finsupp.single (4 : Fin 5) 1) + Finsupp.single (4 : Fin 5) 1 := by
    ext i
    by_cases hi : i = 4
    · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        ite_eq_right (Ne.symm hi), Nat.sub_zero, add_zero]
  have hmul : MvPolynomial.monomial m c =
      MvPolynomial.monomial (m - Finsupp.single (4 : Fin 5) 1) c * MvPolynomial.X 4 := by
    have hX4 : (MvPolynomial.X (4 : Fin 5) : GeoJets5) = MvPolynomial.monomial (Finsupp.single 4 1) 1 := rfl
    rw [hX4, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
  rw [hmul, map_mul, proj54_X_last, mul_zero]

lemma ker_proj54 : RingHom.ker proj54.toRingHom = Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hg
    have hsum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) :=
      g.support_sum_monomial_coeff.symm
    have hzero4 : ∀ m ∈ g.support, m 4 = 0 → False := by
      intro m hm hm4
      let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
      have hm_eq : emb45Exp m4 = m := by
        ext i; fin_cases i
        · exact emb45Exp_apply_castSucc m4 0
        · exact emb45Exp_apply_castSucc m4 1
        · exact emb45Exp_apply_castSucc m4 2
        · exact emb45Exp_apply_castSucc m4 3
        · change emb45Exp m4 4 = m 4; rw [emb45Exp_apply_last]; exact hm4.symm
      have hc : (proj54 g).coeff m4 = g.coeff m := by
        conv_lhs => rw [hsum]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m]
        · rw [← hm_eq, proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_left rfl, hm_eq]
        · intro k _ hkm
          by_cases hk4 : k 4 = 0
          · let k4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k 0, k 1, k 2, k 3]
            have hk_eq : emb45Exp k4 = k := by
              ext i; fin_cases i
              · exact emb45Exp_apply_castSucc k4 0
              · exact emb45Exp_apply_castSucc k4 1
              · exact emb45Exp_apply_castSucc k4 2
              · exact emb45Exp_apply_castSucc k4 3
              · change emb45Exp k4 4 = k 4; rw [emb45Exp_apply_last]; exact hk4.symm
            have hne4 : k4 ≠ m4 := fun heq => hkm (by rw [← hk_eq, ← hm_eq, heq])
            rw [← hk_eq, proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_right hne4]
          · rw [proj54_monomial_of_last_ne_zero hk4]; simp
        · intro hnot; exact (hnot hm).elim
      rw [hg] at hc
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
    rw [hsum]
    apply Ideal.sum_mem
    intro m hm
    have hm4 : 0 < m 4 := Nat.pos_of_ne_zero (hzero4 m hm)
    have hsplit_m : m = (m - Finsupp.single (4 : Fin 5) 1) + Finsupp.single (4 : Fin 5) 1 := by
      ext i; by_cases hi : i = 4
      · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          ite_eq_right (Ne.symm hi), Nat.sub_zero, add_zero]
    have hmul_m : MvPolynomial.monomial m (g.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single (4 : Fin 5) 1) (g.coeff m) * MvPolynomial.X 4 := by
      have hX4 : (MvPolynomial.X (4 : Fin 5) : GeoJets5) = MvPolynomial.monomial (Finsupp.single 4 1) 1 := rfl
      rw [hX4, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit_m]
    rw [hmul_m]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact proj54_X_last

/-- Projection characterization of `ext5 I`: `g ∈ ext5 I ↔ proj54 g ∈ I.map (MvPolynomial.map ι)`. -/
theorem mem_ext5_iff (I : Ideal Poly4) (g : GeoJets5) :
    g ∈ ext5 I ↔ proj54 g ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
  let ι := algebraMap BaseField GeoField
  constructor
  · intro hg
    refine Submodule.mem_sup.mp hg |>.elim fun a ha => ?_
    rcases ha with ⟨ha, b, hb, rfl⟩
    rw [map_add, show proj54 b = 0 from (RingHom.mem_ker.mp (ker_proj54 ▸ hb)), add_zero]
    have hle : (I.map toGeo5).map proj54.toRingHom ≤ I.map (MvPolynomial.map ι) := by
      rw [Ideal.map_map]
      have hcomp : proj54.toRingHom.comp toGeo5 = MvPolynomial.map ι := by
        apply MvPolynomial.ringHom_ext
        · intro c; exact proj54_toGeo5 (MvPolynomial.C c)
        · intro i; exact proj54_toGeo5 (MvPolynomial.X i)
      rw [hcomp]
    exact hle (Ideal.mem_map_of_mem proj54.toRingHom ha)
  · intro hproj
    have hker : g - MvPolynomial.rename Fin.castSucc (proj54 g) ∈
        Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
      rw [← ker_proj54, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, proj54_rename, sub_self]
    have hren : MvPolynomial.rename Fin.castSucc (proj54 g) ∈ I.map toGeo5 := by
      have hle : (I.map (MvPolynomial.map ι)).map (MvPolynomial.rename Fin.castSucc).toRingHom ≤
          I.map toGeo5 := by
        rw [Ideal.map_map]; rfl
      exact hle (Ideal.mem_map_of_mem _ hproj)
    have hsum : g = MvPolynomial.rename Fin.castSucc (proj54 g) +
        (g - MvPolynomial.rename Fin.castSucc (proj54 g)) := by ring
    rw [hsum]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hren) (Ideal.mem_sup_right hker)

/-- Coordinate extraction along a `BaseField`-basis of `GeoField` on `MvPolynomial (Fin 4) GeoField`. -/
private noncomputable def basisCoord {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) : MvPolynomial (Fin 4) GeoField →ₗ[BaseField] Poly4 where
  toFun p := ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) α)
  map_add' p q := by
    classical
    ext m
    have hc : ∀ r : MvPolynomial (Fin 4) GeoField,
        (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
          b.repr (r.coeff m) α := by
      intro r
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
    have hadd_pq : (p + q).coeff m = p.coeff m + q.coeff m := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    change (∑ k ∈ (p + q).support, MvPolynomial.monomial k (b.repr ((p + q).coeff k) α)).coeff m =
      ((∑ k ∈ p.support, MvPolynomial.monomial k (b.repr (p.coeff k) α)) +
        ∑ k ∈ q.support, MvPolynomial.monomial k (b.repr (q.coeff k) α)).coeff m
    rw [hc (p + q), hadd_pq, map_add, Finsupp.add_apply, ← hc p, ← hc q, ← Finsupp.add_apply,
      ← AddMonoidAlgebra.coeff_add]
  map_smul' c p := by
    classical
    ext m
    have hc : ∀ r : MvPolynomial (Fin 4) GeoField,
        (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
          b.repr (r.coeff m) α := by
      intro r
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
    change (∑ k ∈ (c • p).support, MvPolynomial.monomial k (b.repr ((c • p).coeff k) α)).coeff m =
      (c • ∑ k ∈ p.support, MvPolynomial.monomial k (b.repr (p.coeff k) α)).coeff m
    rw [hc (c • p), MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, hc p, map_smul,
      Finsupp.smul_apply]

private lemma basisCoord_coeff {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 4) GeoField) (m : Fin 4 →₀ ℕ) :
    (basisCoord b α p).coeff m = b.repr (p.coeff m) α := by
  classical
  simp only [basisCoord, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]

private lemma basisCoord_mul_map {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 4) GeoField) (a : Poly4) :
    basisCoord b α (p * MvPolynomial.map (algebraMap BaseField GeoField) a) =
      basisCoord b α p * a := by
  classical
  ext m
  rw [basisCoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [MvPolynomial.coeff_map, mul_comm (p.coeff xy.1), ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm, basisCoord_coeff]

private lemma basisCoord_reconstruct {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (p : MvPolynomial (Fin 4) GeoField) :
    ∃ S : Finset ιB,
      p = ∑ α ∈ S, MvPolynomial.C (b α) *
        MvPolynomial.map (algebraMap BaseField GeoField) (basisCoord b α p) := by
  classical
  let S : Finset ιB := p.support.biUnion fun m => (b.repr (p.coeff m)).support
  refine ⟨S, ?_⟩
  ext m
  rw [MvPolynomial.coeff_sum]
  have hsum : ∑ α ∈ S, (MvPolynomial.C (b α) *
      MvPolynomial.map (algebraMap BaseField GeoField) (basisCoord b α p)).coeff m =
      ∑ α ∈ S, (b.repr (p.coeff m) α) • b α := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, basisCoord_coeff,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  by_cases hm : m ∈ p.support
  · have hsub : (b.repr (p.coeff m)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun m => (b.repr (p.coeff m)).support) hm
    rw [← Finset.sum_subset hsub (fun α _ hα => by
      rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
    have hrep := b.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    exact hrep.symm
  · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0, map_zero]
    simp

theorem mem_map_iff_basisCoord {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (I : Ideal Poly4) (p : MvPolynomial (Fin 4) GeoField) :
    p ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) ↔
      ∀ α, basisCoord b α p ∈ I := by
  let ι := algebraMap BaseField GeoField
  let Jb : Ideal (MvPolynomial (Fin 4) GeoField) :=
    { carrier := {q | ∀ α, basisCoord b α q ∈ I}
      add_mem' := fun {x y} hx hy α => by rw [map_add]; exact I.add_mem (hx α) (hy α)
      zero_mem' := fun α => by simp [map_zero]
      smul_mem' := fun g {x} hx α => by
        obtain ⟨S, hS⟩ := basisCoord_reconstruct b x
        have hmul : g * x = ∑ β ∈ S, (g * MvPolynomial.C (b β)) *
            MvPolynomial.map ι (basisCoord b β x) := by
          conv_lhs => rw [hS]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
        change basisCoord b α (g * x) ∈ I
        rw [hmul, map_sum]
        refine I.sum_mem fun β _ => ?_
        rw [basisCoord_mul_map]
        exact I.mul_mem_left _ (hx β) }
  constructor
  · intro hp
    have hle : I.map (MvPolynomial.map ι) ≤ Jb := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf α
      have h1 := basisCoord_mul_map b α 1 f
      rw [one_mul] at h1
      change basisCoord b α (MvPolynomial.map ι f) ∈ I
      rw [h1]
      exact I.mul_mem_left _ hf
    exact hle hp
  · intro hα
    obtain ⟨S, hS⟩ := basisCoord_reconstruct b p
    rw [hS]
    refine Ideal.sum_mem _ fun α _ => ?_
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hα α))

theorem mem_ext5_toGeo5_iff (I : Ideal Poly4) (f : Poly4) :
    toGeo5 f ∈ ext5 I ↔ f ∈ I := by
  rw [mem_ext5_iff, proj54_toGeo5]
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  rw [mem_map_iff_basisCoord b]
  constructor
  · intro h
    have h1ne : (1 : GeoField) ≠ 0 := one_ne_zero
    have hsupp : (b.repr 1).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply h1ne
      have hrep := b.linearCombination_repr (1 : GeoField)
      rw [Finsupp.linearCombination_apply, Finsupp.sum, hempty, Finset.sum_empty] at hrep
      exact hrep.symm
    obtain ⟨α, hα⟩ := hsupp
    have hc : b.repr 1 α ≠ 0 := Finsupp.mem_support_iff.mp hα
    have hmem := h α
    have h1 := basisCoord_mul_map b α 1 f
    rw [one_mul] at h1
    rw [h1] at hmem
    have hbase : basisCoord b α (1 : MvPolynomial (Fin 4) GeoField) = MvPolynomial.C (b.repr 1 α) := by
      ext m
      rw [basisCoord_coeff, MvPolynomial.coeff_one, MvPolynomial.coeff_C]
      split_ifs <;> simp
    rw [hbase] at hmem
    have hinv : MvPolynomial.C (b.repr 1 α)⁻¹ * (MvPolynomial.C (b.repr 1 α) * f) = f := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [← hinv]
    exact I.mul_mem_left _ hmem
  · intro hf α
    have h1 := basisCoord_mul_map b α 1 f
    rw [one_mul] at h1
    rw [h1]
    exact I.mul_mem_left _ hf

theorem ext5_colon {J Q : Ideal Poly4} {a : Poly4} (ha : ∀ x : Poly4, x * a ∈ J ↔ x ∈ Q) :
    ∀ x : GeoJets5, x * toGeo5 a ∈ ext5 J ↔ x ∈ ext5 Q := by
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  intro x
  rw [mem_ext5_iff, mem_ext5_iff, map_mul, proj54_toGeo5, mem_map_iff_basisCoord b,
    mem_map_iff_basisCoord b]
  refine forall_congr' fun α => ?_
  rw [basisCoord_mul_map, ha]

theorem ext5_isLeftRegular {P : Ideal Poly4} {D : Poly4}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    IsLeftRegular (Ideal.Quotient.mk (ext5 P) (toGeo5 D)) := by
  have ha : ∀ x : Poly4, x * D ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro h
      have h0 : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x = 0 := by
        rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact h
      have hmul : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x =
          Ideal.Quotient.mk P D * 0 := by rw [h0, mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg hmul)
    · intro hx; exact P.mul_mem_right D hx
  intro y1 y2 hy
  obtain ⟨x1, rfl⟩ := Ideal.Quotient.mk_surjective y1
  obtain ⟨x2, rfl⟩ := Ideal.Quotient.mk_surjective y2
  have hsub : (x1 - x2) * toGeo5 D ∈ ext5 P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_comm]
    change Ideal.Quotient.mk (ext5 P) (toGeo5 D) *
        (Ideal.Quotient.mk (ext5 P) x1 - Ideal.Quotient.mk (ext5 P) x2) = 0
    rw [mul_sub, sub_eq_zero]
    exact hy
  have hmem := (ext5_colon ha (x1 - x2)).mp hsub
  exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

theorem ext5_sup_span (P : Ideal Poly4) (D : Poly4) :
    ext5 (P ⊔ Ideal.span {D}) = sectionIdeal (ext5 P) (toGeo5 D) := by
  unfold ext5 sectionIdeal
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  ac_rfl

theorem ext5_bot : ext5 (⊥ : Ideal Poly4) = Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
  simp [ext5]

/-- Base-change invariance of finite-dimensional subspace quotient finrank (`BaseField ↪ GeoField`). -/
private lemma finrank_quotient_restrictSupport_baseChange (I : Ideal Poly4)
    (T : Set (Fin 4 →₀ ℕ)) [Finite T] :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map
        (Ideal.Quotient.mkₐ GeoField (I.map (MvPolynomial.map (algebraMap BaseField GeoField)))).toLinearMap) =
    Module.finrank BaseField
      ((MvPolynomial.restrictSupport BaseField T).map
        (Ideal.Quotient.mkₐ BaseField I).toLinearMap) := by
  classical
  let ι := algebraMap BaseField GeoField
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  let V := MvPolynomial.restrictSupport BaseField T
  let Vg := MvPolynomial.restrictSupport GeoField T
  let W : Submodule BaseField V :=
    Submodule.comap V.subtype (I.restrictScalars BaseField)
  obtain ⟨C, hC⟩ := @Submodule.exists_isCompl BaseField V _ _ _ W
  let qK : V →ₗ[BaseField] (Poly4 ⧸ I) :=
    (Ideal.Quotient.mkₐ BaseField I).toLinearMap.comp V.subtype
  have hkerK : LinearMap.ker qK = W := by
    ext x
    simp [qK, W, Ideal.Quotient.eq_zero_iff_mem]
  have hinjC : Function.Injective (qK.domRestrict C) := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ LinearMap.ker qK := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hxy
    rw [hkerK] at hsub
    have hbot : x.1 - y.1 ∈ W ⊓ C := ⟨hsub, C.sub_mem x.2 y.2⟩
    rw [hC.inf_eq_bot] at hbot
    exact Subtype.ext (sub_eq_zero.mp hbot)
  have hfinV : Module.Finite BaseField V := by
    let bV := MvPolynomial.basisRestrictSupport BaseField T
    exact Module.Finite.of_basis bV
  have : Module.Finite BaseField C := Module.Finite.of_injective C.subtype Subtype.val_injective
  let eC := Module.Basis.ofVectorSpace BaseField C
  have hdimK : Module.finrank BaseField (V.map (Ideal.Quotient.mkₐ BaseField I).toLinearMap) =
      Module.finrank BaseField C := by
    have hrange : LinearMap.range (qK.domRestrict C) =
        V.map (Ideal.Quotient.mkₐ BaseField I).toLinearMap := by
      ext y
      constructor
      · rintro ⟨⟨c, hc⟩, rfl⟩
        exact ⟨c.1, c.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' : (⟨x, hx⟩ : V) ∈ W ⊔ C := by rw [hC.sup_eq_top]; trivial
        obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp hx'
        refine ⟨⟨c, hc⟩, ?_⟩
        change qK c = qK ⟨x, hx⟩
        rw [← hwc, map_add, show qK w = 0 from LinearMap.mem_ker.mp (hkerK ▸ hw), zero_add]
    rw [← hrange]
    exact (LinearEquiv.ofInjective (qK.domRestrict C) hinjC).finrank_eq.symm
  let Ig := I.map (MvPolynomial.map ι)
  let Qtarget := Vg.map (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap
  let img (j : Module.Basis.ofVectorSpaceIndex BaseField C) : Qtarget :=
    ⟨Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC j).1.1),
      ⟨MvPolynomial.map ι (eC j).1.1, by
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        exact ((MvPolynomial.mem_restrictSupport_iff BaseField).mp (eC j).1.2)
          (MvPolynomial.support_map_subset ι _ hm), rfl⟩⟩
  have hli : LinearIndependent GeoField img := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hmem : (∑ i ∈ s, MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1) ∈ Ig := by
      have h0 : Ideal.Quotient.mk Ig (∑ i ∈ s, MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1) = 0 := by
        have hval := congrArg Subtype.val hsum
        rw [Submodule.coe_sum] at hval
        simp only [SetLike.val_smul, img, Algebra.smul_def, ZeroMemClass.coe_zero] at hval
        rw [map_sum]
        convert hval using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]; rfl
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [mem_map_iff_basisCoord b] at hmem
    have hcoord : ∀ α, (∑ i ∈ s, b.repr (g i) α • (eC i).1.1) ∈ I := by
      intro α
      have hα := hmem α
      rw [map_sum] at hα
      have heq : (∑ i ∈ s, basisCoord b α (MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1)) =
          ∑ i ∈ s, b.repr (g i) α • (eC i).1.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [basisCoord_mul_map]
        have hC : basisCoord b α (MvPolynomial.C (g i)) = MvPolynomial.C (b.repr (g i) α) := by
          ext m; rw [basisCoord_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs <;> simp
        rw [hC, MvPolynomial.smul_eq_C_mul]
      rwa [heq] at hα
    have hzero_α : ∀ α, b.repr (g j) α = 0 := by
      intro α
      have hW : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1,
          V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ W := hcoord α
      have hCmem : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1,
          V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ C := by
        have : (∑ i ∈ s, b.repr (g i) α • (eC i).1 : V) ∈ C :=
          C.sum_mem fun i _ => C.smul_mem _ (eC i).2
        convert this using 1
        apply Subtype.ext; simp
      have hbot : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1,
          V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ W ⊓ C := ⟨hW, hCmem⟩
      rw [hC.inf_eq_bot] at hbot
      have hsumC : ∑ i ∈ s, b.repr (g i) α • eC i = 0 := by
        apply Subtype.ext; apply Subtype.ext
        simpa using congrArg Subtype.val hbot
      exact (linearIndependent_iff'.mp eC.linearIndependent s (fun i => b.repr (g i) α) hsumC) j hj
    have hrep := b.linearCombination_repr (g j)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    rw [← hrep]
    exact Finset.sum_eq_zero fun α _ => by rw [hzero_α α, zero_smul]
  have hsp : ⊤ ≤ Submodule.span GeoField (Set.range img) := by
    rintro ⟨y, ⟨p, hp, rfl⟩⟩ _
    obtain ⟨S, hS⟩ := basisCoord_reconstruct b p
    have hcoord_mem : ∀ α ∈ S, basisCoord b α p ∈ V := by
      intro α _
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, basisCoord_coeff] at hm
      have hpm : p.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero, Finsupp.zero_apply])
      exact ((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp))
        (MvPolynomial.mem_support_iff.mpr hpm)
    have hdecomp : ∀ α (hα : α ∈ S),
        ∃ (w : Poly4) (f : Module.Basis.ofVectorSpaceIndex BaseField C →₀ BaseField),
          w ∈ I ∧ basisCoord b α p = w + ∑ i ∈ f.support, f i • (eC i).1.1 := by
      intro α hα
      have hv : (⟨basisCoord b α p, hcoord_mem α hα⟩ : V) ∈ W ⊔ C := by
        rw [hC.sup_eq_top]; trivial
      obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp hv
      refine ⟨w.1, eC.repr ⟨c, hc⟩, hw, ?_⟩
      have hc_eq : c = (∑ i ∈ (eC.repr ⟨c, hc⟩).support, (eC.repr ⟨c, hc⟩ i) • eC i).1 := by
        have hrep := eC.linearCombination_repr ⟨c, hc⟩
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
        exact congrArg Subtype.val hrep.symm
      have hval : basisCoord b α p = w.1 + c.1 := (congrArg Subtype.val hwc).symm
      rw [hval]
      conv_lhs => rw [hc_eq]
      simp only [Submodule.coe_sum, SetLike.val_smul]
    choose w_of f_of hw_of hdecomp_eq using hdecomp
    have hmk_eq : (⟨(Ideal.Quotient.mkₐ GeoField Ig).toLinearMap p, ⟨p, hp, rfl⟩⟩ : Qtarget) =
        ∑ α ∈ S.attach, ∑ i ∈ (f_of α.1 α.2).support,
          (b α.1 * ι (f_of α.1 α.2 i)) • img i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_sum, SetLike.val_smul]
      change Ideal.Quotient.mk Ig p =
        ∑ α ∈ S.attach, ∑ i ∈ (f_of α.1 α.2).support,
          (b α.1 * ι (f_of α.1 α.2 i)) • Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC i).1.1)
      conv_lhs => rw [hS]
      rw [map_sum, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hdecomp_eq α.1 α.2, map_add, mul_add, map_add,
        show Ideal.Quotient.mk Ig (MvPolynomial.C (b α.1) * MvPolynomial.map ι (w_of α.1 α.2)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hw_of α.1 α.2))),
        zero_add, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.map_C, map_mul,
        ← mul_assoc, ← map_mul (Ideal.Quotient.mk Ig), ← map_mul MvPolynomial.C]
      exact (Algebra.smul_def (R := GeoField) (A := MvPolynomial (Fin 4) GeoField ⧸ Ig)
        (b α.1 * ι (f_of α.1 α.2 i)) _).symm
    rw [hmk_eq]
    refine Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bTarget := Module.Basis.mk hli hsp
  rw [hdimK, Module.finrank_eq_card_basis bTarget, Module.finrank_eq_card_basis eC]

private lemma quotient_image_finrank_gen {F R S : Type*} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] (V : Submodule F R) (I : Ideal R) (J : Ideal S)
    (φ : R →ₐ[F] S) (hle : I ≤ J.comap φ) (hmem : ∀ x ∈ V, φ x ∈ J → x ∈ I) :
    Module.finrank F (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) =
    Module.finrank F ((V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap) := by
  let ψ : (R ⧸ I) →ₐ[F] (S ⧸ J) := Ideal.quotientMapₐ J φ hle
  have hmap : (V.map (Ideal.Quotient.mkₐ F I).toLinearMap).map ψ.toLinearMap =
      (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
    ext y; simp [Submodule.mem_map, ψ]
  rw [← hmap]
  have hinj : Function.Injective (ψ.toLinearMap.domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap)) := by
    rintro ⟨_, ⟨x1, hx1, rfl⟩⟩ ⟨_, ⟨x2, hx2, rfl⟩⟩ heq
    apply Subtype.ext
    change Ideal.Quotient.mk I x1 = Ideal.Quotient.mk I x2
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    apply hmem (x1 - x2) (V.sub_mem hx1 hx2)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
    exact heq
  rw [← LinearMap.range_domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) ψ.toLinearMap]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq

theorem affineHilbertFunction_ext5_eq (I : Ideal Poly4) (S : Set (Fin 4 →₀ ℕ)) [Finite S]
    (h0 : (0 : Fin 4 →₀ ℕ) ∈ S) (N : ℕ) :
    MvPolynomial.affineHilbertFunction
      ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S))) N =
    MvPolynomial.affineHilbertFunction
      (I.comap (MvPolynomial.monomialMap BaseField S)) N := by
  classical
  let ι := algebraMap BaseField GeoField
  have hS5_0 : (0 : Exponent) ∈ emb45Exp '' S := ⟨0, h0, emb45Exp_zero⟩
  have himg_nsmul : N • (emb45Exp '' S) = emb45Exp '' (N • S) := by
    induction N with
    | zero =>
      ext m
      simp only [zero_smul, Set.mem_zero, Set.mem_image]
      constructor
      · rintro rfl; exact ⟨0, rfl, emb45Exp_zero⟩
      · rintro ⟨a, rfl, rfl⟩; exact emb45Exp_zero
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      ext m
      constructor
      · rintro ⟨a, ⟨a4, ha4, rfl⟩, b, ⟨b4, hb4, rfl⟩, rfl⟩
        exact ⟨a4 + b4, Set.add_mem_add ha4 hb4, emb45Exp_add a4 b4⟩
      · rintro ⟨c4, ⟨a4, ha4, b4, hb4, rfl⟩, rfl⟩
        exact ⟨emb45Exp a4, ⟨a4, ha4, rfl⟩, emb45Exp b4, ⟨b4, hb4, rfl⟩, (emb45Exp_add a4 b4).symm⟩
  -- Compare both sides to `finrank (restrictSupport (N • S) mod I)` via `quotient_image_finrank_gen`!
  have hRHS := quotient_image_finrank_gen
    (MvPolynomial.restrictTotalDegree S BaseField N)
    (I.comap (MvPolynomial.monomialMap BaseField S)) I
    (MvPolynomial.monomialMap BaseField S) le_rfl (fun _ _ h => h)
  have hLHS := quotient_image_finrank_gen
    (MvPolynomial.restrictTotalDegree (emb45Exp '' S) GeoField N)
    ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S))) (ext5 I)
    (MvPolynomial.monomialMap GeoField (emb45Exp '' S)) le_rfl (fun _ _ h => h)
  have haffK : (MvPolynomial.restrictTotalDegree S BaseField N).map
      (MvPolynomial.monomialMap BaseField S).toLinearMap =
      MvPolynomial.restrictSupport BaseField (N • S) := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0
        (MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mp hp)
    · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      -- Every `m ∈ N • S` is a sum of `N` elements of `S`
      have hex : ∀ (k : ℕ) {m : Fin 4 →₀ ℕ}, m ∈ k • S →
          ∃ p : MvPolynomial S BaseField, p.totalDegree ≤ k ∧
            MvPolynomial.monomialMap BaseField S p = MvPolynomial.monomial m 1 := by
        intro k
        induction k with
        | zero =>
          intro m hm; simp only [zero_smul, Set.mem_zero] at hm; subst hm
          exact ⟨1, by simp, by simp⟩
        | succ k ih =>
          intro m hm
          rw [succ_nsmul] at hm
          rcases hm with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨p, hp, hmp⟩ := ih ha
          refine ⟨p * MvPolynomial.X ⟨b, hb⟩, ?_, ?_⟩
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
          · rw [map_mul, hmp, MvPolynomial.monomialMap_X, MvPolynomial.monomial_mul_monomial, mul_one]
      obtain ⟨p, hp, hmp⟩ := hex N hm
      exact ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp, hmp⟩
  have haffG : (MvPolynomial.restrictTotalDegree (emb45Exp '' S) GeoField N).map
      (MvPolynomial.monomialMap GeoField (emb45Exp '' S)).toLinearMap =
      MvPolynomial.restrictSupport GeoField (N • (emb45Exp '' S)) :=
    K1_13_6_2_4_1_2.affine_image (emb45Exp '' S) hS5_0 N
  change Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (emb45Exp '' S) GeoField N).map
        (Ideal.Quotient.mkₐ GeoField ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S)))).toLinearMap) =
    Module.finrank BaseField
      ((MvPolynomial.restrictTotalDegree S BaseField N).map
        (Ideal.Quotient.mkₐ BaseField (I.comap (MvPolynomial.monomialMap BaseField S))).toLinearMap)
  rw [hLHS, hRHS, haffG, haffK, himg_nsmul]
  -- Now map `GeoJets5 ⧸ ext5 I ≃ₐ[GeoField] MvPolynomial (Fin 4) GeoField ⧸ I.map (map ι)` via `proj54`!
  let Ig := I.map (MvPolynomial.map ι)
  let eqv : (GeoJets5 ⧸ ext5 I) ≃ₗ[GeoField] (MvPolynomial (Fin 4) GeoField ⧸ Ig) :=
    LinearEquiv.ofBijective
      (Ideal.Quotient.liftₐ (ext5 I) ((Ideal.Quotient.mkₐ GeoField Ig).comp proj54) (fun g hg => by
        change Ideal.Quotient.mk Ig (proj54 g) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ext5_iff I g).mp hg))).toLinearMap
      ⟨by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hsub : proj54 (a - b) ∈ Ig := by
          rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          exact hxy
        exact sub_eq_zero.mp (by
          rw [← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ext5_iff I (a - b)).mpr hsub)),
       by
        intro y
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨Ideal.Quotient.mk (ext5 I) (MvPolynomial.rename Fin.castSucc q), ?_⟩
        change Ideal.Quotient.mk Ig (proj54 (MvPolynomial.rename Fin.castSucc q)) = Ideal.Quotient.mk Ig q
        rw [proj54_rename]⟩
  have hmap_eq : ((MvPolynomial.restrictSupport GeoField (emb45Exp '' (N • S))).map
      (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap).map eqv.toLinearMap =
      (MvPolynomial.restrictSupport GeoField (N • S)).map
        (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨proj54 p, ?_, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff] at hp ⊢
      intro m4 hm4
      have hc : (proj54 p).coeff m4 = p.coeff (emb45Exp m4) := by
        have hsum := p.support_sum_monomial_coeff
        conv_lhs => rw [← hsum, map_sum, MvPolynomial.coeff_sum]
        by_cases hmem : emb45Exp m4 ∈ p.support
        · rw [Finset.sum_eq_single (emb45Exp m4)]
          · rw [proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro k hk hkne
            obtain ⟨k4, _, rfl⟩ := hp hk
            have hne4 : k4 ≠ m4 := fun h => hkne (congrArg emb45Exp h)
            rw [proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_right hne4]
          · intro hnot; exact (hnot hmem).elim
        · have h0 : p.coeff (emb45Exp m4) = 0 := MvPolynomial.notMem_support_iff.mp hmem
          rw [h0]
          apply Finset.sum_eq_zero
          intro k hk
          obtain ⟨k4, _, rfl⟩ := hp hk
          have hne4 : k4 ≠ m4 := fun h => hmem (h ▸ hk)
          rw [proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_right hne4]
      have hne : p.coeff (emb45Exp m4) ≠ 0 := by
        rw [← hc]; exact MvPolynomial.mem_support_iff.mp hm4
      obtain ⟨k4, hk4, hEq⟩ := hp (MvPolynomial.mem_support_iff.mpr hne)
      exact (emb45Exp.injective hEq) ▸ hk4
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Ideal.Quotient.mk (ext5 I) (MvPolynomial.rename Fin.castSucc q),
        ⟨MvPolynomial.rename Fin.castSucc q, ?_, rfl⟩, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff] at hq ⊢
        intro m hm
        rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
        obtain ⟨m4, hm4, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨m4, hq hm4, rfl⟩
      · change Ideal.Quotient.mk Ig (proj54 (MvPolynomial.rename Fin.castSucc q)) = Ideal.Quotient.mk Ig q
        rw [proj54_rename]
  have hfin_eq : Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField (emb45Exp '' (N • S))).map
        (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) =
      Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (N • S)).map
          (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap) := by
    rw [← hmap_eq]
    exact (Submodule.equivMapOfInjective eqv.toLinearMap eqv.injective _).finrank_eq
  rw [hfin_eq]
  have hfinNS : (N • S).Finite := by
    have hstep : ∀ k : ℕ, (k • S).Finite := fun k => by
      induction k with
      | zero => simp
      | succ n ih => rw [succ_nsmul]; exact ih.add (Set.toFinite S)
    exact hstep N
  have : Finite ↑(N • S) := hfinNS.to_subtype
  exact finrank_quotient_restrictSupport_baseChange I (N • S)

theorem affineHilbertPolynomial_ext5_eq (I : Ideal Poly4) (S : Set (Fin 4 →₀ ℕ)) [Finite S]
    (h0 : (0 : Fin 4 →₀ ℕ) ∈ S) :
    MvPolynomial.affineHilbertPolynomial
      ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S))) =
    MvPolynomial.affineHilbertPolynomial
      (I.comap (MvPolynomial.monomialMap BaseField S)) := by
  obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial
    (I.comap (MvPolynomial.monomialMap BaseField S))
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hN0 N hN, affineHilbertFunction_ext5_eq I S h0 N]

/-! ### 4. Three-Cap Family in `Low48BentCycle`, Ambient `I3`, `Poly4` Cycle Bounds, and `curveDeg` -/

/-- The last-slot coordinate set `{0, e_4}` in `Fin 5 →₀ ℕ`. -/
def lastSlotSet : Set Exponent := {0, Finsupp.single (4 : Fin 5) 1}

lemma lastSlotSet_finite : lastSlotSet.Finite :=
  (Set.finite_singleton _).union (Set.finite_singleton _)

instance instFiniteLastSlotSet : Finite lastSlotSet := lastSlotSet_finite.to_subtype

lemma lastSlotSet_nsmul_finite (k : ℕ) : (k • lastSlotSet).Finite := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact ih.add lastSlotSet_finite

instance instFiniteSupport3Cap5AddLast (c : Class3) (k : ℕ) :
    Finite (Support3Cap5 c + k • lastSlotSet) :=
  ((support3Cap5_finite c).add (lastSlotSet_nsmul_finite k)).to_subtype

lemma zero_mem_nsmul_lastSlotSet (k : ℕ) : (0 : Exponent) ∈ k • lastSlotSet := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    have h0 : (0 : Exponent) ∈ lastSlotSet := Or.inl rfl
    simpa only [add_zero] using Set.add_mem_add ih h0

/-- 5-slot `Low48BentCycle.Family` built from four 3-cap classes `cs : Fin 4 → Class3`
(doubled on slots `0..3` so `D` and `D^2` both fit `family3 cs i`) plus `{0, e_4}` on slot `4`. -/
def family3 (cs : Fin 4 → Class3) : Family :=
  Fin.lastCases lastSlotSet (fun i => Support3Cap5 (scaleClass3 2 (cs i)))

@[simp] lemma family3_castSucc (cs : Fin 4 → Class3) (i : Fin 4) :
    family3 cs i.castSucc = Support3Cap5 (scaleClass3 2 (cs i)) := by
  simp [family3]

@[simp] lemma family3_last (cs : Fin 4 → Class3) :
    family3 cs (Fin.last 4) = lastSlotSet :=
  Fin.lastCases_last

instance instFiniteFamily3 (cs : Fin 4 → Class3) (i : Fin 5) : Finite (family3 cs i) := by
  refine Fin.lastCases ?_ ?_ i
  · rw [family3_last]; infer_instance
  · intro j; rw [family3_castSucc]; infer_instance

theorem zero_mem_family3 (cs : Fin 4 → Class3) (i : Fin 5) : (0 : Exponent) ∈ family3 cs i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [family3_last]; exact Or.inl rfl
  · intro j; rw [family3_castSucc]; exact zero_mem_support3Cap5 _

/-- Admissibility condition for `family3 cs` to cover all 5 coordinates. -/
def CoversCoords (cs : Fin 4 → Class3) : Prop :=
  (∃ i : Fin 4, 1 ≤ (cs i).1.1) ∧
  (∃ i : Fin 4, 1 ≤ (cs i).1.2.1 ∧ 1 ≤ (cs i).1.1) ∧
  (∃ i : Fin 4, 1 ≤ (cs i).1.2.2 ∧ 1 ≤ (cs i).1.2.1 ∧ 1 ≤ (cs i).1.1) ∧
  (∃ i : Fin 4, 1 ≤ (cs i).2)

theorem coversCoords_of_unit {cs : Fin 4 → Class3} {i : Fin 4}
    (h : leClass3 unitClass3 (cs i)) : CoversCoords cs :=
  ⟨⟨i, h.1.1⟩, ⟨i, h.1.2.1, h.1.1⟩, ⟨i, h.1.2.2, h.1.2.1, h.1.1⟩, ⟨i, h.2⟩⟩

theorem coords_family3 {cs : Fin 4 → Class3} (hc : CoversCoords cs) :
    ∀ v : Fin 5, ∃ i : Fin 5, Finsupp.single v 1 ∈ family3 cs i := by
  intro v
  fin_cases v
  · obtain ⟨i, hi⟩ := hc.1
    refine ⟨i.castSucc, ?_⟩
    rw [family3_castSucc]
    simp only [Support3Cap5, scaleClass3, scaleCap3, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · obtain ⟨i, ht, hd⟩ := hc.2.1
    refine ⟨i.castSucc, ?_⟩
    rw [family3_castSucc]
    simp only [Support3Cap5, scaleClass3, scaleCap3, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · obtain ⟨i, hu, ht, hd⟩ := hc.2.2.1
    refine ⟨i.castSucc, ?_⟩
    rw [family3_castSucc]
    simp only [Support3Cap5, scaleClass3, scaleCap3, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · obtain ⟨i, ha⟩ := hc.2.2.2
    refine ⟨i.castSucc, ?_⟩
    rw [family3_castSucc]
    simp only [Support3Cap5, scaleClass3, scaleCap3, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · refine ⟨Fin.last 4, ?_⟩
    rw [family3_last]
    exact Or.inr rfl

/-- Three-cap mixed degree of a `Poly4` ideal `I` against `cs : Fin 4 → Class3` on slot set `S`. -/
def mixedDeg3 (cs : Fin 4 → Class3) (I : Ideal Poly4) (S : Finset (Fin 4)) : ℚ :=
  mixedDegree (family3 cs) (ext5 I) (S.image Fin.castSucc)

/-- Support membership `D.support ⊆ Support3Cap c` gives both `D` and `D^2` inside `family3 cs i`. -/
def HasCap3 (c : Class3) (D : Poly4) : Prop :=
  ∀ m ∈ D.support, m ∈ Support3Cap c.1.1 c.1.2.1 c.1.2.2 c.2

lemma toGeo5_support_mem_family3 {cs : Fin 4 → Class3} {i : Fin 4} {D : Poly4}
    (hD : HasCap3 (cs i) D) :
    (∀ m ∈ (toGeo5 D).support, m ∈ family3 cs i.castSucc) ∧
    (∀ m ∈ ((toGeo5 D) ^ 2).support, m ∈ family3 cs i.castSucc) := by
  have h1 : ∀ m ∈ (toGeo5 D).support, m ∈ Support3Cap5 (cs i) := by
    intro m hm
    have hm' : m ∈ (MvPolynomial.rename Fin.castSucc
        (MvPolynomial.map (algebraMap BaseField GeoField) D)).support := hm
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm'
    obtain ⟨m4, hm4, rfl⟩ := Finset.mem_image.mp hm'
    have hm4D := MvPolynomial.support_map_subset (algebraMap BaseField GeoField) D hm4
    rw [support3Cap5_eq_image]
    exact ⟨m4, hD m4 hm4D, rfl⟩
  have hle : leClass3 (cs i) (scaleClass3 2 (cs i)) := by
    rcases cs i with ⟨⟨d, t, u⟩, a⟩
    unfold leClass3 leCap3 scaleClass3 scaleCap3; dsimp only; omega
  refine ⟨fun m hm => by rw [family3_castSucc]; exact support3Cap5_mono hle (h1 m hm), ?_⟩
  intro m hm
  rw [family3_castSucc]
  rw [pow_two] at hm
  have hmul := MvPolynomial.support_mul (toGeo5 D) (toGeo5 D) hm
  rw [Finset.mem_add] at hmul
  obtain ⟨a, ha, b, hb, rfl⟩ := hmul
  have ha' := h1 a ha
  have hb' := h1 b hb
  simp only [Support3Cap5, scaleClass3, scaleCap3, Set.mem_ofPred_eq, Finsupp.add_apply] at ha' hb' ⊢
  omega

/-- Sum of `t i • cs i` over `Fin 4`. -/
def sumClass3 (cs : Fin 4 → Class3) (t : Fin 4 → ℕ) : Class3 :=
  ((∑ i : Fin 4, t i * (cs i).1.1,
    ∑ i : Fin 4, t i * (cs i).1.2.1,
    ∑ i : Fin 4, t i * (cs i).1.2.2),
   ∑ i : Fin 4, t i * (cs i).2)

lemma chamber3_sumClass3 {cs : Fin 4 → Class3} (hc : ∀ i, Chamber3 (cs i).1) (t : Fin 4 → ℕ) :
    Chamber3 (sumClass3 cs t).1 := by
  unfold Chamber3 sumClass3
  dsimp only
  refine ⟨Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hc i).1,
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hc i).2⟩

private lemma finset_sum_mem_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Exponent} {S : ι → Set Exponent} (h : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma diagonalExponents_family3 (cs : Fin 4 → Class3) (hc : ∀ i, Chamber3 (cs i).1)
    (t : Grade) :
    diagonalExponents (family3 cs) t =
      Support3Cap5 (scaleClass3 2 (sumClass3 cs (fun i => t i.castSucc))) +
        (t (Fin.last 4)) • lastSlotSet := by
  classical
  have hsum4 : ∀ (s : Finset (Fin 4)),
      (∑ i ∈ s, (t i.castSucc) • Support3Cap5 (scaleClass3 2 (cs i))) =
        Support3Cap5 (scaleClass3 2
          ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2),
           ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [scaleClass3, scaleCap3, zeroClass3, zeroCap3] using support3Cap5_zero.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, support3Cap5_nsmul (chamber3_scale (hc i) 2)]
      have hch1 : Chamber3 (scaleClass3 (t i.castSucc) (scaleClass3 2 (cs i))).1 :=
        chamber3_scale (chamber3_scale (hc i) 2) _
      have hch2 : Chamber3 (scaleClass3 2
          ((∑ j ∈ s, t j.castSucc * (cs j).1.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2),
           ∑ j ∈ s, t j.castSucc * (cs j).2)).1 :=
        chamber3_scale ⟨Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).1,
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).2⟩ 2
      rw [support3Cap5_add hch1 hch2]
      congr 1
      simp only [addClass3, addCap3, scaleClass3, scaleCap3, Finset.sum_insert hi]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
  have hdiag : diagonalExponents (family3 cs) t =
      ∑ i : Fin 5, (t i) • family3 cs i := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • family3 cs i := by
        intro i
        have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ family3 cs i) →
            (∑ j : Fin k, f j) ∈ k • family3 cs i := by
          intro k
          induction k with
          | zero => intro f _; simp
          | succ k ih =>
            intro f hf
            rw [Fin.sum_univ_castSucc, succ_nsmul]
            exact Set.add_mem_add (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
        exact hstep (t i) (u i) (hu i)
      exact finset_sum_mem_sum Finset.univ (fun i _ => hmem i)
    · intro hm
      have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • family3 cs i →
          ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
            (∀ i ∈ s, ∀ j, u i j ∈ family3 cs i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro m hm; simp only [Finset.sum_empty, Set.mem_zero] at hm; subst hm
          exact ⟨fun _ _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
        | insert i s hi ih =>
          intro m hm
          rw [Finset.sum_insert hi] at hm
          rcases hm with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨u, hu, rfl⟩ := ih hb
          have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • family3 cs i →
              ∃ v : Fin k → Exponent, (∀ j, v j ∈ family3 cs i) ∧ a = ∑ j, v j := by
            intro k
            induction k with
            | zero =>
              intro a ha; simp only [zero_smul, Set.mem_zero] at ha; subst ha
              exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
            | succ k ihk =>
              intro a ha; rw [succ_nsmul] at ha
              rcases ha with ⟨a1, ha1, a2, ha2, rfl⟩
              obtain ⟨v, hv, rfl⟩ := ihk ha1
              refine ⟨Fin.snoc v a2, fun j => Fin.lastCases (by simpa using ha2) (fun j' => by simpa using hv j') j, ?_⟩
              rw [Fin.sum_univ_castSucc]; simp
          obtain ⟨v, hv, rfl⟩ := h1 (t i) ha
          refine ⟨Function.update u i v, ?_, ?_⟩
          · intro k hk j
            rcases Finset.mem_insert.mp hk with rfl | hks
            · simp [hv j]
            · have hne : k ≠ i := fun he => hi (he ▸ hks)
              simp [Function.update_of_ne hne, hu k hks j]
          · rw [Finset.sum_insert hi, Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k ≠ i := fun he => hi (he ▸ hk)
            simp [Function.update_of_ne hne]
      obtain ⟨u, hu, rfl⟩ := hex Finset.univ hm
      exact ⟨u, fun i j => hu i (Finset.mem_univ i) j, rfl⟩
  rw [hdiag, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin 4, (t i.castSucc) • family3 cs i.castSucc) =
      ∑ i : Fin 4, (t i.castSucc) • Support3Cap5 (scaleClass3 2 (cs i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [family3_castSucc]
  rw [hcast, hsum4 Finset.univ, family3_last]
  rfl

/-- Hilbert count of `Ideal.span {X 4}` against `Support3Cap5 c + k • lastSlotSet`. -/
private lemma affineHilbertFunction_span_X4_eq (c : Class3) (hc : Chamber3 c.1) (k N : ℕ) :
    MvPolynomial.affineHilbertFunction
      ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField (Support3Cap5 c + k • lastSlotSet))) N =
    (Support3Cap5 (scaleClass3 N c)).ncard := by
  classical
  let S := Support3Cap5 c + k • lastSlotSet
  have h0S : (0 : Exponent) ∈ S := by
    simpa only [add_zero] using Set.add_mem_add (zero_mem_support3Cap5 c) (zero_mem_nsmul_lastSlotSet k)
  let IX4 : Ideal GeoJets5 := Ideal.span {MvPolynomial.X (4 : Fin 5)}
  have hquot := K1_13_6_2_4_1_2.quotient_image_finrank
    (MvPolynomial.restrictTotalDegree S GeoField N)
    (IX4.comap (MvPolynomial.monomialMap GeoField S))
    IX4 (MvPolynomial.monomialMap GeoField S) le_rfl (fun _ _ h => h)
  have haff := K1_13_6_2_4_1_2.affine_image S h0S N
  change Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree S GeoField N).map
        (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
  rw [hquot, haff]
  let eqv : (GeoJets5 ⧸ IX4) ≃ₗ[GeoField] MvPolynomial (Fin 4) GeoField :=
    LinearEquiv.ofBijective
      (Ideal.Quotient.liftₐ IX4 proj54 (fun g hg =>
        RingHom.mem_ker.mp (ker_proj54.symm ▸ hg))).toLinearMap
      ⟨by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hsub : proj54 (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
        exact sub_eq_zero.mp (by
          rw [← map_sub]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          change a - b ∈ Ideal.span {MvPolynomial.X (4 : Fin 5)}
          rw [← ker_proj54]
          exact RingHom.mem_ker.mpr hsub),
       fun q => ⟨Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc q), proj54_rename q⟩⟩
  let S4 := Support3Cap (N * c.1.1) (N * c.1.2.1) (N * c.1.2.2) (N * c.2)
  have hmap_eq : ((MvPolynomial.restrictSupport GeoField (N • S)).map
      (Ideal.Quotient.mkₐ GeoField IX4).toLinearMap).map eqv.toLinearMap =
      MvPolynomial.restrictSupport GeoField S4 := by
    have hNS : N • S = Support3Cap5 (scaleClass3 N c) + (N * k) • lastSlotSet := by
      have hadd : ∀ (A B : Set Exponent) (n : ℕ), n • (A + B) = n • A + n • B := by
        intro A B n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
          ext x; constructor
          · rintro ⟨_, ⟨a1, ha1, b1, hb1, rfl⟩, _, ⟨a2, ha2, b2, hb2, rfl⟩, rfl⟩
            exact ⟨a1 + a2, Set.add_mem_add ha1 ha2, b1 + b2, Set.add_mem_add hb1 hb2,
              by dsimp only; rw [add_assoc, add_left_comm a2, ← add_assoc]⟩
          · rintro ⟨_, ⟨a1, ha1, a2, ha2, rfl⟩, _, ⟨b1, hb1, b2, hb2, rfl⟩, rfl⟩
            exact ⟨a1 + b1, Set.add_mem_add ha1 hb1, a2 + b2, Set.add_mem_add ha2 hb2,
              by dsimp only; rw [add_assoc, add_left_comm b1, ← add_assoc]⟩
      rw [hadd, support3Cap5_nsmul hc N, mul_smul]
    have hzero_nk : (0 : Exponent) ∈ (N * k) • lastSlotSet := zero_mem_nsmul_lastSlotSet (N * k)
    have hlast_only_all : ∀ (n : ℕ) {m : Exponent}, m ∈ n • lastSlotSet → ∀ i : Fin 4, m i.castSucc = 0 := by
      intro n
      induction n with
      | zero => intro m hm; simp only [zero_smul, Set.mem_zero] at hm; subst hm; intro i; simp
      | succ n ih =>
        intro m hm
        rw [succ_nsmul] at hm
        rcases hm with ⟨a, ha, b, hb, rfl⟩
        intro i
        rw [Finsupp.add_apply, ih ha i, zero_add]
        rcases hb with rfl | rfl
        · simp
        · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
    have hlast_only : ∀ m ∈ (N * k) • lastSlotSet, ∀ i : Fin 4, m i.castSucc = 0 :=
      fun _ hm => hlast_only_all (N * k) hm
    apply le_antisymm
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change proj54 p ∈ MvPolynomial.restrictSupport GeoField S4
      have hsum := p.support_sum_monomial_coeff
      rw [← hsum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hmS := ((MvPolynomial.mem_restrictSupport_iff GeoField).mp hp) hm
      rw [hNS] at hmS
      rcases hmS with ⟨a, ha, b, hb, rfl⟩
      by_cases hb4 : b 4 = 0
      · have hb0 : b = 0 := by
          ext i; refine Fin.lastCases hb4 (fun j => hlast_only b hb j) i
        subst hb0; dsimp only; rw [add_zero]
        rw [support3Cap5_eq_image] at ha
        obtain ⟨a4, ha4, rfl⟩ := ha
        rw [proj54_monomial_emb45, MvPolynomial.monomial_mem_restrictSupport]
        exact Or.inl ha4
      · have hab4 : (a + b) 4 ≠ 0 := by rw [Finsupp.add_apply, ha.2.2.2.2, zero_add]; exact hb4
        rw [proj54_monomial_of_last_ne_zero hab4]; exact Submodule.zero_mem _
    · intro q hq
      refine ⟨Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc q),
        ⟨MvPolynomial.rename Fin.castSucc q, ?_, rfl⟩, proj54_rename q⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
      rw [MvPolynomial.mem_restrictSupport_iff] at hq
      intro m hm
      rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
      obtain ⟨m4, hm4, rfl⟩ := Finset.mem_image.mp hm
      rw [hNS]
      have hm5 : emb45Exp m4 ∈ Support3Cap5 (scaleClass3 N c) := by
        rw [support3Cap5_eq_image]; exact ⟨m4, hq hm4, rfl⟩
      have hadd5 : emb45Exp m4 ∈ Support3Cap5 (scaleClass3 N c) + (N * k) • lastSlotSet := by
        simpa only [add_zero] using Set.add_mem_add hm5 hzero_nk
      exact hadd5
  have hfin_eq : Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField (N • S)).map
        (Ideal.Quotient.mkₐ GeoField IX4).toLinearMap) =
      Module.finrank GeoField (MvPolynomial.restrictSupport GeoField S4) := by
    rw [← hmap_eq]
    exact (Submodule.equivMapOfInjective eqv.toLinearMap eqv.injective _).finrank_eq
  rw [hfin_eq, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField S4),
    Nat.card_coe_set_eq, support3Cap5_eq_image, Set.ncard_image_of_injective _ emb45Exp.injective]
  rfl

/-- Leading `X^4`-coefficient of `affineHilbertPolynomial` of `span {X 4}` against `Support3Cap5 c + k • lastSlotSet`. -/
private lemma coeff4_span_X4_eq (c : Class3) (hc : Chamber3 c.1) (k : ℕ) :
    (MvPolynomial.affineHilbertPolynomial
      ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField (Support3Cap5 c + k • lastSlotSet)))).coeff 4 =
    ((c.2 : ℚ) * (J3 c.1 : ℚ)) / 6 := by
  let d : ℚ := c.1.1; let t : ℚ := c.1.2.1; let u : ℚ := c.1.2.2; let a : ℚ := c.2
  let J : ℚ := 6 * d * t - 3 * d * u - 3 * t * t + u * u
  let L1 : ℚ := 6 * d + 3 * t - 4 * u
  let P : Polynomial ℚ :=
    Polynomial.C (1 / 6 : ℚ) * (Polynomial.C a * Polynomial.X + 1) *
      (Polynomial.C u * Polynomial.X + 1) *
      (Polynomial.C J * Polynomial.X ^ 2 + Polynomial.C L1 * Polynomial.X + Polynomial.C 6)
  have hPeq : P = MvPolynomial.affineHilbertPolynomial
      ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField (Support3Cap5 c + k • lastSlotSet))) := by
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => ?_
    rw [affineHilbertFunction_span_X4_eq c hc k N]
    have hcard := card_support3Cap5_eq (scaleClass3 N c) (chamber3_scale hc N)
    have hcardQ : 6 * (((Support3Cap5 (scaleClass3 N c)).ncard : ℕ) : ℚ) =
        (((N : ℚ) * a + 1) * ((N : ℚ) * u + 1) *
          ((N : ℚ) ^ 2 * J + (N : ℚ) * L1 + 6)) := by
      have hZ : (6 : ℚ) * (((Support3Cap5 (scaleClass3 N c)).ncard : ℕ) : ℚ) =
          ((((scaleClass3 N c).2 : ℚ) + 1) * (((scaleClass3 N c).1.2.2 : ℚ) + 1) *
            (6 * (scaleClass3 N c).1.1 * (scaleClass3 N c).1.2.1 -
             3 * (scaleClass3 N c).1.1 * (scaleClass3 N c).1.2.2 -
             3 * (scaleClass3 N c).1.2.1 * (scaleClass3 N c).1.2.1 +
             (scaleClass3 N c).1.2.2 * (scaleClass3 N c).1.2.2 +
             6 * (scaleClass3 N c).1.1 + 3 * (scaleClass3 N c).1.2.1 -
             4 * (scaleClass3 N c).1.2.2 + 6)) := by
        exact_mod_cast hcard
      rw [hZ]
      simp only [scaleClass3, scaleCap3, d, t, u, a, J, L1]
      push_cast; ring
    have hev : P.eval (N : ℚ) =
        (1 / 6 : ℚ) * (a * N + 1) * (u * N + 1) * (J * N ^ 2 + L1 * N + 6) := by
      simp [P]
    rw [hev]; linarith
  rw [← hPeq]
  have hPexp : P =
      Polynomial.C (a * u * J / 6) * Polynomial.X ^ 4 +
      Polynomial.C (((a * u * L1 + (a + u) * J) / 6)) * Polynomial.X ^ 3 +
      Polynomial.C (((6 * a * u + (a + u) * L1 + J) / 6)) * Polynomial.X ^ 2 +
      Polynomial.C (((6 * (a + u) + L1) / 6)) * Polynomial.X +
      Polynomial.C 1 := by
    apply Polynomial.funext; intro x; simp [P]; ring
  rw [hPexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num
  simp only [J3, J3Z, d, t, u, a, J]
  push_cast; ring

private lemma affineHilbertPolynomial_comap_congr {I : Ideal GeoJets5} {S1 S2 : Set Exponent}
    [Finite S1] [Finite S2] (h : S1 = S2) :
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S1)) =
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S2)) := by
  subst h; congr!

/-- **Ambient Three-Cap Intersection Identity (`mixedDeg3_bot_eq_I3`):**
For any four chamber classes `cs : Fin 4 → Class3`, the 4-fold mixed degree of `⊥ ⊆ Poly4`
equals `I3 (cs 0) (cs 1) (cs 2) (cs 3)` identically. -/
theorem mixedDeg3_bot_eq_I3 (cs : Fin 4 → Class3) (hc : ∀ i, Chamber3 (cs i).1) :
    mixedDeg3 cs ⊥ Finset.univ = (I3 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := by
  unfold mixedDeg3 mixedDegree
  rw [ext5_bot]
  have hcard : (Finset.univ.image Fin.castSucc : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 4), Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hsum : (∑ J ∈ (Finset.univ.image Fin.castSucc : Finset (Fin 5)).powerset,
      (-1 : ℚ) ^ (4 - J.card) *
        (MvPolynomial.affineHilbertPolynomial
          ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
            (MvPolynomial.monomialMap GeoField (diagonalExponents (family3 cs) (positiveDiagonal J))))).coeff 4) =
      ∑ K ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1 : ℚ) ^ (4 - K.card) *
          (let s := sumClass3 cs (fun i => if i ∈ K then 2 else 1)
           16 * ((s.2 : ℚ) * (J3 s.1 : ℚ)) / 6) := by
    refine Finset.sum_bij (fun J _ => Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ J) ?_ ?_ ?_ ?_
    · intro J _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro J1 hJ1 J2 hJ2 hEq
      have hsub1 := Finset.mem_powerset.mp hJ1
      have hsub2 := Finset.mem_powerset.mp hJ2
      ext x
      refine Fin.lastCases ?_ ?_ x
      · constructor <;> intro hx
        · have := hsub1 hx; simp at this
        · have := hsub2 hx; simp at this
      · intro i
        have hi := Finset.ext_iff.mp hEq i
        simpa using hi
    · intro K _
      refine ⟨K.image Fin.castSucc, Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _)), ?_⟩
      ext i; simp [(Fin.castSucc_injective 4).eq_iff]
    · intro J hJ
      have hsub := Finset.mem_powerset.mp hJ
      set K := Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ J
      have hKJ : K.image Fin.castSucc = J := by
        ext x; refine Fin.lastCases ?_ ?_ x
        · simp only [Finset.mem_image, Fin.castSucc_ne_last, and_false, exists_false, false_iff]
          intro hx; have := hsub hx; simp at this
        · intro i; simp [K, (Fin.castSucc_injective 4).eq_iff]
      have hcardEq : K.card = J.card := by
        rw [← hKJ, Finset.card_image_of_injective _ (Fin.castSucc_injective 4)]
      rw [hcardEq]
      congr 1
      have hdiag := diagonalExponents_family3 cs hc (positiveDiagonal J)
      have hpos_i : ∀ i : Fin 4, positiveDiagonal J i.castSucc = if i ∈ K then 2 else 1 := by
        intro i; rw [positiveDiagonal_apply]; simp [K]
      have hsum_eq : sumClass3 cs (fun i => positiveDiagonal J i.castSucc) =
          sumClass3 cs (fun i => if i ∈ K then 2 else 1) := by
        unfold sumClass3; simp only [hpos_i]
      rw [hsum_eq] at hdiag
      have hcoeff : (MvPolynomial.affineHilbertPolynomial
          ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
            (MvPolynomial.monomialMap GeoField (diagonalExponents (family3 cs) (positiveDiagonal J))))).coeff 4 =
          (MvPolynomial.affineHilbertPolynomial
            ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
              (MvPolynomial.monomialMap GeoField
                (Support3Cap5 (scaleClass3 2 (sumClass3 cs (fun i => if i ∈ K then 2 else 1))) +
                  (positiveDiagonal J (Fin.last 4)) • lastSlotSet)))).coeff 4 :=
        congrArg (fun p => p.coeff 4) (affineHilbertPolynomial_comap_congr hdiag)
      rw [hcoeff, coeff4_span_X4_eq (scaleClass3 2 (sumClass3 cs (fun i => if i ∈ K then 2 else 1)))
        (chamber3_scale (chamber3_sumClass3 hc _) 2)]
      simp only [scaleClass3, scaleCap3, J3, J3Z]
      push_cast; ring
  rw [hsum]
  -- Biject `powerset univ` with `Bool × Bool × Bool × Bool` to expand the 16-term alternating sum cleanly!
  have h16 : (∑ K ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1 : ℚ) ^ (4 - K.card) *
          (let s := sumClass3 cs (fun i => if i ∈ K then 2 else 1)
           16 * ((s.2 : ℚ) * (J3 s.1 : ℚ)) / 6)) =
      ∑ b : Bool × Bool × Bool × Bool,
        (-1 : ℚ) ^ (4 - ((if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) +
            (if b.2.2.1 then 1 else 0) + (if b.2.2.2 then 1 else 0))) *
          (let s := sumClass3 cs ![if b.1 then 2 else 1, if b.2.1 then 2 else 1,
              if b.2.2.1 then 2 else 1, if b.2.2.2 then 2 else 1]
           16 * ((s.2 : ℚ) * (J3 s.1 : ℚ)) / 6) := by
    refine Finset.sum_bij (fun K _ => (decide ((0 : Fin 4) ∈ K), decide ((1 : Fin 4) ∈ K),
        decide ((2 : Fin 4) ∈ K), decide ((3 : Fin 4) ∈ K))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro K1 _ K2 _ hEq
      have h0 : ((0 : Fin 4) ∈ K1) ↔ ((0 : Fin 4) ∈ K2) := by
        have := congrArg Prod.fst hEq; simpa using this
      have h1 : ((1 : Fin 4) ∈ K1) ↔ ((1 : Fin 4) ∈ K2) := by
        have := congrArg (fun p => p.2.1) hEq; simpa using this
      have h2 : ((2 : Fin 4) ∈ K1) ↔ ((2 : Fin 4) ∈ K2) := by
        have := congrArg (fun p => p.2.2.1) hEq; simpa using this
      have h3 : ((3 : Fin 4) ∈ K1) ↔ ((3 : Fin 4) ∈ K2) := by
        have := congrArg (fun p => p.2.2.2) hEq; simpa using this
      ext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]
    · rintro ⟨b0, b1, b2, b3⟩ _
      refine ⟨Finset.univ.filter fun i : Fin 4 => (![b0, b1, b2, b3] i) = true,
        Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      simp
    · intro K _
      have hcardK : K.card =
          (if decide ((0 : Fin 4) ∈ K) then 1 else 0) +
          (if decide ((1 : Fin 4) ∈ K) then 1 else 0) +
          (if decide ((2 : Fin 4) ∈ K) then 1 else 0) +
          (if decide ((3 : Fin 4) ∈ K) then 1 else 0) := by
        have hsumK : K.card = ∑ i : Fin 4, if i ∈ K then 1 else 0 := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        rw [hsumK, Fin.sum_univ_four]
        simp only [decide_eq_true_eq]
      have hfK : (fun i : Fin 4 => if i ∈ K then (2 : ℕ) else 1) =
          ![if decide ((0 : Fin 4) ∈ K) then 2 else 1,
            if decide ((1 : Fin 4) ∈ K) then 2 else 1,
            if decide ((2 : Fin 4) ∈ K) then 2 else 1,
            if decide ((3 : Fin 4) ∈ K) then 2 else 1] := by
        funext i; fin_cases i <;> simp
      rw [hcardK, hfK]
  rw [h16]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sumClass3, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ite_true, ite_false, Bool.false_eq_true, J3, J3Z, I3, M3, M3Z, cap3Z]
  norm_num
  ring

/-! ### 5. `Poly4` Proper Cut, Cycle Comparison, Divisor Bound, and `curveDeg` -/

/-- `LengthAt` directly in `Poly4 = MvPolynomial (Fin 4) BaseField`. -/
def LengthAt4 (J P : Ideal Poly4) (hP : P.IsPrime) : ℕ∞ :=
  letI := hP
  let A := Localization.AtPrime P
  Module.length A (A ⧸ J.map (algebraMap Poly4 A))

/-- Dimension predicates on `Poly4` via `ext5` into `GeoJets5`. -/
def DimLE4 (P : Ideal Poly4) (d : ℕ) : Prop := DimLE (ext5 P) d
def OfDim4 (P : Ideal Poly4) (d : ℕ) : Prop := OfDim (ext5 P) d

theorem dimLE4_bot : DimLE4 (⊥ : Ideal Poly4) 4 := by
  unfold DimLE4
  rw [ext5_bot]
  have h5 : DimLE (⊥ : Ideal GeoJets5) 5 := K1_13_6_2_4.ambient_dim
  have hreg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5) (MvPolynomial.X (4 : Fin 5))) := by
    intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hq : Ideal.Quotient.mk (⊥ : Ideal GeoJets5) (MvPolynomial.X (4 : Fin 5) * (p - q)) = 0 := by
      rw [map_mul, map_sub, mul_sub, sub_eq_zero]; exact hab
    have h0 : MvPolynomial.X (4 : Fin 5) * (p - q) = 0 :=
      Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    have hpq : p - q = 0 := (mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _)
    exact congrArg (Ideal.Quotient.mk ⊥) (sub_eq_zero.mp hpq)
  have hd := dim_le_after_section (P := (⊥ : Ideal GeoJets5)) (D := MvPolynomial.X (4 : Fin 5))
    (d := 4) hreg h5
  simpa [sectionIdeal] using hd

theorem dimLE4_of_le {P Q : Ideal Poly4} {d : ℕ} (h : P ≤ Q) (hP : DimLE4 P d) : DimLE4 Q d :=
  K1_13_6_2_4_2.dim_mono (sup_le_sup_right (Ideal.map_mono h) _) hP

theorem dimLE4_after_section {P : Ideal Poly4} {D : Poly4} {d : ℕ}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) (hd : DimLE4 P (d + 1)) :
    DimLE4 (P ⊔ Ideal.span {D}) d := by
  unfold DimLE4
  rw [ext5_sup_span]
  exact dim_le_after_section (ext5_isLeftRegular hreg) hd

theorem mixedDeg3_nonneg (cs : Fin 4 → Class3) (P : Ideal Poly4) (S : Finset (Fin 4))
    (hdim : DimLE4 P S.card) : 0 ≤ mixedDeg3 cs P S := by
  unfold mixedDeg3
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  exact mixedDegree_nonneg (family3 cs) (zero_mem_family3 cs) (ext5 P) _ (by rw [hcard]; exact hdim)

/-- **Proper Cut Inequality over `Poly4` (`properCut_poly4`):**
Cutting `P` by a regular `D : Poly4` of 3-cap `cs i` bounds `mixedDeg3 cs (P ⊔ span {D}) S`
by `mixedDeg3 cs P (insert i S)`. -/
theorem properCut_poly4 (cs : Fin 4 → Class3) (P : Ideal Poly4) (S : Finset (Fin 4)) (i : Fin 4)
    (hi : i ∉ S) (hdim : DimLE4 P (S.card + 1)) (D : Poly4)
    (hD : HasCap3 (cs i) D) (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDeg3 cs (P ⊔ Ideal.span {D}) S ≤ mixedDeg3 cs P (insert i S) := by
  unfold mixedDeg3
  rw [ext5_sup_span, Finset.image_insert]
  have hi' : i.castSucc ∉ S.image Fin.castSucc := by
    intro hmem; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hmem
    exact hi (Fin.castSucc_injective 4 hEq ▸ hj)
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  obtain ⟨hD1, hD2⟩ := toGeo5_support_mem_family3 hD
  exact properCut (family3 cs) (zero_mem_family3 cs) (ext5 P) (S.image Fin.castSucc)
    i.castSucc hi' (by rw [hcard]; exact hdim) (toGeo5 D) hD1 hD2 (ext5_isLeftRegular hreg)

/-- `mixed_step` directly over `Poly4` via `ext5_colon`. -/
private theorem mixed_step_poly4 {cs : Fin 4 → Class3} (hc : CoversCoords cs)
    {S : Finset (Fin 4)} {J Q : Ideal Poly4} (hJ : DimLE4 J S.card) {a : Poly4}
    (ha : ∀ x : Poly4, x * a ∈ J ↔ x ∈ Q) :
    mixedDeg3 cs J S = mixedDeg3 cs (J ⊔ Ideal.span {a}) S + mixedDeg3 cs Q S := by
  classical
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  have hcolon := ext5_colon ha
  have hdiag (U : Finset (Fin 5)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents (family3 cs) (positiveDiagonal U))
      (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
          (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents (family3 cs) t)
    have hf : Function.Surjective f :=
      Low48BentCycle.diagonal_surjective (zero_mem_family3 cs) (coords_family3 hc) ht
    obtain ⟨A, hA⟩ := hf (toGeo5 a)
    change (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
      (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
        (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card
    have hsection : (sectionIdeal (ext5 J) (toGeo5 a)).comap f = (ext5 J).comap f ⊔ Ideal.span {A} := by
      have hk : (ext5 J).comap f ⊔ Ideal.span {A} =
          ((ext5 J).comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal (ext5 J) (toGeo5 a)).comap f =
            (((ext5 J).comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal]
        _ = (ext5 J).comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents (family3 cs) t) GeoField) :
        x * A ∈ (ext5 J).comap f ↔ x ∈ (ext5 Q).comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, hcolon]
    have hd := Low48BentCycle.diagonal_degree_le (family3 cs) (ext5 J) t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := (ext5 J).comap f) (K := (ext5 J).comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mixedDeg3 mixedDegree
  rw [ext5_sup_span, hcard, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hdiag U, mul_add]

private lemma local_step_poly4 {H J Q P : Ideal Poly4} (hHJ : H ≤ J) (hQ : Q.IsPrime)
    {a : Poly4} (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) (hP : H.IsMinimalPrime P) :
    LengthAt4 J P hP.isPrime =
      (if Q = P then 1 else 0) + LengthAt4 (J ⊔ Ideal.span {a}) P hP.isPrime := by
  classical
  have := hP.isPrime
  let A := Localization.AtPrime P
  let f : Poly4 →+* A := algebraMap Poly4 A
  have hf := K1_13_7_6_1.length_factor
    (K1_13_7_6_1.factor_localizes (S := A) P.primeCompl ha)
  change Module.length A (A ⧸ J.map f) = _ +
    Module.length A (A ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf]
  congr 1
  by_cases h : Q = P
  · subst Q
    rw [ite_eq_left rfl]
    have he : P.map f = IsLocalRing.maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
    rw [he]
    have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
    exact Module.length_eq_one A _
  · rw [ite_eq_right h]
    have hHQ : H ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ (hHJ hx))
    have hnot : ¬ Q ≤ P := fun hle => h (hle.antisymm (hP.2 ⟨hQ, hHQ⟩ hle))
    obtain ⟨s, hs, hsp⟩ := Set.not_subset.mp hnot
    have he : Q.map f = ⊤ :=
      (Q.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
        (IsLocalization.map_units A (⟨s, hsp⟩ : P.primeCompl))
    rw [he]
    exact Module.length_eq_zero

private lemma lengthAt4_top (P : Ideal Poly4) (hP : P.IsPrime) : LengthAt4 ⊤ P hP = 0 := by
  have := hP
  let A := Localization.AtPrime P
  change Module.length A (A ⧸ (⊤ : Ideal Poly4).map (algebraMap Poly4 A)) = 0
  rw [Ideal.map_top]
  exact Module.length_eq_zero

theorem one_le_lengthAt4 {J P : Ideal Poly4} (h : J.IsMinimalPrime P) :
    (1 : ℕ∞) ≤ LengthAt4 J P h.isPrime := by
  have := h.isPrime
  let A := Localization.AtPrime P
  have hne : J.map (algebraMap Poly4 A) ≠ ⊤ := by
    have hle := Ideal.map_mono (f := algebraMap Poly4 A) h.le
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A] at hle
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle
  have : Nontrivial (A ⧸ J.map (algebraMap Poly4 A)) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'

private def weight4 (J P : Ideal Poly4) : ℕ := by
  classical
  exact if h : P.IsPrime then (LengthAt4 J P h).toNat else 0

private lemma weight4_eq {J P : Ideal Poly4} (h : P.IsPrime) :
    weight4 J P = (LengthAt4 J P h).toNat := dite_eq_left h

private theorem cycleBudget_poly4 {cs : Fin 4 → Class3} (hc : CoversCoords cs)
    {H : Ideal Poly4} {S : Finset (Fin 4)} (hH : DimLE4 H S.card)
    {ι : Type*} (T : Finset ι) {C : ι → Ideal Poly4}
    (hinj : Set.InjOn C (T : Set ι)) (hp : ∀ a ∈ T, H.IsMinimalPrime (C a))
    (J : Ideal Poly4) (hHJ : H ≤ J) :
    (∀ a (ha : a ∈ T), LengthAt4 J (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ T, (weight4 J (C a) : ℚ) * mixedDeg3 cs (C a) S) ≤ mixedDeg3 cs J S := by
  classical
  let D (P : Ideal Poly4) := mixedDeg3 cs P S
  change _ ∧ (∑ a ∈ T, (weight4 J (C a) : ℚ) * D (C a)) ≤ D J
  revert hHJ
  induction J using WellFounded.induction (wellFounded_gt (α := Ideal Poly4)) with
  | h J ih =>
    intro hHJ
    by_cases hJ : J = ⊤
    · subst J
      have hz (a : ι) (ha : a ∈ T) : LengthAt4 ⊤ (C a) (hp a ha).isPrime = 0 :=
        lengthAt4_top _ (hp a ha).isPrime
      refine ⟨fun a ha => by simp [hz a ha], ?_⟩
      have hs : (∑ a ∈ T, (weight4 ⊤ (C a) : ℚ) * D (C a)) = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [weight4_eq (hp a ha).isPrime, hz a ha]
      rw [hs]
      have htop : ext5 (⊤ : Ideal Poly4) = ⊤ := by
        unfold ext5; rw [Ideal.map_top, top_sup_eq]
      simp [D, mixedDeg3, mixedDegree, htop, MvPolynomial.affineHilbertPolynomial_top]
    obtain ⟨a, Q, haJ, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hJ
    let K := J ⊔ Ideal.span {a}
    have hJK : J ≤ K := le_sup_left
    have haK : a ∈ K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    have hlt : J < K := lt_of_le_of_ne hJK fun he => haJ (he ▸ haK)
    have hHQ : H ≤ Q := fun x hx => (hann x).mp (J.mul_mem_right _ (hHJ hx))
    obtain ⟨hfinK, hboundK⟩ := ih K hlt (hHJ.trans hJK)
    have hstep (i : ι) (hi : i ∈ T) :
        LengthAt4 J (C i) (hp i hi).isPrime =
          (if Q = C i then 1 else 0) + LengthAt4 K (C i) (hp i hi).isPrime :=
      local_step_poly4 hHJ hQ hann (hp i hi)
    have hDQ : 0 ≤ D Q := mixedDeg3_nonneg cs Q S (dimLE4_of_le hHQ hH)
    have hweight (i : ι) (hi : i ∈ T) :
        (weight4 J (C i) : ℚ) = (weight4 K (C i) : ℚ) + (if Q = C i then 1 else 0) := by
      rw [weight4_eq (hp i hi).isPrime, weight4_eq (J := K) (hp i hi).isPrime, hstep i hi]
      split_ifs with hEq
      · rw [ENat.toNat_add (by simp) (hfinK i hi)]; simp [add_comm]
      · simp
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hstep i hi]
      have hfinite : (if Q = C i then 1 else 0 : ℕ∞) ≠ ⊤ := by split_ifs <;> simp
      exact WithTop.add_ne_top.mpr ⟨hfinite, hfinK i hi⟩
    · have hindicator : (∑ i ∈ T, if Q = C i then D Q else 0) ≤ D Q := by
        by_cases hex : ∃ i ∈ T, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji
          exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))]
          exact hDQ
      calc
        _ = (∑ i ∈ T, (weight4 K (C i) : ℚ) * D (C i)) +
            (∑ i ∈ T, if Q = C i then D Q else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hweight i hi, add_mul]
          split_ifs with he
          · rw [← he, one_mul]
          · rw [zero_mul]
        _ ≤ D K + D Q := add_le_add hboundK hindicator
        _ = D J := (mixed_step_poly4 hc (dimLE4_of_le hHJ hH) hann).symm

/-- **Cycle Comparison Theorem over `Poly4` (`cycleComparison_poly4`).** -/
theorem cycleComparison_poly4 {cs : Fin 4 → Class3} (hc : CoversCoords cs)
    (J : Ideal Poly4) (S : Finset (Fin 4)) (hJ : DimLE4 J S.card)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly4) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (h : ∀ a ∈ T, ∃ hm : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt4 J (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mixedDeg3 cs (C a) S) ≤ mixedDeg3 cs J S := by
  have hp (a : ι) (ha : a ∈ T) : J.IsMinimalPrime (C a) := (h a ha).choose
  obtain ⟨hfin, hbudget⟩ := cycleBudget_poly4 hc hJ T hinj hp J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbudget
  have hlen : (w a : ℕ∞) ≤ LengthAt4 J (C a) (hp a ha).isPrime := (h a ha).choose_spec
  have hw : w a ≤ weight4 J (C a) := by
    rw [weight4_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat hlen (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mixedDeg3_nonneg cs (C a) S (dimLE4_of_le (hp a ha).le hJ))

/-- **Divisor Bound over `Poly4` (`divisorBound_poly4`):**
Cutting a prime `P` by `D ∉ P` of 3-cap `cs i` bounds the weighted sum of minimal primes `C a`
by `mixedDeg3 cs P (insert i S)`. -/
theorem divisorBound_poly4 {cs : Fin 4 → Class3} (hc : CoversCoords cs)
    (P : Ideal Poly4) (S : Finset (Fin 4)) (i : Fin 4)
    (hP : P.IsPrime) (hi : i ∉ S) (hdim : DimLE4 P (S.card + 1))
    (D : Poly4) (hD : HasCap3 (cs i) D) (hprop : D ∉ P)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly4) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (hcomp : ∀ a ∈ T, ∃ hm : (P ⊔ Ideal.span {D}).IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ LengthAt4 (P ⊔ Ideal.span {D}) (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mixedDeg3 cs (C a) S) ≤ mixedDeg3 cs P (insert i S) := by
  have := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison_poly4 hc (P ⊔ Ideal.span {D}) S (dimLE4_after_section hr hdim)
    T C w hinj hcomp).trans (properCut_poly4 cs P S i hi hdim D hD hr)

/-- Point ideal `RingHom.ker (MvPolynomial.eval x)` in `Poly4` has `mixedDeg3 = 1` on `∅`. -/
def pointKer4 (x : Fin 4 → BaseField) : Ideal Poly4 :=
  RingHom.ker (MvPolynomial.eval x)

theorem pointKer4_injective : Function.Injective pointKer4 := by
  intro x y h
  funext i
  have hx : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointKer4 x := by
    simp [pointKer4, RingHom.mem_ker]
  have hy := RingHom.mem_ker.mp (h ▸ hx : _ ∈ pointKer4 y)
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hy
  exact hy.symm

theorem mixedDeg3_pointKer4 (cs : Fin 4 → Class3) (x : Fin 4 → BaseField) :
    mixedDeg3 cs (pointKer4 x) ∅ = 1 := by
  let x5 : Fin 5 → GeoField := Fin.lastCases 0 (fun i => algebraMap BaseField GeoField (x i))
  have heq : ext5 (pointKer4 x) = pointIdeal x5 := by
    apply le_antisymm
    · rw [ext5]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro f hf
        change MvPolynomial.eval x5 (toGeo5 f) = 0
        have hev : ∀ g : Poly4, MvPolynomial.eval x5 (toGeo5 g) =
            algebraMap BaseField GeoField (MvPolynomial.eval x g) := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c => simp [toGeo5]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, map_mul, hp]
            congr 1
            simp [toGeo5, x5, Fin.lastCases_castSucc]
        rw [hev f, RingHom.mem_ker.mp hf, map_zero]
      · rw [Ideal.span_singleton_le_iff_mem]
        change MvPolynomial.eval x5 (MvPolynomial.X (Fin.last 4)) = 0
        rw [MvPolynomial.eval_X]
        exact Fin.lastCases_last
    · intro g hg
      rw [mem_ext5_iff]
      let x4 : Fin 4 → GeoField := fun i => algebraMap BaseField GeoField (x i)
      have hg4 : MvPolynomial.eval x4 (proj54 g) = 0 := by
        have hcomp : (MvPolynomial.eval x4).comp proj54.toRingHom = MvPolynomial.eval x5 := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [proj54]
          · intro c
            refine Fin.lastCases ?_ ?_ c
            · rw [RingHom.comp_apply, MvPolynomial.eval_X]
              have h0 : proj54 (MvPolynomial.X (Fin.last 4)) = 0 := proj54_X_last
              have hx50 : x5 (Fin.last 4) = 0 := Fin.lastCases_last
              rw [show proj54.toRingHom (MvPolynomial.X (Fin.last 4)) = 0 from h0, map_zero, hx50]
            · intro i; simp [proj54, x5, x4, Fin.lastCases_castSucc]
        have := congrArg (fun f : GeoJets5 →+* GeoField => f g) hcomp
        simpa [RingHom.mem_ker.mp hg] using this
      -- Every polynomial over `GeoField` vanishing at `x4` is in `span {X i - C (x4 i)} = (pointKer4 x).map ι`!
      have hspan : proj54 g - MvPolynomial.C (MvPolynomial.eval x4 (proj54 g)) ∈
          (pointKer4 x).map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
        induction (proj54 g) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq =>
          rw [map_add, map_add]
          have hsub : p + q - (MvPolynomial.C (MvPolynomial.eval x4 p) + MvPolynomial.C (MvPolynomial.eval x4 q)) =
              (p - MvPolynomial.C (MvPolynomial.eval x4 p)) + (q - MvPolynomial.C (MvPolynomial.eval x4 q)) := by ring
          rw [hsub]; exact Ideal.add_mem _ hp hq
        | mul_X p i hp =>
          rw [map_mul, MvPolynomial.eval_X, map_mul]
          have hsub : p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval x4 p) * MvPolynomial.C (x4 i) =
              (p - MvPolynomial.C (MvPolynomial.eval x4 p)) * MvPolynomial.X i +
              MvPolynomial.C (MvPolynomial.eval x4 p) * (MvPolynomial.X i - MvPolynomial.C (x4 i)) := by ring
          rw [hsub]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
          have hXi : MvPolynomial.X i - MvPolynomial.C (x4 i) =
              MvPolynomial.map (algebraMap BaseField GeoField) (MvPolynomial.X i - MvPolynomial.C (x i)) := by
            simp [x4]
          rw [hXi]
          exact Ideal.mem_map_of_mem _ (by simp [pointKer4, RingHom.mem_ker])
      rwa [hg4, map_zero, sub_zero] at hspan
  unfold mixedDeg3 mixedDegree
  rw [heq]
  simp only [Finset.image_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    tsub_self, pow_zero, one_mul, div_one]
  let A := diagonalExponents (family3 cs) (positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval x5).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have hker : (pointIdeal x5).comap (MvPolynomial.monomialMap GeoField A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  have : Module.Finite GeoField (MvPolynomial A GeoField ⧸ RingHom.ker φ) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal x5).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [hker, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

/-- Point component lemma over `Poly4`: any `z : Fin 4 → BaseField` on a 1D prime `C` with
`D ∉ C` and `eval z D = 0` gives a minimal prime `pointKer4 z` of `C ⊔ span {D}` of length `≥ 1`. -/
theorem point_component_poly4 {C : Ideal Poly4} (hprime : C.IsPrime) (hdim : DimLE4 C 1)
    {z : Fin 4 → BaseField} (hz : C ≤ pointKer4 z) {D : Poly4} (hprop : D ∉ C)
    (hD : MvPolynomial.eval z D = 0) :
    ∃ hm : (C ⊔ Ideal.span {D}).IsMinimalPrime (pointKer4 z),
      (1 : ℕ∞) ≤ LengthAt4 (C ⊔ Ideal.span {D}) (pointKer4 z) hm.isPrime := by
  have hmax : (pointKer4 z).IsMaximal := by
    have hsurj : Function.Surjective (MvPolynomial.eval z) := fun c => ⟨MvPolynomial.C c, by simp⟩
    let eqv := RingHom.quotientKerEquivOfSurjective hsurj
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
      (eqv.toMulEquiv.isField (Field.toIsField BaseField))
  have := hprime
  have hreg : IsLeftRegular (Ideal.Quotient.mk C D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdim0 : DimLE4 (C ⊔ Ideal.span {D}) 0 := dimLE4_after_section hreg hdim
  have hmin : (C ⊔ Ideal.span {D}).IsMinimalPrime (pointKer4 z) := by
    refine ⟨⟨hmax.isPrime, sup_le hz ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hD))⟩, ?_⟩
    intro P hP hPle
    have := hP.1
    have hP0 : DimLE4 P 0 := dimLE4_of_le hP.2 hdim0
    let S1 : Set (Fin 4 →₀ ℕ) := Support3Cap 1 1 1 1
    have h0S1 : (0 : Fin 4 →₀ ℕ) ∈ S1 := by simp [S1, Support3Cap]
    have hP_hilb : (MvPolynomial.affineHilbertPolynomial
        (P.comap (MvPolynomial.monomialMap BaseField S1))).natDegree = 0 := by
      rw [← affineHilbertPolynomial_ext5_eq P S1 h0S1]
      let φ := Ideal.quotientMapₐ (ext5 P) (MvPolynomial.monomialMap GeoField (emb45Exp '' S1)) le_rfl
      have hdeg := (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ
        Ideal.quotientMap_injective).trans (K1_13_6_2_4_2.hilbert_degree_le hP0)
      omega
    have hfinS1 : Module.Finite BaseField
        (MvPolynomial S1 BaseField ⧸ P.comap (MvPolynomial.monomialMap BaseField S1)) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hP_hilb
    have hsurjS1 : Function.Surjective (MvPolynomial.monomialMap BaseField S1) := by
      apply MvPolynomial.monomialMap_surjective
      intro i
      fin_cases i <;> simp [S1, Support3Cap]
    let ψ := (Ideal.Quotient.mkₐ BaseField P).comp (MvPolynomial.monomialMap BaseField S1)
    have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hsurjS1
    have hkerψ : RingHom.ker ψ = P.comap (MvPolynomial.monomialMap BaseField S1) := by
      ext f; simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    let eqvP := (Ideal.quotientEquivAlgOfEq BaseField hkerψ.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hψ)
    have hfinP : Module.Finite BaseField (Poly4 ⧸ P) :=
      Module.Finite.equiv eqvP.toLinearEquiv
    have hdomP : IsDomain (Poly4 ⧸ P) := Ideal.Quotient.isDomain P
    have : Algebra.IsIntegral BaseField (Poly4 ⧸ P) := Algebra.IsIntegral.of_finite BaseField (Poly4 ⧸ P)
    have hfieldP : IsField (Poly4 ⧸ P) :=
      (Algebra.IsIntegral.isField_iff_isField (R := BaseField) (S := Poly4 ⧸ P)
        (RingHom.injective (algebraMap BaseField (Poly4 ⧸ P)))).mp
        (Field.toIsField BaseField)
    have hPmax : P.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr hfieldP
    exact (hPmax.eq_of_le hmax.ne_top hPle).ge
  exact ⟨hmin, one_le_lengthAt4 hmin⟩

/-! ### 6. Intrinsic Curve Degree `curveDeg`, Additivity, Monotonicity, and `deg3Cap` Equivalence -/

/-- Intrinsic 3-cap curve degree `curveDeg C c` for a 1D ideal `C : Ideal Poly4` and class `c`. -/
def curveDeg (C : Ideal Poly4) (c : Class3) : ℚ :=
  mixedDeg3 ![c, unitClass3, unitClass3, unitClass3] C {0}

private lemma coeff1_le_of_eventually_le {P Q : Polynomial ℚ} (hP : P.natDegree ≤ 1)
    (hQ : Q.natDegree ≤ 1) {N0 : ℕ} {M : ℚ}
    (h : ∀ N ≥ N0, P.eval (N : ℚ) ≤ Q.eval (N : ℚ) + M) : P.coeff 1 ≤ Q.coeff 1 := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < P.coeff 1 - Q.coeff 1 := sub_pos.mpr hlt
  have hlinP : ∀ x : ℚ, P.eval x = P.coeff 0 + P.coeff 1 * x := fun x => by
    have := P.as_sum_range_C_mul_X_pow' (show P.natDegree < 2 by omega)
    conv_lhs => rw [this]
    simp [Finset.sum_range_succ]
  have hlinQ : ∀ x : ℚ, Q.eval x = Q.coeff 0 + Q.coeff 1 * x := fun x => by
    have := Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 2 by omega)
    conv_lhs => rw [this]
    simp [Finset.sum_range_succ]
  obtain ⟨N, hN⟩ := exists_nat_gt ((Q.coeff 0 - P.coeff 0 + M) / (P.coeff 1 - Q.coeff 1))
  let N' := max N N0
  have h1 := h N' (le_max_right _ _)
  rw [hlinP, hlinQ] at h1
  have h2 : (Q.coeff 0 - P.coeff 0 + M) / (P.coeff 1 - Q.coeff 1) < (N' : ℚ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N N0)
  have h3 := (div_lt_iff₀ hpos).mp h2
  linarith

private lemma linear_natDegree_le (a b : ℚ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private def grade5 (a0 a1 a2 a3 a4 : ℕ) : Grade :=
  Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3, a4]

@[simp] private lemma grade5_apply (a0 a1 a2 a3 a4 : ℕ) (i : Fin 5) :
    grade5 a0 a1 a2 a3 a4 i = ![a0, a1, a2, a3, a4] i := rfl
@[simp] private lemma grade5_0 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] private lemma grade5_1 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] private lemma grade5_2 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] private lemma grade5_3 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] private lemma grade5_4 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 4 = a4 := rfl
@[simp] private lemma grade5_last (a0 a1 a2 a3 a4 : ℕ) :
    grade5 a0 a1 a2 a3 a4 (Fin.last 4) = a4 := rfl
@[simp] private lemma grade5_castSucc0 (a0 a1 a2 a3 a4 : ℕ) :
    grade5 a0 a1 a2 a3 a4 (Fin.castSucc (0 : Fin 4)) = a0 := rfl
@[simp] private lemma grade5_castSucc1 (a0 a1 a2 a3 a4 : ℕ) :
    grade5 a0 a1 a2 a3 a4 (Fin.castSucc (1 : Fin 4)) = a1 := rfl
@[simp] private lemma grade5_castSucc2 (a0 a1 a2 a3 a4 : ℕ) :
    grade5 a0 a1 a2 a3 a4 (Fin.castSucc (2 : Fin 4)) = a2 := rfl
@[simp] private lemma grade5_castSucc3 (a0 a1 a2 a3 a4 : ℕ) :
    grade5 a0 a1 a2 a3 a4 (Fin.castSucc (3 : Fin 4)) = a3 := rfl

private lemma grade5_le {N a0 a1 a2 a3 a4 : ℕ}
    (h0 : N ≤ a0) (h1 : N ≤ a1) (h2 : N ≤ a2) (h3 : N ≤ a3) (h4 : N ≤ a4) :
    ∀ i : Fin 5, N ≤ grade5 a0 a1 a2 a3 a4 i := fun i => by
  fin_cases i <;> assumption

private lemma linear_form_eval {p : K1_13_6_2_4_1.Form} (hp : p.totalDegree ≤ 1) (t : Grade) :
    MvPolynomial.eval (fun i => (t i : ℚ)) p =
      p.coeff 0 + ∑ i : Fin 5, p.coeff (unitGrade i) * (t i : ℚ) := by
  classical
  have hsupp : p.support ⊆ insert (0 : Grade) (Finset.univ.image unitGrade) := by
    intro d hd
    have hdeg : d.degree ≤ 1 := (MvPolynomial.le_totalDegree hd).trans hp
    rw [Finsupp.degree_eq_sum] at hdeg
    by_cases h0 : d = 0
    · subst h0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hex : ∃ i : Fin 5, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      have hle1 : d i ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hdeg
      have hdi : d i = 1 := by omega
      have hother : ∀ j : Fin 5, j ≠ i → d j = 0 := by
        intro j hj
        have h2 : d i + d j ≤ ∑ k : Fin 5, d k := by
          rw [← Finset.sum_pair hj.symm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        omega
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [unitGrade, hdi]
      · simp [unitGrade, Finsupp.single_eq_of_ne hji, hother j hji]
  rw [MvPolynomial.eval_eq, Finset.sum_subset hsupp (fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul])]
  have h0not : (0 : Grade) ∉ Finset.univ.image unitGrade := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have := congrArg (fun g : Grade => g i) hi
    simp [unitGrade] at this
  rw [Finset.sum_insert h0not, Finset.sum_image (fun i _ j _ h => by
    by_contra hne
    have := congrArg (fun g : Grade => g i) h
    simp [unitGrade, Finsupp.single_eq_of_ne hne] at this)]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitGrade, Finsupp.support_single i one_ne_zero, Finset.prod_singleton,
    Finsupp.single_eq_same, pow_one]

/-- Exact linear representation of `gradedHilbert` on a 1-dimensional ideal `P : Ideal GeoJets5`. -/
private lemma gradedHilbert_curve_linear (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (hdim : DimLE P 1) :
    ∃ (N0 : ℕ) (c0 : ℚ) (c : Fin 5 → ℚ),
      (∀ i, mixedDegree B P {i} = c i / 2) ∧
      ∀ t : Grade, (∀ i, N0 ≤ t i) →
        (Module.finrank GeoField
          ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
            (Ideal.Quotient.mkₐ GeoField P).toLinearMap) : ℚ) =
          c0 + ∑ i : Fin 5, c i * (t i : ℚ) := by
  obtain ⟨p, _, hp, _, _⟩ := forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B) (gradedIdeal B P) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) (gradedIdeal_homogeneous B P) le_rfl
  have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) := diagonal_hilbert B h0 P t n
  have hdeg : p.totalDegree ≤ 1 := gradedIdeal_degree_le B P hdim hp hdiag
  obtain ⟨N0, hN0⟩ := hp
  refine ⟨N0, p.coeff 0, fun i => p.coeff (unitGrade i), ?_, ?_⟩
  · intro i
    rw [mixedDegree_eq B P {i} ⟨N0, hN0⟩ hdiag, Finset.card_singleton, pow_one]
    congr 1
    have hsq : squarefree ({i} : Finset (Fin 5)) = unitGrade i := by
      ext j
      simp [squarefree, unitGrade, Finsupp.single_apply]
    rw [hsq]
  · intro t ht
    have hrep := hN0 t ht
    have hlin := linear_form_eval hdeg t
    rw [hlin] at hrep
    dsimp only at hrep
    have hq_eq : K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (gradedIdeal B P) t =
        Module.finrank GeoField
          ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
            (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
      have h1 := diagonal_hilbert B h0 P t 1
      rw [one_smul] at h1
      have haff := K1_13_6_2_4_1_2.quotient_image_finrank
        (MvPolynomial.restrictTotalDegree (diagonalExponents B t) GeoField 1)
        (diagonalIdeal B P t) P (MvPolynomial.monomialMap GeoField (diagonalExponents B t))
        le_rfl (fun _ _ h => h)
      have hzero_diag : (0 : Exponent) ∈ diagonalExponents B t :=
        ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
      have himg := K1_13_6_2_4_1_2.affine_image (diagonalExponents B t) hzero_diag 1
      rw [one_smul] at himg
      rw [h1]
      change Module.finrank GeoField
          ((MvPolynomial.restrictTotalDegree (diagonalExponents B t) GeoField 1).map
            (Ideal.Quotient.mkₐ GeoField (diagonalIdeal B P t)).toLinearMap) = _
      rw [haff, himg]
    rw [← hq_eq, ← hrep]

private lemma finrank_restrictSupport_mono (P : Ideal GeoJets5) {S T : Set Exponent}
    [Finite S] [Finite T] (hsub : S ⊆ T) :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap) ≤
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
  have hfinT : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
  have : Module.Finite GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap) :=
    Module.Finite.map _ _
  refine Submodule.finrank_mono (Submodule.map_mono ?_)
  intro p hp
  rw [MvPolynomial.mem_restrictSupport_iff] at hp ⊢
  exact fun m hm => hsub (hp hm)

/-- Helper: if `S ⊆ T` modulo `lastSlotSet` (`m 4 = 0` elements of `S` lie in `T`), the quotient
finranks modulo `ext5 C` satisfy `finrank S ≤ finrank T`. -/
private lemma finrank_restrictSupport_mono_mod_X4 (C : Ideal Poly4) {S T : Set Exponent}
    [Finite S] [Finite T]
    (hsub : ∀ m ∈ S, m 4 = 0 → m ∈ T) :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) ≤
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) := by
  have hfinT : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
  have : Module.Finite GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) :=
    Module.Finite.map _ _
  refine Submodule.finrank_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  let q : GeoJets5 := ∑ m ∈ p.support.filter (fun m => m 4 = 0), MvPolynomial.monomial m (p.coeff m)
  refine ⟨q, ?_, ?_⟩
  · rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hms := Finset.mem_filter.mp (by
      have hsup : q.support ⊆ p.support.filter (fun m => m 4 = 0) := by
        intro k hk
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hk
        obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with heq
        · exact heq ▸ hk'
        · exact (hne rfl).elim
      exact hsup hm)
    exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
  · change Ideal.Quotient.mk (ext5 C) q = Ideal.Quotient.mk (ext5 C) p
    symm
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_ext5_iff, map_sub]
    have hpq : proj54 p = proj54 q := by
      conv_lhs => rw [← p.support_sum_monomial_coeff]
      rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not p.support (fun m => m 4 = 0)]
      have hzero : ∑ m ∈ p.support.filter (fun m => ¬m 4 = 0),
          proj54 (MvPolynomial.monomial m (p.coeff m)) = 0 :=
        Finset.sum_eq_zero fun m hm => proj54_monomial_of_last_ne_zero (Finset.mem_filter.mp hm).2 _
      rw [hzero, add_zero]
    rw [hpq, sub_self]; exact Submodule.zero_mem _

private lemma m4_zero_of_mem_support3Cap5_add_last {c : Class3} {k : ℕ} {m : Exponent}
    (hm : m ∈ Support3Cap5 c + k • lastSlotSet) (hm4 : m 4 = 0) : m ∈ Support3Cap5 c := by
  rcases hm with ⟨a, ha, b, hb, rfl⟩
  have hlast : ∀ (n : ℕ) {b : Exponent}, b ∈ n • lastSlotSet → ∀ i : Fin 4, b i.castSucc = 0 := by
    intro n
    induction n with
    | zero => intro b hb i; simp only [zero_smul, Set.mem_zero] at hb; subst hb; simp
    | succ n ih =>
      intro b hb i; rw [succ_nsmul] at hb
      rcases hb with ⟨x, hx, y, hy, rfl⟩
      rw [Finsupp.add_apply, ih hx i, zero_add]
      rcases hy with rfl | rfl
      · simp
      · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
  have hb4 : b 4 = 0 := by rw [Finsupp.add_apply, ha.2.2.2.2, zero_add] at hm4; exact hm4
  have hb0 : b = 0 := by ext i; exact Fin.lastCases hb4 (fun j => hlast k hb j) i
  simpa [hb0] using ha

/-- Master slope comparison for `curveDeg`: `mixedDeg3 cs C {0}` is independent of `cs 1, cs 2, cs 3`
whenever `cs 1 + cs 2 + cs 3` covers `unitClass3`. -/
theorem mixedDeg3_curve_eq_curveDeg {C : Ideal Poly4} (hdim : DimLE4 C 1)
    {cs : Fin 4 → Class3} (hc : ∀ i, Chamber3 (cs i).1)
    (hcov : leClass3 unitClass3 (addClass3 (cs 1) (addClass3 (cs 2) (cs 3)))) :
    mixedDeg3 cs C {0} = curveDeg C (cs 0) := by
  let cs0 : Fin 4 → Class3 := ![cs 0, unitClass3, unitClass3, unitClass3]
  have hc0 : ∀ i, Chamber3 (cs0 i).1 := fun i => by fin_cases i <;> [exact hc 0; exact chamber3_unit; exact chamber3_unit; exact chamber3_unit]
  obtain ⟨N1, a1, c1, hm1, hl1⟩ := gradedHilbert_curve_linear (family3 cs) (zero_mem_family3 cs) (ext5 C) hdim
  obtain ⟨N2, a2, c2, hm2, hl2⟩ := gradedHilbert_curve_linear (family3 cs0) (zero_mem_family3 cs0) (ext5 C) hdim
  have heq1 : mixedDeg3 cs C {0} = c1 0 / 2 := by
    unfold mixedDeg3; simpa using hm1 0
  have heq2 : curveDeg C (cs 0) = c2 0 / 2 := by
    unfold curveDeg mixedDeg3; simpa using hm2 0
  rw [heq1, heq2]
  let R := addClass3 (cs 1) (addClass3 (cs 2) (cs 3))
  let M : ℕ := max (max R.1.1 R.2) 1
  have hR_le : leClass3 R (scaleClass3 M unitClass3) := by
    have hchR : Chamber3 R.1 := chamber3_add (hc 1) (chamber3_add (hc 2) (hc 3))
    have h1 := hchR.1; have h2 := hchR.2
    simp only [leClass3, leCap3, scaleClass3, scaleCap3, unitClass3, unitCap3, M]
    omega
  let N0 := max (max N1 N2) 1
  have hle1 : c2 0 ≤ c1 0 := by
    have hP := coeff1_le_of_eventually_le
      (P := Polynomial.C (a2 + c2 1 * N0 + c2 2 * N0 + c2 3 * N0 + c2 4 * N0) + Polynomial.C (c2 0) * Polynomial.X)
      (Q := Polynomial.C (a1 + c1 1 * (3 * N0) + c1 2 * (3 * N0) + c1 3 * (3 * N0) + c1 4 * (3 * N0)) + Polynomial.C (c1 0) * Polynomial.X)
      (linear_natDegree_le _ _) (linear_natDegree_le _ _)
      (N0 := N0) (M := 0) (fun N hN => by
        let t2 : Grade := grade5 N N0 N0 N0 N0
        let t1 : Grade := grade5 N (3 * N0) (3 * N0) (3 * N0) (3 * N0)
        have ht2 : ∀ i, N2 ≤ t2 i := grade5_le (by omega) (by omega) (by omega) (by omega) (by omega)
        have ht1 : ∀ i, N1 ≤ t1 i := grade5_le (by omega) (by omega) (by omega) (by omega) (by omega)
        have he2 := hl2 t2 ht2
        have he1 := hl1 t1 ht1
        have hsub : ∀ m ∈ diagonalExponents (family3 cs0) t2, m 4 = 0 →
            m ∈ diagonalExponents (family3 cs) t1 := by
          intro m hm hm4
          rw [diagonalExponents_family3 cs0 hc0 t2] at hm
          rw [diagonalExponents_family3 cs hc t1]
          have hm0 := m4_zero_of_mem_support3Cap5_add_last hm hm4
          have h0last : (0 : Exponent) ∈ (t1 (Fin.last 4)) • lastSlotSet :=
            zero_mem_nsmul_lastSlotSet _
          have hle_sum : leClass3 (scaleClass3 2 (sumClass3 cs0 (fun i => t2 i.castSucc)))
              (scaleClass3 2 (sumClass3 cs (fun i => t1 i.castSucc))) := by
            simp only [leClass3, leCap3, scaleClass3, scaleCap3, sumClass3, Fin.sum_univ_four,
              cs0, t1, t2, unitClass3, unitCap3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
            have h1 := hcov.1.1; have h2 := hcov.1.2.1; have h3 := hcov.1.2.2; have h4 := hcov.2
            simp only [addClass3, addCap3, unitClass3, unitCap3] at h1 h2 h3 h4
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
          simpa using Set.add_mem_add (support3Cap5_mono hle_sum hm0) h0last
        have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs0) t2)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) ≤
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs) t1)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) := by
          exact_mod_cast finrank_restrictSupport_mono_mod_X4 C hsub
        rw [he2, he1] at hfin
        simp only [Fin.sum_univ_five, t1, t2, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          add_zero] at hfin ⊢
        push_cast at hfin ⊢; linarith)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hP
    norm_num at hP; exact hP
  have hle2 : c1 0 ≤ c2 0 := by
    have hP := coeff1_le_of_eventually_le
      (P := Polynomial.C (a1 + c1 1 * N0 + c1 2 * N0 + c1 3 * N0 + c1 4 * N0) + Polynomial.C (c1 0) * Polynomial.X)
      (Q := Polynomial.C (a2 + c2 1 * (M * N0) + c2 2 * (M * N0) + c2 3 * (M * N0) + c2 4 * (M * N0)) + Polynomial.C (c2 0) * Polynomial.X)
      (linear_natDegree_le _ _) (linear_natDegree_le _ _)
      (N0 := N0) (M := 0) (fun N hN => by
        let t1 : Grade := grade5 N N0 N0 N0 N0
        let t2 : Grade := grade5 N (M * N0) (M * N0) (M * N0) (M * N0)
        have hM1 : 1 ≤ M := le_max_right _ _
        have hN2 : N2 ≤ N0 := le_trans (le_max_right N1 N2) (le_max_left _ 1)
        have ht1 : ∀ i, N1 ≤ t1 i := grade5_le (by omega) (by omega) (by omega) (by omega) (by omega)
        have ht2 : ∀ i, N2 ≤ t2 i := grade5_le (by omega) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
        have he1 := hl1 t1 ht1
        have he2 := hl2 t2 ht2
        have hsub : ∀ m ∈ diagonalExponents (family3 cs) t1, m 4 = 0 →
            m ∈ diagonalExponents (family3 cs0) t2 := by
          intro m hm hm4
          rw [diagonalExponents_family3 cs hc t1] at hm
          rw [diagonalExponents_family3 cs0 hc0 t2]
          have hm0 := m4_zero_of_mem_support3Cap5_add_last hm hm4
          have h0last : (0 : Exponent) ∈ (t2 (Fin.last 4)) • lastSlotSet :=
            zero_mem_nsmul_lastSlotSet _
          have hle_sum : leClass3 (scaleClass3 2 (sumClass3 cs (fun i => t1 i.castSucc)))
              (scaleClass3 2 (sumClass3 cs0 (fun i => t2 i.castSucc))) := by
            simp only [leClass3, leCap3, scaleClass3, scaleCap3, sumClass3, Fin.sum_univ_four,
              cs0, t1, t2, unitClass3, unitCap3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
            have h1 := hR_le.1.1; have h2 := hR_le.1.2.1; have h3 := hR_le.1.2.2; have h4 := hR_le.2
            simp only [R, addClass3, addCap3, scaleClass3, scaleCap3, unitClass3, unitCap3] at h1 h2 h3 h4
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
          simpa using Set.add_mem_add (support3Cap5_mono hle_sum hm0) h0last
        have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs) t1)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) ≤
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs0) t2)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) := by
          exact_mod_cast finrank_restrictSupport_mono_mod_X4 C hsub
        rw [he1, he2] at hfin
        simp only [Fin.sum_univ_five, t1, t2, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          add_zero] at hfin ⊢
        push_cast at hfin ⊢; linarith)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hP
    norm_num at hP; exact hP
  linarith

/-- **Additivity of `curveDeg` on chamber sums (`curveDeg_add`).** -/
theorem curveDeg_add {C : Ideal Poly4} (hdim : DimLE4 C 1) {c1 c2 : Class3}
    (h1 : Chamber3 c1.1) (h2 : Chamber3 c2.1) :
    curveDeg C (addClass3 c1 c2) = curveDeg C c1 + curveDeg C c2 := by
  let cs12 : Fin 4 → Class3 := ![c1, c2, unitClass3, unitClass3]
  let csSum : Fin 4 → Class3 := ![addClass3 c1 c2, unitClass3, unitClass3, unitClass3]
  have hc12 : ∀ i, Chamber3 (cs12 i).1 := fun i => by fin_cases i <;> [exact h1; exact h2; exact chamber3_unit; exact chamber3_unit]
  have hcSum : ∀ i, Chamber3 (csSum i).1 := fun i => by fin_cases i <;> [exact chamber3_add h1 h2; exact chamber3_unit; exact chamber3_unit; exact chamber3_unit]
  obtain ⟨N1, a1, d1, hm1, hl1⟩ := gradedHilbert_curve_linear (family3 cs12) (zero_mem_family3 cs12) (ext5 C) hdim
  obtain ⟨N2, a2, d2, hm2, hl2⟩ := gradedHilbert_curve_linear (family3 csSum) (zero_mem_family3 csSum) (ext5 C) hdim
  have hd10 : d1 0 / 2 = curveDeg C c1 := by
    rw [← hm1 0]
    have hcov1 : leClass3 unitClass3 (addClass3 (cs12 1) (addClass3 (cs12 2) (cs12 3))) := by
      simp only [cs12, leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3,
        Matrix.cons_val_one, Matrix.cons_val]
      omega
    exact mixedDeg3_curve_eq_curveDeg hdim hc12 hcov1
  have hd11 : d1 1 / 2 = curveDeg C c2 := by
    let cs21 : Fin 4 → Class3 := ![c2, c1, unitClass3, unitClass3]
    have hc21 : ∀ i, Chamber3 (cs21 i).1 := fun i => by fin_cases i <;> [exact h2; exact h1; exact chamber3_unit; exact chamber3_unit]
    have hcov2 : leClass3 unitClass3 (addClass3 (cs21 1) (addClass3 (cs21 2) (cs21 3))) := by
      simp only [cs21, leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3,
        Matrix.cons_val_one, Matrix.cons_val]
      omega
    have hswap : mixedDegree (family3 cs12) (ext5 C) {1} = mixedDegree (family3 cs21) (ext5 C) {0} := by
      obtain ⟨N3, a3, d3, hm3, hl3⟩ := gradedHilbert_curve_linear (family3 cs21) (zero_mem_family3 cs21) (ext5 C) hdim
      rw [hm1 1, hm3 0]
      let N0 := max N1 N3
      have hEq : ∀ N ≥ N0, a1 + d1 0 * N0 + d1 1 * N + d1 2 * N0 + d1 3 * N0 + d1 4 * N0 =
          a3 + d3 0 * N + d3 1 * N0 + d3 2 * N0 + d3 3 * N0 + d3 4 * N0 := by
        intro N hN
        let t1 : Grade := grade5 N0 N N0 N0 N0
        let t3 : Grade := grade5 N N0 N0 N0 N0
        have h1' := hl1 t1 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
        have h3' := hl3 t3 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
        have hdiag_eq : diagonalExponents (family3 cs12) t1 = diagonalExponents (family3 cs21) t3 := by
          rw [diagonalExponents_family3 cs12 hc12 t1, diagonalExponents_family3 cs21 hc21 t3]
          congr 2
          simp only [sumClass3, Fin.sum_univ_four, cs12, cs21, t1, t3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
          refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
        rw [hdiag_eq] at h1'
        have heq := h1'.symm.trans h3'
        simp only [Fin.sum_univ_five, t1, t3, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4] at heq
        linarith
      have hleA := coeff1_le_of_eventually_le
        (P := Polynomial.C (a1 + d1 0 * N0 + d1 2 * N0 + d1 3 * N0 + d1 4 * N0) + Polynomial.C (d1 1) * Polynomial.X)
        (Q := Polynomial.C (a3 + d3 1 * N0 + d3 2 * N0 + d3 3 * N0 + d3 4 * N0) + Polynomial.C (d3 0) * Polynomial.X)
        (linear_natDegree_le _ _) (linear_natDegree_le _ _)
        (N0 := N0) (M := 0) (fun N hN => by simp; linarith [hEq N hN])
      have hleB := coeff1_le_of_eventually_le
        (P := Polynomial.C (a3 + d3 1 * N0 + d3 2 * N0 + d3 3 * N0 + d3 4 * N0) + Polynomial.C (d3 0) * Polynomial.X)
        (Q := Polynomial.C (a1 + d1 0 * N0 + d1 2 * N0 + d1 3 * N0 + d1 4 * N0) + Polynomial.C (d1 1) * Polynomial.X)
        (linear_natDegree_le _ _) (linear_natDegree_le _ _)
        (N0 := N0) (M := 0) (fun N hN => by simp; linarith [hEq N hN])
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hleA hleB
      norm_num at hleA hleB
      linarith
    rw [← hm1 1, hswap]
    exact mixedDeg3_curve_eq_curveDeg hdim hc21 hcov2
  let N0 := max (max N1 N2) 1
  have hdiag_eq : ∀ N ≥ N0,
      a1 + d1 0 * N + d1 1 * N + d1 2 * (3 * N0) + d1 3 * (3 * N0) + d1 4 * N0 =
      a2 + d2 0 * N + d2 1 * (2 * N0) + d2 2 * (2 * N0) + d2 3 * (2 * N0) + d2 4 * N0 := by
    intro N hN
    let t1 : Grade := grade5 N N (3 * N0) (3 * N0) N0
    let t2 : Grade := grade5 N (2 * N0) (2 * N0) (2 * N0) N0
    have h1' := hl1 t1 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have h2' := hl2 t2 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hdeq : diagonalExponents (family3 cs12) t1 = diagonalExponents (family3 csSum) t2 := by
      rw [diagonalExponents_family3 cs12 hc12 t1, diagonalExponents_family3 csSum hcSum t2]
      congr 2
      simp only [sumClass3, Fin.sum_univ_four, cs12, csSum, addClass3, addCap3, t1, t2,
        unitClass3, unitCap3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
    rw [hdeq] at h1'
    have heq := h1'.symm.trans h2'
    simp only [Fin.sum_univ_five, t1, t2, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4] at heq
    push_cast at heq ⊢; linarith
  have hleA := coeff1_le_of_eventually_le
    (P := Polynomial.C (a1 + d1 2 * (3 * N0) + d1 3 * (3 * N0) + d1 4 * N0) + Polynomial.C (d1 0 + d1 1) * Polynomial.X)
    (Q := Polynomial.C (a2 + d2 1 * (2 * N0) + d2 2 * (2 * N0) + d2 3 * (2 * N0) + d2 4 * N0) + Polynomial.C (d2 0) * Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0 := N0) (M := 0) (fun N hN => by simp; linarith [hdiag_eq N hN])
  have hleB := coeff1_le_of_eventually_le
    (P := Polynomial.C (a2 + d2 1 * (2 * N0) + d2 2 * (2 * N0) + d2 3 * (2 * N0) + d2 4 * N0) + Polynomial.C (d2 0) * Polynomial.X)
    (Q := Polynomial.C (a1 + d1 2 * (3 * N0) + d1 3 * (3 * N0) + d1 4 * N0) + Polynomial.C (d1 0 + d1 1) * Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0 := N0) (M := 0) (fun N hN => by simp; linarith [hdiag_eq N hN])
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hleA hleB
  norm_num at hleA hleB
  have hsum_eq : curveDeg C (addClass3 c1 c2) = d2 0 / 2 := by
    unfold curveDeg mixedDeg3; simpa using hm2 0
  linarith

theorem curveDeg_zero {C : Ideal Poly4} (hdim : DimLE4 C 1) : curveDeg C zeroClass3 = 0 := by
  have h := curveDeg_add hdim (c1 := zeroClass3) (c2 := zeroClass3) chamber3_zero chamber3_zero
  have hz : addClass3 zeroClass3 zeroClass3 = zeroClass3 := rfl
  rw [hz] at h
  linarith

theorem curveDeg_scale {C : Ideal Poly4} (hdim : DimLE4 C 1) {c : Class3} (hc : Chamber3 c.1)
    (n : ℕ) : curveDeg C (scaleClass3 n c) = (n : ℚ) * curveDeg C c := by
  induction n with
  | zero =>
    have hz : scaleClass3 0 c = zeroClass3 := by simp [scaleClass3, scaleCap3, zeroClass3, zeroCap3]
    rw [hz, curveDeg_zero hdim]; simp
  | succ n ih =>
    have hadd : scaleClass3 (n + 1) c = addClass3 (scaleClass3 n c) c := by
      rcases c with ⟨⟨d, t, u⟩, a⟩
      simp [scaleClass3, scaleCap3, addClass3, addCap3, Nat.succ_mul]
    rw [hadd, curveDeg_add hdim (chamber3_scale hc n) hc, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- **Coordinatewise Monotonicity of `curveDeg` (`curveDeg_mono`).** -/
theorem curveDeg_mono {C : Ideal Poly4} (hdim : DimLE4 C 1) {c1 c2 : Class3}
    (h1 : Chamber3 c1.1) (h2 : Chamber3 c2.1) (hle : leClass3 c1 c2) :
    curveDeg C c1 ≤ curveDeg C c2 := by
  let cs1 : Fin 4 → Class3 := ![c1, unitClass3, unitClass3, unitClass3]
  let cs2 : Fin 4 → Class3 := ![c2, unitClass3, unitClass3, unitClass3]
  have hc1 : ∀ i, Chamber3 (cs1 i).1 := fun i => by fin_cases i <;> [exact h1; exact chamber3_unit; exact chamber3_unit; exact chamber3_unit]
  have hc2 : ∀ i, Chamber3 (cs2 i).1 := fun i => by fin_cases i <;> [exact h2; exact chamber3_unit; exact chamber3_unit; exact chamber3_unit]
  obtain ⟨N1, a1, d1, hm1, hl1⟩ := gradedHilbert_curve_linear (family3 cs1) (zero_mem_family3 cs1) (ext5 C) hdim
  obtain ⟨N2, a2, d2, hm2, hl2⟩ := gradedHilbert_curve_linear (family3 cs2) (zero_mem_family3 cs2) (ext5 C) hdim
  let N0 := max N1 N2
  have hP := coeff1_le_of_eventually_le
    (P := Polynomial.C (a1 + d1 1 * N0 + d1 2 * N0 + d1 3 * N0 + d1 4 * N0) + Polynomial.C (d1 0) * Polynomial.X)
    (Q := Polynomial.C (a2 + d2 1 * N0 + d2 2 * N0 + d2 3 * N0 + d2 4 * N0) + Polynomial.C (d2 0) * Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0 := N0) (M := 0) (fun N hN => by
      let t : Grade := grade5 N N0 N0 N0 N0
      have h1' := hl1 t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
      have h2' := hl2 t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
      have hsub : ∀ m ∈ diagonalExponents (family3 cs1) t, m 4 = 0 →
          m ∈ diagonalExponents (family3 cs2) t := by
        intro m hm hm4
        rw [diagonalExponents_family3 cs1 hc1 t] at hm
        rw [diagonalExponents_family3 cs2 hc2 t]
        have hm0 := m4_zero_of_mem_support3Cap5_add_last hm hm4
        have h0last : (0 : Exponent) ∈ (t (Fin.last 4)) • lastSlotSet :=
          zero_mem_nsmul_lastSlotSet _
        have hle_sum : leClass3 (scaleClass3 2 (sumClass3 cs1 (fun i => t i.castSucc)))
            (scaleClass3 2 (sumClass3 cs2 (fun i => t i.castSucc))) := by
          simp only [leClass3, leCap3, scaleClass3, scaleCap3, sumClass3, Fin.sum_univ_four,
            cs1, cs2, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
          have := hle.1.1; have := hle.1.2.1; have := hle.1.2.2; have := hle.2
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
        simpa using Set.add_mem_add (support3Cap5_mono hle_sum hm0) h0last
      have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs1) t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) ≤
          (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs2) t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) := by
        exact_mod_cast finrank_restrictSupport_mono_mod_X4 C hsub
      rw [h1', h2'] at hfin
      simp only [Fin.sum_univ_five, t, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        add_zero] at hfin ⊢
      linarith)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hP
  norm_num at hP
  have heq1 : curveDeg C c1 = d1 0 / 2 := by unfold curveDeg mixedDeg3; simpa using hm1 0
  have heq2 : curveDeg C c2 = d2 0 / 2 := by unfold curveDeg mixedDeg3; simpa using hm2 0
  linarith

/-- **Exact Bridge to `IsolatedJet22JSpec.deg3Cap` (`deg3Cap_eq_curveDeg`):**
For every 1-dimensional ideal `C : Ideal Poly4` and chamber triple `L0`,
`deg3Cap C L0 = curveDeg C (L0, 0)`. -/
theorem deg3Cap_eq_curveDeg {C : Ideal Poly4} (hdim : DimLE4 C 1) {L0 : Cap3} (hL0 : Chamber3 L0) :
    deg3Cap C L0 = curveDeg C (L0, 0) := by
  let B : Family :=
    ![Support3Cap5 (L0, 0), Support3Cap5 unitClass3, {0}, {0}, lastSlotSet]
  have : ∀ i, Finite (B i) := fun i => by
    fin_cases i
    · change Finite (Support3Cap5 (L0, 0)); infer_instance
    · change Finite (Support3Cap5 unitClass3); infer_instance
    · change Finite ({0} : Set Exponent); exact (Set.finite_singleton _).to_subtype
    · change Finite ({0} : Set Exponent); exact (Set.finite_singleton _).to_subtype
    · change Finite lastSlotSet; infer_instance
  have h0B : ∀ i, (0 : Exponent) ∈ B i := fun i => by
    fin_cases i
    · exact zero_mem_support3Cap5 _
    · exact zero_mem_support3Cap5 _
    · exact Set.mem_singleton _
    · exact Set.mem_singleton _
    · exact Or.inl rfl
  obtain ⟨NB, aB, dB, hmB, hlB⟩ := gradedHilbert_curve_linear B h0B (ext5 C) hdim
  have hdiagB : ∀ t : Grade,
      diagonalExponents B t =
        Support3Cap5 (addClass3 (scaleClass3 (t 0) (L0, 0)) (scaleClass3 (t 1) unitClass3)) +
          (t 4) • lastSlotSet := by
    intro t
    have hstep : ∀ (S : Set Exponent) (k : ℕ),
        {m | ∃ f : Fin k → Exponent, (∀ j, f j ∈ S) ∧ m = ∑ j, f j} = k • S := by
      intro S k
      induction k with
      | zero =>
        ext m; simp only [Set.mem_ofPred_eq, zero_smul, Set.mem_zero]
        constructor
        · rintro ⟨_, _, rfl⟩; simp
        · rintro rfl; exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
      | succ k ih =>
        ext m; rw [succ_nsmul]; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨f, hf, rfl⟩
          rw [Fin.sum_univ_castSucc]
          exact Set.add_mem_add (ih ▸ ⟨fun j => f j.castSucc, fun j => hf j.castSucc, rfl⟩)
            (hf (Fin.last k))
        · rintro ⟨a, ha, b, hb, rfl⟩
          rw [← ih] at ha; rcases ha with ⟨f, hf, rfl⟩
          refine ⟨Fin.snoc f b, fun j => Fin.lastCases (by simpa using hb) (fun j' => by simpa using hf j') j, ?_⟩
          rw [Fin.sum_univ_castSucc]; simp
    have hdiag_sum : diagonalExponents B t = ∑ i : Fin 5, (t i) • B i := by
      ext m
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact finset_sum_mem_sum Finset.univ fun i _ =>
          (hstep (B i) (t i)) ▸ ⟨u i, hu i, rfl⟩
      · intro hm
        rw [Fin.sum_univ_five] at hm
        rcases hm with ⟨_, ⟨_, ⟨_, ⟨a0, ha0, a1, ha1, rfl⟩, a2, ha2, rfl⟩, a3, ha3, rfl⟩, a4, ha4, rfl⟩
        rw [← hstep] at ha0 ha1 ha2 ha3 ha4
        rcases ha0 with ⟨u0, hu0, rfl⟩
        rcases ha1 with ⟨u1, hu1, rfl⟩
        rcases ha2 with ⟨u2, hu2, rfl⟩
        rcases ha3 with ⟨u3, hu3, rfl⟩
        rcases ha4 with ⟨u4, hu4, rfl⟩
        refine ⟨fun i => match i with
          | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1 | ⟨2, _⟩ => u2 | ⟨3, _⟩ => u3 | ⟨4, _⟩ => u4,
          fun i => by fin_cases i <;> [exact hu0; exact hu1; exact hu2; exact hu3; exact hu4], ?_⟩
        rw [Fin.sum_univ_five]
    rw [hdiag_sum, Fin.sum_univ_five]
    have hz2 : (t 2) • ({0} : Set Exponent) = 0 := by
      have h : ∀ k : ℕ, k • ({0} : Set Exponent) = 0 := fun k => by
        induction k with | zero => simp | succ k ih => rw [succ_nsmul, ih]; ext x; simp
      exact h (t 2)
    have hz3 : (t 3) • ({0} : Set Exponent) = 0 := by
      have h : ∀ k : ℕ, k • ({0} : Set Exponent) = 0 := fun k => by
        induction k with | zero => simp | succ k ih => rw [succ_nsmul, ih]; ext x; simp
      exact h (t 3)
    change (t 0) • Support3Cap5 (L0, 0) + (t 1) • Support3Cap5 unitClass3 +
        (t 2) • ({0} : Set Exponent) + (t 3) • ({0} : Set Exponent) + (t 4) • lastSlotSet = _
    rw [hz2, hz3, add_zero, add_zero, support3Cap5_nsmul hL0 (t 0),
      support3Cap5_nsmul chamber3_unit (t 1),
      support3Cap5_add (chamber3_scale hL0 (t 0)) (chamber3_scale chamber3_unit (t 1))]
  let S1 := Support3Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2 + 1) 1
  let S2 := Support3Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2 + 1) 1
  have h0S1 : (0 : Fin 4 →₀ ℕ) ∈ S1 := by simp [S1, Support3Cap]
  have h0S2 : (0 : Fin 4 →₀ ℕ) ∈ S2 := by simp [S2, Support3Cap]
  have hP1 : MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S1)) =
      Polynomial.C aB + Polynomial.C (dB 0 + dB 1 + dB 2 + dB 3 + dB 4) * Polynomial.X := by
    rw [← affineHilbertPolynomial_ext5_eq C S1 h0S1]
    symm
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := max NB 1) fun N hN => ?_
    let t : Grade := grade5 N N N N N
    have hlt := hlB t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hquot := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (emb45Exp '' S1) GeoField N)
      ((ext5 C).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S1))) (ext5 C)
      (MvPolynomial.monomialMap GeoField (emb45Exp '' S1)) le_rfl (fun _ _ h => h)
    have haff := K1_13_6_2_4_1_2.affine_image (emb45Exp '' S1) ⟨0, h0S1, emb45Exp_zero⟩ N
    have hfin_eq : MvPolynomial.affineHilbertFunction
        ((ext5 C).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S1))) N =
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (emb45Exp '' S1) GeoField N).map
          (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [hquot, haff]
      have hS1eq : N • (emb45Exp '' S1) = Support3Cap5 (scaleClass3 N ((L0.1 + 1, L0.2.1 + 1, L0.2.2 + 1), 1)) := by
        have h1 : emb45Exp '' S1 = Support3Cap5 ((L0.1 + 1, L0.2.1 + 1, L0.2.2 + 1), 1) :=
          (support3Cap5_eq_image ((L0.1 + 1, L0.2.1 + 1, L0.2.2 + 1), 1)).symm
        rw [h1, support3Cap5_nsmul (chamber3_add hL0 chamber3_unit) N]
      have hB_eq : addClass3 (scaleClass3 (t 0) (L0, 0)) (scaleClass3 (t 1) unitClass3) =
          scaleClass3 N ((L0.1 + 1, L0.2.1 + 1, L0.2.2 + 1), 1) := by
        simp only [t, addClass3, addCap3, scaleClass3, scaleCap3, unitClass3, unitCap3,
          grade5_0, grade5_1]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
      rw [hS1eq]
      apply le_antisymm
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm _ => ?_
        rw [hdiagB t, hB_eq]
        simpa using Set.add_mem_add hm (zero_mem_nsmul_lastSlotSet (t 4))
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm hm4 => ?_
        rw [hdiagB t, hB_eq] at hm
        exact m4_zero_of_mem_support3Cap5_add_last hm hm4
    rw [hfin_eq, hlt]
    simp only [Fin.sum_univ_five, t, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hP2 : MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S2)) =
      Polynomial.C aB + Polynomial.C (2 * dB 0 + dB 1 + dB 2 + dB 3 + dB 4) * Polynomial.X := by
    rw [← affineHilbertPolynomial_ext5_eq C S2 h0S2]
    symm
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := max NB 1) fun N hN => ?_
    let t : Grade := grade5 (2 * N) N N N N
    have hlt := hlB t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hquot := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (emb45Exp '' S2) GeoField N)
      ((ext5 C).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S2))) (ext5 C)
      (MvPolynomial.monomialMap GeoField (emb45Exp '' S2)) le_rfl (fun _ _ h => h)
    have haff := K1_13_6_2_4_1_2.affine_image (emb45Exp '' S2) ⟨0, h0S2, emb45Exp_zero⟩ N
    have hfin_eq : MvPolynomial.affineHilbertFunction
        ((ext5 C).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S2))) N =
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (emb45Exp '' S2) GeoField N).map
          (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [hquot, haff]
      have hS2eq : N • (emb45Exp '' S2) = Support3Cap5 (scaleClass3 N ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2 + 1), 1)) := by
        have h2 : emb45Exp '' S2 = Support3Cap5 ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2 + 1), 1) :=
          (support3Cap5_eq_image ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2 + 1), 1)).symm
        rw [h2, support3Cap5_nsmul (chamber3_add (chamber3_scale hL0 2) chamber3_unit) N]
      have hB_eq : addClass3 (scaleClass3 (t 0) (L0, 0)) (scaleClass3 (t 1) unitClass3) =
          scaleClass3 N ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2 + 1), 1) := by
        simp only [t, addClass3, addCap3, scaleClass3, scaleCap3, unitClass3, unitCap3,
          grade5_0, grade5_1]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
      rw [hS2eq]
      apply le_antisymm
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm _ => ?_
        rw [hdiagB t, hB_eq]
        simpa using Set.add_mem_add hm (zero_mem_nsmul_lastSlotSet (t 4))
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm hm4 => ?_
        rw [hdiagB t, hB_eq] at hm
        exact m4_zero_of_mem_support3Cap5_add_last hm hm4
    rw [hfin_eq, hlt]
    simp only [Fin.sum_univ_five, t, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  have hdeg_eq : deg3Cap C L0 = dB 0 := by
    unfold deg3Cap
    change (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S2))).coeff 1 -
      (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S1))).coeff 1 = dB 0
    rw [hP2, hP1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      one_ne_zero, ite_false, ite_true, zero_add]
    ring
  let cs0 : Fin 4 → Class3 := ![(L0, 0), unitClass3, unitClass3, unitClass3]
  have hc0 : ∀ i, Chamber3 (cs0 i).1 := fun i => by fin_cases i <;> [exact hL0; exact chamber3_unit; exact chamber3_unit; exact chamber3_unit]
  obtain ⟨N0', a0, d0, hm0, hl0⟩ := gradedHilbert_curve_linear (family3 cs0) (zero_mem_family3 cs0) (ext5 C) hdim
  let K0 := max (max NB N0') 1
  have hEq0 : ∀ N ≥ K0,
      aB + dB 0 * (2 * N) + dB 1 * (6 * K0) + dB 2 * K0 + dB 3 * K0 + dB 4 * K0 =
      a0 + d0 0 * N + d0 1 * K0 + d0 2 * K0 + d0 3 * K0 + d0 4 * K0 := by
    intro N hN
    let tB : Grade := grade5 (2 * N) (6 * K0) K0 K0 K0
    let t0 : Grade := grade5 N K0 K0 K0 K0
    have hB' := hlB tB (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have h0' := hl0 t0 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hdeq : diagonalExponents B tB = diagonalExponents (family3 cs0) t0 := by
      rw [hdiagB tB, diagonalExponents_family3 cs0 hc0 t0]
      congr 2
      simp only [addClass3, addCap3, scaleClass3, scaleCap3, sumClass3, Fin.sum_univ_four,
        cs0, tB, t0, unitClass3, unitCap3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        grade5_0, grade5_1, grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
    rw [hdeq] at hB'
    have heq := hB'.symm.trans h0'
    simp only [Fin.sum_univ_five, tB, t0, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4] at heq
    push_cast at heq ⊢; linarith
  have hleA := coeff1_le_of_eventually_le
    (P := Polynomial.C (aB + dB 1 * (6 * K0) + dB 2 * K0 + dB 3 * K0 + dB 4 * K0) + Polynomial.C (2 * dB 0) * Polynomial.X)
    (Q := Polynomial.C (a0 + d0 1 * K0 + d0 2 * K0 + d0 3 * K0 + d0 4 * K0) + Polynomial.C (d0 0) * Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0 := K0) (M := 0) (fun N hN => by simp; linarith [hEq0 N hN])
  have hleB := coeff1_le_of_eventually_le
    (P := Polynomial.C (a0 + d0 1 * K0 + d0 2 * K0 + d0 3 * K0 + d0 4 * K0) + Polynomial.C (d0 0) * Polynomial.X)
    (Q := Polynomial.C (aB + dB 1 * (6 * K0) + dB 2 * K0 + dB 3 * K0 + dB 4 * K0) + Polynomial.C (2 * dB 0) * Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0 := K0) (M := 0) (fun N hN => by simp; linarith [hEq0 N hN])
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hleA hleB
  norm_num at hleA hleB
  have hcurve : curveDeg C (L0, 0) = d0 0 / 2 := by unfold curveDeg mixedDeg3; simpa using hm0 0
  linarith

/-! ### 7. Bridge from `Source2` (`TriRectAmbient` / `toPoly4`) to `Poly4` and `jetPoint` -/

/-- Lift a 1-pole `Source2` polynomial into `Poly4 = MvPolynomial (Fin 4) BaseField`. -/
def sourceToPoly4 (P : Koala6971.Order2.Source2) : Poly4 :=
  MvPolynomial.map (algebraMap (Polynomial L) BaseField) (Koala7000.Anchor25Q.toPoly4 P)

theorem sourceToPoly4_hasCap3 {D w t u A : ℕ} {P : Koala6971.Order2.Source2}
    (hP : P ∈ Koala7000.TriNodeRank.TriRectAmbient D w t u A 0) :
    HasCap3 ((D, t, u), A) (sourceToPoly4 P) := by
  intro m hm
  have hm' := MvPolynomial.support_map_subset (algebraMap (Polynomial L) BaseField) _ hm
  have hne : (Koala7000.Anchor25Q.toPoly4 P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
  have hex : ∃ a, ((Koala7000.Anchor25Q.toPoly4 P).coeff m).coeff a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by ext n; exact hall n)
  obtain ⟨a, ha⟩ := hex
  have h1p : Koala7000.Anchor25Q.IsOnePole P := Koala7000.Anchor25Q.isOnePole_of_rect hP
  have hcoeff : Koala6971.Order2.coeffAt2 P (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) a
      (Finsupp.single 0 (m 3)) ≠ 0 := by
    have heq := Koala7000.Anchor25Q.coeff_toPoly4 h1p m a
    simpa [heq] using ha
  by_contra hnot
  apply hcoeff
  refine hP _ a _ fun htri => hnot ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := htri.1.1; simpa [Koala7000.Plucker.jetMon3] using this
  · have := htri.1.2.1; simpa [Koala7000.Plucker.jetMon3] using this
  · have := htri.1.2.2.1; simpa [Koala7000.Plucker.jetMon3] using this
  · have := htri.2.1; simpa using this

private lemma evalAt2_ofPoly4 (Q : MvPolynomial (Fin 4) (Polynomial L)) (z : K) (g : Polynomial K) :
    Koala6971.Order2.evalAt2 (Koala7000.Anchor25Q.ofPoly4 Q) z g =
      MvPolynomial.aeval ![liftPoly g, (liftPoly g).derivative, Koala6971.Order2.hasse2 (liftPoly g),
        Polynomial.C (algebraMap K L z)] Q := by
  induction Q using MvPolynomial.induction_on with
  | C f =>
    simp only [Koala7000.Anchor25Q.ofPoly4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      Koala6971.Order2.evalAt2_C]
    rw [Polynomial.map_map]
    have hcomp : (Koala6971.Order2.evalSeedAt z).comp MvPolynomial.C = RingHom.id L := by
      ext c
      change MvPolynomial.aeval (K1_14_1.seedPair z) (MvPolynomial.C c) = c
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hcomp, Polynomial.map_id]
  | add p q hp hq =>
    rw [map_add, map_add, Koala6971.Order2.evalAt2_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Koala6971.Order2.evalAt2_mul, hp]
    refine congrArg (_ * ·) ?_
    rw [Koala7000.Anchor25Q.ofPoly4, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    match i with
    | ⟨0, _⟩ =>
      change Koala6971.Order2.evalAt2 (MvPolynomial.X 0) z g = liftPoly g
      rw [Koala6971.Order2.evalAt2, MvPolynomial.eval₂Hom_X']
      rfl
    | ⟨1, _⟩ =>
      change Koala6971.Order2.evalAt2 (MvPolynomial.X 1) z g = (liftPoly g).derivative
      rw [Koala6971.Order2.evalAt2, MvPolynomial.eval₂Hom_X']
      rfl
    | ⟨2, _⟩ =>
      change Koala6971.Order2.evalAt2 (MvPolynomial.X 2) z g = Koala6971.Order2.hasse2 (liftPoly g)
      rw [Koala6971.Order2.evalAt2, MvPolynomial.eval₂Hom_X']
      rfl
    | ⟨3, _⟩ =>
      change Koala6971.Order2.evalAt2 (MvPolynomial.C (Polynomial.C (MvPolynomial.X 0))) z g =
        Polynomial.C (algebraMap K L z)
      rw [Koala6971.Order2.evalAt2_C, Polynomial.map_C]
      congr 1
      change MvPolynomial.aeval (K1_14_1.seedPair z) (MvPolynomial.X 0) = algebraMap K L z
      rw [MvPolynomial.aeval_X]
      rfl

theorem aeval_jetPoint_sourceToPoly4 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) {P : Koala6971.Order2.Source2}
    (h1p : Koala7000.Anchor25Q.IsOnePole P) :
    MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 P) =
      algebraMap (Polynomial L) BaseField (Koala6971.Order2.evalAt2 P (M.label γ) (F.scalar γ)) := by
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  let zL := algebraMap K L (M.label γ)
  unfold sourceToPoly4 jetPoint
  rw [MvPolynomial.aeval_map_algebraMap]
  have hpoly : MvPolynomial.aeval ![sL, sL.derivative, Koala6971.Order2.hasse2 sL, Polynomial.C zL]
      (Koala7000.Anchor25Q.toPoly4 P) = Koala6971.Order2.evalAt2 P (M.label γ) (F.scalar γ) := by
    rw [← evalAt2_ofPoly4, Koala7000.Anchor25Q.ofPoly4_toPoly4 h1p]
  rw [← hpoly]
  have hcomp : MvPolynomial.aeval ![ι sL, ι sL.derivative, ι (Koala6971.Order2.hasse2 sL), ι (Polynomial.C zL)] =
      (Algebra.ofId (Polynomial L) BaseField).comp
        (MvPolynomial.aeval ![sL, sL.derivative, Koala6971.Order2.hasse2 sL, Polynomial.C zL]) := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Algebra.ofId_apply]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  exact congrArg (fun f : MvPolynomial (Fin 4) (Polynomial L) →ₐ[Polynomial L] BaseField =>
    f (Koala7000.Anchor25Q.toPoly4 P)) hcomp

end
end Koala7000.Bezout3Cap

