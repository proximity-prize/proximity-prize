import ProximityPrize.SubmissionLower.Bezout3Cap7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

/-!
# Four-Cap Clipped Multigraded Intersection Engine (`Bezout4Cap7014.lean`)

Formalizes the 4-cap clipped toric/multigraded intersection theory over
`Poly4 = MvPolynomial (Fin 4) BaseField` (`0 = Y, 1 = Z, 2 = E, 3 = z`),
where the fourth cap `w` enforces the clipped weight bound `e 1 + 2 * e 2 ≤ w`
(i.e. `j + 2 * l ≤ w`):

1. Computable 4-cap combinatorics (`Cap4`, `Class4`, `Chamber4`, `env4`, `J4Z`, `M4Z`,
   `J4`, `M4`, `I4`, extremal rays `(1,0,0,0), (1,1,0,1), (1,1,1,2), (2,2,1,2)`),
   symmetry, multilinearity, coordinate-axis nonnegativity `M4Z x y e_r ≥ 0`,
   and coordinatewise monotonicity on `Chamber4`.
2. Monomial supports (`Support4Cap`, `Support4Cap3`, `Support4Cap5`), exact Minkowski
   additivity on `Chamber4`, and exact closed-form lattice count polynomial
   (`card_Support4Cap3_eq`, `card_Support4Cap_eq_mul_count4`, `card_support4Cap5_eq`)
   whose leading homogeneous cubic term in `(d, t, u, w)` is `J4 / 6`.
3. Exact bridge to `Low48BentCycle` reusing `Koala7000.Bezout3Cap` (`ext5`, `DimLE4`,
   `LengthAt4`, `pointKer4`, `one_le_lengthAt4`, `affineHilbertPolynomial_ext5_eq`,
   `lastSlotSet`):
   - `mixedDeg4_bot_eq_I4`, `mixedDeg4_nonneg`, `properCut4_poly4`,
     `cycleComparison4_poly4`, `divisorBound4_poly4`, `mixedDeg4_pointKer4`,
     `point_component4_poly4`,
   - `curveDeg4`, `mixedDeg4_curve_eq_curveDeg4`, `curveDeg4_add`, `curveDeg4_zero`,
     `curveDeg4_scale`, `curveDeg4_mono`,
   - `deg4Cap` and `deg4Cap_eq_curveDeg4`,
   - `HasCap4`, `cap4OfRow`, `chamber4_cap4OfRow`, and `hasCap4_of_sourceToPoly4`.
-/

namespace Koala7014.Bezout4Cap

open Polynomial MvPolynomial Finset
open K1 (K)
open K1_14 (L liftPoly)
open K1_13_6 (GenericField GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 Support3Cap Support3Cap3
  support3Cap_finite support3Cap3_finite)
open Koala7000.Bezout3Cap (Cap3 Class3 Chamber3 J3 J3Z emb45Exp emb45Exp_apply_castSucc
  emb45Exp_apply_last emb45Exp_zero emb45Exp_add emb45Exp_single toGeo5 proj54 ext5
  proj54_toGeo5 proj54_X_last proj54_rename ker_proj54 mem_ext5_iff ext5_colon
  ext5_isLeftRegular ext5_sup_span ext5_bot affineHilbertFunction_ext5_eq
  affineHilbertPolynomial_ext5_eq lastSlotSet lastSlotSet_finite instFiniteLastSlotSet
  lastSlotSet_nsmul_finite zero_mem_nsmul_lastSlotSet LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4
  pointKer4_injective HasCap3 sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open scoped BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

/-! ### 1. Computable Four-Cap Combinatorics -/

/-- Four-cap tuple `(d, t, u, w)` enforcing `i + j + l ≤ d`, `j + l ≤ t`, `l ≤ u`, `j + 2*l ≤ w`. -/
abbrev Cap4 := ℕ × ℕ × ℕ × ℕ

/-- Four-cap polynomial class `(s, A)` pairing jet cap `s : Cap4` with parameter degree `A`. -/
abbrev Class4 := Cap4 × ℕ

/-- Four-cap nef chamber: `0 ≤ u ≤ t ≤ d` and `max t (2*u) ≤ w ≤ t + u`. -/
def Chamber4 (s : Cap4) : Prop :=
  s.2.2.1 ≤ s.2.1 ∧ s.2.1 ≤ s.1 ∧ max s.2.1 (2 * s.2.2.1) ≤ s.2.2.2 ∧ s.2.2.2 ≤ s.2.1 + s.2.2.1

def addCap4 (x y : Cap4) : Cap4 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def scaleCap4 (n : ℕ) (x : Cap4) : Cap4 :=
  (n * x.1, n * x.2.1, n * x.2.2.1, n * x.2.2.2)

def addClass4 (x y : Class4) : Class4 := (addCap4 x.1 y.1, x.2 + y.2)
def scaleClass4 (n : ℕ) (x : Class4) : Class4 := (scaleCap4 n x.1, n * x.2)

def zeroCap4 : Cap4 := (0, 0, 0, 0)
def unitCap4 : Cap4 := (1, 1, 1, 2)
def zeroClass4 : Class4 := (zeroCap4, 0)
def unitClass4 : Class4 := (unitCap4, 1)

def UClass4 : Class4 := ((0, 0, 0, 0), 1)
def J0Class4 : Class4 := ((1, 1, 1, 2), 0)
def Y0Class4 : Class4 := ((1, 0, 0, 0), 0)

/-- The four extremal rays of `Chamber4`. -/
def ray1 : Cap4 := (1, 0, 0, 0)
def ray2 : Cap4 := (1, 1, 0, 1)
def ray3 : Cap4 := (1, 1, 1, 2)
def ray4 : Cap4 := (2, 2, 1, 2)

def leCap4 (x y : Cap4) : Prop :=
  x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2.1 ≤ y.2.2.1 ∧ x.2.2.2 ≤ y.2.2.2

def leClass4 (x y : Class4) : Prop := leCap4 x.1 y.1 ∧ x.2 ≤ y.2

def maxCap4 (x y : Cap4) : Cap4 :=
  (max x.1 y.1, max x.2.1 y.2.1, max x.2.2.1 y.2.2.1, max x.2.2.2 y.2.2.2)

def maxClass4 (x y : Class4) : Class4 := (maxCap4 x.1 y.1, max x.2 y.2)

/-- Embed an unclipped `Cap3 = (d, t, u)` into `Cap4` as `(d, t, u, t + u)`. -/
def toCap4 (s : Cap3) : Cap4 := (s.1, s.2.1, s.2.2, s.2.1 + s.2.2)

/-- Smallest chamber envelope above `(d, t, u, w) : ℤ⁴`, matching `clipped_polytope.py`. -/
def env4 (d t u w : ℤ) : Cap4 :=
  let u' : ℤ := max 0 u
  let t0 : ℤ := max u' t
  let w' : ℤ := max w (max t0 (2 * u'))
  let t' : ℤ := max t0 (w' - u')
  let d' : ℤ := max t' d
  (d'.toNat, t'.toNat, u'.toNat, w'.toNat)

/-- Clipped 4-cap cubic volume polynomial `J4Z (d, t, u, w) = 6 * vol(P(d,t,u,w))`. -/
def J4Z (d t u w : ℤ) : ℤ :=
  let a := t + u - w
  u * (6 * d * t - 3 * d * u - 3 * t * t + u * u) - a * a * (3 * (d - t) + a)

/-- Clipped 4-cap polarized symmetric trilinear form `M4Z`, matching `clipped_polytope.py`. -/
def M4Z (x y z : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let d := x.1; let t := x.2.1; let u := x.2.2.1; let w := x.2.2.2
  let D := y.1; let T := y.2.1; let U := y.2.2.1; let W := y.2.2.2
  let e := z.1; let h := z.2.1; let i := z.2.2.1; let j := z.2.2.2
  let a := t + u - w; let A := T + U - W; let b := h + i - j
  d * (T * i + h * U - U * i) + D * (t * i + h * u - u * i) + e * (t * U + T * u - u * U)
    - u * T * h - U * t * h - i * t * T + u * U * i
    - (d - t) * A * b - (D - T) * a * b - (e - h) * a * A - a * A * b

def cap4Z (s : Cap4) : ℤ × ℤ × ℤ × ℤ := (s.1, s.2.1, s.2.2.1, s.2.2.2)

def J4 (s : Cap4) : ℤ := J4Z s.1 s.2.1 s.2.2.1 s.2.2.2

def M4 (x y z : Cap4) : ℤ := M4Z (cap4Z x) (cap4Z y) (cap4Z z)

def I4 (c0 c1 c2 c3 : Class4) : ℤ :=
  (c0.2 : ℤ) * M4 c1.1 c2.1 c3.1 +
  (c1.2 : ℤ) * M4 c0.1 c2.1 c3.1 +
  (c2.2 : ℤ) * M4 c0.1 c1.1 c3.1 +
  (c3.2 : ℤ) * M4 c0.1 c1.1 c2.1

theorem chamber4_zero : Chamber4 zeroCap4 := by simp [Chamber4, zeroCap4]
theorem chamber4_unit : Chamber4 unitCap4 := by simp [Chamber4, unitCap4]
theorem chamber4_U : Chamber4 UClass4.1 := by simp [Chamber4, UClass4]
theorem chamber4_J0 : Chamber4 J0Class4.1 := by simp [Chamber4, J0Class4]
theorem chamber4_Y0 : Chamber4 Y0Class4.1 := by simp [Chamber4, Y0Class4]

theorem chamber4_ray1 : Chamber4 ray1 := by simp [Chamber4, ray1]
theorem chamber4_ray2 : Chamber4 ray2 := by simp [Chamber4, ray2]
theorem chamber4_ray3 : Chamber4 ray3 := by simp [Chamber4, ray3]
theorem chamber4_ray4 : Chamber4 ray4 := by simp [Chamber4, ray4]

theorem chamber4_toCap3 {s : Cap4} (hs : Chamber4 s) : Chamber3 (s.1, s.2.1, s.2.2.1) :=
  ⟨hs.1, hs.2.1⟩

theorem chamber4_of_chamber3 {s : Cap3} (hs : Chamber3 s) : Chamber4 (toCap4 s) := by
  rcases s with ⟨d, t, u⟩
  unfold Chamber3 at hs
  unfold Chamber4 toCap4
  dsimp only at hs ⊢
  omega

theorem chamber4_add {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    Chamber4 (addCap4 x y) := by
  rcases x with ⟨dx, tx, ux, wx⟩; rcases y with ⟨dy, ty, uy, wy⟩
  unfold Chamber4 addCap4 at *
  dsimp only at *
  omega

theorem chamber4_scale {x : Cap4} (hx : Chamber4 x) (n : ℕ) :
    Chamber4 (scaleCap4 n x) := by
  rcases x with ⟨dx, tx, ux, wx⟩
  unfold Chamber4 scaleCap4 at *
  dsimp only at *
  refine ⟨Nat.mul_le_mul_left n hx.1, Nat.mul_le_mul_left n hx.2.1, ?_, ?_⟩
  · have ht : tx ≤ wx := le_trans (le_max_left _ _) hx.2.2.1
    have hu : 2 * ux ≤ wx := le_trans (le_max_right _ _) hx.2.2.1
    refine max_le (Nat.mul_le_mul_left n ht) ?_
    calc 2 * (n * ux) = n * (2 * ux) := by ring
      _ ≤ n * wx := Nat.mul_le_mul_left n hu
  · calc n * wx ≤ n * (tx + ux) := Nat.mul_le_mul_left n hx.2.2.2
      _ = n * tx + n * ux := Nat.mul_add n tx ux

theorem chamber4_max {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    Chamber4 (maxCap4 x y) := by
  rcases x with ⟨dx, tx, ux, wx⟩; rcases y with ⟨dy, ty, uy, wy⟩
  unfold Chamber4 maxCap4 at *
  dsimp only at *
  omega

theorem chamber4_env4 (d t u w : ℤ) : Chamber4 (env4 d t u w) := by
  unfold Chamber4 env4
  dsimp only
  omega

theorem env4_ge (d t u w : ℤ) :
    d ≤ (env4 d t u w).1 ∧ t ≤ (env4 d t u w).2.1 ∧
    u ≤ (env4 d t u w).2.2.1 ∧ w ≤ (env4 d t u w).2.2.2 := by
  unfold env4
  dsimp only
  omega

theorem env4_eq_self {s : Cap4} (hs : Chamber4 s) :
    env4 s.1 s.2.1 s.2.2.1 s.2.2.2 = s := by
  rcases s with ⟨d, t, u, w⟩
  unfold Chamber4 at hs
  unfold env4
  dsimp only at hs ⊢
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)

/-- Exact nonnegative decomposition of every `Chamber4` cap along the 4 extremal rays
`(1,0,0,0), (1,1,0,1), (1,1,1,2), (2,2,1,2)`, with `a = t + u - w`. -/
theorem cap4_ray_decomp {s : Cap4} (hs : Chamber4 s) :
    let d := s.1; let t := s.2.1; let u := s.2.2.1; let w := s.2.2.2
    let a := t + u - w
    a ≤ u ∧ u + a ≤ t ∧
    s = addCap4 (addCap4 (addCap4 (scaleCap4 (d - t) ray1) (scaleCap4 (t - u - a) ray2))
          (scaleCap4 (u - a) ray3)) (scaleCap4 a ray4) := by
  rcases s with ⟨d, t, u, w⟩
  unfold Chamber4 at hs
  dsimp only at hs ⊢
  refine ⟨by omega, by omega, ?_⟩
  unfold addCap4 scaleCap4 ray1 ray2 ray3 ray4
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)

theorem leCap4_refl (x : Cap4) : leCap4 x x := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem leCap4_trans {x y z : Cap4} (h1 : leCap4 x y) (h2 : leCap4 y z) : leCap4 x z :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem leClass4_refl (x : Class4) : leClass4 x x := ⟨leCap4_refl x.1, le_rfl⟩

theorem leClass4_trans {x y z : Class4} (h1 : leClass4 x y) (h2 : leClass4 y z) : leClass4 x z :=
  ⟨leCap4_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem leCap4_max_left (x y : Cap4) : leCap4 x (maxCap4 x y) := by
  rcases x with ⟨dx, tx, ux, wx⟩; rcases y with ⟨dy, ty, uy, wy⟩
  unfold leCap4 maxCap4; dsimp only; omega

theorem leCap4_max_right (x y : Cap4) : leCap4 y (maxCap4 x y) := by
  rcases x with ⟨dx, tx, ux, wx⟩; rcases y with ⟨dy, ty, uy, wy⟩
  unfold leCap4 maxCap4; dsimp only; omega

theorem leClass4_max_left (x y : Class4) : leClass4 x (maxClass4 x y) :=
  ⟨leCap4_max_left x.1 y.1, le_max_left _ _⟩

theorem leClass4_max_right (x y : Class4) : leClass4 y (maxClass4 x y) :=
  ⟨leCap4_max_right x.1 y.1, le_max_right _ _⟩

theorem M4Z_diag (x : ℤ × ℤ × ℤ × ℤ) : M4Z x x x = J4Z x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold M4Z J4Z; ring

theorem M4_diag (x : Cap4) : M4 x x x = J4 x := M4Z_diag (cap4Z x)

theorem M4Z_symm12 (x y z : ℤ × ℤ × ℤ × ℤ) : M4Z x y z = M4Z y x z := by
  unfold M4Z; ring

theorem M4Z_symm23 (x y z : ℤ × ℤ × ℤ × ℤ) : M4Z x y z = M4Z x z y := by
  unfold M4Z; ring

theorem M4Z_add_left (x1 x2 y z : ℤ × ℤ × ℤ × ℤ) :
    M4Z (x1.1 + x2.1, x1.2.1 + x2.2.1, x1.2.2.1 + x2.2.2.1, x1.2.2.2 + x2.2.2.2) y z =
      M4Z x1 y z + M4Z x2 y z := by
  unfold M4Z; ring

theorem M4Z_smul_left (k : ℤ) (x y z : ℤ × ℤ × ℤ × ℤ) :
    M4Z (k * x.1, k * x.2.1, k * x.2.2.1, k * x.2.2.2) y z = k * M4Z x y z := by
  unfold M4Z; ring

theorem M4_symm12 (x y z : Cap4) : M4 x y z = M4 y x z := M4Z_symm12 _ _ _
theorem M4_symm23 (x y z : Cap4) : M4 x y z = M4 x z y := M4Z_symm23 _ _ _

theorem M4_add_left (x1 x2 y z : Cap4) : M4 (addCap4 x1 x2) y z = M4 x1 y z + M4 x2 y z := by
  have h : cap4Z (addCap4 x1 x2) =
      ((cap4Z x1).1 + (cap4Z x2).1, (cap4Z x1).2.1 + (cap4Z x2).2.1,
       (cap4Z x1).2.2.1 + (cap4Z x2).2.2.1, (cap4Z x1).2.2.2 + (cap4Z x2).2.2.2) := by
    simp [cap4Z, addCap4]
  unfold M4; rw [h]; exact M4Z_add_left (cap4Z x1) (cap4Z x2) (cap4Z y) (cap4Z z)

theorem M4_scale_left (n : ℕ) (x y z : Cap4) : M4 (scaleCap4 n x) y z = (n : ℤ) * M4 x y z := by
  have h : cap4Z (scaleCap4 n x) =
      ((n : ℤ) * (cap4Z x).1, (n : ℤ) * (cap4Z x).2.1,
       (n : ℤ) * (cap4Z x).2.2.1, (n : ℤ) * (cap4Z x).2.2.2) := by
    simp [cap4Z, scaleCap4]
  unfold M4; rw [h]; exact M4Z_smul_left (n : ℤ) (cap4Z x) (cap4Z y) (cap4Z z)

/-- Coordinate-axis nonnegativity of `M4Z` on `Chamber4`, proved via the 4 extremal ray coordinates
`(c1, c2, c3, c4) = (d - t, w - 2*u, w - t, t + u - w)`. -/
theorem M4Z_axis_nonneg {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    0 ≤ M4Z (cap4Z x) (cap4Z y) (1, 0, 0, 0) ∧
    0 ≤ M4Z (cap4Z x) (cap4Z y) (0, 1, 0, 0) ∧
    0 ≤ M4Z (cap4Z x) (cap4Z y) (0, 0, 1, 0) ∧
    0 ≤ M4Z (cap4Z x) (cap4Z y) (0, 0, 0, 1) := by
  rcases x with ⟨dx, tx, ux, wx⟩; rcases y with ⟨dy, ty, uy, wy⟩
  unfold Chamber4 at hx hy
  dsimp only at hx hy
  set c1x : ℤ := (dx : ℤ) - tx
  set c2x : ℤ := (wx : ℤ) - 2 * ux
  set c3x : ℤ := (wx : ℤ) - tx
  set c4x : ℤ := (tx : ℤ) + ux - wx
  set c1y : ℤ := (dy : ℤ) - ty
  set c2y : ℤ := (wy : ℤ) - 2 * uy
  set c3y : ℤ := (wy : ℤ) - ty
  set c4y : ℤ := (ty : ℤ) + uy - wy
  have hc1x : 0 ≤ c1x := by omega
  have hc2x : 0 ≤ c2x := by omega
  have hc3x : 0 ≤ c3x := by omega
  have hc4x : 0 ≤ c4x := by omega
  have hc1y : 0 ≤ c1y := by omega
  have hc2y : 0 ≤ c2y := by omega
  have hc3y : 0 ≤ c3y := by omega
  have hc4y : 0 ≤ c4y := by omega
  have he1 : M4Z (cap4Z (dx, tx, ux, wx)) (cap4Z (dy, ty, uy, wy)) (1, 0, 0, 0) =
      c2x * c3y + c2x * c4y + c3x * c2y + c3x * c3y + 2 * c3x * c4y +
      c4x * c2y + 2 * c4x * c3y + 2 * c4x * c4y := by
    unfold M4Z cap4Z; dsimp only [c1x, c2x, c3x, c4x, c1y, c2y, c3y, c4y]; ring
  have he2 : M4Z (cap4Z (dx, tx, ux, wx)) (cap4Z (dy, ty, uy, wy)) (0, 1, 0, 0) =
      c1x * c3y + c3x * c1y := by
    unfold M4Z cap4Z; dsimp only [c1x, c2x, c3x, c4x, c1y, c2y, c3y, c4y]; ring
  have he3 : M4Z (cap4Z (dx, tx, ux, wx)) (cap4Z (dy, ty, uy, wy)) (0, 0, 1, 0) =
      c1x * c2y + c2x * c1y + c2x * c2y + c2x * c4y + c4x * c2y := by
    unfold M4Z cap4Z; dsimp only [c1x, c2x, c3x, c4x, c1y, c2y, c3y, c4y]; ring
  have he4 : M4Z (cap4Z (dx, tx, ux, wx)) (cap4Z (dy, ty, uy, wy)) (0, 0, 0, 1) =
      c1x * c4y + c4x * c1y + c4x * c4y := by
    unfold M4Z cap4Z; dsimp only [c1x, c2x, c3x, c4x, c1y, c2y, c3y, c4y]; ring
  rw [he1, he2, he3, he4]
  refine ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem M4_nonneg {x y z : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) (_hz : Chamber4 z) :
    0 ≤ M4 x y z := by
  have hax := M4Z_axis_nonneg hx hy
  have hdecomp : M4 x y z =
      (z.1 : ℤ) * M4Z (cap4Z x) (cap4Z y) (1, 0, 0, 0) +
      (z.2.1 : ℤ) * M4Z (cap4Z x) (cap4Z y) (0, 1, 0, 0) +
      (z.2.2.1 : ℤ) * M4Z (cap4Z x) (cap4Z y) (0, 0, 1, 0) +
      (z.2.2.2 : ℤ) * M4Z (cap4Z x) (cap4Z y) (0, 0, 0, 1) := by
    unfold M4 M4Z cap4Z; ring
  rw [hdecomp]
  have hz1 : (0 : ℤ) ≤ z.1 := Nat.cast_nonneg _
  have hz2 : (0 : ℤ) ≤ z.2.1 := Nat.cast_nonneg _
  have hz3 : (0 : ℤ) ≤ z.2.2.1 := Nat.cast_nonneg _
  have hz4 : (0 : ℤ) ≤ z.2.2.2 := Nat.cast_nonneg _
  linarith [mul_nonneg hz1 hax.1, mul_nonneg hz2 hax.2.1,
    mul_nonneg hz3 hax.2.2.1, mul_nonneg hz4 hax.2.2.2]

theorem M4_mono_right {x y z1 z2 : Cap4} (hx : Chamber4 x) (hy : Chamber4 y)
    (hle : leCap4 z1 z2) : M4 x y z1 ≤ M4 x y z2 := by
  have hax := M4Z_axis_nonneg hx hy
  have hdiff : M4 x y z2 - M4 x y z1 =
      ((z2.1 : ℤ) - z1.1) * M4Z (cap4Z x) (cap4Z y) (1, 0, 0, 0) +
      ((z2.2.1 : ℤ) - z1.2.1) * M4Z (cap4Z x) (cap4Z y) (0, 1, 0, 0) +
      ((z2.2.2.1 : ℤ) - z1.2.2.1) * M4Z (cap4Z x) (cap4Z y) (0, 0, 1, 0) +
      ((z2.2.2.2 : ℤ) - z1.2.2.2) * M4Z (cap4Z x) (cap4Z y) (0, 0, 0, 1) := by
    unfold M4 M4Z cap4Z; ring
  have hd1 : (0 : ℤ) ≤ (z2.1 : ℤ) - z1.1 := by have := hle.1; omega
  have hd2 : (0 : ℤ) ≤ (z2.2.1 : ℤ) - z1.2.1 := by have := hle.2.1; omega
  have hd3 : (0 : ℤ) ≤ (z2.2.2.1 : ℤ) - z1.2.2.1 := by have := hle.2.2.1; omega
  have hd4 : (0 : ℤ) ≤ (z2.2.2.2 : ℤ) - z1.2.2.2 := by have := hle.2.2.2; omega
  linarith [mul_nonneg hd1 hax.1, mul_nonneg hd2 hax.2.1,
    mul_nonneg hd3 hax.2.2.1, mul_nonneg hd4 hax.2.2.2]

theorem M4_mono {x1 x2 y1 y2 z1 z2 : Cap4}
    (_hx1 : Chamber4 x1) (hx2 : Chamber4 x2)
    (hy1 : Chamber4 y1) (hy2 : Chamber4 y2)
    (hz1 : Chamber4 z1) (_hz2 : Chamber4 z2)
    (hlex : leCap4 x1 x2) (hley : leCap4 y1 y2) (hlez : leCap4 z1 z2) :
    M4 x1 y1 z1 ≤ M4 x2 y2 z2 := by
  calc M4 x1 y1 z1
      = M4 y1 z1 x1 := by rw [M4_symm12, M4_symm23]
    _ ≤ M4 y1 z1 x2 := M4_mono_right hy1 hz1 hlex
    _ = M4 x2 z1 y1 := by rw [M4_symm23, M4_symm12, M4_symm23]
    _ ≤ M4 x2 z1 y2 := M4_mono_right hx2 hz1 hley
    _ = M4 x2 y2 z1 := M4_symm23 _ _ _
    _ ≤ M4 x2 y2 z2 := M4_mono_right hx2 hy2 hlez

theorem J4_nonneg {x : Cap4} (hx : Chamber4 x) : 0 ≤ J4 x := by
  rw [← M4_diag]; exact M4_nonneg hx hx hx

theorem J4_superadd {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    J4 x + J4 y ≤ J4 (addCap4 x y) := by
  rw [← M4_diag, ← M4_diag, ← M4_diag]
  have hexp : M4 (addCap4 x y) (addCap4 x y) (addCap4 x y) =
      M4 x x x + 3 * M4 x x y + 3 * M4 x y y + M4 y y y := by
    unfold M4 M4Z cap4Z addCap4; push_cast; ring
  rw [hexp]
  have h1 := M4_nonneg hx hx hy
  have h2 := M4_nonneg hx hy hy
  linarith

theorem J4_mono {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) (hle : leCap4 x y) :
    J4 x ≤ J4 y := by
  rw [← M4_diag, ← M4_diag]
  exact M4_mono hx hy hx hy hx hy hle hle hle

theorem J4_le_J3 {x : Cap4} (hx : Chamber4 x) : J4 x ≤ J3 (x.1, x.2.1, x.2.2.1) := by
  rcases x with ⟨d, t, u, w⟩
  unfold Chamber4 at hx; dsimp only at hx
  unfold J4 J4Z J3 J3Z; dsimp only
  set a : ℤ := (t : ℤ) + u - w
  have ha : 0 ≤ a := by omega
  have hdt : 0 ≤ (d : ℤ) - t := by omega
  have hpen : 0 ≤ a * a * (3 * ((d : ℤ) - t) + a) := by positivity
  linarith

theorem I4_diag (c : Class4) : I4 c c c c = 4 * (c.2 : ℤ) * J4 c.1 := by
  unfold I4; rw [M4_diag]; ring

theorem I4_nonneg {c0 c1 c2 c3 : Class4}
    (h0 : Chamber4 c0.1) (h1 : Chamber4 c1.1) (h2 : Chamber4 c2.1) (h3 : Chamber4 c3.1) :
    0 ≤ I4 c0 c1 c2 c3 := by
  unfold I4
  have m0 := M4_nonneg h1 h2 h3
  have m1 := M4_nonneg h0 h2 h3
  have m2 := M4_nonneg h0 h1 h3
  have m3 := M4_nonneg h0 h1 h2
  have a0 : (0 : ℤ) ≤ c0.2 := Nat.cast_nonneg _
  have a1 : (0 : ℤ) ≤ c1.2 := Nat.cast_nonneg _
  have a2 : (0 : ℤ) ≤ c2.2 := Nat.cast_nonneg _
  have a3 : (0 : ℤ) ≤ c3.2 := Nat.cast_nonneg _
  linarith [mul_nonneg a0 m0, mul_nonneg a1 m1, mul_nonneg a2 m2, mul_nonneg a3 m3]

theorem I4_symm01 (c0 c1 c2 c3 : Class4) : I4 c0 c1 c2 c3 = I4 c1 c0 c2 c3 := by
  unfold I4
  rw [M4_symm12 c0.1 c1.1 c3.1, M4_symm12 c0.1 c1.1 c2.1]
  ring

theorem I4_symm12 (c0 c1 c2 c3 : Class4) : I4 c0 c1 c2 c3 = I4 c0 c2 c1 c3 := by
  unfold I4
  rw [M4_symm12 c1.1 c2.1 c3.1, M4_symm23 c0.1 c1.1 c2.1]
  ring

theorem I4_symm23 (c0 c1 c2 c3 : Class4) : I4 c0 c1 c2 c3 = I4 c0 c1 c3 c2 := by
  unfold I4
  rw [M4_symm23 c1.1 c2.1 c3.1, M4_symm23 c0.1 c2.1 c3.1]
  ring

theorem I4_add_left (c0 c0' c1 c2 c3 : Class4) :
    I4 (addClass4 c0 c0') c1 c2 c3 = I4 c0 c1 c2 c3 + I4 c0' c1 c2 c3 := by
  unfold I4 addClass4
  dsimp only
  rw [Nat.cast_add, M4_add_left, M4_add_left, M4_add_left]
  ring

theorem I4_scale_left (n : ℕ) (c0 c1 c2 c3 : Class4) :
    I4 (scaleClass4 n c0) c1 c2 c3 = (n : ℤ) * I4 c0 c1 c2 c3 := by
  unfold I4 scaleClass4
  dsimp only
  rw [Nat.cast_mul, M4_scale_left, M4_scale_left, M4_scale_left]
  ring

theorem I4_mono_left {c0 c0' c1 c2 c3 : Class4}
    (h1 : Chamber4 c1.1) (h2 : Chamber4 c2.1) (h3 : Chamber4 c3.1) (hle : leClass4 c0 c0') :
    I4 c0 c1 c2 c3 ≤ I4 c0' c1 c2 c3 := by
  unfold I4
  have ha : (c0.2 : ℤ) ≤ c0'.2 := by exact_mod_cast hle.2
  have hm0 := M4_nonneg h1 h2 h3
  have hm1 : M4 c0.1 c2.1 c3.1 ≤ M4 c0'.1 c2.1 c3.1 := by
    rw [M4_symm12 c0.1 c2.1 c3.1, M4_symm23 c2.1 c0.1 c3.1,
      M4_symm12 c0'.1 c2.1 c3.1, M4_symm23 c2.1 c0'.1 c3.1]
    exact M4_mono_right h2 h3 hle.1
  have hm2 : M4 c0.1 c1.1 c3.1 ≤ M4 c0'.1 c1.1 c3.1 := by
    rw [M4_symm12 c0.1 c1.1 c3.1, M4_symm23 c1.1 c0.1 c3.1,
      M4_symm12 c0'.1 c1.1 c3.1, M4_symm23 c1.1 c0'.1 c3.1]
    exact M4_mono_right h1 h3 hle.1
  have hm3 : M4 c0.1 c1.1 c2.1 ≤ M4 c0'.1 c1.1 c2.1 := by
    rw [M4_symm12 c0.1 c1.1 c2.1, M4_symm23 c1.1 c0.1 c2.1,
      M4_symm12 c0'.1 c1.1 c2.1, M4_symm23 c1.1 c0'.1 c2.1]
    exact M4_mono_right h1 h2 hle.1
  nlinarith [Nat.cast_nonneg (α := ℤ) c1.2, Nat.cast_nonneg (α := ℤ) c2.2,
    Nat.cast_nonneg (α := ℤ) c3.2]

theorem I4_mono {c0 c0' c1 c1' c2 c2' c3 c3' : Class4}
    (h0' : Chamber4 c0'.1) (h1 : Chamber4 c1.1) (h1' : Chamber4 c1'.1)
    (h2 : Chamber4 c2.1) (h2' : Chamber4 c2'.1) (h3 : Chamber4 c3.1)
    (hle0 : leClass4 c0 c0') (hle1 : leClass4 c1 c1')
    (hle2 : leClass4 c2 c2') (hle3 : leClass4 c3 c3') :
    I4 c0 c1 c2 c3 ≤ I4 c0' c1' c2' c3' := by
  calc I4 c0 c1 c2 c3
      ≤ I4 c0' c1 c2 c3 := I4_mono_left h1 h2 h3 hle0
    _ = I4 c1 c0' c2 c3 := I4_symm01 _ _ _ _
    _ ≤ I4 c1' c0' c2 c3 := I4_mono_left h0' h2 h3 hle1
    _ = I4 c2 c0' c1' c3 := by rw [I4_symm12, I4_symm01, I4_symm12]
    _ ≤ I4 c2' c0' c1' c3 := I4_mono_left h0' h1' h3 hle2
    _ = I4 c3 c0' c1' c2' := by rw [I4_symm23, I4_symm12, I4_symm01, I4_symm12, I4_symm23]
    _ ≤ I4 c3' c0' c1' c2' := I4_mono_left h0' h1' h2' hle3
    _ = I4 c0' c1' c2' c3' := by rw [I4_symm01, I4_symm12, I4_symm23]

/-! ### 2. Four-Cap Supports, Minkowski Additivity, and Exact Lattice Count -/

/-- Four-cap clipped monomial support in `Fin 4` (`0 = Y, 1 = Z, 2 = E, 3 = z`):
`e 3 ≤ A`, `e 2 ≤ u`, `e 1 + e 2 ≤ t`, `e 1 + 2 * e 2 ≤ w`, `e 0 + e 1 + e 2 ≤ d`. -/
def Support4Cap (d t u w A : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {e | e 3 ≤ A ∧ e 2 ≤ u ∧ e 1 + e 2 ≤ t ∧ e 1 + 2 * e 2 ≤ w ∧ e 0 + e 1 + e 2 ≤ d}

/-- Four-cap clipped jet monomial support in `Fin 3` (`0 = Y, 1 = Z, 2 = E`):
`e 2 ≤ u`, `e 1 + e 2 ≤ t`, `e 1 + 2 * e 2 ≤ w`, `e 0 + e 1 + e 2 ≤ d`. -/
def Support4Cap3 (d t u w : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {e | e 2 ≤ u ∧ e 1 + e 2 ≤ t ∧ e 1 + 2 * e 2 ≤ w ∧ e 0 + e 1 + e 2 ≤ d}

/-- Exact computable 3-variable lattice count `count4 d t u w` matching `clipped_polytope.py`. -/
def count4 (d t u w : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (u + 1), ∑ j ∈ Finset.range (min (t - l) (w - 2 * l) + 1), (d - j - l + 1)

theorem Support4Cap_subset_Support3Cap (d t u w A : ℕ) :
    Support4Cap d t u w A ⊆ Support3Cap d t u A := by
  intro e he
  exact ⟨he.2.2.2.2, he.2.2.1, he.2.1, he.1⟩

theorem Support4Cap3_subset_Support3Cap3 (d t u w : ℕ) :
    Support4Cap3 d t u w ⊆ Support3Cap3 d t u := by
  intro e he
  exact ⟨he.2.2.2, he.2.1, he.1⟩

theorem Support4Cap_finite (d t u w A : ℕ) : (Support4Cap d t u w A).Finite :=
  (support3Cap_finite d t u A).subset (Support4Cap_subset_Support3Cap d t u w A)

instance instFiniteSupport4Cap (d t u w A : ℕ) : Finite (Support4Cap d t u w A) :=
  (Support4Cap_finite d t u w A).to_subtype

theorem Support4Cap3_finite (d t u w : ℕ) : (Support4Cap3 d t u w).Finite :=
  (support3Cap3_finite d t u).subset (Support4Cap3_subset_Support3Cap3 d t u w)

instance instFiniteSupport4Cap3 (d t u w : ℕ) : Finite (Support4Cap3 d t u w) :=
  (Support4Cap3_finite d t u w).to_subtype

theorem zero_mem_Support4Cap (d t u w A : ℕ) : (0 : Fin 4 →₀ ℕ) ∈ Support4Cap d t u w A := by
  simp [Support4Cap]

theorem zero_mem_Support4Cap3 (d t u w : ℕ) : (0 : Fin 3 →₀ ℕ) ∈ Support4Cap3 d t u w := by
  simp [Support4Cap3]

theorem Support4Cap_mono {d1 t1 u1 w1 A1 d2 t2 u2 w2 A2 : ℕ}
    (hd : d1 ≤ d2) (ht : t1 ≤ t2) (hu : u1 ≤ u2) (hw : w1 ≤ w2) (hA : A1 ≤ A2) :
    Support4Cap d1 t1 u1 w1 A1 ⊆ Support4Cap d2 t2 u2 w2 A2 := by
  intro e he
  exact ⟨he.1.trans hA, he.2.1.trans hu, he.2.2.1.trans ht,
    he.2.2.2.1.trans hw, he.2.2.2.2.trans hd⟩

theorem Support4Cap3_mono {d1 t1 u1 w1 d2 t2 u2 w2 : ℕ}
    (hd : d1 ≤ d2) (ht : t1 ≤ t2) (hu : u1 ≤ u2) (hw : w1 ≤ w2) :
    Support4Cap3 d1 t1 u1 w1 ⊆ Support4Cap3 d2 t2 u2 w2 := by
  intro e he
  exact ⟨he.1.trans hu, he.2.1.trans ht, he.2.2.1.trans hw, he.2.2.2.trans hd⟩

/-- Core explicit Minkowski splitting lemma for two `Chamber4` caps. -/
private lemma split_cap4_triple {d1 t1 u1 w1 d2 t2 u2 w2 y z e : ℕ}
    (h1 : Chamber4 (d1, t1, u1, w1)) (h2 : Chamber4 (d2, t2, u2, w2))
    (he : e ≤ u1 + u2) (hze : z + e ≤ t1 + t2) (hz2e : z + 2 * e ≤ w1 + w2)
    (hyze : y + z + e ≤ d1 + d2) :
    ∃ y1 z1 e1 y2 z2 e2 : ℕ,
      y1 + y2 = y ∧ z1 + z2 = z ∧ e1 + e2 = e ∧
      e1 ≤ u1 ∧ z1 + e1 ≤ t1 ∧ z1 + 2 * e1 ≤ w1 ∧ y1 + z1 + e1 ≤ d1 ∧
      e2 ≤ u2 ∧ z2 + e2 ≤ t2 ∧ z2 + 2 * e2 ≤ w2 ∧ y2 + z2 + e2 ≤ d2 := by
  unfold Chamber4 at h1 h2
  dsimp only at h1 h2
  by_cases hcase : e ≤ (w1 - t1) + (w2 - t2)
  · let e1 := min e (w1 - t1)
    let e2 := e - e1
    let z1 := min z (t1 - e1)
    let z2 := z - z1
    let y1 := min y (d1 - (z1 + e1))
    let y2 := y - y1
    refine ⟨y1, z1, e1, y2, z2, e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [y1, y2, z1, z2, e1, e2]; omega
  · let e1 := min u1 (e - (w2 - t2))
    let e2 := e - e1
    let z1 := min z (w1 - 2 * e1)
    let z2 := z - z1
    let y1 := min y (d1 - (z1 + e1))
    let y2 := y - y1
    refine ⟨y1, z1, e1, y2, z2, e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [y1, y2, z1, z2, e1, e2]; omega

/-- Minkowski additivity for 3-variable clipped supports on `Chamber4`. -/
theorem Support4Cap3_add {s1 s2 : Cap4} (h1 : Chamber4 s1) (h2 : Chamber4 s2) :
    Support4Cap3 s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 + Support4Cap3 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 =
      Support4Cap3 (s1.1 + s2.1) (s1.2.1 + s2.2.1) (s1.2.2.1 + s2.2.2.1) (s1.2.2.2 + s2.2.2.2) := by
  ext m
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [Support4Cap3, Set.mem_ofPred_eq, Finsupp.add_apply] at ha hb ⊢
    omega
  · intro hm
    simp only [Support4Cap3, Set.mem_ofPred_eq] at hm
    obtain ⟨y1, z1, e1, y2, z2, e2, hy, hz, he, h1e, h1ze, h1w, h1d, h2e, h2ze, h2w, h2d⟩ :=
      split_cap4_triple h1 h2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    let v1 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![y1, z1, e1]
    let v2 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![y2, z2, e2]
    refine ⟨v1, ⟨h1e, h1ze, h1w, h1d⟩, v2, ⟨h2e, h2ze, h2w, h2d⟩, ?_⟩
    ext i
    fin_cases i
    · exact hy
    · exact hz
    · exact he

/-- Minkowski additivity for 4-variable clipped supports on `Chamber4`. -/
theorem Support4Cap_add {c1 c2 : Class4} (h1 : Chamber4 c1.1) (h2 : Chamber4 c2.1) :
    Support4Cap c1.1.1 c1.1.2.1 c1.1.2.2.1 c1.1.2.2.2 c1.2 +
      Support4Cap c2.1.1 c2.1.2.1 c2.1.2.2.1 c2.1.2.2.2 c2.2 =
    Support4Cap (c1.1.1 + c2.1.1) (c1.1.2.1 + c2.1.2.1)
      (c1.1.2.2.1 + c2.1.2.2.1) (c1.1.2.2.2 + c2.1.2.2.2) (c1.2 + c2.2) := by
  ext m
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply] at ha hb ⊢
    omega
  · intro hm
    simp only [Support4Cap, Set.mem_ofPred_eq] at hm
    obtain ⟨y1, z1, e1, y2, z2, e2, hy, hz, he, h1e, h1ze, h1w, h1d, h2e, h2ze, h2w, h2d⟩ :=
      split_cap4_triple h1 h2 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
    let x1 := min (m 3) c1.2
    let x2 := m 3 - x1
    have hx : x1 + x2 = m 3 ∧ x1 ≤ c1.2 ∧ x2 ≤ c2.2 := by dsimp [x1, x2]; omega
    let v1 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![y1, z1, e1, x1]
    let v2 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![y2, z2, e2, x2]
    refine ⟨v1, ⟨hx.2.1, h1e, h1ze, h1w, h1d⟩, v2, ⟨hx.2.2, h2e, h2ze, h2w, h2d⟩, ?_⟩
    ext i
    fin_cases i
    · exact hy
    · exact hz
    · exact he
    · exact hx.1

theorem Support4Cap_zero : Support4Cap 0 0 0 0 0 = 0 := by
  ext m
  simp only [Support4Cap, Set.mem_ofPred_eq, Set.mem_zero]
  constructor
  · rintro ⟨h3, h2, h12, _, h012⟩
    ext i; fin_cases i
    · change m 0 = 0; omega
    · change m 1 = 0; omega
    · change m 2 = 0; omega
    · change m 3 = 0; omega
  · rintro rfl; simp

theorem Support4Cap_nsmul {c : Class4} (hc : Chamber4 c.1) (n : ℕ) :
    n • Support4Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2 =
      Support4Cap (n * c.1.1) (n * c.1.2.1) (n * c.1.2.2.1) (n * c.1.2.2.2) (n * c.2) := by
  induction n with
  | zero => simpa using Support4Cap_zero.symm
  | succ n ih =>
    rw [succ_nsmul, ih]
    have hadd := Support4Cap_add (c1 := scaleClass4 n c) (c2 := c) (chamber4_scale hc n) hc
    simp only [scaleClass4, scaleCap4] at hadd
    rw [hadd]
    simp only [Nat.succ_mul]

/-- 4-cap clipped support embedded in `Fin 5 →₀ ℕ` (`m 4 = 0`). -/
def Support4Cap5 (c : Class4) : Set Exponent :=
  {m | m 3 ≤ c.2 ∧ m 2 ≤ c.1.2.2.1 ∧ m 1 + m 2 ≤ c.1.2.1 ∧
       m 1 + 2 * m 2 ≤ c.1.2.2.2 ∧ m 0 + m 1 + m 2 ≤ c.1.1 ∧ m 4 = 0}

noncomputable section

lemma support4Cap5_eq_image (c : Class4) :
    Support4Cap5 c = emb45Exp '' Support4Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2 := by
  ext m
  constructor
  · intro hm
    let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    refine ⟨m4, ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩, ?_⟩
    ext i
    fin_cases i
    · exact emb45Exp_apply_castSucc m4 0
    · exact emb45Exp_apply_castSucc m4 1
    · exact emb45Exp_apply_castSucc m4 2
    · exact emb45Exp_apply_castSucc m4 3
    · change emb45Exp m4 4 = m 4
      rw [emb45Exp_apply_last]; exact hm.2.2.2.2.2.symm
  · rintro ⟨m4, hm4, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, emb45Exp_apply_last m4⟩
    · change emb45Exp m4 (3 : Fin 4).castSucc ≤ c.2
      simp only [emb45Exp_apply_castSucc]; exact hm4.1
    · change emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.2.2.1
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.1
    · change emb45Exp m4 (1 : Fin 4).castSucc + emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.2.1
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.2.1
    · change emb45Exp m4 (1 : Fin 4).castSucc + 2 * emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.2.2.2
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.2.2.1
    · change emb45Exp m4 (0 : Fin 4).castSucc + emb45Exp m4 (1 : Fin 4).castSucc +
        emb45Exp m4 (2 : Fin 4).castSucc ≤ c.1.1
      simp only [emb45Exp_apply_castSucc]; exact hm4.2.2.2.2

theorem support4Cap5_finite (c : Class4) : (Support4Cap5 c).Finite := by
  rw [support4Cap5_eq_image]
  exact (Support4Cap_finite _ _ _ _ _).image _

instance instFiniteSupport4Cap5 (c : Class4) : Finite (Support4Cap5 c) :=
  (support4Cap5_finite c).to_subtype

theorem zero_mem_support4Cap5 (c : Class4) : (0 : Exponent) ∈ Support4Cap5 c := by
  simp [Support4Cap5]

theorem support4Cap5_mono {c1 c2 : Class4} (h : leClass4 c1 c2) :
    Support4Cap5 c1 ⊆ Support4Cap5 c2 := by
  intro m hm
  exact ⟨hm.1.trans h.2, hm.2.1.trans h.1.2.2.1, hm.2.2.1.trans h.1.2.1,
    hm.2.2.2.1.trans h.1.2.2.2, hm.2.2.2.2.1.trans h.1.1, hm.2.2.2.2.2⟩

theorem support4Cap5_zero : Support4Cap5 zeroClass4 = 0 := by
  ext m
  simp only [Support4Cap5, zeroClass4, zeroCap4, Set.mem_ofPred_eq, Set.mem_zero]
  constructor
  · rintro ⟨h3, h2, h12, _, h012, h4⟩
    ext i; fin_cases i
    · change m 0 = 0; omega
    · change m 1 = 0; omega
    · change m 2 = 0; omega
    · change m 3 = 0; omega
    · change m 4 = 0; omega
  · rintro rfl; simp

/-- Minkowski additivity on `Support4Cap5` over `Chamber4`. -/
theorem support4Cap5_add {c1 c2 : Class4} (h1 : Chamber4 c1.1) (h2 : Chamber4 c2.1) :
    Support4Cap5 c1 + Support4Cap5 c2 = Support4Cap5 (addClass4 c1 c2) := by
  rw [support4Cap5_eq_image, support4Cap5_eq_image, support4Cap5_eq_image]
  have himg : emb45Exp '' Support4Cap c1.1.1 c1.1.2.1 c1.1.2.2.1 c1.1.2.2.2 c1.2 +
      emb45Exp '' Support4Cap c2.1.1 c2.1.2.1 c2.1.2.2.1 c2.1.2.2.2 c2.2 =
      emb45Exp '' (Support4Cap c1.1.1 c1.1.2.1 c1.1.2.2.1 c1.1.2.2.2 c1.2 +
        Support4Cap c2.1.1 c2.1.2.1 c2.1.2.2.1 c2.1.2.2.2 c2.2) := by
    ext m
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, emb45Exp_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨emb45Exp a, ⟨a, ha, rfl⟩, emb45Exp b, ⟨b, hb, rfl⟩, (emb45Exp_add a b).symm⟩
  rw [himg, Support4Cap_add h1 h2]
  rfl

theorem support4Cap5_nsmul {c : Class4} (hc : Chamber4 c.1) (n : ℕ) :
    n • Support4Cap5 c = Support4Cap5 (scaleClass4 n c) := by
  induction n with
  | zero => simpa [scaleClass4, scaleCap4, zeroClass4, zeroCap4] using support4Cap5_zero.symm
  | succ n ih =>
    rw [succ_nsmul, ih, support4Cap5_add (chamber4_scale hc n) hc]
    rcases c with ⟨⟨d, t, u, w⟩, a⟩
    simp [addClass4, addCap4, scaleClass4, scaleCap4, Nat.succ_mul]

private def jetFinset4 (d t u w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (u + 1)).biUnion fun l =>
    (Finset.range (min (t - l) (w - 2 * l) + 1)).biUnion fun j =>
      (Finset.range (d - j - l + 1)).image fun i => (i, j, l)

private lemma card_jetFinset4_eq_count4 (d t u w : ℕ) :
    (jetFinset4 d t u w).card = count4 d t u w := by
  have hdisj1 : Set.PairwiseDisjoint (Finset.range (u + 1) : Set ℕ) fun l =>
      (Finset.range (min (t - l) (w - 2 * l) + 1)).biUnion fun j =>
        (Finset.range (d - j - l + 1)).image fun i => (i, j, l) := by
    intro l1 _ l2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hp1 hp2
    rcases hp1 with ⟨_, _, _, _, rfl⟩
    rcases hp2 with ⟨_, _, _, _, hEq⟩
    exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
  unfold jetFinset4 count4
  rw [Finset.card_biUnion hdisj1]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hdisj2 : Set.PairwiseDisjoint (Finset.range (min (t - l) (w - 2 * l) + 1) : Set ℕ) fun j =>
      (Finset.range (d - j - l + 1)).image fun i => (i, j, l) := by
    intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_range] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
  rw [Finset.card_biUnion hdisj2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]

private lemma sum_j_eq (d l m : ℕ) (hml : m + l ≤ d) :
    2 * ((∑ j ∈ Finset.range (m + 1), (d - j - l + 1) : ℕ) : ℤ) =
      ((m : ℤ) + 1) * (2 * d - 2 * l - m + 2) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have hcast : ((d - l + 1 : ℕ) : ℤ) = (d : ℤ) - l + 1 := by omega
    rw [hcast]; push_cast; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
    have hcast : ((d - (m + 1) - l + 1 : ℕ) : ℤ) = (d : ℤ) - (m + 1) - l + 1 := by omega
    rw [hcast]; push_cast; ring

/-- Exact closed-form lattice count polynomial for `count4 d t u w` on `Chamber4`. -/
theorem card_count4_eq {d t u w : ℕ} (hc : Chamber4 (d, t, u, w)) :
    6 * (count4 d t u w : ℤ) =
      ((u : ℤ) + 1) * (6 * d * t - 3 * d * u - 3 * t * t + u * u + 6 * d + 3 * t - 4 * u + 6) -
        ((t : ℤ) + u - w) * ((t : ℤ) + u - w + 1) *
          (3 * ((d : ℤ) - t) + ((t : ℤ) + u - w) + 2) := by
  unfold Chamber4 at hc
  dsimp only at hc
  have hpart1 : ∀ k : ℕ, k ≤ w - t →
      6 * ((∑ l ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (min (t - l) (w - 2 * l) + 1), (d - j - l + 1) : ℕ) : ℤ) =
        ((k : ℤ) + 1) * (6 * d * t - 3 * d * k - 3 * t * t + k * k + 6 * d + 3 * t - 4 * k + 6) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, mul_zero]
      have hmin : min t w = t := min_eq_left (by omega)
      rw [hmin]
      have hj := sum_j_eq d 0 t (by omega)
      simp only [Nat.sub_zero] at hj
      push_cast at hj ⊢; linarith
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
      have hmin : min (t - (k + 1)) (w - 2 * (k + 1)) = t - (k + 1) := min_eq_left (by omega)
      rw [hmin]
      have hj := sum_j_eq d (k + 1) (t - (k + 1)) (by omega)
      have hsub : ((t - (k + 1) : ℕ) : ℤ) = (t : ℤ) - (k + 1) := by omega
      rw [hsub] at hj
      push_cast at hj ⊢; linarith
  have hpart2 : ∀ u' : ℕ, w - t ≤ u' → u' ≤ u →
      6 * ((∑ l ∈ Finset.range (u' + 1),
        ∑ j ∈ Finset.range (min (t - l) (w - 2 * l) + 1), (d - j - l + 1) : ℕ) : ℤ) =
        ((u' : ℤ) + 1) * (6 * d * t - 3 * d * u' - 3 * t * t + u' * u' + 6 * d + 3 * t - 4 * u' + 6) -
          ((t : ℤ) + u' - w) * ((t : ℤ) + u' - w + 1) *
            (3 * ((d : ℤ) - t) + ((t : ℤ) + u' - w) + 2) := by
    intro u' hlo hhi
    induction u', hlo using Nat.le_induction with
    | base =>
      rw [hpart1 (w - t) le_rfl]
      have hsub : ((w - t : ℕ) : ℤ) = (w : ℤ) - t := by omega
      rw [hsub]; ring
    | succ u0 hlo0 ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
      have hmin : min (t - (u0 + 1)) (w - 2 * (u0 + 1)) = w - 2 * (u0 + 1) := min_eq_right (by omega)
      rw [hmin]
      have hj := sum_j_eq d (u0 + 1) (w - 2 * (u0 + 1)) (by omega)
      have hsub : ((w - 2 * (u0 + 1) : ℕ) : ℤ) = (w : ℤ) - 2 * (u0 + 1) := by omega
      rw [hsub] at hj
      push_cast at hj ⊢; linarith
  exact hpart2 u (by omega) le_rfl

theorem ncard_Support4Cap3_eq_count4 {d t u w : ℕ} (hc : Chamber4 (d, t, u, w)) :
    (Support4Cap3 d t u w).ncard = count4 d t u w := by
  classical
  unfold Chamber4 at hc; dsimp only at hc
  let e : Support4Cap3 d t u w ≃ jetFinset4 d t u w :=
    { toFun := fun m =>
        ⟨(m.1 0, m.1 1, m.1 2), by
          unfold jetFinset4
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
          have hm := m.2
          simp only [Support4Cap3, Set.mem_ofPred_eq] at hm
          refine ⟨m.1 2, by omega, m.1 1, by omega, m.1 0, by omega, rfl⟩⟩
      invFun := fun p =>
        ⟨Finsupp.equivFunOnFinite.symm ![p.1.1, p.1.2.1, p.1.2.2], by
          have hp := p.2
          unfold jetFinset4 at hp
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
          rcases hp with ⟨l0, hl0, j0, hj0, i0, hi0, hEq⟩
          have hi : p.1.1 = i0 := (Prod.mk.inj hEq).1.symm
          have hj : p.1.2.1 = j0 := (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
          have hl : p.1.2.2 = l0 := (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
          change p.1.2.2 ≤ u ∧ p.1.2.1 + p.1.2.2 ≤ t ∧
            p.1.2.1 + 2 * p.1.2.2 ≤ w ∧ p.1.1 + p.1.2.1 + p.1.2.2 ≤ d
          omega⟩
      left_inv := fun m => by
        apply Subtype.ext; ext i; fin_cases i <;> rfl
      right_inv := fun p => by
        apply Subtype.ext; rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, card_jetFinset4_eq_count4]

theorem card_Support4Cap_eq_mul_count4 {d t u w : ℕ} (hc : Chamber4 (d, t, u, w)) (A : ℕ) :
    (Support4Cap d t u w A).ncard = (A + 1) * count4 d t u w := by
  classical
  let e : Support4Cap d t u w A ≃ Fin (A + 1) × Support4Cap3 d t u w :=
    { toFun := fun m =>
        ⟨⟨m.1 3, Nat.lt_succ_of_le m.2.1⟩,
         ⟨Finsupp.equivFunOnFinite.symm ![m.1 0, m.1 1, m.1 2],
           ⟨m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2⟩⟩⟩
      invFun := fun p =>
        ⟨Finsupp.equivFunOnFinite.symm ![p.2.1 0, p.2.1 1, p.2.1 2, p.1.1],
          ⟨Nat.lt_succ_iff.mp p.1.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩⟩
      left_inv := fun m => by
        apply Subtype.ext; ext i; fin_cases i <;> rfl
      right_inv := fun p => by
        apply Prod.ext
        · apply Fin.ext; rfl
        · apply Subtype.ext; ext i; fin_cases i <;> rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_fin,
    Nat.card_coe_set_eq, ncard_Support4Cap3_eq_count4 hc]

theorem card_Support4Cap3_eq {d t u w : ℕ} (hc : Chamber4 (d, t, u, w)) :
    6 * ((Support4Cap3 d t u w).ncard : ℤ) =
      ((u : ℤ) + 1) * (6 * d * t - 3 * d * u - 3 * t * t + u * u + 6 * d + 3 * t - 4 * u + 6) -
        ((t : ℤ) + u - w) * ((t : ℤ) + u - w + 1) *
          (3 * ((d : ℤ) - t) + ((t : ℤ) + u - w) + 2) := by
  rw [ncard_Support4Cap3_eq_count4 hc]
  exact card_count4_eq hc

theorem card_Support4Cap_eq {d t u w : ℕ} (hc : Chamber4 (d, t, u, w)) (A : ℕ) :
    6 * ((Support4Cap d t u w A).ncard : ℤ) =
      ((A : ℤ) + 1) *
        (((u : ℤ) + 1) * (6 * d * t - 3 * d * u - 3 * t * t + u * u + 6 * d + 3 * t - 4 * u + 6) -
          ((t : ℤ) + u - w) * ((t : ℤ) + u - w + 1) *
            (3 * ((d : ℤ) - t) + ((t : ℤ) + u - w) + 2)) := by
  rw [card_Support4Cap_eq_mul_count4 hc A, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination ((A : ℤ) + 1) * card_count4_eq hc

theorem card_support4Cap5_eq (c : Class4) (hc : Chamber4 c.1) :
    6 * ((Support4Cap5 c).ncard : ℤ) =
      ((c.2 : ℤ) + 1) *
        (((c.1.2.2.1 : ℤ) + 1) *
          (6 * c.1.1 * c.1.2.1 - 3 * c.1.1 * c.1.2.2.1 - 3 * c.1.2.1 * c.1.2.1 +
            c.1.2.2.1 * c.1.2.2.1 + 6 * c.1.1 + 3 * c.1.2.1 - 4 * c.1.2.2.1 + 6) -
          ((c.1.2.1 : ℤ) + c.1.2.2.1 - c.1.2.2.2) *
            ((c.1.2.1 : ℤ) + c.1.2.2.1 - c.1.2.2.2 + 1) *
            (3 * ((c.1.1 : ℤ) - c.1.2.1) + ((c.1.2.1 : ℤ) + c.1.2.2.1 - c.1.2.2.2) + 2)) := by
  rw [support4Cap5_eq_image, Set.ncard_image_of_injective _ emb45Exp.injective]
  exact card_Support4Cap_eq hc c.2

/-! ### 3. Four-Cap Family in `Low48BentCycle`, Ambient `I4`, `Poly4` Cycle Bounds, `curveDeg4`, `deg4Cap` -/

instance instFiniteSupport4Cap5AddLast (c : Class4) (k : ℕ) :
    Finite (Support4Cap5 c + k • lastSlotSet) :=
  ((support4Cap5_finite c).add (lastSlotSet_nsmul_finite k)).to_subtype

/-- 5-slot `Low48BentCycle.Family` built from four 4-cap classes `cs : Fin 4 → Class4`
(doubled on slots `0..3` so `D` and `D^2` both fit `family4 cs i`) plus `{0, e_4}` on slot `4`. -/
def family4 (cs : Fin 4 → Class4) : Family :=
  Fin.lastCases lastSlotSet (fun i => Support4Cap5 (scaleClass4 2 (cs i)))

@[simp] lemma family4_castSucc (cs : Fin 4 → Class4) (i : Fin 4) :
    family4 cs i.castSucc = Support4Cap5 (scaleClass4 2 (cs i)) := by
  simp [family4]

@[simp] lemma family4_last (cs : Fin 4 → Class4) :
    family4 cs (Fin.last 4) = lastSlotSet :=
  Fin.lastCases_last

instance instFiniteFamily4 (cs : Fin 4 → Class4) (i : Fin 5) : Finite (family4 cs i) := by
  refine Fin.lastCases ?_ ?_ i
  · rw [family4_last]; infer_instance
  · intro j; rw [family4_castSucc]; infer_instance

theorem zero_mem_family4 (cs : Fin 4 → Class4) (i : Fin 5) : (0 : Exponent) ∈ family4 cs i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [family4_last]; exact Or.inl rfl
  · intro j; rw [family4_castSucc]; exact zero_mem_support4Cap5 _

/-- Admissibility condition for `family4 cs` to cover all 5 coordinates. -/
def CoversCoords4 (cs : Fin 4 → Class4) : Prop :=
  (∃ i : Fin 4, 1 ≤ (cs i).1.1) ∧
  (∃ i : Fin 4, 1 ≤ (cs i).1.2.1 ∧ 1 ≤ (cs i).1.2.2.2 ∧ 1 ≤ (cs i).1.1) ∧
  (∃ i : Fin 4, 1 ≤ (cs i).1.2.2.1 ∧ 1 ≤ (cs i).1.2.1 ∧ 1 ≤ (cs i).1.2.2.2 ∧ 1 ≤ (cs i).1.1) ∧
  (∃ i : Fin 4, 1 ≤ (cs i).2)

theorem coversCoords4_of_unit {cs : Fin 4 → Class4} {i : Fin 4}
    (h : leClass4 unitClass4 (cs i)) : CoversCoords4 cs :=
  ⟨⟨i, h.1.1⟩,
   ⟨i, h.1.2.1, le_trans (by decide : 1 ≤ 2) h.1.2.2.2, h.1.1⟩,
   ⟨i, h.1.2.2.1, h.1.2.1, le_trans (by decide : 1 ≤ 2) h.1.2.2.2, h.1.1⟩,
   ⟨i, h.2⟩⟩

theorem coords_family4 {cs : Fin 4 → Class4} (hc : CoversCoords4 cs) :
    ∀ v : Fin 5, ∃ i : Fin 5, Finsupp.single v 1 ∈ family4 cs i := by
  intro v
  fin_cases v
  · obtain ⟨i, hi⟩ := hc.1
    refine ⟨i.castSucc, ?_⟩
    rw [family4_castSucc]
    simp only [Support4Cap5, scaleClass4, scaleCap4, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · obtain ⟨i, ht, hw, hd⟩ := hc.2.1
    refine ⟨i.castSucc, ?_⟩
    rw [family4_castSucc]
    simp only [Support4Cap5, scaleClass4, scaleCap4, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · obtain ⟨i, hu, ht, hw, hd⟩ := hc.2.2.1
    refine ⟨i.castSucc, ?_⟩
    rw [family4_castSucc]
    simp only [Support4Cap5, scaleClass4, scaleCap4, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · obtain ⟨i, ha⟩ := hc.2.2.2
    refine ⟨i.castSucc, ?_⟩
    rw [family4_castSucc]
    simp only [Support4Cap5, scaleClass4, scaleCap4, Set.mem_ofPred_eq, Finsupp.single_apply]
    norm_num; omega
  · refine ⟨Fin.last 4, ?_⟩
    rw [family4_last]
    exact Or.inr rfl

/-- Four-cap mixed degree of a `Poly4` ideal `I` against `cs : Fin 4 → Class4` on slot set `S`. -/
def mixedDeg4 (cs : Fin 4 → Class4) (I : Ideal Poly4) (S : Finset (Fin 4)) : ℚ :=
  mixedDegree (family4 cs) (ext5 I) (S.image Fin.castSucc)

/-- Four-cap support predicate `HasCap4 P c`: every monomial of `P` lies in `Support4Cap c`. -/
def HasCap4 (P : Poly4) (c : Class4) : Prop :=
  ∀ m ∈ P.support, m ∈ Support4Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2

theorem hasCap4_mono {P : Poly4} {c1 c2 : Class4} (h : leClass4 c1 c2) (hP : HasCap4 P c1) :
    HasCap4 P c2 :=
  fun m hm => Support4Cap_mono h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2 (hP m hm)

theorem hasCap4_zero (c : Class4) : HasCap4 0 c := by
  intro m hm; simp at hm

theorem hasCap4_C (c : Class4) (a : BaseField) : HasCap4 (MvPolynomial.C a) c := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
  subst hm0
  exact zero_mem_Support4Cap _ _ _ _ _

theorem hasCap4_neg {P : Poly4} {c : Class4} (hP : HasCap4 P c) : HasCap4 (-P) c := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hP m hm

theorem hasCap4_add {P Q : Poly4} {c : Class4} (hP : HasCap4 P c) (hQ : HasCap4 Q c) :
    HasCap4 (P + Q) c := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

theorem hasCap4_sub {P Q : Poly4} {c : Class4} (hP : HasCap4 P c) (hQ : HasCap4 Q c) :
    HasCap4 (P - Q) c := by
  rw [sub_eq_add_neg]
  exact hasCap4_add hP (hasCap4_neg hQ)

theorem hasCap4_sum {ι : Type*} (s : Finset ι) (f : ι → Poly4) {c : Class4}
    (hf : ∀ i ∈ s, HasCap4 (f i) c) : HasCap4 (∑ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCap4_zero c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasCap4_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem hasCap4_C_mul (a : BaseField) {P : Poly4} {c : Class4} (hP : HasCap4 P c) :
    HasCap4 (MvPolynomial.C a * P) c := by
  intro m hm
  rw [← MvPolynomial.smul_eq_C_mul] at hm
  exact hP m (MvPolynomial.support_smul hm)

theorem hasCap4_mul {P Q : Poly4} {c1 c2 : Class4} (hP : HasCap4 P c1) (hQ : HasCap4 Q c2) :
    HasCap4 (P * Q) (addClass4 c1 c2) := by
  intro m hm
  have hmul := MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at hmul
  obtain ⟨a, ha, b, hb, rfl⟩ := hmul
  have ha' := hP a ha
  have hb' := hQ b hb
  simp only [Support4Cap, addClass4, addCap4, Set.mem_ofPred_eq, Finsupp.add_apply] at ha' hb' ⊢
  omega

theorem hasCap4_pow {P : Poly4} {c : Class4} (hP : HasCap4 P c) (n : ℕ) :
    HasCap4 (P ^ n) (scaleClass4 n c) := by
  induction n with
  | zero => simpa [scaleClass4, scaleCap4, zeroClass4, zeroCap4] using hasCap4_C zeroClass4 1
  | succ n ih =>
    rw [pow_succ]
    have hmul := hasCap4_mul ih hP
    have heq : addClass4 (scaleClass4 n c) c = scaleClass4 (n + 1) c := by
      rcases c with ⟨⟨d, t, u, w⟩, a⟩
      simp [addClass4, addCap4, scaleClass4, scaleCap4, Nat.succ_mul]
    rwa [heq] at hmul

theorem hasCap4_X_0 : HasCap4 (MvPolynomial.X (0 : Fin 4)) Y0Class4 := by
  intro m hm
  have h : m = Finsupp.single 0 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support4Cap, Y0Class4]

theorem hasCap4_X_1 : HasCap4 (MvPolynomial.X (1 : Fin 4)) (ray2, 0) := by
  intro m hm
  have h : m = Finsupp.single 1 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support4Cap, ray2]

theorem hasCap4_X_2 : HasCap4 (MvPolynomial.X (2 : Fin 4)) J0Class4 := by
  intro m hm
  have h : m = Finsupp.single 2 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support4Cap, J0Class4]

theorem hasCap4_X_3 : HasCap4 (MvPolynomial.X (3 : Fin 4)) UClass4 := by
  intro m hm
  have h : m = Finsupp.single 3 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support4Cap, UClass4]

theorem hasCap4_to_hasCap3 {P : Poly4} {c : Class4} (hP : HasCap4 P c) :
    HasCap3 ((c.1.1, c.1.2.1, c.1.2.2.1), c.2) P :=
  fun m hm => Support4Cap_subset_Support3Cap _ _ _ _ _ (hP m hm)

lemma toGeo5_support_mem_family4 {cs : Fin 4 → Class4} {i : Fin 4} {D : Poly4}
    (hD : HasCap4 D (cs i)) :
    (∀ m ∈ (toGeo5 D).support, m ∈ family4 cs i.castSucc) ∧
    (∀ m ∈ ((toGeo5 D) ^ 2).support, m ∈ family4 cs i.castSucc) := by
  have h1 : ∀ m ∈ (toGeo5 D).support, m ∈ Support4Cap5 (cs i) := by
    intro m hm
    have hm' : m ∈ (MvPolynomial.rename Fin.castSucc
        (MvPolynomial.map (algebraMap BaseField GeoField) D)).support := hm
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm'
    obtain ⟨m4, hm4, rfl⟩ := Finset.mem_image.mp hm'
    have hm4D := MvPolynomial.support_map_subset (algebraMap BaseField GeoField) D hm4
    rw [support4Cap5_eq_image]
    exact ⟨m4, hD m4 hm4D, rfl⟩
  have hle : leClass4 (cs i) (scaleClass4 2 (cs i)) := by
    rcases cs i with ⟨⟨d, t, u, w⟩, a⟩
    unfold leClass4 leCap4 scaleClass4 scaleCap4; dsimp only; omega
  refine ⟨fun m hm => by rw [family4_castSucc]; exact support4Cap5_mono hle (h1 m hm), ?_⟩
  intro m hm
  rw [family4_castSucc]
  rw [pow_two] at hm
  have hmul := MvPolynomial.support_mul (toGeo5 D) (toGeo5 D) hm
  rw [Finset.mem_add] at hmul
  obtain ⟨a, ha, b, hb, rfl⟩ := hmul
  have ha' := h1 a ha
  have hb' := h1 b hb
  simp only [Support4Cap5, scaleClass4, scaleCap4, Set.mem_ofPred_eq, Finsupp.add_apply] at ha' hb' ⊢
  omega

/-- Sum of `t i • cs i` over `Fin 4`. -/
def sumClass4 (cs : Fin 4 → Class4) (t : Fin 4 → ℕ) : Class4 :=
  ((∑ i : Fin 4, t i * (cs i).1.1,
    ∑ i : Fin 4, t i * (cs i).1.2.1,
    ∑ i : Fin 4, t i * (cs i).1.2.2.1,
    ∑ i : Fin 4, t i * (cs i).1.2.2.2),
   ∑ i : Fin 4, t i * (cs i).2)

lemma chamber4_sumClass4 {cs : Fin 4 → Class4} (hc : ∀ i, Chamber4 (cs i).1) (t : Fin 4 → ℕ) :
    Chamber4 (sumClass4 cs t).1 := by
  unfold Chamber4 sumClass4
  dsimp only
  refine ⟨Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hc i).1,
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hc i).2.1, ?_, ?_⟩
  · refine max_le
      (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc i).2.2.1))
      ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc 2 * (t i * (cs i).1.2.2.1) = t i * (2 * (cs i).1.2.2.1) := by ring
      _ ≤ t i * (cs i).1.2.2.2 := Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc i).2.2.1)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (hc i).2.2.2

private lemma finset_sum_mem_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Exponent} {S : ι → Set Exponent} (h : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma diagonalExponents_family4 (cs : Fin 4 → Class4) (hc : ∀ i, Chamber4 (cs i).1)
    (t : Grade) :
    diagonalExponents (family4 cs) t =
      Support4Cap5 (scaleClass4 2 (sumClass4 cs (fun i => t i.castSucc))) +
        (t (Fin.last 4)) • lastSlotSet := by
  classical
  have hsum4 : ∀ (s : Finset (Fin 4)),
      (∑ i ∈ s, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i))) =
        Support4Cap5 (scaleClass4 2
          ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.2),
           ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [scaleClass4, scaleCap4, zeroClass4, zeroCap4] using support4Cap5_zero.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, support4Cap5_nsmul (chamber4_scale (hc i) 2)]
      have hch1 : Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1 :=
        chamber4_scale (chamber4_scale (hc i) 2) _
      have hch2_inner : Chamber4
          (∑ j ∈ s, t j.castSucc * (cs j).1.1,
           ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
           ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.1,
           ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.2) := by
        unfold Chamber4; dsimp only
        refine ⟨Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).1,
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
        · refine max_le
            (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1))
            ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          calc 2 * (t j.castSucc * (cs j).1.2.2.1) = t j.castSucc * (2 * (cs j).1.2.2.1) := by ring
            _ ≤ t j.castSucc * (cs j).1.2.2.2 := Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (hc j).2.2.2
      have hch2 : Chamber4 (scaleClass4 2
          ((∑ j ∈ s, t j.castSucc * (cs j).1.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.2),
           ∑ j ∈ s, t j.castSucc * (cs j).2)).1 := chamber4_scale hch2_inner 2
      rw [support4Cap5_add hch1 hch2]
      congr 1
      simp only [addClass4, addCap4, scaleClass4, scaleCap4, Finset.sum_insert hi]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
  have hdiag : diagonalExponents (family4 cs) t =
      ∑ i : Fin 5, (t i) • family4 cs i := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • family4 cs i := by
        intro i
        have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ family4 cs i) →
            (∑ j : Fin k, f j) ∈ k • family4 cs i := by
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
      have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • family4 cs i →
          ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
            (∀ i ∈ s, ∀ j, u i j ∈ family4 cs i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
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
          have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • family4 cs i →
              ∃ v : Fin k → Exponent, (∀ j, v j ∈ family4 cs i) ∧ a = ∑ j, v j := by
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
  have hcast : (∑ i : Fin 4, (t i.castSucc) • family4 cs i.castSucc) =
      ∑ i : Fin 4, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [family4_castSucc]
  rw [hcast, hsum4 Finset.univ, family4_last]
  rfl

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

/-- Hilbert count of `Ideal.span {X 4}` against `Support4Cap5 c + k • lastSlotSet`. -/
private lemma affineHilbertFunction_span_X4_eq (c : Class4) (hc : Chamber4 c.1) (k N : ℕ) :
    MvPolynomial.affineHilbertFunction
      ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField (Support4Cap5 c + k • lastSlotSet))) N =
    (Support4Cap5 (scaleClass4 N c)).ncard := by
  classical
  let S := Support4Cap5 c + k • lastSlotSet
  have h0S : (0 : Exponent) ∈ S := by
    simpa only [add_zero] using Set.add_mem_add (zero_mem_support4Cap5 c) (zero_mem_nsmul_lastSlotSet k)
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
  let S4 := Support4Cap (N * c.1.1) (N * c.1.2.1) (N * c.1.2.2.1) (N * c.1.2.2.2) (N * c.2)
  have hmap_eq : ((MvPolynomial.restrictSupport GeoField (N • S)).map
      (Ideal.Quotient.mkₐ GeoField IX4).toLinearMap).map eqv.toLinearMap =
      MvPolynomial.restrictSupport GeoField S4 := by
    have hNS : N • S = Support4Cap5 (scaleClass4 N c) + (N * k) • lastSlotSet := by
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
      rw [hadd, support4Cap5_nsmul hc N, mul_smul]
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
        rw [support4Cap5_eq_image] at ha
        obtain ⟨a4, ha4, rfl⟩ := ha
        rw [proj54_monomial_emb45, MvPolynomial.monomial_mem_restrictSupport]
        exact Or.inl ha4
      · have hab4 : (a + b) 4 ≠ 0 := by rw [Finsupp.add_apply, ha.2.2.2.2.2, zero_add]; exact hb4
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
      have hm5 : emb45Exp m4 ∈ Support4Cap5 (scaleClass4 N c) := by
        rw [support4Cap5_eq_image]; exact ⟨m4, hq hm4, rfl⟩
      have hadd5 : emb45Exp m4 ∈ Support4Cap5 (scaleClass4 N c) + (N * k) • lastSlotSet := by
        simpa only [add_zero] using Set.add_mem_add hm5 hzero_nk
      exact hadd5
  have hfin_eq : Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField (N • S)).map
        (Ideal.Quotient.mkₐ GeoField IX4).toLinearMap) =
      Module.finrank GeoField (MvPolynomial.restrictSupport GeoField S4) := by
    rw [← hmap_eq]
    exact (Submodule.equivMapOfInjective eqv.toLinearMap eqv.injective _).finrank_eq
  rw [hfin_eq, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField S4),
    Nat.card_coe_set_eq, support4Cap5_eq_image, Set.ncard_image_of_injective _ emb45Exp.injective]
  rfl

/-- Leading `X^4`-coefficient of `affineHilbertPolynomial` of `span {X 4}` against
`Support4Cap5 c + k • lastSlotSet`. -/
private lemma coeff4_span_X4_eq (c : Class4) (hc : Chamber4 c.1) (k : ℕ) :
    (MvPolynomial.affineHilbertPolynomial
      ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField (Support4Cap5 c + k • lastSlotSet)))).coeff 4 =
    ((c.2 : ℚ) * (J4 c.1 : ℚ)) / 6 := by
  let d : ℚ := c.1.1; let t : ℚ := c.1.2.1; let u : ℚ := c.1.2.2.1; let w : ℚ := c.1.2.2.2
  let A : ℚ := c.2
  let a : ℚ := t + u - w
  let J3in : ℚ := 6 * d * t - 3 * d * u - 3 * t * t + u * u
  let L1in : ℚ := 6 * d + 3 * t - 4 * u
  let Q3 : ℚ := u * J3in - a * a * (3 * (d - t) + a)
  let Q2 : ℚ := u * L1in + J3in - (2 * a * a + a * (3 * (d - t) + a))
  let Q1 : ℚ := 6 * u + L1in - 2 * a
  let P : Polynomial ℚ :=
    Polynomial.C (A * Q3 / 6) * Polynomial.X ^ 4 +
    Polynomial.C ((A * Q2 + Q3) / 6) * Polynomial.X ^ 3 +
    Polynomial.C ((A * Q1 + Q2) / 6) * Polynomial.X ^ 2 +
    Polynomial.C ((6 * A + Q1) / 6) * Polynomial.X +
    Polynomial.C 1
  have hPeq : P = MvPolynomial.affineHilbertPolynomial
      ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField (Support4Cap5 c + k • lastSlotSet))) := by
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => ?_
    rw [affineHilbertFunction_span_X4_eq c hc k N]
    have hcard := card_support4Cap5_eq (scaleClass4 N c) (chamber4_scale hc N)
    have hcardQ : (6 : ℚ) * (((Support4Cap5 (scaleClass4 N c)).ncard : ℕ) : ℚ) =
        (((scaleClass4 N c).2 : ℚ) + 1) *
          ((((scaleClass4 N c).1.2.2.1 : ℚ) + 1) *
            (6 * (scaleClass4 N c).1.1 * (scaleClass4 N c).1.2.1 -
             3 * (scaleClass4 N c).1.1 * (scaleClass4 N c).1.2.2.1 -
             3 * (scaleClass4 N c).1.2.1 * (scaleClass4 N c).1.2.1 +
             (scaleClass4 N c).1.2.2.1 * (scaleClass4 N c).1.2.2.1 +
             6 * (scaleClass4 N c).1.1 + 3 * (scaleClass4 N c).1.2.1 -
             4 * (scaleClass4 N c).1.2.2.1 + 6) -
            (((scaleClass4 N c).1.2.1 : ℚ) + (scaleClass4 N c).1.2.2.1 - (scaleClass4 N c).1.2.2.2) *
              (((scaleClass4 N c).1.2.1 : ℚ) + (scaleClass4 N c).1.2.2.1 - (scaleClass4 N c).1.2.2.2 + 1) *
              (3 * (((scaleClass4 N c).1.1 : ℚ) - (scaleClass4 N c).1.2.1) +
                (((scaleClass4 N c).1.2.1 : ℚ) + (scaleClass4 N c).1.2.2.1 - (scaleClass4 N c).1.2.2.2) + 2)) := by
      exact_mod_cast hcard
    have hPeval : 6 * P.eval (N : ℚ) = (6 : ℚ) * (((Support4Cap5 (scaleClass4 N c)).ncard : ℕ) : ℚ) := by
      rw [hcardQ]
      simp only [P, Q3, Q2, Q1, J3in, L1in, a, d, t, u, w, A, scaleClass4, scaleCap4,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      push_cast; ring
    linarith
  rw [← hPeq]
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num
  simp only [Q3, J3in, a, d, t, u, w, A, J4, J4Z]
  push_cast; ring

private lemma affineHilbertPolynomial_comap_congr {I : Ideal GeoJets5} {S1 S2 : Set Exponent}
    [Finite S1] [Finite S2] (h : S1 = S2) :
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S1)) =
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S2)) := by
  subst h; congr!

/-! #### Fast Polarization Identity for `I4` (avoids 20-variable degree-4 `ring` blowup) -/

private def F4Q (c0 c1 c2 c3 : Class4) : ℚ := (I4 c0 c1 c2 c3 : ℚ)

private lemma F4Q_diag (c : Class4) : F4Q c c c c = 4 * (c.2 : ℚ) * (J4 c.1 : ℚ) := by
  unfold F4Q; exact_mod_cast I4_diag c

private lemma F4Q_symm01 (c0 c1 c2 c3 : Class4) : F4Q c0 c1 c2 c3 = F4Q c1 c0 c2 c3 := by
  unfold F4Q; exact_mod_cast I4_symm01 c0 c1 c2 c3

private lemma F4Q_symm12 (c0 c1 c2 c3 : Class4) : F4Q c0 c1 c2 c3 = F4Q c0 c2 c1 c3 := by
  unfold F4Q; exact_mod_cast I4_symm12 c0 c1 c2 c3

private lemma F4Q_symm23 (c0 c1 c2 c3 : Class4) : F4Q c0 c1 c2 c3 = F4Q c0 c1 c3 c2 := by
  unfold F4Q; exact_mod_cast I4_symm23 c0 c1 c2 c3

private lemma F4Q_add0 (a b c1 c2 c3 : Class4) :
    F4Q (addClass4 a b) c1 c2 c3 = F4Q a c1 c2 c3 + F4Q b c1 c2 c3 := by
  unfold F4Q; exact_mod_cast I4_add_left a b c1 c2 c3

private lemma F4Q_add1 (c0 a b c2 c3 : Class4) :
    F4Q c0 (addClass4 a b) c2 c3 = F4Q c0 a c2 c3 + F4Q c0 b c2 c3 := by
  rw [F4Q_symm01, F4Q_add0, F4Q_symm01 a, F4Q_symm01 b]

private lemma F4Q_add2 (c0 c1 a b c3 : Class4) :
    F4Q c0 c1 (addClass4 a b) c3 = F4Q c0 c1 a c3 + F4Q c0 c1 b c3 := by
  rw [F4Q_symm12, F4Q_add1, F4Q_symm12 c0 a, F4Q_symm12 c0 b]

private lemma F4Q_add3 (c0 c1 c2 a b : Class4) :
    F4Q c0 c1 c2 (addClass4 a b) = F4Q c0 c1 c2 a + F4Q c0 c1 c2 b := by
  rw [F4Q_symm23, F4Q_add2, F4Q_symm23 c0 c1 a, F4Q_symm23 c0 c1 b]

private lemma F4Q_diff1 (x v : Class4) :
    F4Q (addClass4 x v) (addClass4 x v) (addClass4 x v) (addClass4 x v) - F4Q x x x x =
      4 * F4Q x x x v + 6 * F4Q x x v v + 4 * F4Q x v v v + F4Q v v v v := by
  simp only [F4Q_add0, F4Q_add1, F4Q_add2, F4Q_add3]
  have h1 : F4Q x x v x = F4Q x x x v := F4Q_symm23 _ _ _ _
  have h2 : F4Q x v x x = F4Q x x x v := by rw [F4Q_symm12, F4Q_symm23]
  have h3 : F4Q v x x x = F4Q x x x v := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  have h4 : F4Q x v x v = F4Q x x v v := F4Q_symm12 _ _ _ _
  have h5 : F4Q x v v x = F4Q x x v v := by rw [F4Q_symm23, F4Q_symm12]
  have h6 : F4Q v x x v = F4Q x x v v := by rw [F4Q_symm01, F4Q_symm12]
  have h7 : F4Q v x v x = F4Q x x v v := by rw [F4Q_symm01, F4Q_symm23, F4Q_symm12]
  have h8 : F4Q v v x x = F4Q x x v v := by rw [F4Q_symm12, F4Q_symm01, F4Q_symm23, F4Q_symm12]
  have h9 : F4Q v x v v = F4Q x v v v := F4Q_symm01 _ _ _ _
  have h10 : F4Q v v x v = F4Q x v v v := by rw [F4Q_symm12, F4Q_symm01]
  have h11 : F4Q v v v x = F4Q x v v v := by rw [F4Q_symm23, F4Q_symm12, F4Q_symm01]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

private lemma F4Q_diff2 (x v0 v1 : Class4) :
    (F4Q (addClass4 (addClass4 x v1) v0) (addClass4 (addClass4 x v1) v0)
         (addClass4 (addClass4 x v1) v0) (addClass4 (addClass4 x v1) v0) -
     F4Q (addClass4 x v1) (addClass4 x v1) (addClass4 x v1) (addClass4 x v1)) -
    (F4Q (addClass4 x v0) (addClass4 x v0) (addClass4 x v0) (addClass4 x v0) - F4Q x x x x) =
      12 * F4Q x x v0 v1 + 12 * F4Q x v0 v0 v1 + 12 * F4Q x v0 v1 v1 +
      4 * F4Q v0 v0 v0 v1 + 6 * F4Q v0 v0 v1 v1 + 4 * F4Q v0 v1 v1 v1 := by
  rw [F4Q_diff1 (addClass4 x v1) v0, F4Q_diff1 x v0]
  simp only [F4Q_add0, F4Q_add1, F4Q_add2]
  have h1 : F4Q x x v1 v0 = F4Q x x v0 v1 := F4Q_symm23 _ _ _ _
  have h2 : F4Q x v1 x v0 = F4Q x x v0 v1 := by rw [F4Q_symm12, F4Q_symm23]
  have h3 : F4Q v1 x x v0 = F4Q x x v0 v1 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  have h4 : F4Q x v1 v1 v0 = F4Q x v0 v1 v1 := by rw [F4Q_symm23, F4Q_symm12]
  have h5 : F4Q v1 x v1 v0 = F4Q x v0 v1 v1 := by rw [F4Q_symm01, F4Q_symm23, F4Q_symm12]
  have h6 : F4Q v1 v1 x v0 = F4Q x v0 v1 v1 := by rw [F4Q_symm12, F4Q_symm01, F4Q_symm23, F4Q_symm12]
  have h7 : F4Q v1 v1 v1 v0 = F4Q v0 v1 v1 v1 := by rw [F4Q_symm23, F4Q_symm12, F4Q_symm01]
  have h8 : F4Q x v1 v0 v0 = F4Q x v0 v0 v1 := by rw [F4Q_symm12, F4Q_symm23]
  have h9 : F4Q v1 x v0 v0 = F4Q x v0 v0 v1 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  have h10 : F4Q v1 v1 v0 v0 = F4Q v0 v0 v1 v1 := by rw [F4Q_symm12, F4Q_symm01, F4Q_symm23, F4Q_symm12]
  have h11 : F4Q v1 v0 v0 v0 = F4Q v0 v0 v0 v1 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

private lemma F4Q_diff3 (x v0 v1 v2 : Class4) :
    let g := fun y : Class4 => F4Q y y y y
    ((g (addClass4 (addClass4 (addClass4 x v2) v1) v0) - g (addClass4 (addClass4 x v2) v1)) -
     (g (addClass4 (addClass4 x v2) v0) - g (addClass4 x v2))) -
    ((g (addClass4 (addClass4 x v1) v0) - g (addClass4 x v1)) -
     (g (addClass4 x v0) - g x)) =
      24 * F4Q x v0 v1 v2 + 12 * F4Q v0 v0 v1 v2 + 12 * F4Q v0 v1 v1 v2 + 12 * F4Q v0 v1 v2 v2 := by
  dsimp only
  rw [F4Q_diff2 (addClass4 x v2) v0 v1, F4Q_diff2 x v0 v1]
  simp only [F4Q_add0, F4Q_add1]
  have h1 : F4Q x v2 v0 v1 = F4Q x v0 v1 v2 := by rw [F4Q_symm12, F4Q_symm23]
  have h2 : F4Q v2 x v0 v1 = F4Q x v0 v1 v2 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  have h3 : F4Q v2 v2 v0 v1 = F4Q v0 v1 v2 v2 := by rw [F4Q_symm12, F4Q_symm01, F4Q_symm23, F4Q_symm12]
  have h4 : F4Q v2 v0 v0 v1 = F4Q v0 v0 v1 v2 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  have h5 : F4Q v2 v0 v1 v1 = F4Q v0 v1 v1 v2 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  rw [h1, h2, h3, h4, h5]
  ring

private lemma F4Q_diff4 (x v0 v1 v2 v3 : Class4) :
    let g := fun y : Class4 => F4Q y y y y
    let d3 := fun y : Class4 =>
      ((g (addClass4 (addClass4 (addClass4 y v2) v1) v0) - g (addClass4 (addClass4 y v2) v1)) -
       (g (addClass4 (addClass4 y v2) v0) - g (addClass4 y v2))) -
      ((g (addClass4 (addClass4 y v1) v0) - g (addClass4 y v1)) -
       (g (addClass4 y v0) - g y))
    d3 (addClass4 x v3) - d3 x = 24 * F4Q v0 v1 v2 v3 := by
  dsimp only
  rw [F4Q_diff3 (addClass4 x v3) v0 v1 v2, F4Q_diff3 x v0 v1 v2, F4Q_add0]
  have h1 : F4Q v3 v0 v1 v2 = F4Q v0 v1 v2 v3 := by rw [F4Q_symm01, F4Q_symm12, F4Q_symm23]
  rw [h1]
  ring

/-- **Ambient Four-Cap Intersection Identity (`mixedDeg4_bot_eq_I4`):**
For any four chamber classes `cs : Fin 4 → Class4`, the 4-fold mixed degree of `⊥ ⊆ Poly4`
equals `I4 (cs 0) (cs 1) (cs 2) (cs 3)` identically. -/
theorem mixedDeg4_bot_eq_I4 (cs : Fin 4 → Class4) (hc : ∀ i, Chamber4 (cs i).1) :
    mixedDeg4 cs ⊥ Finset.univ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := by
  unfold mixedDeg4 mixedDegree
  rw [ext5_bot]
  have hcard : (Finset.univ.image Fin.castSucc : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 4), Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hsum : (∑ J ∈ (Finset.univ.image Fin.castSucc : Finset (Fin 5)).powerset,
      (-1 : ℚ) ^ (4 - J.card) *
        (MvPolynomial.affineHilbertPolynomial
          ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
            (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal J))))).coeff 4) =
      ∑ K ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1 : ℚ) ^ (4 - K.card) *
          (let s := sumClass4 cs (fun i => if i ∈ K then 2 else 1)
           (2 / 3 : ℚ) * F4Q s s s s) := by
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
      have hdiag := diagonalExponents_family4 cs hc (positiveDiagonal J)
      have hpos_i : ∀ i : Fin 4, positiveDiagonal J i.castSucc = if i ∈ K then 2 else 1 := by
        intro i; rw [positiveDiagonal_apply]; simp [K]
      have hsum_eq : sumClass4 cs (fun i => positiveDiagonal J i.castSucc) =
          sumClass4 cs (fun i => if i ∈ K then 2 else 1) := by
        unfold sumClass4; simp only [hpos_i]
      rw [hsum_eq] at hdiag
      have hcoeff : (MvPolynomial.affineHilbertPolynomial
          ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
            (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal J))))).coeff 4 =
          (MvPolynomial.affineHilbertPolynomial
            ((Ideal.span {MvPolynomial.X (4 : Fin 5)} : Ideal GeoJets5).comap
              (MvPolynomial.monomialMap GeoField
                (Support4Cap5 (scaleClass4 2 (sumClass4 cs (fun i => if i ∈ K then 2 else 1))) +
                  (positiveDiagonal J (Fin.last 4)) • lastSlotSet)))).coeff 4 :=
        congrArg (fun p => p.coeff 4) (affineHilbertPolynomial_comap_congr hdiag)
      rw [hcoeff, coeff4_span_X4_eq (scaleClass4 2 (sumClass4 cs (fun i => if i ∈ K then 2 else 1)))
        (chamber4_scale (chamber4_sumClass4 hc _) 2)]
      set s := sumClass4 cs (fun i => if i ∈ K then 2 else 1)
      have hJ2 : (J4 (scaleCap4 2 s.1) : ℚ) = 8 * (J4 s.1 : ℚ) := by
        have hZ : J4 (scaleCap4 2 s.1) = 8 * J4 s.1 := by
          unfold J4 J4Z scaleCap4; push_cast; ring
        exact_mod_cast hZ
      dsimp only
      rw [F4Q_diag]
      change (((2 * s.2 : ℕ) : ℚ) * (J4 (scaleCap4 2 s.1) : ℚ)) / 6 =
        (2 / 3 : ℚ) * (4 * (s.2 : ℚ) * (J4 s.1 : ℚ))
      rw [hJ2, Nat.cast_mul]; norm_num; ring
  rw [hsum]
  let base := addClass4 (addClass4 (addClass4 (cs 0) (cs 1)) (cs 2)) (cs 3)
  let addIf := fun (b : Bool) (x v : Class4) => if b then addClass4 x v else x
  have h16 : (∑ K ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1 : ℚ) ^ (4 - K.card) *
          (let s := sumClass4 cs (fun i => if i ∈ K then 2 else 1)
           (2 / 3 : ℚ) * F4Q s s s s)) =
      ∑ b : Bool × Bool × Bool × Bool,
        (-1 : ℚ) ^ (4 - ((if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) +
            (if b.2.2.1 then 1 else 0) + (if b.2.2.2 then 1 else 0))) *
          (let s := addIf b.2.2.2 (addIf b.2.2.1 (addIf b.2.1 (addIf b.1 base (cs 0)) (cs 1)) (cs 2)) (cs 3)
           (2 / 3 : ℚ) * F4Q s s s s) := by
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
      have hsEq : sumClass4 cs (fun i => if i ∈ K then 2 else 1) =
          addIf (decide ((3 : Fin 4) ∈ K))
            (addIf (decide ((2 : Fin 4) ∈ K))
              (addIf (decide ((1 : Fin 4) ∈ K))
                (addIf (decide ((0 : Fin 4) ∈ K)) base (cs 0))
                (cs 1))
              (cs 2))
            (cs 3) := by
        have hstep : ∀ (b0 b1 b2 b3 : Bool),
            sumClass4 cs ![if b0 then 2 else 1, if b1 then 2 else 1,
                if b2 then 2 else 1, if b3 then 2 else 1] =
            addIf b3 (addIf b2 (addIf b1 (addIf b0 base (cs 0)) (cs 1)) (cs 2)) (cs 3) := by
          intro b0 b1 b2 b3
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            · simp only [sumClass4, Fin.sum_univ_four, addIf, base, addClass4, addCap4,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                ite_true, ite_false, Bool.false_eq_true]
              refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> (dsimp only; omega)
        have hfK : (fun i : Fin 4 => if i ∈ K then (2 : ℕ) else 1) =
            ![if decide ((0 : Fin 4) ∈ K) then 2 else 1,
              if decide ((1 : Fin 4) ∈ K) then 2 else 1,
              if decide ((2 : Fin 4) ∈ K) then 2 else 1,
              if decide ((3 : Fin 4) ∈ K) then 2 else 1] := by
          funext i; fin_cases i <;> simp
        rw [hfK]
        exact hstep _ _ _ _
      rw [hcardK, hsEq]
  rw [h16]
  have hpol := F4Q_diff4 base (cs 3) (cs 2) (cs 1) (cs 0)
  have hsym : F4Q (cs 3) (cs 2) (cs 1) (cs 0) = F4Q (cs 0) (cs 1) (cs 2) (cs 3) := by
    rw [F4Q_symm01, F4Q_symm12, F4Q_symm23, F4Q_symm01, F4Q_symm12, F4Q_symm01]
  rw [hsym] at hpol
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, addIf,
    ite_true, ite_false, Bool.false_eq_true]
  change _ / (2 : ℚ) ^ 4 = F4Q (cs 0) (cs 1) (cs 2) (cs 3)
  linarith

/-! ### 4. `Poly4` Proper Cut, Cycle Comparison, Divisor Bound, and Points -/

theorem mixedDeg4_nonneg (cs : Fin 4 → Class4) (P : Ideal Poly4) (S : Finset (Fin 4))
    (hdim : DimLE4 P S.card) : 0 ≤ mixedDeg4 cs P S := by
  unfold mixedDeg4
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  exact mixedDegree_nonneg (family4 cs) (zero_mem_family4 cs) (ext5 P) _ (by rw [hcard]; exact hdim)

/-- **Proper Cut Inequality over `Poly4` (`properCut4_poly4`):**
Cutting `P` by a regular `D : Poly4` of 4-cap `cs i` bounds `mixedDeg4 cs (P ⊔ span {D}) S`
by `mixedDeg4 cs P (insert i S)`. -/
theorem properCut4_poly4 (cs : Fin 4 → Class4) (P : Ideal Poly4) (S : Finset (Fin 4)) (i : Fin 4)
    (hi : i ∉ S) (hdim : DimLE4 P (S.card + 1)) (D : Poly4)
    (hD : HasCap4 D (cs i)) (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDeg4 cs (P ⊔ Ideal.span {D}) S ≤ mixedDeg4 cs P (insert i S) := by
  unfold mixedDeg4
  rw [ext5_sup_span, Finset.image_insert]
  have hi' : i.castSucc ∉ S.image Fin.castSucc := by
    intro hmem; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hmem
    exact hi (Fin.castSucc_injective 4 hEq ▸ hj)
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  obtain ⟨hD1, hD2⟩ := toGeo5_support_mem_family4 hD
  exact properCut (family4 cs) (zero_mem_family4 cs) (ext5 P) (S.image Fin.castSucc)
    i.castSucc hi' (by rw [hcard]; exact hdim) (toGeo5 D) hD1 hD2 (ext5_isLeftRegular hreg)

private theorem mixed_step4_poly4 {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    {S : Finset (Fin 4)} {J Q : Ideal Poly4} (hJ : DimLE4 J S.card) {a : Poly4}
    (ha : ∀ x : Poly4, x * a ∈ J ↔ x ∈ Q) :
    mixedDeg4 cs J S = mixedDeg4 cs (J ⊔ Ideal.span {a}) S + mixedDeg4 cs Q S := by
  classical
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  have hcolon := ext5_colon ha
  have hdiag (U : Finset (Fin 5)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal U))
      (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
          (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)
    have hf : Function.Surjective f :=
      Low48BentCycle.diagonal_surjective (zero_mem_family4 cs) (coords_family4 hc) ht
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
    have hAann (x : MvPolynomial (diagonalExponents (family4 cs) t) GeoField) :
        x * A ∈ (ext5 J).comap f ↔ x ∈ (ext5 Q).comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, hcolon]
    have hd := Low48BentCycle.diagonal_degree_le (family4 cs) (ext5 J) t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := (ext5 J).comap f) (K := (ext5 J).comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mixedDeg4 mixedDegree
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

private def weight4 (J P : Ideal Poly4) : ℕ := by
  classical
  exact if h : P.IsPrime then (LengthAt4 J P h).toNat else 0

private lemma weight4_eq {J P : Ideal Poly4} (h : P.IsPrime) :
    weight4 J P = (LengthAt4 J P h).toNat := dite_eq_left h

private theorem cycleBudget4_poly4 {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    {H : Ideal Poly4} {S : Finset (Fin 4)} (hH : DimLE4 H S.card)
    {ι : Type*} (T : Finset ι) {C : ι → Ideal Poly4}
    (hinj : Set.InjOn C (T : Set ι)) (hp : ∀ a ∈ T, H.IsMinimalPrime (C a))
    (J : Ideal Poly4) (hHJ : H ≤ J) :
    (∀ a (ha : a ∈ T), LengthAt4 J (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ T, (weight4 J (C a) : ℚ) * mixedDeg4 cs (C a) S) ≤ mixedDeg4 cs J S := by
  classical
  let D (P : Ideal Poly4) := mixedDeg4 cs P S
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
      simp [D, mixedDeg4, mixedDegree, htop, MvPolynomial.affineHilbertPolynomial_top]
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
    have hDQ : 0 ≤ D Q := mixedDeg4_nonneg cs Q S (dimLE4_of_le hHQ hH)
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
        _ = D J := (mixed_step4_poly4 hc (dimLE4_of_le hHJ hH) hann).symm

/-- **Cycle Comparison Theorem over `Poly4` (`cycleComparison4_poly4`).** -/
theorem cycleComparison4_poly4 {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    (J : Ideal Poly4) (S : Finset (Fin 4)) (hJ : DimLE4 J S.card)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly4) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (h : ∀ a ∈ T, ∃ hm : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt4 J (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mixedDeg4 cs (C a) S) ≤ mixedDeg4 cs J S := by
  have hp (a : ι) (ha : a ∈ T) : J.IsMinimalPrime (C a) := (h a ha).choose
  obtain ⟨hfin, hbudget⟩ := cycleBudget4_poly4 hc hJ T hinj hp J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbudget
  have hlen : (w a : ℕ∞) ≤ LengthAt4 J (C a) (hp a ha).isPrime := (h a ha).choose_spec
  have hw : w a ≤ weight4 J (C a) := by
    rw [weight4_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat hlen (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mixedDeg4_nonneg cs (C a) S (dimLE4_of_le (hp a ha).le hJ))

/-- **Divisor Bound over `Poly4` (`divisorBound4_poly4`):**
Cutting a prime `P` by `D ∉ P` of 4-cap `cs i` bounds the weighted sum of minimal primes `C a`
by `mixedDeg4 cs P (insert i S)`. -/
theorem divisorBound4_poly4 {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    (P : Ideal Poly4) (S : Finset (Fin 4)) (i : Fin 4)
    (hP : P.IsPrime) (hi : i ∉ S) (hdim : DimLE4 P (S.card + 1))
    (D : Poly4) (hD : HasCap4 D (cs i)) (hprop : D ∉ P)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly4) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (hcomp : ∀ a ∈ T, ∃ hm : (P ⊔ Ideal.span {D}).IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ LengthAt4 (P ⊔ Ideal.span {D}) (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mixedDeg4 cs (C a) S) ≤ mixedDeg4 cs P (insert i S) := by
  have := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison4_poly4 hc (P ⊔ Ideal.span {D}) S (dimLE4_after_section hr hdim)
    T C w hinj hcomp).trans (properCut4_poly4 cs P S i hi hdim D hD hr)

private lemma ext5_pointKer4 (x : Fin 4 → BaseField) :
    ext5 (pointKer4 x) =
      pointIdeal (Fin.lastCases (0 : GeoField) (fun i => algebraMap BaseField GeoField (x i))) := by
  let x5 : Fin 5 → GeoField := Fin.lastCases 0 (fun i => algebraMap BaseField GeoField (x i))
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
      have h1 := congrArg (fun f : GeoJets5 →+* GeoField => f g) hcomp
      have hg0 : MvPolynomial.eval x5 g = 0 := RingHom.mem_ker.mp hg
      exact h1.trans hg0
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

theorem mixedDeg4_pointKer4 (cs : Fin 4 → Class4) (x : Fin 4 → BaseField) :
    mixedDeg4 cs (pointKer4 x) ∅ = 1 := by
  let x5 : Fin 5 → GeoField := Fin.lastCases 0 (fun i => algebraMap BaseField GeoField (x i))
  unfold mixedDeg4 mixedDegree
  rw [ext5_pointKer4 x]
  simp only [Finset.image_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    tsub_self, pow_zero, one_mul, div_one]
  let A := diagonalExponents (family4 cs) (positiveDiagonal ∅)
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

/-- Point component lemma over `Poly4` (reused directly from `Bezout3Cap7000`). -/
theorem point_component4_poly4 {C : Ideal Poly4} (hprime : C.IsPrime) (hdim : DimLE4 C 1)
    {z : Fin 4 → BaseField} (hz : C ≤ pointKer4 z) {D : Poly4} (hprop : D ∉ C)
    (hD : MvPolynomial.eval z D = 0) :
    ∃ hm : (C ⊔ Ideal.span {D}).IsMinimalPrime (pointKer4 z),
      (1 : ℕ∞) ≤ LengthAt4 (C ⊔ Ideal.span {D}) (pointKer4 z) hm.isPrime :=
  Koala7000.Bezout3Cap.point_component_poly4 hprime hdim hz hprop hD

/-! ### 5. Intrinsic Curve Degree `curveDeg4`, Additivity, Monotonicity, and `deg4Cap` Equivalence -/

/-- Intrinsic 4-cap curve degree `curveDeg4 C c` for a 1D ideal `C : Ideal Poly4` and class `c`. -/
def curveDeg4 (C : Ideal Poly4) (c : Class4) : ℚ :=
  mixedDeg4 ![c, unitClass4, unitClass4, unitClass4] C {0}

/-- Intrinsic 4-cap curve degree `[L0, 0] · [C]` defined via the difference of `X^1`-coefficients
of the affine Hilbert polynomials for `2 • Support4Cap L0 0 + Support4Cap 1 1 1 2 1` and
`Support4Cap L0 0 + Support4Cap 1 1 1 2 1`. -/
def deg4Cap (C : Ideal Poly4) (L0 : Cap4) : ℚ :=
  (MvPolynomial.affineHilbertPolynomial
    (C.comap (MvPolynomial.monomialMap BaseField
      (Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1)))).coeff 1 -
  (MvPolynomial.affineHilbertPolynomial
    (C.comap (MvPolynomial.monomialMap BaseField
      (Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1)))).coeff 1

theorem support4Cap_deg4Cap_sets {L0 : Cap4} (hL0 : Chamber4 L0) :
    (2 • Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 + Support4Cap 1 1 1 2 1 =
      Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1) ∧
    (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 + Support4Cap 1 1 1 2 1 =
      Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1) := by
  refine ⟨?_, ?_⟩
  · have hns := Support4Cap_nsmul (c := (L0, 0)) hL0 2
    have hadd := Support4Cap_add (c1 := scaleClass4 2 (L0, 0)) (c2 := unitClass4)
      (chamber4_scale hL0 2) chamber4_unit
    simpa [scaleClass4, scaleCap4, unitClass4, unitCap4] using hns.symm ▸ hadd
  · have hadd := Support4Cap_add (c1 := (L0, 0)) (c2 := unitClass4) hL0 chamber4_unit
    simpa [unitClass4, unitCap4] using hadd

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

@[simp] private lemma grade5_0 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] private lemma grade5_1 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] private lemma grade5_2 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] private lemma grade5_3 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] private lemma grade5_4 (a0 a1 a2 a3 a4 : ℕ) : grade5 a0 a1 a2 a3 a4 4 = a4 := rfl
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

private lemma m4_zero_of_mem_support4Cap5_add_last {c : Class4} {k : ℕ} {m : Exponent}
    (hm : m ∈ Support4Cap5 c + k • lastSlotSet) (hm4 : m 4 = 0) : m ∈ Support4Cap5 c := by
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
  have hb4 : b 4 = 0 := by rw [Finsupp.add_apply, ha.2.2.2.2.2, zero_add] at hm4; exact hm4
  have hb0 : b = 0 := by ext i; exact Fin.lastCases hb4 (fun j => hlast k hb j) i
  simpa [hb0] using ha

/-- Master slope comparison for `curveDeg4`: `mixedDeg4 cs C {0}` is independent of
`cs 1, cs 2, cs 3` whenever `cs 1 + cs 2 + cs 3` covers `unitClass4`. -/
theorem mixedDeg4_curve_eq_curveDeg4 {C : Ideal Poly4} (hdim : DimLE4 C 1)
    {cs : Fin 4 → Class4} (hc : ∀ i, Chamber4 (cs i).1)
    (hcov : leClass4 unitClass4 (addClass4 (cs 1) (addClass4 (cs 2) (cs 3)))) :
    mixedDeg4 cs C {0} = curveDeg4 C (cs 0) := by
  let cs0 : Fin 4 → Class4 := ![cs 0, unitClass4, unitClass4, unitClass4]
  have hc0 : ∀ i, Chamber4 (cs0 i).1 := fun i => by
    fin_cases i <;> [exact hc 0; exact chamber4_unit; exact chamber4_unit; exact chamber4_unit]
  obtain ⟨N1, a1, c1, hm1, hl1⟩ := gradedHilbert_curve_linear (family4 cs) (zero_mem_family4 cs) (ext5 C) hdim
  obtain ⟨N2, a2, c2, hm2, hl2⟩ := gradedHilbert_curve_linear (family4 cs0) (zero_mem_family4 cs0) (ext5 C) hdim
  have heq1 : mixedDeg4 cs C {0} = c1 0 / 2 := by
    unfold mixedDeg4; simpa using hm1 0
  have heq2 : curveDeg4 C (cs 0) = c2 0 / 2 := by
    unfold curveDeg4 mixedDeg4; simpa using hm2 0
  rw [heq1, heq2]
  let R := addClass4 (cs 1) (addClass4 (cs 2) (cs 3))
  let M : ℕ := max (max R.1.1 R.2) 1
  have hR_le : leClass4 R (scaleClass4 M unitClass4) := by
    have hchR : Chamber4 R.1 := chamber4_add (hc 1) (chamber4_add (hc 2) (hc 3))
    have h1 := hchR.1; have h2 := hchR.2.1; have h4 := hchR.2.2.2
    simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4, M]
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
        have hsub : ∀ m ∈ diagonalExponents (family4 cs0) t2, m 4 = 0 →
            m ∈ diagonalExponents (family4 cs) t1 := by
          intro m hm hm4
          rw [diagonalExponents_family4 cs0 hc0 t2] at hm
          rw [diagonalExponents_family4 cs hc t1]
          have hm0 := m4_zero_of_mem_support4Cap5_add_last hm hm4
          have h0last : (0 : Exponent) ∈ (t1 (Fin.last 4)) • lastSlotSet :=
            zero_mem_nsmul_lastSlotSet _
          have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs0 (fun i => t2 i.castSucc)))
              (scaleClass4 2 (sumClass4 cs (fun i => t1 i.castSucc))) := by
            simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
              cs0, t1, t2, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
            have h1 := hcov.1.1; have h2 := hcov.1.2.1; have h3 := hcov.1.2.2.1
            have h4 := hcov.1.2.2.2; have h5 := hcov.2
            simp only [addClass4, addCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5
            refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
          simpa using Set.add_mem_add (support4Cap5_mono hle_sum hm0) h0last
        have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs0) t2)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) ≤
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t1)).map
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
        have hsub : ∀ m ∈ diagonalExponents (family4 cs) t1, m 4 = 0 →
            m ∈ diagonalExponents (family4 cs0) t2 := by
          intro m hm hm4
          rw [diagonalExponents_family4 cs hc t1] at hm
          rw [diagonalExponents_family4 cs0 hc0 t2]
          have hm0 := m4_zero_of_mem_support4Cap5_add_last hm hm4
          have h0last : (0 : Exponent) ∈ (t2 (Fin.last 4)) • lastSlotSet :=
            zero_mem_nsmul_lastSlotSet _
          have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs (fun i => t1 i.castSucc)))
              (scaleClass4 2 (sumClass4 cs0 (fun i => t2 i.castSucc))) := by
            simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
              cs0, t1, t2, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
            have h1 := hR_le.1.1; have h2 := hR_le.1.2.1; have h3 := hR_le.1.2.2.1
            have h4 := hR_le.1.2.2.2; have h5 := hR_le.2
            simp only [R, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5
            refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
          simpa using Set.add_mem_add (support4Cap5_mono hle_sum hm0) h0last
        have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t1)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) ≤
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs0) t2)).map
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

/-- **Additivity of `curveDeg4` on chamber sums (`curveDeg4_add`).** -/
theorem curveDeg4_add {C : Ideal Poly4} (hdim : DimLE4 C 1) {c1 c2 : Class4}
    (h1 : Chamber4 c1.1) (h2 : Chamber4 c2.1) :
    curveDeg4 C (addClass4 c1 c2) = curveDeg4 C c1 + curveDeg4 C c2 := by
  let cs12 : Fin 4 → Class4 := ![c1, c2, unitClass4, unitClass4]
  let csSum : Fin 4 → Class4 := ![addClass4 c1 c2, unitClass4, unitClass4, unitClass4]
  have hc12 : ∀ i, Chamber4 (cs12 i).1 := fun i => by
    fin_cases i <;> [exact h1; exact h2; exact chamber4_unit; exact chamber4_unit]
  have hcSum : ∀ i, Chamber4 (csSum i).1 := fun i => by
    fin_cases i <;> [exact chamber4_add h1 h2; exact chamber4_unit; exact chamber4_unit; exact chamber4_unit]
  obtain ⟨N1, a1, d1, hm1, hl1⟩ := gradedHilbert_curve_linear (family4 cs12) (zero_mem_family4 cs12) (ext5 C) hdim
  obtain ⟨N2, a2, d2, hm2, hl2⟩ := gradedHilbert_curve_linear (family4 csSum) (zero_mem_family4 csSum) (ext5 C) hdim
  have hd10 : d1 0 / 2 = curveDeg4 C c1 := by
    rw [← hm1 0]
    have hcov1 : leClass4 unitClass4 (addClass4 (cs12 1) (addClass4 (cs12 2) (cs12 3))) := by
      simp only [cs12, leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4,
        Matrix.cons_val_one, Matrix.cons_val]
      omega
    exact mixedDeg4_curve_eq_curveDeg4 hdim hc12 hcov1
  have hd11 : d1 1 / 2 = curveDeg4 C c2 := by
    let cs21 : Fin 4 → Class4 := ![c2, c1, unitClass4, unitClass4]
    have hc21 : ∀ i, Chamber4 (cs21 i).1 := fun i => by
      fin_cases i <;> [exact h2; exact h1; exact chamber4_unit; exact chamber4_unit]
    have hcov2 : leClass4 unitClass4 (addClass4 (cs21 1) (addClass4 (cs21 2) (cs21 3))) := by
      simp only [cs21, leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4,
        Matrix.cons_val_one, Matrix.cons_val]
      omega
    have hswap : mixedDegree (family4 cs12) (ext5 C) {1} = mixedDegree (family4 cs21) (ext5 C) {0} := by
      obtain ⟨N3, a3, d3, hm3, hl3⟩ := gradedHilbert_curve_linear (family4 cs21) (zero_mem_family4 cs21) (ext5 C) hdim
      rw [hm1 1, hm3 0]
      let N0 := max N1 N3
      have hEq : ∀ N ≥ N0, a1 + d1 0 * N0 + d1 1 * N + d1 2 * N0 + d1 3 * N0 + d1 4 * N0 =
          a3 + d3 0 * N + d3 1 * N0 + d3 2 * N0 + d3 3 * N0 + d3 4 * N0 := by
        intro N hN
        let t1 : Grade := grade5 N0 N N0 N0 N0
        let t3 : Grade := grade5 N N0 N0 N0 N0
        have h1' := hl1 t1 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
        have h3' := hl3 t3 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
        have hdiag_eq : diagonalExponents (family4 cs12) t1 = diagonalExponents (family4 cs21) t3 := by
          rw [diagonalExponents_family4 cs12 hc12 t1, diagonalExponents_family4 cs21 hc21 t3]
          congr 2
          simp only [scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four, cs12, cs21, t1, t3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
          refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> (dsimp only; ring)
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
    exact mixedDeg4_curve_eq_curveDeg4 hdim hc21 hcov2
  let N0 := max (max N1 N2) 1
  have hdiag_eq : ∀ N ≥ N0,
      a1 + d1 0 * N + d1 1 * N + d1 2 * (3 * N0) + d1 3 * (3 * N0) + d1 4 * N0 =
      a2 + d2 0 * N + d2 1 * (2 * N0) + d2 2 * (2 * N0) + d2 3 * (2 * N0) + d2 4 * N0 := by
    intro N hN
    let t1 : Grade := grade5 N N (3 * N0) (3 * N0) N0
    let t2 : Grade := grade5 N (2 * N0) (2 * N0) (2 * N0) N0
    have h1' := hl1 t1 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have h2' := hl2 t2 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hdeq : diagonalExponents (family4 cs12) t1 = diagonalExponents (family4 csSum) t2 := by
      rw [diagonalExponents_family4 cs12 hc12 t1, diagonalExponents_family4 csSum hcSum t2]
      congr 2
      simp only [scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four, cs12, csSum, addClass4, addCap4, t1, t2,
        unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> (dsimp only; ring)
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
  have hsum_eq : curveDeg4 C (addClass4 c1 c2) = d2 0 / 2 := by
    unfold curveDeg4 mixedDeg4; simpa using hm2 0
  linarith

theorem curveDeg4_zero {C : Ideal Poly4} (hdim : DimLE4 C 1) : curveDeg4 C zeroClass4 = 0 := by
  have h := curveDeg4_add hdim (c1 := zeroClass4) (c2 := zeroClass4) chamber4_zero chamber4_zero
  have hz : addClass4 zeroClass4 zeroClass4 = zeroClass4 := rfl
  rw [hz] at h
  linarith

theorem curveDeg4_scale {C : Ideal Poly4} (hdim : DimLE4 C 1) {c : Class4} (hc : Chamber4 c.1)
    (n : ℕ) : curveDeg4 C (scaleClass4 n c) = (n : ℚ) * curveDeg4 C c := by
  induction n with
  | zero =>
    have hz : scaleClass4 0 c = zeroClass4 := by simp [scaleClass4, scaleCap4, zeroClass4, zeroCap4]
    rw [hz, curveDeg4_zero hdim]; simp
  | succ n ih =>
    have hadd : scaleClass4 (n + 1) c = addClass4 (scaleClass4 n c) c := by
      rcases c with ⟨⟨d, t, u, w⟩, a⟩
      simp [scaleClass4, scaleCap4, addClass4, addCap4, Nat.succ_mul]
    rw [hadd, curveDeg4_add hdim (chamber4_scale hc n) hc, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- **Coordinatewise Monotonicity of `curveDeg4` (`curveDeg4_mono`).** -/
theorem curveDeg4_mono {C : Ideal Poly4} (hdim : DimLE4 C 1) {c1 c2 : Class4}
    (h1 : Chamber4 c1.1) (h2 : Chamber4 c2.1) (hle : leClass4 c1 c2) :
    curveDeg4 C c1 ≤ curveDeg4 C c2 := by
  let cs1 : Fin 4 → Class4 := ![c1, unitClass4, unitClass4, unitClass4]
  let cs2 : Fin 4 → Class4 := ![c2, unitClass4, unitClass4, unitClass4]
  have hc1 : ∀ i, Chamber4 (cs1 i).1 := fun i => by
    fin_cases i <;> [exact h1; exact chamber4_unit; exact chamber4_unit; exact chamber4_unit]
  have hc2 : ∀ i, Chamber4 (cs2 i).1 := fun i => by
    fin_cases i <;> [exact h2; exact chamber4_unit; exact chamber4_unit; exact chamber4_unit]
  obtain ⟨N1, a1, d1, hm1, hl1⟩ := gradedHilbert_curve_linear (family4 cs1) (zero_mem_family4 cs1) (ext5 C) hdim
  obtain ⟨N2, a2, d2, hm2, hl2⟩ := gradedHilbert_curve_linear (family4 cs2) (zero_mem_family4 cs2) (ext5 C) hdim
  let N0 := max N1 N2
  have hP := coeff1_le_of_eventually_le
    (P := Polynomial.C (a1 + d1 1 * N0 + d1 2 * N0 + d1 3 * N0 + d1 4 * N0) + Polynomial.C (d1 0) * Polynomial.X)
    (Q := Polynomial.C (a2 + d2 1 * N0 + d2 2 * N0 + d2 3 * N0 + d2 4 * N0) + Polynomial.C (d2 0) * Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0 := N0) (M := 0) (fun N hN => by
      let t : Grade := grade5 N N0 N0 N0 N0
      have h1' := hl1 t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
      have h2' := hl2 t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
      have hsub : ∀ m ∈ diagonalExponents (family4 cs1) t, m 4 = 0 →
          m ∈ diagonalExponents (family4 cs2) t := by
        intro m hm hm4
        rw [diagonalExponents_family4 cs1 hc1 t] at hm
        rw [diagonalExponents_family4 cs2 hc2 t]
        have hm0 := m4_zero_of_mem_support4Cap5_add_last hm hm4
        have h0last : (0 : Exponent) ∈ (t (Fin.last 4)) • lastSlotSet :=
          zero_mem_nsmul_lastSlotSet _
        have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs1 (fun i => t i.castSucc)))
            (scaleClass4 2 (sumClass4 cs2 (fun i => t i.castSucc))) := by
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
            cs1, cs2, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
          have := hle.1.1; have := hle.1.2.1; have := hle.1.2.2.1
          have := hle.1.2.2.2; have := hle.2
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
        simpa using Set.add_mem_add (support4Cap5_mono hle_sum hm0) h0last
      have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs1) t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) ≤
          (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs2) t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) := by
        exact_mod_cast finrank_restrictSupport_mono_mod_X4 C hsub
      rw [h1', h2'] at hfin
      simp only [Fin.sum_univ_five, t, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        add_zero] at hfin ⊢
      linarith)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hP
  norm_num at hP
  have heq1 : curveDeg4 C c1 = d1 0 / 2 := by unfold curveDeg4 mixedDeg4; simpa using hm1 0
  have heq2 : curveDeg4 C c2 = d2 0 / 2 := by unfold curveDeg4 mixedDeg4; simpa using hm2 0
  linarith

/-- **Exact Bridge (`deg4Cap_eq_curveDeg4`):**
For every 1-dimensional ideal `C : Ideal Poly4` and chamber 4-cap `L0`,
`deg4Cap C L0 = curveDeg4 C (L0, 0)`. -/
theorem deg4Cap_eq_curveDeg4 {C : Ideal Poly4} (hdim : DimLE4 C 1) {L0 : Cap4} (hL0 : Chamber4 L0) :
    deg4Cap C L0 = curveDeg4 C (L0, 0) := by
  let B : Family :=
    ![Support4Cap5 (L0, 0), Support4Cap5 unitClass4, {0}, {0}, lastSlotSet]
  have : ∀ i, Finite (B i) := fun i => by
    fin_cases i
    · change Finite (Support4Cap5 (L0, 0)); infer_instance
    · change Finite (Support4Cap5 unitClass4); infer_instance
    · change Finite ({0} : Set Exponent); exact (Set.finite_singleton _).to_subtype
    · change Finite ({0} : Set Exponent); exact (Set.finite_singleton _).to_subtype
    · change Finite lastSlotSet; infer_instance
  have h0B : ∀ i, (0 : Exponent) ∈ B i := fun i => by
    fin_cases i
    · exact zero_mem_support4Cap5 _
    · exact zero_mem_support4Cap5 _
    · exact Set.mem_singleton _
    · exact Set.mem_singleton _
    · exact Or.inl rfl
  obtain ⟨NB, aB, dB, hmB, hlB⟩ := gradedHilbert_curve_linear B h0B (ext5 C) hdim
  have hdiagB : ∀ t : Grade,
      diagonalExponents B t =
        Support4Cap5 (addClass4 (scaleClass4 (t 0) (L0, 0)) (scaleClass4 (t 1) unitClass4)) +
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
    change (t 0) • Support4Cap5 (L0, 0) + (t 1) • Support4Cap5 unitClass4 +
        (t 2) • ({0} : Set Exponent) + (t 3) • ({0} : Set Exponent) + (t 4) • lastSlotSet = _
    rw [hz2, hz3, add_zero, add_zero, support4Cap5_nsmul hL0 (t 0),
      support4Cap5_nsmul chamber4_unit (t 1),
      support4Cap5_add (chamber4_scale hL0 (t 0)) (chamber4_scale chamber4_unit (t 1))]
  let S1 := Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1
  let S2 := Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1
  have h0S1 : (0 : Fin 4 →₀ ℕ) ∈ S1 := zero_mem_Support4Cap _ _ _ _ _
  have h0S2 : (0 : Fin 4 →₀ ℕ) ∈ S2 := zero_mem_Support4Cap _ _ _ _ _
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
      have hS1eq : N • (emb45Exp '' S1) =
          Support4Cap5 (scaleClass4 N ((L0.1 + 1, L0.2.1 + 1, L0.2.2.1 + 1, L0.2.2.2 + 2), 1)) := by
        have h1 : emb45Exp '' S1 =
            Support4Cap5 ((L0.1 + 1, L0.2.1 + 1, L0.2.2.1 + 1, L0.2.2.2 + 2), 1) :=
          (support4Cap5_eq_image ((L0.1 + 1, L0.2.1 + 1, L0.2.2.1 + 1, L0.2.2.2 + 2), 1)).symm
        rw [h1, support4Cap5_nsmul (chamber4_add hL0 chamber4_unit) N]
      have hB_eq : addClass4 (scaleClass4 (t 0) (L0, 0)) (scaleClass4 (t 1) unitClass4) =
          scaleClass4 N ((L0.1 + 1, L0.2.1 + 1, L0.2.2.1 + 1, L0.2.2.2 + 2), 1) := by
        simp only [t, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4,
          grade5_0, grade5_1]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
      rw [hS1eq]
      apply le_antisymm
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm _ => ?_
        rw [hdiagB t, hB_eq]
        simpa using Set.add_mem_add hm (zero_mem_nsmul_lastSlotSet (t 4))
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm hm4 => ?_
        rw [hdiagB t, hB_eq] at hm
        exact m4_zero_of_mem_support4Cap5_add_last hm hm4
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
      have hS2eq : N • (emb45Exp '' S2) =
          Support4Cap5 (scaleClass4 N ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2.1 + 1, 2 * L0.2.2.2 + 2), 1)) := by
        have h2 : emb45Exp '' S2 =
            Support4Cap5 ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2.1 + 1, 2 * L0.2.2.2 + 2), 1) :=
          (support4Cap5_eq_image ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2.1 + 1, 2 * L0.2.2.2 + 2), 1)).symm
        rw [h2, support4Cap5_nsmul (chamber4_add (chamber4_scale hL0 2) chamber4_unit) N]
      have hB_eq : addClass4 (scaleClass4 (t 0) (L0, 0)) (scaleClass4 (t 1) unitClass4) =
          scaleClass4 N ((2 * L0.1 + 1, 2 * L0.2.1 + 1, 2 * L0.2.2.1 + 1, 2 * L0.2.2.2 + 2), 1) := by
        simp only [t, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4,
          grade5_0, grade5_1]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
      rw [hS2eq]
      apply le_antisymm
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm _ => ?_
        rw [hdiagB t, hB_eq]
        simpa using Set.add_mem_add hm (zero_mem_nsmul_lastSlotSet (t 4))
      · refine finrank_restrictSupport_mono_mod_X4 C fun m hm hm4 => ?_
        rw [hdiagB t, hB_eq] at hm
        exact m4_zero_of_mem_support4Cap5_add_last hm hm4
    rw [hfin_eq, hlt]
    simp only [Fin.sum_univ_five, t, grade5_0, grade5_1, grade5_2, grade5_3, grade5_4,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  have hdeg_eq : deg4Cap C L0 = dB 0 := by
    unfold deg4Cap
    change (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S2))).coeff 1 -
      (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S1))).coeff 1 = dB 0
    rw [hP2, hP1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      one_ne_zero, ite_false, ite_true, zero_add]
    ring
  let cs0 : Fin 4 → Class4 := ![(L0, 0), unitClass4, unitClass4, unitClass4]
  have hc0 : ∀ i, Chamber4 (cs0 i).1 := fun i => by
    fin_cases i <;> [exact hL0; exact chamber4_unit; exact chamber4_unit; exact chamber4_unit]
  obtain ⟨N0', a0, d0, hm0, hl0⟩ := gradedHilbert_curve_linear (family4 cs0) (zero_mem_family4 cs0) (ext5 C) hdim
  let K0 := max (max NB N0') 1
  have hEq0 : ∀ N ≥ K0,
      aB + dB 0 * (2 * N) + dB 1 * (6 * K0) + dB 2 * K0 + dB 3 * K0 + dB 4 * K0 =
      a0 + d0 0 * N + d0 1 * K0 + d0 2 * K0 + d0 3 * K0 + d0 4 * K0 := by
    intro N hN
    let tB : Grade := grade5 (2 * N) (6 * K0) K0 K0 K0
    let t0 : Grade := grade5 N K0 K0 K0 K0
    have hB' := hlB tB (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have h0' := hl0 t0 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hdeq : diagonalExponents B tB = diagonalExponents (family4 cs0) t0 := by
      rw [hdiagB tB, diagonalExponents_family4 cs0 hc0 t0]
      congr 2
      simp only [addClass4, addCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
        cs0, tB, t0, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        grade5_0, grade5_1, grade5_castSucc0, grade5_castSucc1, grade5_castSucc2, grade5_castSucc3]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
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
  have hcurve : curveDeg4 C (L0, 0) = d0 0 / 2 := by unfold curveDeg4 mixedDeg4; simpa using hm0 0
  linarith

/-! ### 6. Bridge from `Source2` (`TriRectAmbient` / `sourceToPoly4`) to `HasCap4` -/

/-- Four-cap tuple associated to a triangular-support bank row `(D, w, t, u)`. -/
def cap4OfRow (D w t u : ℕ) : Cap4 := (D, t, u, min w (t + u))

theorem chamber4_cap4OfRow {D w t u : ℕ} (hut : u ≤ t) (htD : t ≤ D)
    (htw : t ≤ w) (h2uw : 2 * u ≤ w) : Chamber4 (cap4OfRow D w t u) := by
  unfold Chamber4 cap4OfRow; dsimp only; omega

theorem chamber4_of_row_tight {D w t u : ℕ} (hut : u ≤ t) (htD : t ≤ D) (h2uw : 2 * u ≤ w) :
    Chamber4 (D, min t w, u, min w (t + u)) := by
  unfold Chamber4; dsimp only; omega

theorem hasCap4_of_sourceToPoly4_raw {D w t u A : ℕ} {P : Koala6971.Order2.Source2}
    (hP : P ∈ Koala7000.TriNodeRank.TriRectAmbient D w t u A 0) :
    HasCap4 (sourceToPoly4 P) ((D, t, u, w), A) := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := htri.2.1; simpa using this
  · have := htri.1.2.2.1; simpa [Koala7000.Plucker.jetMon3] using this
  · have := htri.1.2.1; simpa [Koala7000.Plucker.jetMon3] using this
  · have := htri.1.2.2.2; simpa [Koala7000.Plucker.jetMon3] using this
  · have := htri.1.1; simpa [Koala7000.Plucker.jetMon3] using this

theorem hasCap4_of_sourceToPoly4 {D w t u A : ℕ} {P : Koala6971.Order2.Source2}
    (hP : P ∈ Koala7000.TriNodeRank.TriRectAmbient D w t u A 0) :
    HasCap4 (sourceToPoly4 P) (cap4OfRow D w t u, A) := by
  intro m hm
  have hraw := hasCap4_of_sourceToPoly4_raw hP m hm
  simp only [Support4Cap, cap4OfRow, Set.mem_ofPred_eq] at hraw ⊢
  omega

theorem hasCap4_of_sourceToPoly4_tight {D w t u A : ℕ} {P : Koala6971.Order2.Source2}
    (hP : P ∈ Koala7000.TriNodeRank.TriRectAmbient D w t u A 0) :
    HasCap4 (sourceToPoly4 P) ((D, min t w, u, min w (t + u)), A) := by
  intro m hm
  have hraw := hasCap4_of_sourceToPoly4_raw hP m hm
  simp only [Support4Cap, Set.mem_ofPred_eq] at hraw ⊢
  omega

end
end Koala7014.Bezout4Cap
