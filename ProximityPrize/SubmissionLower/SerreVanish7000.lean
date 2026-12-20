import Mathlib.LinearAlgebra.Dimension.Finrank
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.ProjNoetherP27000
import ProximityPrize.SubmissionLower.P2CechCore7000
import ProximityPrize.SubmissionLower.P2CechSerre7000
import ProximityPrize.SubmissionLower.SurfaceAsympRR7000
import ProximityPrize.SubmissionLower.P2CechHodge7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Serre Vanishing, Global Generation, and Smooth-Curve `QSheaf` Cohomology (`SerreVanish7000`)

Builds on the 3-chart Cech cohomology engine (`P2CechCore7000`, `P2CechSerre7000`,
`SurfaceAsympRR7000`, `P2CechHodge7000`) to establish the cohomological tools required for
Castelnuovo's `(-1)`-curve contraction (`Castelnuovo7000`):

1. **Twisting `P2Coh C` and Serre Vanishing / Global Generation**:
   - `twistCoh F m` twists a 3-chart coherent sheaf by `O_{ℙ²}(m)` via the exact Cech cocycle.
   - `subsingleton_H2_O_P2` (`m ≥ -2 → H²(O(m)) = 0`), yielding Serre vanishing for EVERY
     `F : P2Coh C` (`H¹(F(m)) = 0` and `H²(F(m)) = 0` for `m ≫ 0`) and chart-level global
     generation of `F(m)` for `m ≫ 0`.
2. **`OSheaf` and `QSheaf` Twisting & Principal-Divisor Isomorphisms**:
   - `twistCoh (OSheaf π D) m ≅ OSheaf π (D + m • H₀)` and
     `twistCoh (QSheaf π C₀ D) m ≅ QSheaf π C₀ (D + m • H₀)`.
   - `exists_global_gen_divSpace`: global sections `divSpace S (D + m • H₀)` generate every
     chart module `(OSheaf π (D + m • H₀)).M_a` over `π.P a` for `m ≫ 0`.
3. **Smooth-Curve `QSheaf` Identification & Castelnuovo Inductive Surjectivity**:
   - On any smooth prime divisor `E`, `H⁰(QSheaf π E D) ≃ₗ[C] CurveRR7000.rrSpace C L (D|_E)`
     whenever `E ∉ D.support`, giving `χ(QSheaf π E 0) = 1 - g(E)`.
   - On a smooth rational `(-1)`-curve `E`, inductive `H¹`-vanishing yields surjectivity of
     `H⁰(O_S(H_big + r • E)) → H⁰(QSheaf π E (H_big + r • E))` for all `0 ≤ r ≤ H_big · E`.
-/

namespace SerreVanish7000

noncomputable section

open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SmoothAdjunction7000 ProjNoetherP27000
open P2CechCore7000 P2CechSerre7000 SurfaceAsympRR7000 P2CechHodge7000

/-! ## Section 1: `P2Coh` Isomorphisms, Twisting, Serre Vanishing & Global Generation -/

section P2CohTwist

universe u v₁ v₂ v₃ v₄

variable {C : Type u} [Field C]

/-- Isomorphism of 3-chart coherent sheaves on `ℙ²_C`. -/
structure P2CohIso (F : P2Coh.{u, v₁} C) (G : P2Coh.{u, v₂} C) where
  hom : P2Coh.Hom F G
  inv : P2Coh.Hom G F
  left0 : ∀ x, inv.f0 (hom.f0 x) = x
  left1 : ∀ x, inv.f1 (hom.f1 x) = x
  left2 : ∀ x, inv.f2 (hom.f2 x) = x
  left01 : ∀ x, inv.f01 (hom.f01 x) = x
  left02 : ∀ x, inv.f02 (hom.f02 x) = x
  left12 : ∀ x, inv.f12 (hom.f12 x) = x
  left012 : ∀ x, inv.f012 (hom.f012 x) = x
  right0 : ∀ y, hom.f0 (inv.f0 y) = y
  right1 : ∀ y, hom.f1 (inv.f1 y) = y
  right2 : ∀ y, hom.f2 (inv.f2 y) = y
  right01 : ∀ y, hom.f01 (inv.f01 y) = y
  right02 : ∀ y, hom.f02 (inv.f02 y) = y
  right12 : ∀ y, hom.f12 (inv.f12 y) = y
  right012 : ∀ y, hom.f012 (inv.f012 y) = y

namespace P2CohIso

def symm {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (e : P2CohIso F G) : P2CohIso G F where
  hom := e.inv
  inv := e.hom
  left0 := e.right0; left1 := e.right1; left2 := e.right2
  left01 := e.right01; left02 := e.right02; left12 := e.right12; left012 := e.right012
  right0 := e.left0; right1 := e.left1; right2 := e.left2
  right01 := e.left01; right02 := e.left02; right12 := e.left12; right012 := e.left012

def H0_equiv {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (e : P2CohIso F G) :
    P2Coh.H0 F ≃ₗ[C] P2Coh.H0 G :=
  LinearEquiv.ofLinearMap (P2Coh.H0_map e.hom) (P2Coh.H0_map e.inv)
    (LinearMap.ext fun _ => Subtype.ext (Prod.ext (e.right0 _) (Prod.ext (e.right1 _) (e.right2 _))))
    (LinearMap.ext fun _ => Subtype.ext (Prod.ext (e.left0 _) (Prod.ext (e.left1 _) (e.left2 _))))

def H1_equiv {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (e : P2CohIso F G) :
    P2Coh.H1 F ≃ₗ[C] P2Coh.H1 G :=
  LinearEquiv.ofLinearMap (P2Coh.H1_map e.hom) (P2Coh.H1_map e.inv)
    (LinearMap.ext fun q => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (P2Coh.Z1_map e.hom (P2Coh.Z1_map e.inv y)) = Submodule.Quotient.mk y
      congr 1; exact Subtype.ext (Prod.ext (e.right01 _) (Prod.ext (e.right02 _) (e.right12 _))))
    (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (P2Coh.Z1_map e.inv (P2Coh.Z1_map e.hom x)) = Submodule.Quotient.mk x
      congr 1; exact Subtype.ext (Prod.ext (e.left01 _) (Prod.ext (e.left02 _) (e.left12 _))))

def H2_equiv {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (e : P2CohIso F G) :
    P2Coh.H2 F ≃ₗ[C] P2Coh.H2 G :=
  LinearEquiv.ofLinearMap (P2Coh.H2_map e.hom) (P2Coh.H2_map e.inv)
    (LinearMap.ext fun q => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.hom.f012 (e.inv.f012 y)) = Submodule.Quotient.mk y
      rw [e.right012])
    (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.inv.f012 (e.hom.f012 x)) = Submodule.Quotient.mk x
      rw [e.left012])

lemma chi_eq {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (e : P2CohIso F G) :
    P2Coh.chi F = P2Coh.chi G := by
  unfold P2Coh.chi
  rw [e.H0_equiv.finrank_eq, e.H1_equiv.finrank_eq, e.H2_equiv.finrank_eq]

end P2CohIso

/-- Scaling an `IsAwayLoc` map by a unit preserves `IsAwayLoc`. -/
private lemma isAwayLoc_smul_unit {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {i : R →+* S} {s : R} {r : M → N} (h : IsAwayLoc i s r) (w : Sˣ) :
    IsAwayLoc i s (fun x => (w : S) • r x) where
  map_smul a x := by rw [h.map_smul, smul_smul, smul_smul, mul_comm]
  surj y := by
    obtain ⟨n, x, hx⟩ := h.surj ((w⁻¹ : Sˣ) • y)
    refine ⟨n, x, ?_⟩
    rw [hx, smul_smul, mul_comm (w : S), mul_smul]
    congr 1; rw [Units.smul_def, smul_smul, Units.mul_inv, one_smul]
  ker x hx := by
    have h0 : r x = 0 := by
      calc r x = ((w⁻¹ : Sˣ) : S) • ((w : S) • r x) := by rw [smul_smul, Units.inv_mul, one_smul]
        _ = 0 := by rw [hx, smul_zero]
    exact h.ker x h0

-- Explicit monomial values of integer powers of the transition units
private lemma uUnit01_zpow_val (m : ℤ) : ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) = mon C m 0 := by
  have hnat : ∀ k : ℕ, ((uUnit01 (C := C) ^ k : (A01 C)ˣ).1 : Laur2 C) = (mon C 1 0) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((uUnit01 (C := C) ^ n : (A01 C)ˣ).1 : Laur2 C) = mon C (n : ℤ) 0
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((uUnit01 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C) = mon C (-(n + 1 : ℤ)) 0
    have hpos : ((uUnit01 (C := C) ^ (n + 1) : (A01 C)ˣ).1 : Laur2 C) = mon C (n + 1 : ℤ) 0 := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((uUnit01 (C := C) ^ (n + 1) : (A01 C)ˣ).1 : Laur2 C) *
        (((uUnit01 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((uUnit01 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C)
        = (mon C (-(n + 1 : ℤ)) 0 * mon C (n + 1 : ℤ) 0) *
            (((uUnit01 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C (-(n + 1 : ℤ)) 0 * (mon C (n + 1 : ℤ) 0 *
            (((uUnit01 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C)) := mul_assoc _ _ _
      _ = mon C (-(n + 1 : ℤ)) 0 := by rw [hprod, mul_one]

private lemma vUnit02_zpow_val (m : ℤ) : ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) = mon C 0 m := by
  have hnat : ∀ k : ℕ, ((vUnit02 (C := C) ^ k : (A02 C)ˣ).1 : Laur2 C) = (mon C 0 1) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((vUnit02 (C := C) ^ n : (A02 C)ˣ).1 : Laur2 C) = mon C 0 (n : ℤ)
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((vUnit02 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C) = mon C 0 (-(n + 1 : ℤ))
    have hpos : ((vUnit02 (C := C) ^ (n + 1) : (A02 C)ˣ).1 : Laur2 C) = mon C 0 (n + 1 : ℤ) := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((vUnit02 (C := C) ^ (n + 1) : (A02 C)ˣ).1 : Laur2 C) *
        (((vUnit02 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((vUnit02 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C)
        = (mon C 0 (-(n + 1 : ℤ)) * mon C 0 (n + 1 : ℤ)) *
            (((vUnit02 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C 0 (-(n + 1 : ℤ)) * (mon C 0 (n + 1 : ℤ) *
            (((vUnit02 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C)) := mul_assoc _ _ _
      _ = mon C 0 (-(n + 1 : ℤ)) := by rw [hprod, mul_one]

private lemma vuUnit12_zpow_val (m : ℤ) : ((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) = mon C (-m) m := by
  have hnat : ∀ k : ℕ, ((vuUnit12 (C := C) ^ k : (A12 C)ˣ).1 : Laur2 C) = (mon C (-1) 1) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((vuUnit12 (C := C) ^ n : (A12 C)ˣ).1 : Laur2 C) = mon C (-(n : ℤ)) (n : ℤ)
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((vuUnit12 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C) = mon C (n + 1 : ℤ) (-(n + 1 : ℤ))
    have hpos : ((vuUnit12 (C := C) ^ (n + 1) : (A12 C)ˣ).1 : Laur2 C) = mon C (-(n + 1 : ℤ)) (n + 1 : ℤ) := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((vuUnit12 (C := C) ^ (n + 1) : (A12 C)ˣ).1 : Laur2 C) *
        (((vuUnit12 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((vuUnit12 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C)
        = (mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) * mon C (-(n + 1 : ℤ)) (n + 1 : ℤ)) *
            (((vuUnit12 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) * (mon C (-(n + 1 : ℤ)) (n + 1 : ℤ) *
            (((vuUnit12 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C)) := mul_assoc _ _ _
      _ = mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) := by rw [hprod, mul_one]

private lemma uUnit012_zpow_val (m : ℤ) : ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) = mon C m 0 := by
  have hnat : ∀ k : ℕ, ((uUnit012 (C := C) ^ k : (Laur2 C)ˣ) : Laur2 C) = (mon C 1 0) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((uUnit012 (C := C) ^ n : (Laur2 C)ˣ) : Laur2 C) = mon C (n : ℤ) 0
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((uUnit012 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C) = mon C (-(n + 1 : ℤ)) 0
    have hpos : ((uUnit012 (C := C) ^ (n + 1) : (Laur2 C)ˣ) : Laur2 C) = mon C (n + 1 : ℤ) 0 := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((uUnit012 (C := C) ^ (n + 1) : (Laur2 C)ˣ) : Laur2 C) *
        (((uUnit012 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((uUnit012 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C)
        = (mon C (-(n + 1 : ℤ)) 0 * mon C (n + 1 : ℤ) 0) *
            (((uUnit012 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C (-(n + 1 : ℤ)) 0 * (mon C (n + 1 : ℤ) 0 *
            (((uUnit012 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C)) := mul_assoc _ _ _
      _ = mon C (-(n + 1 : ℤ)) 0 := by rw [hprod, mul_one]

/-- Serre twist `F(m)` of any 3-chart coherent sheaf `F : P2Coh C` by `O_{ℙ²}(m)`.
Uses the identical 7 modules as `F` and multiplies the restriction maps by the `O(m)` cocycle. -/
def twistCoh (F : P2Coh.{u, v₁} C) (m : ℤ) : P2Coh.{u, v₁} C where
  M0 := F.M0
  M1 := F.M1
  M2 := F.M2
  M01 := F.M01
  M02 := F.M02
  M12 := F.M12
  M012 := F.M012
  fin0 := F.fin0
  fin1 := F.fin1
  fin2 := F.fin2
  r0_01 := F.r0_01
  r1_01 :=
    { toFun := fun x => ((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • F.r1_01 x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.r1_01 (c • x) = c • (_ • F.r1_01 x)
        rw [map_smul, smul_comm] }
  r0_02 := F.r0_02
  r2_02 :=
    { toFun := fun x => ((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • F.r2_02 x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.r2_02 (c • x) = c • (_ • F.r2_02 x)
        rw [map_smul, smul_comm] }
  r1_12 := F.r1_12
  r2_12 :=
    { toFun := fun x => ((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • F.r2_12 x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.r2_12 (c • x) = c • (_ • F.r2_12 x)
        rw [map_smul, smul_comm] }
  r01_012 := F.r01_012
  r02_012 := F.r02_012
  r12_012 :=
    { toFun := fun x => ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • F.r12_012 x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.r12_012 (c • x) = c • (_ • F.r12_012 x)
        rw [map_smul, smul_comm] }
  loc0_01 := F.loc0_01
  loc1_01 := isAwayLoc_smul_unit F.loc1_01 (uUnit01 (C := C) ^ m)
  loc0_02 := F.loc0_02
  loc2_02 := isAwayLoc_smul_unit F.loc2_02 (vUnit02 (C := C) ^ m)
  loc1_12 := F.loc1_12
  loc2_12 := isAwayLoc_smul_unit F.loc2_12 (vuUnit12 (C := C) ^ m)
  loc01_012 := F.loc01_012
  loc02_012 := F.loc02_012
  loc12_012 := isAwayLoc_smul_unit F.loc12_012 (uUnit012 (C := C) ^ m)
  comm0 := F.comm0
  comm1 := fun x => by
    change F.r01_012 (((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • F.r1_01 x) =
      ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • F.r12_012 (F.r1_12 x)
    rw [F.loc01_012.map_smul, F.comm1]
    congr 1
    change ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) = ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C)
    rw [uUnit01_zpow_val, uUnit012_zpow_val]
  comm2 := fun x => by
    change F.r02_012 (((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • F.r2_02 x) =
      ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) •
        F.r12_012 (((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • F.r2_12 x)
    rw [F.loc02_012.map_smul, F.loc12_012.map_smul, F.comm2, smul_smul]
    congr 1
    change ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) =
      ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * ((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C)
    rw [vUnit02_zpow_val, uUnit012_zpow_val, vuUnit12_zpow_val, mon_mul]
    simp

/-- Twisting a morphism `φ : F → G` by `m : ℤ` uses the exact same 7 linear maps! -/
def twistHom {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (φ : P2Coh.Hom F G) (m : ℤ) :
    P2Coh.Hom (twistCoh F m) (twistCoh G m) where
  f0 := φ.f0
  f1 := φ.f1
  f2 := φ.f2
  f01 := φ.f01
  f02 := φ.f02
  f12 := φ.f12
  f012 := φ.f012
  comm0_01 := φ.comm0_01
  comm1_01 := fun x => by
    change φ.f01 (((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • F.r1_01 (x : F.M1)) =
      ((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • G.r1_01 (φ.f1 (x : F.M1))
    rw [map_smul]; exact congr_arg _ (φ.comm1_01 (x : F.M1))
  comm0_02 := φ.comm0_02
  comm2_02 := fun x => by
    change φ.f02 (((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • F.r2_02 (x : F.M2)) =
      ((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • G.r2_02 (φ.f2 (x : F.M2))
    rw [map_smul]; exact congr_arg _ (φ.comm2_02 (x : F.M2))
  comm1_12 := φ.comm1_12
  comm2_12 := fun x => by
    change φ.f12 (((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • F.r2_12 (x : F.M2)) =
      ((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • G.r2_12 (φ.f2 (x : F.M2))
    rw [map_smul]; exact congr_arg _ (φ.comm2_12 (x : F.M2))
  comm01_012 := φ.comm01_012
  comm02_012 := φ.comm02_012
  comm12_012 := fun x => by
    change φ.f012 (((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • F.r12_012 (x : F.M12)) =
      ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • G.r12_012 (φ.f12 (x : F.M12))
    rw [map_smul]; exact congr_arg _ (φ.comm12_012 (x : F.M12))

/-- Twisting is exact: any short exact sequence `0 → A → B → D → 0` twists to a short exact sequence! -/
def twistSES {A : P2Coh.{u, v₁} C} {B : P2Coh.{u, v₂} C} {D : P2Coh.{u, v₃} C}
    (E : P2Coh.SES A B D) (m : ℤ) :
    P2Coh.SES (twistCoh A m) (twistCoh B m) (twistCoh D m) where
  ι := twistHom E.ι m
  π := twistHom E.π m
  inj0 := E.inj0; inj1 := E.inj1; inj2 := E.inj2
  inj01 := E.inj01; inj02 := E.inj02; inj12 := E.inj12; inj012 := E.inj012
  surj0 := E.surj0; surj1 := E.surj1; surj2 := E.surj2
  surj01 := E.surj01; surj02 := E.surj02; surj12 := E.surj12; surj012 := E.surj012
  exact0 := E.exact0; exact1 := E.exact1; exact2 := E.exact2
  exact01 := E.exact01; exact02 := E.exact02; exact12 := E.exact12; exact012 := E.exact012

/-- Canonical isomorphism `twistCoh (O_P2 C k) m ≅ O_P2 C (k + m)`. -/
def twistCoh_O_P2_iso (k m : ℤ) : P2CohIso (twistCoh (O_P2 C k) m) (O_P2 C (k + m)) := by
  have hm1 : ∀ (k' m' : ℤ) (x : (O_P2 C k').M1),
      ∀ p ∈ (mon C m' 0 * x.1).coeff.support, p.1 + p.2 ≤ k' + m' ∧ 0 ≤ p.2 := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  have hm2 : ∀ (k' m' : ℤ) (x : (O_P2 C k').M2),
      ∀ p ∈ (mon C 0 m' * x.1).coeff.support, p.1 + p.2 ≤ k' + m' ∧ 0 ≤ p.1 := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  have hm12 : ∀ (k' m' : ℤ) (x : (O_P2 C k').M12),
      ∀ p ∈ (mon C m' 0 * x.1).coeff.support, p.1 + p.2 ≤ k' + m' := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; omega
  have hmk1_back : ∀ x : (O_P2 C (k + m)).M1,
      ∀ p ∈ (mon C (-m) 0 * x.1).coeff.support, p.1 + p.2 ≤ k ∧ 0 ≤ p.2 := fun x p hp => by
    have h := hm1 (k + m) (-m) x p hp; exact ⟨by omega, h.2⟩
  have hmk2_back : ∀ x : (O_P2 C (k + m)).M2,
      ∀ p ∈ (mon C 0 (-m) * x.1).coeff.support, p.1 + p.2 ≤ k ∧ 0 ≤ p.1 := fun x p hp => by
    have h := hm2 (k + m) (-m) x p hp; exact ⟨by omega, h.2⟩
  have hmk12_back : ∀ x : (O_P2 C (k + m)).M12,
      ∀ p ∈ (mon C (-m) 0 * x.1).coeff.support, p.1 + p.2 ≤ k := fun x p hp => by
    have h := hm12 (k + m) (-m) x p hp; omega
  refine
    { hom :=
        { f0 := LinearMap.id
          f1 := { toFun := fun x => ⟨mon C m 0 * x.1, hm1 k m x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C m 0 * (r.1 * x.1) = r.1 * (mon C m 0 * x.1); ring) }
          f2 := { toFun := fun x => ⟨mon C 0 m * x.1, hm2 k m x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C 0 m * (r.1 * x.1) = r.1 * (mon C 0 m * x.1); ring) }
          f01 := LinearMap.id
          f02 := LinearMap.id
          f12 := { toFun := fun x => ⟨mon C m 0 * x.1, hm12 k m x⟩
                   map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                   map_smul' := fun r x => Subtype.ext (by
                     change mon C m 0 * (r.1 * x.1) = r.1 * (mon C m 0 * x.1); ring) }
          f012 := LinearMap.id
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (by
            change ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * x.1 = mon C m 0 * x.1
            rw [uUnit01_zpow_val])
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (by
            change ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * x.1 = mon C 0 m * x.1
            rw [vUnit02_zpow_val])
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (by
            change mon C m 0 * (((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * x.1) = mon C 0 m * x.1
            rw [vuUnit12_zpow_val, ← mul_assoc, mon_mul]; simp)
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => by
            change ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * x.1 = mon C m 0 * x.1
            rw [uUnit012_zpow_val] }
      inv :=
        { f0 := LinearMap.id
          f1 := { toFun := fun x => ⟨mon C (-m) 0 * x.1, hmk1_back x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C (-m) 0 * (r.1 * x.1) = r.1 * (mon C (-m) 0 * x.1); ring) }
          f2 := { toFun := fun x => ⟨mon C 0 (-m) * x.1, hmk2_back x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C 0 (-m) * (r.1 * x.1) = r.1 * (mon C 0 (-m) * x.1); ring) }
          f01 := LinearMap.id
          f02 := LinearMap.id
          f12 := { toFun := fun x => ⟨mon C (-m) 0 * x.1, hmk12_back x⟩
                   map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                   map_smul' := fun r x => Subtype.ext (by
                     change mon C (-m) 0 * (r.1 * x.1) = r.1 * (mon C (-m) 0 * x.1); ring) }
          f012 := LinearMap.id
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (by
            change x.1 = ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * (mon C (-m) 0 * x.1)
            rw [uUnit01_zpow_val, ← mul_assoc, mon_mul]; simp [mon_zero_zero])
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (by
            change x.1 = ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * (mon C 0 (-m) * x.1)
            rw [vUnit02_zpow_val, ← mul_assoc, mon_mul]; simp [mon_zero_zero])
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (by
            change mon C (-m) 0 * x.1 = ((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * (mon C 0 (-m) * x.1)
            rw [vuUnit12_zpow_val, ← mul_assoc, mon_mul]; simp)
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => by
            change x.1 = ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * (mon C (-m) 0 * x.1)
            rw [uUnit012_zpow_val, ← mul_assoc, mon_mul]; simp [mon_zero_zero] }
      left0 := fun _ => rfl
      left1 := fun x => Subtype.ext (by
        change mon C (-m) 0 * (mon C m 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      left2 := fun x => Subtype.ext (by
        change mon C 0 (-m) * (mon C 0 m * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      left01 := fun _ => rfl
      left02 := fun _ => rfl
      left12 := fun x => Subtype.ext (by
        change mon C (-m) 0 * (mon C m 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      left012 := fun _ => rfl
      right0 := fun _ => rfl
      right1 := fun x => Subtype.ext (by
        change mon C m 0 * (mon C (-m) 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      right2 := fun x => Subtype.ext (by
        change mon C 0 m * (mon C 0 (-m) * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      right01 := fun _ => rfl
      right02 := fun _ => rfl
      right12 := fun x => Subtype.ext (by
        change mon C m 0 * (mon C (-m) 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      right012 := fun _ => rfl }

/-- Coordinatewise isomorphism `twistCoh (finSumO C n k) m ≅ finSumO C n (k + m)`. -/
def twistCoh_finSumO_iso (n : ℕ) (k m : ℤ) :
    P2CohIso (twistCoh (finSumO C n k) m) (finSumO C n (k + m)) :=
  let e := twistCoh_O_P2_iso (C := C) k m
  { hom :=
      { f0 := { toFun := fun x i => e.hom.f0 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f1 := { toFun := fun x i => e.hom.f1 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.hom.f1.map_smul r (x i) }
        f2 := { toFun := fun x i => e.hom.f2 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.hom.f2.map_smul r (x i) }
        f01 := { toFun := fun x i => e.hom.f01 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f02 := { toFun := fun x i => e.hom.f02 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f12 := { toFun := fun x i => e.hom.f12 (x i),
                 map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                 map_smul' := fun r x => funext fun i => e.hom.f12.map_smul r (x i) }
        f012 := { toFun := fun x i => e.hom.f012 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        comm0_01 := fun _ => funext fun _ => e.hom.comm0_01 _
        comm1_01 := fun _ => funext fun _ => e.hom.comm1_01 _
        comm0_02 := fun _ => funext fun _ => e.hom.comm0_02 _
        comm2_02 := fun _ => funext fun _ => e.hom.comm2_02 _
        comm1_12 := fun _ => funext fun _ => e.hom.comm1_12 _
        comm2_12 := fun _ => funext fun _ => e.hom.comm2_12 _
        comm01_012 := fun _ => funext fun _ => e.hom.comm01_012 _
        comm02_012 := fun _ => funext fun _ => e.hom.comm02_012 _
        comm12_012 := fun _ => funext fun _ => e.hom.comm12_012 _ }
    inv :=
      { f0 := { toFun := fun x i => e.inv.f0 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f1 := { toFun := fun x i => e.inv.f1 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.inv.f1.map_smul r (x i) }
        f2 := { toFun := fun x i => e.inv.f2 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.inv.f2.map_smul r (x i) }
        f01 := { toFun := fun x i => e.inv.f01 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f02 := { toFun := fun x i => e.inv.f02 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f12 := { toFun := fun x i => e.inv.f12 (x i),
                 map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                 map_smul' := fun r x => funext fun i => e.inv.f12.map_smul r (x i) }
        f012 := { toFun := fun x i => e.inv.f012 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        comm0_01 := fun _ => funext fun _ => e.inv.comm0_01 _
        comm1_01 := fun _ => funext fun _ => e.inv.comm1_01 _
        comm0_02 := fun _ => funext fun _ => e.inv.comm0_02 _
        comm2_02 := fun _ => funext fun _ => e.inv.comm2_02 _
        comm1_12 := fun _ => funext fun _ => e.inv.comm1_12 _
        comm2_12 := fun _ => funext fun _ => e.inv.comm2_12 _
        comm01_012 := fun _ => funext fun _ => e.inv.comm01_012 _
        comm02_012 := fun _ => funext fun _ => e.inv.comm02_012 _
        comm12_012 := fun _ => funext fun _ => e.inv.comm12_012 _ }
    left0 := fun _ => funext fun _ => e.left0 _
    left1 := fun _ => funext fun _ => e.left1 _
    left2 := fun _ => funext fun _ => e.left2 _
    left01 := fun _ => funext fun _ => e.left01 _
    left02 := fun _ => funext fun _ => e.left02 _
    left12 := fun _ => funext fun _ => e.left12 _
    left012 := fun _ => funext fun _ => e.left012 _
    right0 := fun _ => funext fun _ => e.right0 _
    right1 := fun _ => funext fun _ => e.right1 _
    right2 := fun _ => funext fun _ => e.right2 _
    right01 := fun _ => funext fun _ => e.right01 _
    right02 := fun _ => funext fun _ => e.right02 _
    right12 := fun _ => funext fun _ => e.right12 _
    right012 := fun _ => funext fun _ => e.right012 _ }

/-- Explicit vanishing `H²(O_P2 C m) = 0` for all `m ≥ -2`! -/
theorem subsingleton_H2_O_P2 (m : ℤ) (hm : -2 ≤ m) : Subsingleton (P2Coh.H2 (O_P2 C m)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  suffices h0 : ∀ q : P2Coh.H2 (O_P2 C m), q = 0 by rw [h0 q₁, h0 q₂]
  intro q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  let z' : Laur2 C := z
  let y01 : (O_P2 C m).M01 := ⟨laurFilter (fun p => 0 ≤ p.2) z', fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [laurFilter_coeff] at h
    split_ifs at h with hc; exact hc; exact absurd rfl h⟩
  let y02 : (O_P2 C m).M02 := ⟨-(laurFilter (fun p => p.2 < 0 ∧ 0 ≤ p.1) z'), fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, laurFilter_coeff] at h
    split_ifs at h with hc; exact hc.2; exact absurd rfl h⟩
  let y12 : (O_P2 C m).M12 := ⟨laurFilter (fun p => p.2 < 0 ∧ p.1 < 0 ∧ p.1 + p.2 ≤ m) z', fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [laurFilter_coeff] at h
    split_ifs at h with hc; exact hc.2.2; exact absurd rfl h⟩
  refine ⟨(y01, y02, y12), ?_⟩
  change (y12.1 - y02.1 + y01.1 : Laur2 C) = z'
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change y12.1.coeff p - y02.1.coeff p + y01.1.coeff p = z'.coeff p
  simp only [y01, y02, y12, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, laurFilter_coeff]
  by_cases h2 : 0 ≤ p.2
  · have h2' : ¬ (p.2 < 0) := by omega
    simp only [h2, h2', false_and, ↓reduceIte, neg_zero, sub_zero, zero_add]
  · have h2' : p.2 < 0 := by omega
    by_cases h1 : 0 ≤ p.1
    · have h1' : ¬ (p.1 < 0) := by omega
      simp only [h2, h2', h1, h1', and_self, false_and, and_false, ↓reduceIte, sub_neg_eq_add, zero_add, add_zero]
    · have h1' : p.1 < 0 := by omega
      have h3 : p.1 + p.2 ≤ m := by omega
      simp only [h2, h2', h1, h1', h3, and_self, and_false, ↓reduceIte, neg_zero, sub_zero, add_zero]

lemma subsingleton_H1_finSumO (n : ℕ) (m : ℤ) : Subsingleton (P2Coh.H1 (finSumO C n m)) :=
  ⟨fun q₁ q₂ => by
    suffices h0 : ∀ q : P2Coh.H1 (finSumO C n m), q = 0 by rw [h0 q₁, h0 q₂]
    intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    let y01 : Fin n → (O_P2 C m).M01 := y.1.1
    let y02 : Fin n → (O_P2 C m).M02 := y.1.2.1
    let y12 : Fin n → (O_P2 C m).M12 := y.1.2.2
    have hcoord : ∀ i : Fin n, ∃ x : P2Coh.C0 (O_P2 C m), P2Coh.d0 (O_P2 C m) x = (y01 i, y02 i, y12 i) := fun i => by
      have hyi : P2Coh.d1 (O_P2 C m) (y01 i, y02 i, y12 i) = 0 :=
        congr_fun (LinearMap.mem_ker.mp y.2 : (fun j => P2Coh.d1 (O_P2 C m) (y01 j, y02 j, y12 j)) = 0) i
      have h0 := (subsingleton_H1_O_P2 (C := C) m).elim
        (Submodule.Quotient.mk (p := P2Coh.B1 (O_P2 C m)) ⟨(y01 i, y02 i, y12 i), hyi⟩) 0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    choose xi hxi using hcoord
    refine ⟨((fun i => (xi i).1 : (finSumO C n m).M0), (fun i => (xi i).2.1 : (finSumO C n m).M1),
      (fun i => (xi i).2.2 : (finSumO C n m).M2)), ?_⟩
    exact Prod.ext (funext fun i => congr_arg Prod.fst (hxi i))
      (Prod.ext (funext fun i => congr_arg (fun p => p.2.1) (hxi i))
        (funext fun i => congr_arg (fun p => p.2.2) (hxi i)))⟩

lemma subsingleton_H2_finSumO (n : ℕ) (m : ℤ) (hm : -2 ≤ m) :
    Subsingleton (P2Coh.H2 (finSumO C n m)) :=
  ⟨fun q₁ q₂ => by
    suffices h0 : ∀ q : P2Coh.H2 (finSumO C n m), q = 0 by rw [h0 q₁, h0 q₂]
    intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    let get2 : (finSumO C n m).C2 → (Fin n → (O_P2 C m).C2) := id
    have hcoord : ∀ i : Fin n, ∃ y : P2Coh.C1 (O_P2 C m), P2Coh.d1 (O_P2 C m) y = get2 z i := fun i =>
      (Submodule.Quotient.mk_eq_zero _).mp ((subsingleton_H2_O_P2 (C := C) m hm).elim
        (Submodule.Quotient.mk (get2 z i)) 0)
    choose yi hyi using hcoord
    exact ⟨((fun i => (yi i).1 : (finSumO C n m).M01), (fun i => (yi i).2.1 : (finSumO C n m).M02),
      (fun i => (yi i).2.2 : (finSumO C n m).M12)), funext hyi⟩⟩

/-- **Serre Vanishing (`H²`)**: every coherent sheaf `F : P2Coh C` has `H²(F(m)) = 0` for `m ≫ 0`. -/
theorem exists_serre_vanishing_H2 (F : P2Coh C) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (P2Coh.H2 (twistCoh F m)) := by
  obtain ⟨n, k, φ, hφ⟩ := exists_surj_from_finSumO F
  let E := P2Coh.sesOfSurj φ hφ
  refine ⟨(k : ℤ) - 2, fun m hm => ⟨fun q₁ q₂ => ?_⟩⟩
  let Em := twistSES E m
  have hsubO : Subsingleton (P2Coh.H2 (twistCoh (finSumO C n (-(k : ℤ))) m)) :=
    (twistCoh_finSumO_iso (C := C) n (-(k : ℤ)) m).H2_equiv.toEquiv.subsingleton_congr.mpr
      (subsingleton_H2_finSumO n (-(k : ℤ) + m) (by omega))
  obtain ⟨a₁, rfl⟩ := P2Coh.H2_π_surj Em q₁
  obtain ⟨a₂, rfl⟩ := P2Coh.H2_π_surj Em q₂
  rw [hsubO.elim a₁ a₂]

/-- **Serre Vanishing (`H¹`)**: every coherent sheaf `F : P2Coh C` has `H¹(F(m)) = 0` for `m ≫ 0`. -/
theorem exists_serre_vanishing_H1 (F : P2Coh C) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (P2Coh.H1 (twistCoh F m)) := by
  obtain ⟨n, k, φ, hφ⟩ := exists_surj_from_finSumO F
  let E := P2Coh.sesOfSurj φ hφ
  obtain ⟨m₁, hm₁⟩ := exists_serre_vanishing_H2 (P2Coh.kerCoh φ)
  refine ⟨m₁, fun m hm => ⟨fun q₁ q₂ => ?_⟩⟩
  suffices h0 : ∀ q : P2Coh.H1 (twistCoh F m), q = 0 by rw [h0 q₁, h0 q₂]
  intro q
  let Em := twistSES E m
  have hsub2 : Subsingleton (P2Coh.H2 (twistCoh (P2Coh.kerCoh φ) m)) := hm₁ m hm
  have hker : q ∈ LinearMap.ker (P2Coh.delta1 Em) := by
    rw [LinearMap.mem_ker]; exact hsub2.elim _ 0
  rw [P2Coh.exact_H1D Em] at hker
  obtain ⟨b, rfl⟩ := hker
  have hsub1 : Subsingleton (P2Coh.H1 (twistCoh (finSumO C n (-(k : ℤ))) m)) :=
    (twistCoh_finSumO_iso (C := C) n (-(k : ℤ)) m).H1_equiv.toEquiv.subsingleton_congr.mpr
      (subsingleton_H1_finSumO n (-(k : ℤ) + m))
  rw [hsub1.elim b 0, map_zero]

/-- **Serre Global Generation (Theorem A)**: for every `F : P2Coh C`, for all sufficiently large
`m : ℕ`, finitely many global sections `s : Fin N → H⁰(twistCoh F m)` generate `M0`, `M1`, and `M2`
over `A0`, `A1`, and `A2` respectively! -/
theorem exists_global_gen_charts (F : P2Coh C) :
    ∃ k₀ : ℕ, ∀ m : ℕ, k₀ ≤ m →
      ∃ (N : ℕ) (s : Fin N → P2Coh.H0 (twistCoh F (m : ℤ))),
        Submodule.span (A0 C) (Set.range fun i => (s i).1.1) = ⊤ ∧
        Submodule.span (A1 C) (Set.range fun i => (s i).1.2.1) = ⊤ ∧
        Submodule.span (A2 C) (Set.range fun i => (s i).1.2.2) = ⊤ := by
  obtain ⟨n, k, φ, hφ⟩ := exists_surj_from_finSumO F
  refine ⟨k, fun m hm => ?_⟩
  let d : ℤ := -(k : ℤ) + (m : ℤ)
  have hd_nn : 0 ≤ d := by dsimp only [d]; omega
  let eIso := twistCoh_finSumO_iso (C := C) n (-(k : ℤ)) (m : ℤ)
  let φm := twistHom φ (m : ℤ)
  -- Three global generating sections `g0, g1, g2 ∈ H⁰(O_P2 C d)` (`1`, `u^d`, `v^d`):
  let g0 : P2Coh.H0 (O_P2 C d) :=
    ⟨(⟨mon C 0 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨le_rfl, le_rfl⟩⟩,
      ⟨mon C 0 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩,
      ⟨mon C 0 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let g1 : P2Coh.H0 (O_P2 C d) :=
    ⟨(⟨mon C d 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨hd_nn, le_rfl⟩⟩,
      ⟨mon C d 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩,
      ⟨mon C d 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, hd_nn⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let g2 : P2Coh.H0 (O_P2 C d) :=
    ⟨(⟨mon C 0 d, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨le_rfl, hd_nn⟩⟩,
      ⟨mon C 0 d, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, hd_nn⟩⟩,
      ⟨mon C 0 d, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let singleH0 : Fin n → P2Coh.H0 (O_P2 C d) → P2Coh.H0 (finSumO C n d) := fun i g =>
    ⟨((fun j => if j = i then g.1.1 else 0),
      (fun j => if j = i then g.1.2.1 else 0),
      (fun j => if j = i then g.1.2.2 else 0)),
     LinearMap.mem_ker.mpr (Prod.ext
       (funext fun j => by
         change (O_P2 C d).r1_01 (if j = i then g.1.2.1 else 0) -
           (O_P2 C d).r0_01 (if j = i then g.1.1 else 0) = 0
         split_ifs
         · exact congr_arg Prod.fst (LinearMap.mem_ker.mp g.2)
         · simp)
       (Prod.ext
         (funext fun j => by
           change (O_P2 C d).r2_02 (if j = i then g.1.2.2 else 0) -
             (O_P2 C d).r0_02 (if j = i then g.1.1 else 0) = 0
           split_ifs
           · exact congr_arg (fun p => p.2.1) (LinearMap.mem_ker.mp g.2)
           · simp)
         (funext fun j => by
           change (O_P2 C d).r2_12 (if j = i then g.1.2.2 else 0) -
             (O_P2 C d).r1_12 (if j = i then g.1.2.1 else 0) = 0
           split_ifs
           · exact congr_arg (fun p => p.2.2) (LinearMap.mem_ker.mp g.2)
           · simp)))⟩
  let pushSec : P2Coh.H0 (finSumO C n d) → P2Coh.H0 (twistCoh F (m : ℤ)) := fun g =>
    P2Coh.H0_map φm (P2Coh.H0_map eIso.inv g)
  let s : Fin (n + n + n) → P2Coh.H0 (twistCoh F (m : ℤ)) :=
    Fin.addCases (Fin.addCases (fun i => pushSec (singleH0 i g0)) (fun i => pushSec (singleH0 i g1)))
      (fun i => pushSec (singleH0 i g2))
  refine ⟨n + n + n, s, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hφ.s0 y
    let x' := eIso.hom.f0 x
    have hx_eq : x = eIso.inv.f0 x' := (eIso.left0 x).symm
    rw [hx_eq]
    have hx'_sum : x' = ∑ i : Fin n, (⟨(x' i).1, (x' i).2⟩ : A0 C) • (singleH0 i g0).1.1 := by
      have hT : ∀ (T : Finset (Fin n)) (j : Fin n),
          ((∑ i ∈ T, (⟨(x' i).1, (x' i).2⟩ : A0 C) • (singleH0 i g0).1.1 : (finSumO C n d).M0) j) =
            if j ∈ T then x' j else 0 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro j; simp; rfl
        | insert a s ha ih =>
          intro j
          rw [Finset.sum_insert ha]
          change ((⟨(x' a).1, (x' a).2⟩ : A0 C) • (singleH0 a g0).1.1) j +
            (∑ i ∈ s, (⟨(x' i).1, (x' i).2⟩ : A0 C) • (singleH0 i g0).1.1 : (finSumO C n d).M0) j = _
          rw [ih j]
          by_cases hja : j = a
          · subst hja
            have hnot : j ∉ s := ha
            simp only [Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change (⟨(x' j).1, (x' j).2⟩ : A0 C) • (if j = j then g0.1.1 else 0) = x' j
            simp only [↓reduceIte]
            apply Subtype.ext; change (x' j).1 * mon C 0 0 = (x' j).1; rw [mon_zero_zero, mul_one]
          · have h0 : ((⟨(x' a).1, (x' a).2⟩ : A0 C) • (singleH0 a g0).1.1) j = 0 := by
              change (⟨(x' a).1, (x' a).2⟩ : A0 C) • (if j = a then g0.1.1 else 0) = 0
              simp only [hja, ↓reduceIte, smul_zero]
            rw [h0, zero_add]; by_cases hjs : j ∈ s <;> simp [hja, hjs]
      funext j; simpa using (hT Finset.univ j).symm
    change φm.f0 (eIso.inv.f0 x') ∈ _
    rw [hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Fin.castAdd n (Fin.castAdd n i), by
      dsimp only [s]; rw [Fin.addCases_left, Fin.addCases_left]; rfl⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hφ.s1 y
    let x' := eIso.hom.f1 x
    have hx_eq : x = eIso.inv.f1 x' := (eIso.left1 x).symm
    rw [hx_eq]
    let c1 : Fin n → A1 C := fun i => ⟨mon C (-d) 0 * (x' i).1, fun p hp => by
      have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
      have h2 := (x' i).2 _ (Finsupp.mem_support_iff.mpr h1); dsimp at h2; exact ⟨by omega, by omega⟩⟩
    have hx'_sum : x' = ∑ i : Fin n, c1 i • (singleH0 i g1).1.2.1 := by
      have hT : ∀ (T : Finset (Fin n)) (j : Fin n),
          ((∑ i ∈ T, c1 i • (singleH0 i g1).1.2.1 : (finSumO C n d).M1) j) =
            if j ∈ T then x' j else 0 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro j; simp; rfl
        | insert a s ha ih =>
          intro j
          rw [Finset.sum_insert ha]
          change (c1 a • (singleH0 a g1).1.2.1) j +
            (∑ i ∈ s, c1 i • (singleH0 i g1).1.2.1 : (finSumO C n d).M1) j = _
          rw [ih j]
          by_cases hja : j = a
          · subst hja
            have hnot : j ∉ s := ha
            simp only [Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change c1 j • (if j = j then g1.1.2.1 else 0) = x' j
            simp only [↓reduceIte]
            apply Subtype.ext; change (mon C (-d) 0 * (x' j).1) * mon C d 0 = (x' j).1
            rw [mul_comm (mon C (-d) 0), mul_assoc, mon_mul]; simp [mon_zero_zero]
          · have h0 : (c1 a • (singleH0 a g1).1.2.1) j = 0 := by
              change c1 a • (if j = a then g1.1.2.1 else 0) = 0
              simp only [hja, ↓reduceIte, smul_zero]
            rw [h0, zero_add]; by_cases hjs : j ∈ s <;> simp [hja, hjs]
      funext j; simpa using (hT Finset.univ j).symm
    change φm.f1 (eIso.inv.f1 x') ∈ _
    rw [hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Fin.castAdd n (Fin.natAdd n i), by
      dsimp only [s]; rw [Fin.addCases_left, Fin.addCases_right]; rfl⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hφ.s2 y
    let x' := eIso.hom.f2 x
    have hx_eq : x = eIso.inv.f2 x' := (eIso.left2 x).symm
    rw [hx_eq]
    let c2 : Fin n → A2 C := fun i => ⟨mon C 0 (-d) * (x' i).1, fun p hp => by
      have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
      have h2 := (x' i).2 _ (Finsupp.mem_support_iff.mpr h1); dsimp at h2; exact ⟨by omega, by omega⟩⟩
    have hx'_sum : x' = ∑ i : Fin n, c2 i • (singleH0 i g2).1.2.2 := by
      have hT : ∀ (T : Finset (Fin n)) (j : Fin n),
          ((∑ i ∈ T, c2 i • (singleH0 i g2).1.2.2 : (finSumO C n d).M2) j) =
            if j ∈ T then x' j else 0 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro j; simp; rfl
        | insert a s ha ih =>
          intro j
          rw [Finset.sum_insert ha]
          change (c2 a • (singleH0 a g2).1.2.2) j +
            (∑ i ∈ s, c2 i • (singleH0 i g2).1.2.2 : (finSumO C n d).M2) j = _
          rw [ih j]
          by_cases hja : j = a
          · subst hja
            have hnot : j ∉ s := ha
            simp only [Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change c2 j • (if j = j then g2.1.2.2 else 0) = x' j
            simp only [↓reduceIte]
            apply Subtype.ext; change (mon C 0 (-d) * (x' j).1) * mon C 0 d = (x' j).1
            rw [mul_comm (mon C 0 (-d)), mul_assoc, mon_mul]; simp [mon_zero_zero]
          · have h0 : (c2 a • (singleH0 a g2).1.2.2) j = 0 := by
              change c2 a • (if j = a then g2.1.2.2 else 0) = 0
              simp only [hja, ↓reduceIte, smul_zero]
            rw [h0, zero_add]; by_cases hjs : j ∈ s <;> simp [hja, hjs]
      funext j; simpa using (hT Finset.univ j).symm
    change φm.f2 (eIso.inv.f2 x') ∈ _
    rw [hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Fin.natAdd (n + n) i, by
      dsimp only [s]; rw [Fin.addCases_right]; rfl⟩

/-- Helper: lift a linear map between codomains to cokernel quotients. -/
private def liftQHom (R : Type*) [CommRing R]
    {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [AddCommGroup M₄] [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    (a : M₁ →ₗ[R] M₂) (b : M₃ →ₗ[R] M₄) (c : M₂ →ₗ[R] M₄)
    (h : ∀ x, ∃ y, c (a x) = b y) : (M₂ ⧸ LinearMap.range a) →ₗ[R] (M₄ ⧸ LinearMap.range b) :=
  Submodule.liftQ (LinearMap.range a) ((LinearMap.range b).mkQ.comp c) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := h x; exact ⟨y, hy.symm⟩)

private lemma liftQHom_mk (R : Type*) [CommRing R]
    {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [AddCommGroup M₄] [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    (a : M₁ →ₗ[R] M₂) (b : M₃ →ₗ[R] M₄) (c : M₂ →ₗ[R] M₄)
    (h : ∀ x, ∃ y, c (a x) = b y) (x : M₂) :
    liftQHom R a b c h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (c x) := rfl

private def cokerHomOfHom {F₁ : P2Coh.{u, v₁} C} {G₁ : P2Coh.{u, v₂} C}
    {F₂ : P2Coh.{u, v₃} C} {G₂ : P2Coh.{u, v₄} C}
    (i₁ : P2Coh.Hom F₁ G₁) (i₂ : P2Coh.Hom F₂ G₂) (g : P2Coh.Hom G₁ G₂)
    (h0 : ∀ x, ∃ y, g.f0 (i₁.f0 x) = i₂.f0 y)
    (h1 : ∀ x, ∃ y, g.f1 (i₁.f1 x) = i₂.f1 y)
    (h2 : ∀ x, ∃ y, g.f2 (i₁.f2 x) = i₂.f2 y)
    (h01 : ∀ x, ∃ y, g.f01 (i₁.f01 x) = i₂.f01 y)
    (h02 : ∀ x, ∃ y, g.f02 (i₁.f02 x) = i₂.f02 y)
    (h12 : ∀ x, ∃ y, g.f12 (i₁.f12 x) = i₂.f12 y)
    (h012 : ∀ x, ∃ y, g.f012 (i₁.f012 x) = i₂.f012 y) :
    P2Coh.Hom (cokerCoh i₁) (cokerCoh i₂) where
  f0 := liftQHom (A0 C) i₁.f0 i₂.f0 g.f0 h0
  f1 := liftQHom (A1 C) i₁.f1 i₂.f1 g.f1 h1
  f2 := liftQHom (A2 C) i₁.f2 i₂.f2 g.f2 h2
  f01 := liftQHom (A01 C) i₁.f01 i₂.f01 g.f01 h01
  f02 := liftQHom (A02 C) i₁.f02 i₂.f02 g.f02 h02
  f12 := liftQHom (A12 C) i₁.f12 i₂.f12 g.f12 h12
  f012 := liftQHom (Laur2 C) i₁.f012 i₂.f012 g.f012 h012
  comm0_01 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f01)) (g.comm0_01 x)
  comm1_01 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f01)) (g.comm1_01 x)
  comm0_02 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f02)) (g.comm0_02 x)
  comm2_02 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f02)) (g.comm2_02 x)
  comm1_12 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f12)) (g.comm1_12 x)
  comm2_12 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f12)) (g.comm2_12 x)
  comm01_012 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f012)) (g.comm01_012 x)
  comm02_012 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f012)) (g.comm02_012 x)
  comm12_012 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f012)) (g.comm12_012 x)

/-- Helper: lifting a `P2CohIso` of subsheaves to their cokernels! -/
private def cokerIsoOfIso {F₁ : P2Coh.{u, v₁} C} {G₁ : P2Coh.{u, v₂} C}
    {F₂ : P2Coh.{u, v₃} C} {G₂ : P2Coh.{u, v₄} C}
    (i₁ : P2Coh.Hom F₁ G₁) (i₂ : P2Coh.Hom F₂ G₂) (eG : P2CohIso G₁ G₂)
    (hF_fwd0 : ∀ x, ∃ y, eG.hom.f0 (i₁.f0 x) = i₂.f0 y)
    (hF_fwd1 : ∀ x, ∃ y, eG.hom.f1 (i₁.f1 x) = i₂.f1 y)
    (hF_fwd2 : ∀ x, ∃ y, eG.hom.f2 (i₁.f2 x) = i₂.f2 y)
    (hF_fwd01 : ∀ x, ∃ y, eG.hom.f01 (i₁.f01 x) = i₂.f01 y)
    (hF_fwd02 : ∀ x, ∃ y, eG.hom.f02 (i₁.f02 x) = i₂.f02 y)
    (hF_fwd12 : ∀ x, ∃ y, eG.hom.f12 (i₁.f12 x) = i₂.f12 y)
    (hF_fwd012 : ∀ x, ∃ y, eG.hom.f012 (i₁.f012 x) = i₂.f012 y)
    (hF_bwd0 : ∀ x, ∃ y, eG.inv.f0 (i₂.f0 x) = i₁.f0 y)
    (hF_bwd1 : ∀ x, ∃ y, eG.inv.f1 (i₂.f1 x) = i₁.f1 y)
    (hF_bwd2 : ∀ x, ∃ y, eG.inv.f2 (i₂.f2 x) = i₁.f2 y)
    (hF_bwd01 : ∀ x, ∃ y, eG.inv.f01 (i₂.f01 x) = i₁.f01 y)
    (hF_bwd02 : ∀ x, ∃ y, eG.inv.f02 (i₂.f02 x) = i₁.f02 y)
    (hF_bwd12 : ∀ x, ∃ y, eG.inv.f12 (i₂.f12 x) = i₁.f12 y)
    (hF_bwd012 : ∀ x, ∃ y, eG.inv.f012 (i₂.f012 x) = i₁.f012 y) :
    P2CohIso (cokerCoh i₁) (cokerCoh i₂) where
  hom := cokerHomOfHom i₁ i₂ eG.hom hF_fwd0 hF_fwd1 hF_fwd2 hF_fwd01 hF_fwd02 hF_fwd12 hF_fwd012
  inv := cokerHomOfHom i₂ i₁ eG.inv hF_bwd0 hF_bwd1 hF_bwd2 hF_bwd01 hF_bwd02 hF_bwd12 hF_bwd012
  left0 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f0)) (eG.left0 x)
  left1 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f1)) (eG.left1 x)
  left2 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f2)) (eG.left2 x)
  left01 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f01)) (eG.left01 x)
  left02 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f02)) (eG.left02 x)
  left12 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f12)) (eG.left12 x)
  left012 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f012)) (eG.left012 x)
  right0 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f0)) (eG.right0 x)
  right1 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f1)) (eG.right1 x)
  right2 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f2)) (eG.right2 x)
  right01 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f01)) (eG.right01 x)
  right02 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f02)) (eG.right02 x)
  right12 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f12)) (eG.right12 x)
  right012 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f012)) (eG.right012 x)

/-- Helper: `twistCoh (cokerCoh i) m ≅ cokerCoh (twistHom i m)`. -/
private def twistCoh_cokerCoh_fwd {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C}
    (i : P2Coh.Hom F G) (m : ℤ) :
    P2Coh.Hom (twistCoh (cokerCoh i) m) (cokerCoh (twistHom i m)) where
  f0 := LinearMap.id; f1 := LinearMap.id; f2 := LinearMap.id
  f01 := LinearMap.id; f02 := LinearMap.id; f12 := LinearMap.id; f012 := LinearMap.id
  comm0_01 := fun _ => rfl
  comm1_01 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • (LinearMap.range i.f01).mkQ (G.r1_01 x) =
      (LinearMap.range i.f01).mkQ (((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • G.r1_01 x)
    rw [map_smul]
  comm0_02 := fun _ => rfl
  comm2_02 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • (LinearMap.range i.f02).mkQ (G.r2_02 x) =
      (LinearMap.range i.f02).mkQ (((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • G.r2_02 x)
    rw [map_smul]
  comm1_12 := fun _ => rfl
  comm2_12 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • (LinearMap.range i.f12).mkQ (G.r2_12 x) =
      (LinearMap.range i.f12).mkQ (((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • G.r2_12 x)
    rw [map_smul]
  comm01_012 := fun _ => rfl
  comm02_012 := fun _ => rfl
  comm12_012 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • (LinearMap.range i.f012).mkQ (G.r12_012 x) =
      (LinearMap.range i.f012).mkQ (((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • G.r12_012 x)
    rw [map_smul]

private def twistCoh_cokerCoh_bwd {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C}
    (i : P2Coh.Hom F G) (m : ℤ) :
    P2Coh.Hom (cokerCoh (twistHom i m)) (twistCoh (cokerCoh i) m) where
  f0 := LinearMap.id; f1 := LinearMap.id; f2 := LinearMap.id
  f01 := LinearMap.id; f02 := LinearMap.id; f12 := LinearMap.id; f012 := LinearMap.id
  comm0_01 := fun _ => rfl
  comm1_01 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f01).mkQ (((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • G.r1_01 x) =
      ((uUnit01 (C := C) ^ m : (A01 C)ˣ) : A01 C) • (LinearMap.range i.f01).mkQ (G.r1_01 x)
    rw [map_smul]
  comm0_02 := fun _ => rfl
  comm2_02 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f02).mkQ (((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • G.r2_02 x) =
      ((vUnit02 (C := C) ^ m : (A02 C)ˣ) : A02 C) • (LinearMap.range i.f02).mkQ (G.r2_02 x)
    rw [map_smul]
  comm1_12 := fun _ => rfl
  comm2_12 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f12).mkQ (((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • G.r2_12 x) =
      ((vuUnit12 (C := C) ^ m : (A12 C)ˣ) : A12 C) • (LinearMap.range i.f12).mkQ (G.r2_12 x)
    rw [map_smul]
  comm01_012 := fun _ => rfl
  comm02_012 := fun _ => rfl
  comm12_012 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f012).mkQ (((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • G.r12_012 x) =
      ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) • (LinearMap.range i.f012).mkQ (G.r12_012 x)
    rw [map_smul]

private def twistCoh_cokerCoh_iso {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C}
    (i : P2Coh.Hom F G) (m : ℤ) :
    P2CohIso (twistCoh (cokerCoh i) m) (cokerCoh (twistHom i m)) where
  hom := twistCoh_cokerCoh_fwd i m
  inv := twistCoh_cokerCoh_bwd i m
  left0 := fun _ => rfl; left1 := fun _ => rfl; left2 := fun _ => rfl
  left01 := fun _ => rfl; left02 := fun _ => rfl; left12 := fun _ => rfl; left012 := fun _ => rfl
  right0 := fun _ => rfl; right1 := fun _ => rfl; right2 := fun _ => rfl
  right01 := fun _ => rfl; right02 := fun _ => rfl; right12 := fun _ => rfl; right012 := fun _ => rfl

/-- Composition of `P2CohIso`. -/
def P2CohIso.trans {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} {H : P2Coh.{u, v₃} C}
    (e₁ : P2CohIso F G) (e₂ : P2CohIso G H) : P2CohIso F H where
  hom :=
    { f0 := e₂.hom.f0.comp e₁.hom.f0, f1 := e₂.hom.f1.comp e₁.hom.f1, f2 := e₂.hom.f2.comp e₁.hom.f2
      f01 := e₂.hom.f01.comp e₁.hom.f01, f02 := e₂.hom.f02.comp e₁.hom.f02
      f12 := e₂.hom.f12.comp e₁.hom.f12, f012 := e₂.hom.f012.comp e₁.hom.f012
      comm0_01 := fun x => by dsimp; rw [e₁.hom.comm0_01, e₂.hom.comm0_01]
      comm1_01 := fun x => by dsimp; rw [e₁.hom.comm1_01, e₂.hom.comm1_01]
      comm0_02 := fun x => by dsimp; rw [e₁.hom.comm0_02, e₂.hom.comm0_02]
      comm2_02 := fun x => by dsimp; rw [e₁.hom.comm2_02, e₂.hom.comm2_02]
      comm1_12 := fun x => by dsimp; rw [e₁.hom.comm1_12, e₂.hom.comm1_12]
      comm2_12 := fun x => by dsimp; rw [e₁.hom.comm2_12, e₂.hom.comm2_12]
      comm01_012 := fun x => by dsimp; rw [e₁.hom.comm01_012, e₂.hom.comm01_012]
      comm02_012 := fun x => by dsimp; rw [e₁.hom.comm02_012, e₂.hom.comm02_012]
      comm12_012 := fun x => by dsimp; rw [e₁.hom.comm12_012, e₂.hom.comm12_012] }
  inv :=
    { f0 := e₁.inv.f0.comp e₂.inv.f0, f1 := e₁.inv.f1.comp e₂.inv.f1, f2 := e₁.inv.f2.comp e₂.inv.f2
      f01 := e₁.inv.f01.comp e₂.inv.f01, f02 := e₁.inv.f02.comp e₂.inv.f02
      f12 := e₁.inv.f12.comp e₂.inv.f12, f012 := e₁.inv.f012.comp e₂.inv.f012
      comm0_01 := fun x => by dsimp; rw [e₂.inv.comm0_01, e₁.inv.comm0_01]
      comm1_01 := fun x => by dsimp; rw [e₂.inv.comm1_01, e₁.inv.comm1_01]
      comm0_02 := fun x => by dsimp; rw [e₂.inv.comm0_02, e₁.inv.comm0_02]
      comm2_02 := fun x => by dsimp; rw [e₂.inv.comm2_02, e₁.inv.comm2_02]
      comm1_12 := fun x => by dsimp; rw [e₂.inv.comm1_12, e₁.inv.comm1_12]
      comm2_12 := fun x => by dsimp; rw [e₂.inv.comm2_12, e₁.inv.comm2_12]
      comm01_012 := fun x => by dsimp; rw [e₂.inv.comm01_012, e₁.inv.comm01_012]
      comm02_012 := fun x => by dsimp; rw [e₂.inv.comm02_012, e₁.inv.comm02_012]
      comm12_012 := fun x => by dsimp; rw [e₂.inv.comm12_012, e₁.inv.comm12_012] }
  left0 := fun x => by dsimp; rw [e₂.left0, e₁.left0]
  left1 := fun x => by dsimp; rw [e₂.left1, e₁.left1]
  left2 := fun x => by dsimp; rw [e₂.left2, e₁.left2]
  left01 := fun x => by dsimp; rw [e₂.left01, e₁.left01]
  left02 := fun x => by dsimp; rw [e₂.left02, e₁.left02]
  left12 := fun x => by dsimp; rw [e₂.left12, e₁.left12]
  left012 := fun x => by dsimp; rw [e₂.left012, e₁.left012]
  right0 := fun y => by dsimp; rw [e₁.right0, e₂.right0]
  right1 := fun y => by dsimp; rw [e₁.right1, e₂.right1]
  right2 := fun y => by dsimp; rw [e₁.right2, e₂.right2]
  right01 := fun y => by dsimp; rw [e₁.right01, e₂.right01]
  right02 := fun y => by dsimp; rw [e₁.right02, e₂.right02]
  right12 := fun y => by dsimp; rw [e₁.right12, e₂.right12]
  right012 := fun y => by dsimp; rw [e₁.right012, e₂.right012]

end P2CohTwist

/-! ## Section 2: `OSheaf` & `QSheaf` Twisting, Principal Shifting, and Global Generation on `S` -/

section SurfaceSheafTwist

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

omit [IsAlgClosed C] in
private lemma ordVal_zpow_S (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {x : K} (hx : x ≠ 0) (m : ℤ) : S.ordVal D (x ^ m) = m * S.ordVal D x := by
  cases m with
  | ofNat n =>
    change S.ordVal D (x ^ (n : ℤ)) = (n : ℤ) * S.ordVal D x
    rw [zpow_natCast, ordVal_pow S D hx n]
  | negSucc n =>
    rw [zpow_negSucc, ordVal_inv S D (x ^ (n + 1)), ordVal_pow S D hx (n + 1)]
    change -(((n + 1 : ℕ) : ℤ) * S.ordVal D x) = -(↑(n + 1) : ℤ) * S.ordVal D x; ring

/-- Multiplication by `g ≠ 0` gives an isomorphism `OSheaf π (E + div(g)) ≅ OSheaf π E`. -/
def mulIsoOSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    P2CohIso (OSheaf π (E + S.principalDiv g)) (OSheaf π E) := by
  have hfwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g) D ≤ S.ordVal D x) →
      (g * x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D (g * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.principalDiv_apply hg] at h1
      rw [ordVal_mul S D hg hx0]; omega
  have hbwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D x) →
      (g⁻¹ * x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g) D ≤ S.ordVal D (g⁻¹ * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hx0, ordVal_inv S D g]
      omega
  refine
    { hom :=
        { f0 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f1 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f02 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f12 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨⟨g * x.1.val⟩, by
                      by_cases hx0 : x.1.val = 0
                      · exact Or.inl (by rw [hx0, mul_zero])
                      · right; intro D h0 h1 h2
                        have h := x.2.resolve_left hx0 D h0 h1 h2
                        rw [Finsupp.add_apply, S.principalDiv_apply hg] at h
                        rw [ordVal_mul S D hg hx0]; omega⟩,
                    map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                    map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r * x.1.val) = laurEmbed π r * (g * x.1.val); ring)) }
          comm0_01 := fun _ => rfl, comm1_01 := fun _ => rfl, comm0_02 := fun _ => rfl
          comm2_02 := fun _ => rfl, comm1_12 := fun _ => rfl, comm2_12 := fun _ => rfl
          comm01_012 := fun _ => rfl, comm02_012 := fun _ => rfl, comm12_012 := fun _ => rfl }
      inv :=
        { f0 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f1 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f02 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f12 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, by
                      by_cases hx0 : x.1.val = 0
                      · exact Or.inl (by rw [hx0, mul_zero])
                      · right; intro D h0 h1 h2
                        have h := x.2.resolve_left hx0 D h0 h1 h2
                        rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hx0, ordVal_inv S D g]
                        omega⟩,
                    map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                    map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r * x.1.val) = laurEmbed π r * (g⁻¹ * x.1.val); ring)) }
          comm0_01 := fun _ => rfl, comm1_01 := fun _ => rfl, comm0_02 := fun _ => rfl
          comm2_02 := fun _ => rfl, comm1_12 := fun _ => rfl, comm2_12 := fun _ => rfl
          comm01_012 := fun _ => rfl, comm02_012 := fun _ => rfl, comm12_012 := fun _ => rfl }
      left0 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left1 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left2 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left01 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left02 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left12 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left012 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      right0 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right1 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right2 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right01 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right02 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right12 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right012 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _)) }

/-- Multiplication by `g ≠ 0` gives an isomorphism `QSheaf π C₀ (E + div(g)) ≅ QSheaf π C₀ E`. -/
def mulIsoQSheaf {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (E : S.Div) {g : K} (hg : g ≠ 0) :
    P2CohIso (QSheaf π C₀ (E + S.principalDiv g)) (QSheaf π C₀ E) := by
  have heq_sub : E + S.principalDiv g - Finsupp.single C₀ (1 : ℤ) =
      E - Finsupp.single C₀ (1 : ℤ) + S.principalDiv g := by abel
  let eG := mulIsoOSheaf π E hg
  let eF := mulIsoOSheaf π (E - Finsupp.single C₀ (1 : ℤ)) hg
  have hcast : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g - Finsupp.single C₀ (1 : ℤ)) D ≤ S.ordVal D x) ↔
      (x = 0 ∨ ∀ D, U D → -(E - Finsupp.single C₀ (1 : ℤ) + S.principalDiv g) D ≤ S.ordVal D x) := by
    rw [heq_sub]
  exact cokerIsoOfIso (incDivHom π (E + S.principalDiv g) C₀) (incDivHom π E C₀) eG
    (fun x => ⟨eF.hom.f0 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f1 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f2 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f01 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f02 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f12 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f012 ⟨x.1, by rw [← heq_sub]; exact x.2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f0 x).1, hcast.mpr (eF.inv.f0 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f1 x).1, hcast.mpr (eF.inv.f1 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f2 x).1, hcast.mpr (eF.inv.f2 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f01 x).1, hcast.mpr (eF.inv.f01 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f02 x).1, hcast.mpr (eF.inv.f02 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f12 x).1, hcast.mpr (eF.inv.f12 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f012 x).1, by rw [heq_sub]; exact (eF.inv.f012 x).2⟩, rfl⟩)

/-- Canonical isomorphism `twistCoh (OSheaf π D) m ≅ OSheaf π (D + m • π.hyperplaneDiv 0)`! -/
def twistCoh_OSheaf_iso {S : SmoothProjSurface C K} (π : P2Projection S) (D : S.Div) (m : ℤ) :
    P2CohIso (twistCoh (OSheaf π D) m) (OSheaf π (D + m • π.hyperplaneDiv 0)) := by
  have hH0_0 : ∀ D' : S.toProjModel.PrimeDiv, π.B 0 ≤ D'.1 → π.hyperplaneDiv 0 D' = 0 :=
    fun D' h => (π.hyperplaneDiv_eq_zero_iff 0 D').mpr h
  have hH0_1 : ∀ D' : S.toProjModel.PrimeDiv, π.B 1 ≤ D'.1 → π.hyperplaneDiv 0 D' = -S.ordVal D' π.u := fun D' h => by
    have h1 := congr_arg (fun div : S.Div => div D') (π.hyperplaneDiv_eq_add_principalDiv 0 1)
    rw [Finsupp.add_apply, (π.hyperplaneDiv_eq_zero_iff 1 D').mpr h,
      S.principalDiv_apply (div_ne_zero (π.y_ne0 1) (π.y_ne0 0))] at h1
    change 0 = π.hyperplaneDiv 0 D' + S.ordVal D' π.u at h1; omega
  have hH0_2 : ∀ D' : S.toProjModel.PrimeDiv, π.B 2 ≤ D'.1 → π.hyperplaneDiv 0 D' = -S.ordVal D' π.v := fun D' h => by
    have h1 := congr_arg (fun div : S.Div => div D') (π.hyperplaneDiv_eq_add_principalDiv 0 2)
    rw [Finsupp.add_apply, (π.hyperplaneDiv_eq_zero_iff 2 D').mpr h,
      S.principalDiv_apply (div_ne_zero (π.y_ne0 2) (π.y_ne0 0))] at h1
    change 0 = π.hyperplaneDiv 0 D' + S.ordVal D' π.v at h1; omega
  have hf0 : ∀ {U : S.toProjModel.PrimeDiv → Prop} (_hU : ∀ D', U D' → π.B 0 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -D D' ≤ S.ordVal D' x) ↔
      (x = 0 ∨ ∀ D', U D' → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' x) := by
    intro U hU x
    constructor <;> refine fun h => h.imp id fun hx D' hUD' => ?_
    · rw [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero]
      exact hx D' hUD'
    · have := hx D' hUD'
      rwa [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero] at this
  have hf1_fwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} (_hU : ∀ D', U D' → π.B 1 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -D D' ≤ S.ordVal D' x) →
      (π.u ^ m * x = 0 ∨ ∀ D', U D' → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' (π.u ^ m * x)) := by
    intro U hU x hx
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [ordVal_mul S D' (zpow_ne_zero m π.u_ne0) hx0, ordVal_zpow_S S D' π.u_ne0 m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')]
      linarith
  have hf1_bwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} (_hU : ∀ D', U D' → π.B 1 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' x) →
      (π.u ^ (-m) * x = 0 ∨ ∀ D', U D' → -D D' ≤ S.ordVal D' (π.u ^ (-m) * x)) := by
    intro U hU x hx
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')] at h1
      rw [ordVal_mul S D' (zpow_ne_zero (-m) π.u_ne0) hx0, ordVal_zpow_S S D' π.u_ne0 (-m)]
      linarith
  have hf2_fwd : ∀ {x : K},
      (x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -D D' ≤ S.ordVal D' x) →
      (π.v ^ m * x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' (π.v ^ m * x)) := fun {x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [ordVal_mul S D' (zpow_ne_zero m π.v_ne0) hx0, ordVal_zpow_S S D' π.v_ne0 m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD']
      linarith
  have hf2_bwd : ∀ {x : K},
      (x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' x) →
      (π.v ^ (-m) * x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -D D' ≤ S.ordVal D' (π.v ^ (-m) * x)) := fun {x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD'] at h1
      rw [ordVal_mul S D' (zpow_ne_zero (-m) π.v_ne0) hx0, ordVal_zpow_S S D' π.v_ne0 (-m)]
      linarith
  have hu_inv : ∀ z : K, π.u ^ (-m) * (π.u ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.u_ne0, neg_add_cancel, zpow_zero, one_mul]
  have hu_inv' : ∀ z : K, π.u ^ m * (π.u ^ (-m) * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.u_ne0, add_neg_cancel, zpow_zero, one_mul]
  have hv_inv : ∀ z : K, π.v ^ (-m) * (π.v ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.v_ne0, neg_add_cancel, zpow_zero, one_mul]
  have hv_inv' : ∀ z : K, π.v ^ m * (π.v ^ (-m) * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.v_ne0, add_neg_cancel, zpow_zero, one_mul]
  have huv_eq : laurEmbed π (mon C (-m) m) = π.u ^ (-m) * π.v ^ m := laurEmbed_mon π (-m) m
  refine
    { hom :=
        { f0 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f1 := { toFun := fun x => ⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h => h) x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ m * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ m * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨π.v ^ m * x.1.val⟩, hf2_fwd x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.v ^ m * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.v ^ m * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f02 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f12 := { toFun := fun x => ⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h => h.1) x.2⟩,
                   map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ m * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ m * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
                      rw [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero]
                      exact h D' h0 h1 h2⟩,
                    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (KOver.ext (by
            change laurEmbed π ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * x.1.val = π.u ^ m * x.1.val
            rw [uUnit01_zpow_val, laurEmbed_mon, zpow_zero, mul_one]))
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (KOver.ext (by
            change laurEmbed π ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * x.1.val = π.v ^ m * x.1.val
            rw [vUnit02_zpow_val, laurEmbed_mon, zpow_zero, one_mul]))
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (KOver.ext (by
            change π.u ^ m * (laurEmbed π ((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * x.1.val) = π.v ^ m * x.1.val
            rw [vuUnit12_zpow_val, huv_eq, ← mul_assoc, ← mul_assoc, ← zpow_add₀ π.u_ne0, add_neg_cancel, zpow_zero, one_mul]))
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => Subtype.ext (KOver.ext (by
            change laurEmbed π ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * x.1.val = π.u ^ m * x.1.val
            rw [uUnit012_zpow_val, laurEmbed_mon, zpow_zero, mul_one])) }
      inv :=
        { f0 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f1 := { toFun := fun x => ⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h => h) x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ (-m) * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ (-m) * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨π.v ^ (-m) * x.1.val⟩, hf2_bwd x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.v ^ (-m) * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.v ^ (-m) * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f02 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f12 := { toFun := fun x => ⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h => h.1) x.2⟩,
                   map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ (-m) * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ (-m) * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
                      have h1' := h D' h0 h1 h2
                      rwa [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero] at h1'⟩,
                    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (KOver.ext (by
            change x.1.val = laurEmbed π ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * (π.u ^ (-m) * x.1.val)
            rw [uUnit01_zpow_val, laurEmbed_mon, zpow_zero, mul_one, hu_inv']))
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (KOver.ext (by
            change x.1.val = laurEmbed π ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * (π.v ^ (-m) * x.1.val)
            rw [vUnit02_zpow_val, laurEmbed_mon, zpow_zero, one_mul, hv_inv']))
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (KOver.ext (by
            change π.u ^ (-m) * x.1.val = laurEmbed π ((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * (π.v ^ (-m) * x.1.val)
            rw [vuUnit12_zpow_val, huv_eq, mul_assoc (π.u ^ (-m)), ← mul_assoc (π.v ^ m),
              ← zpow_add₀ π.v_ne0, add_neg_cancel, zpow_zero, one_mul]))
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => Subtype.ext (KOver.ext (by
            change x.1.val = laurEmbed π ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * (π.u ^ (-m) * x.1.val)
            rw [uUnit012_zpow_val, laurEmbed_mon, zpow_zero, mul_one, hu_inv'])) }
      left0 := fun _ => rfl
      left1 := fun _ => Subtype.ext (KOver.ext (hu_inv _))
      left2 := fun _ => Subtype.ext (KOver.ext (hv_inv _))
      left01 := fun _ => rfl
      left02 := fun _ => rfl
      left12 := fun _ => Subtype.ext (KOver.ext (hu_inv _))
      left012 := fun _ => rfl
      right0 := fun _ => rfl
      right1 := fun _ => Subtype.ext (KOver.ext (hu_inv' _))
      right2 := fun _ => Subtype.ext (KOver.ext (hv_inv' _))
      right01 := fun _ => rfl
      right02 := fun _ => rfl
      right12 := fun _ => Subtype.ext (KOver.ext (hu_inv' _))
      right012 := fun _ => rfl }

/-- Canonical isomorphism `twistCoh (QSheaf π C₀ D) m ≅ QSheaf π C₀ (D + m • π.hyperplaneDiv 0)`. -/
def twistCoh_QSheaf_iso {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (D : S.Div) (m : ℤ) :
    P2CohIso (twistCoh (QSheaf π C₀ D) m) (QSheaf π C₀ (D + m • π.hyperplaneDiv 0)) := by
  have heq : D - Finsupp.single C₀ 1 + m • π.hyperplaneDiv 0 =
      D + m • π.hyperplaneDiv 0 - Finsupp.single C₀ 1 := by abel
  let eG := twistCoh_OSheaf_iso π D m
  let eF := twistCoh_OSheaf_iso π (D - Finsupp.single C₀ 1) m
  have h1 : P2CohIso (twistCoh (QSheaf π C₀ D) m) (cokerCoh (twistHom (incDivHom π D C₀) m)) :=
    twistCoh_cokerCoh_iso (incDivHom π D C₀) m
  have h2 : P2CohIso (cokerCoh (twistHom (incDivHom π D C₀) m))
      (QSheaf π C₀ (D + m • π.hyperplaneDiv 0)) :=
    cokerIsoOfIso (twistHom (incDivHom π D C₀) m) (incDivHom π (D + m • π.hyperplaneDiv 0) C₀) eG
      (fun x => ⟨⟨(eF.hom.f0 x).1, by rw [← heq]; exact (eF.hom.f0 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f1 x).1, by rw [← heq]; exact (eF.hom.f1 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f2 x).1, by rw [← heq]; exact (eF.hom.f2 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f01 x).1, by rw [← heq]; exact (eF.hom.f01 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f02 x).1, by rw [← heq]; exact (eF.hom.f02 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f12 x).1, by rw [← heq]; exact (eF.hom.f12 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f012 x).1, by rw [← heq]; exact (eF.hom.f012 x).2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f0 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f1 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f2 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f01 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f02 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f12 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f012 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
  exact h1.trans h2

/-- Serre vanishing for `OSheaf π (D + m • H₀)` (`H¹ = H² = 0` for `m ≫ 0`). -/
theorem exists_serre_vanishing_OSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (D : S.Div) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Subsingleton (P2Coh.H1 (OSheaf π (D + (m : ℤ) • π.hyperplaneDiv 0))) ∧
      Subsingleton (P2Coh.H2 (OSheaf π (D + (m : ℤ) • π.hyperplaneDiv 0))) := by
  obtain ⟨m₁, hm₁⟩ := exists_serre_vanishing_H1 (OSheaf π D)
  obtain ⟨m₂, hm₂⟩ := exists_serre_vanishing_H2 (OSheaf π D)
  refine ⟨(max m₁ m₂).toNat, fun m hm => ?_⟩
  have hmZ1 : m₁ ≤ (m : ℤ) := le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  have hmZ2 : m₂ ≤ (m : ℤ) := le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  let e := twistCoh_OSheaf_iso π D (m : ℤ)
  exact ⟨e.H1_equiv.toEquiv.subsingleton_congr.mp (hm₁ (m : ℤ) hmZ1),
    e.H2_equiv.toEquiv.subsingleton_congr.mp (hm₂ (m : ℤ) hmZ2)⟩

/-- Serre vanishing for `QSheaf π C₀ (D + m • H₀)` (`H¹ = H² = 0` for `m ≫ 0`). -/
theorem exists_serre_vanishing_QSheaf {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (D : S.Div) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Subsingleton (P2Coh.H1 (QSheaf π C₀ (D + (m : ℤ) • π.hyperplaneDiv 0))) ∧
      Subsingleton (P2Coh.H2 (QSheaf π C₀ (D + (m : ℤ) • π.hyperplaneDiv 0))) := by
  obtain ⟨m₁, hm₁⟩ := exists_serre_vanishing_H1 (QSheaf π C₀ D)
  obtain ⟨m₂, hm₂⟩ := exists_serre_vanishing_H2 (QSheaf π C₀ D)
  refine ⟨(max m₁ m₂).toNat, fun m hm => ?_⟩
  have hmZ1 : m₁ ≤ (m : ℤ) := le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  have hmZ2 : m₂ ≤ (m : ℤ) := le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  let e := twistCoh_QSheaf_iso π C₀ D (m : ℤ)
  exact ⟨e.H1_equiv.toEquiv.subsingleton_congr.mp (hm₁ (m : ℤ) hmZ1),
    e.H2_equiv.toEquiv.subsingleton_congr.mp (hm₂ (m : ℤ) hmZ2)⟩

/-- **Global Generation of `divSpace S (D + m • H₀)` on all 3 affine charts of `π`**:
for all sufficiently large `m : ℕ`, there exist finitely many global sections
`t : Fin N → divSpace S (D + m • H₀)` that span `(OSheaf π (D + m • H₀)).M_a` over `π.P a`
for every `a : Fin 3`! -/
theorem exists_global_gen_divSpace {S : SmoothProjSurface C K} (π : P2Projection S) (D : S.Div) :
    ∃ k₀ : ℕ, ∀ m : ℕ, k₀ ≤ m →
      ∃ (N : ℕ) (t : Fin N → divSpace S (D + (m : ℤ) • π.hyperplaneDiv 0)),
        ∀ (a : Fin 3) (x : K), chartSectPred π a (D + (m : ℤ) • π.hyperplaneDiv 0) x →
          ∃ c : Fin N → π.P a, x = ∑ i, (c i).1 * (t i).1 := by
  obtain ⟨k₀, hk₀⟩ := exists_global_gen_charts (OSheaf π D)
  refine ⟨k₀, fun m hm => ?_⟩
  obtain ⟨N, s, hspan0, hspan1, hspan2⟩ := hk₀ m hm
  let E := D + (m : ℤ) • π.hyperplaneDiv 0
  let e := twistCoh_OSheaf_iso π D (m : ℤ)
  let sE : Fin N → P2Coh.H0 (OSheaf π E) := fun i => e.H0_equiv (s i)
  let t : Fin N → divSpace S E := fun i => H0_OSheaf_equiv_divSpace π E (sE i)
  have ht_chart0 : ∀ i, ((sE i).1.1).1.val = (t i).1 := fun _ => rfl
  have ht_chart1 : ∀ i, ((sE i).1.2.1).1.val = (t i).1 := fun i => by
    have hker := LinearMap.mem_ker.mp (sE i).2
    exact sub_eq_zero.mp (congr_arg (fun z : (OSheaf π E).M01 => z.1.val) (congr_arg Prod.fst hker))
  have ht_chart2 : ∀ i, ((sE i).1.2.2).1.val = (t i).1 := fun i => by
    have hker := LinearMap.mem_ker.mp (sE i).2
    exact sub_eq_zero.mp (congr_arg (fun z : (OSheaf π E).M02 => z.1.val) (congr_arg (fun p => p.2.1) hker))
  refine ⟨N, t, fun a x hx => ?_⟩
  fin_cases a
  · let y : (OSheaf π E).M0 := ⟨⟨x⟩, hx⟩
    have hy_mem : e.inv.f0 y ∈ Submodule.span (A0 C) (Set.range fun i => (s i).1.1) := by rw [hspan0]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    refine ⟨fun i => equivP0 π (c i), ?_⟩
    have hEq := congr_arg (fun z : (OSheaf π E).M0 => z.1.val) (by
      calc y = e.hom.f0 (e.inv.f0 y) := (e.right0 y).symm
        _ = e.hom.f0 (∑ i : Fin N, c i • (s i).1.1) := by
            rw [← hc, Finsupp.sum_fintype c (fun i a => a • (s i).1.1) (fun _ => zero_smul _ _)]
        _ = ∑ i : Fin N, c i • (sE i).1.1 := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    change x = _ at hEq
    rw [hEq]
    have hval_sum : ∀ T : Finset (Fin N),
        ((∑ i ∈ T, c i • (sE i).1.1 : (OSheaf π E).M0)).1.val =
          ∑ i ∈ T, (equivP0 π (c i)).1 * (t i).1 := fun T => by
      induction T using Finset.induction_on with
      | empty => simp; rfl
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.1).1.val + (∑ j ∈ T, c j • (sE j).1.1 : (OSheaf π E).M0).1.val = _
        rw [ih]; congr 1
    exact hval_sum Finset.univ
  · let y : (OSheaf π E).M1 := ⟨⟨x⟩, hx⟩
    have hy_mem : e.inv.f1 y ∈ Submodule.span (A1 C) (Set.range fun i => (s i).1.2.1) := by rw [hspan1]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    refine ⟨fun i => equivP1 π (c i), ?_⟩
    have hEq := congr_arg (fun z : (OSheaf π E).M1 => z.1.val) (by
      calc y = e.hom.f1 (e.inv.f1 y) := (e.right1 y).symm
        _ = e.hom.f1 (∑ i : Fin N, c i • (s i).1.2.1) := by
            rw [← hc, Finsupp.sum_fintype c (fun i a => a • (s i).1.2.1) (fun _ => zero_smul _ _)]
        _ = ∑ i : Fin N, c i • (sE i).1.2.1 := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    change x = _ at hEq
    rw [hEq]
    have hval_sum : ∀ T : Finset (Fin N),
        ((∑ i ∈ T, c i • (sE i).1.2.1 : (OSheaf π E).M1)).1.val =
          ∑ i ∈ T, (equivP1 π (c i)).1 * (t i).1 := fun T => by
      induction T using Finset.induction_on with
      | empty => simp; rfl
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.2.1).1.val + (∑ j ∈ T, c j • (sE j).1.2.1 : (OSheaf π E).M1).1.val = _
        rw [ih]; congr 1
        change laurEmbed π (c i).1 * ((sE i).1.2.1).1.val = (equivP1 π (c i)).1 * (t i).1
        rw [ht_chart1]; rfl
    exact hval_sum Finset.univ
  · let y : (OSheaf π E).M2 := ⟨⟨x⟩, hx⟩
    have hy_mem : e.inv.f2 y ∈ Submodule.span (A2 C) (Set.range fun i => (s i).1.2.2) := by rw [hspan2]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    refine ⟨fun i => equivP2 π (c i), ?_⟩
    have hEq := congr_arg (fun z : (OSheaf π E).M2 => z.1.val) (by
      calc y = e.hom.f2 (e.inv.f2 y) := (e.right2 y).symm
        _ = e.hom.f2 (∑ i : Fin N, c i • (s i).1.2.2) := by
            rw [← hc, Finsupp.sum_fintype c (fun i a => a • (s i).1.2.2) (fun _ => zero_smul _ _)]
        _ = ∑ i : Fin N, c i • (sE i).1.2.2 := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    change x = _ at hEq
    rw [hEq]
    have hval_sum : ∀ T : Finset (Fin N),
        ((∑ i ∈ T, c i • (sE i).1.2.2 : (OSheaf π E).M2)).1.val =
          ∑ i ∈ T, (equivP2 π (c i)).1 * (t i).1 := fun T => by
      induction T using Finset.induction_on with
      | empty => simp; rfl
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.2.2).1.val + (∑ j ∈ T, c j • (sE j).1.2.2 : (OSheaf π E).M2).1.val = _
        rw [ih]; congr 1
        change laurEmbed π (c i).1 * ((sE i).1.2.2).1.val = (equivP2 π (c i)).1 * (t i).1
        rw [ht_chart2]; rfl
    exact hval_sum Finset.univ

end SurfaceSheafTwist

/-! ## Section 3: Smooth-Curve `QSheaf` Global Sections, `χ(O_E) = 1 - g(E)`, & Inductive Surjectivity -/

section SmoothCurveQSheaf

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Restriction of a divisor `D : S.Div` (with `E ∉ D.support`) to a smooth curve `E` via the
bijection `e : {P // P.onDiv E} ≃ CurveRR7000.Place C L`. -/
def restrictDiv (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (D : S.Div) : CurveRR7000.Divisor C (IsLocalRing.ResidueField E.1) :=
  ∑ D' ∈ D.support,
    if h : D' = E then 0
    else ∑ P ∈ (finite_common_closedPt S h).toFinset.attach,
      Finsupp.single (e ⟨P.1, ((finite_common_closedPt S h).mem_toFinset.mp P.2).2⟩)
        (D D' * (localInter S P.1 D' E : ℤ))

lemma restrictDiv_apply (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    {D : S.Div} (hnotE : E ∉ D.support) (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) :
    restrictDiv S E e D (e P) = ∑ D' ∈ D.support, D D' * (localInter S P.1 D' E : ℤ) := by
  unfold restrictDiv
  change (Finsupp.applyAddHom (e P)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun D' hD' => ?_
  have hne : D' ≠ E := fun hEq => hnotE (hEq ▸ hD')
  rw [dite_eq_right hne, map_sum]
  by_cases hPD' : P.1.onDiv D'
  · have hPmem : P.1 ∈ (finite_common_closedPt S hne).toFinset :=
      (finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD', P.2⟩
    rw [Finset.sum_eq_single ⟨P.1, hPmem⟩
      (fun Q _ hQne => by
        change Finsupp.single (e ⟨Q.1, _⟩) _ (e P) = 0
        rw [Finsupp.single_eq_of_ne]
        intro hEq
        have hQeq : Q.1 = P.1 := congr_arg (fun z : { x : S.toProjModel.ClosedPt // x.onDiv E } => z.1) (e.injective hEq).symm
        exact hQne (Subtype.ext hQeq))
      (fun h => absurd (Finset.mem_attach _ _) h)]
    change Finsupp.single (e P) (D D' * (localInter S P.1 D' E : ℤ)) (e P) = _
    rw [Finsupp.single_eq_same]
  · rw [localInter_eq_zero_of_not_onDiv_left S P.1 hPD' E, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun Q _ => ?_
    change Finsupp.single (e ⟨Q.1, _⟩) _ (e P) = 0
    rw [Finsupp.single_eq_of_ne]
    intro hEq
    have hQeq : Q.1 = P.1 := congr_arg Subtype.val (e.injective hEq).symm
    exact hPD' (hQeq ▸ ((finite_common_closedPt S hne).mem_toFinset.mp Q.2).1)

private lemma deg_finset_sum (F L : Type*) [Field F] [Field L]
    [Algebra (RatFunc F) L] [Algebra F L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    {ι : Type*} (s : Finset ι) (f : ι → CurveRR7000.Divisor F L) :
    CurveRR7000.Divisor.deg F L (∑ i ∈ s, f i) = ∑ i ∈ s, CurveRR7000.Divisor.deg F L (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact CurveRR7000.Divisor.deg_zero F L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CurveRR7000.Divisor.deg_add, ih]

private lemma place_ord_zpow (F L : Type*) [Field F] [Field L]
    [Algebra (RatFunc F) L] [Algebra F L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (v : CurveRR7000.Place F L) {x : L} (hx : x ≠ 0) (k : ℤ) :
    CurveRR7000.Place.ord F L v (x ^ k) = k * CurveRR7000.Place.ord F L v x := by
  have hnat : ∀ n : ℕ, CurveRR7000.Place.ord F L v (x ^ n) = (n : ℤ) * CurveRR7000.Place.ord F L v x := fun n => by
    induction n with
    | zero => rw [pow_zero, CurveRR7000.Place.ord_one]; simp
    | succ m ih =>
      rw [pow_succ, CurveRR7000.Place.ord_mul F L v (pow_ne_zero m hx) hx, ih]
      push_cast; ring
  cases k with
  | ofNat n =>
    change CurveRR7000.Place.ord F L v (x ^ (n : ℤ)) = (n : ℤ) * CurveRR7000.Place.ord F L v x
    rw [zpow_natCast, hnat n]
  | negSucc n =>
    rw [zpow_negSucc, CurveRR7000.Place.ord_inv F L v (pow_ne_zero (n + 1) hx), hnat (n + 1)]
    change -(((n + 1 : ℕ) : ℤ) * CurveRR7000.Place.ord F L v x) = -(↑(n + 1) : ℤ) * CurveRR7000.Place.ord F L v x; ring

lemma deg_restrictDiv (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    {D : S.Div} (hnotE : E ∉ D.support) :
    CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D) =
      inter S D (Finsupp.single E 1) := by
  unfold restrictDiv
  rw [deg_finset_sum C (IsLocalRing.ResidueField E.1)]
  have hRHS : inter S D (Finsupp.single E 1) = ∑ D' ∈ D.support, D D' * (primeInterDistinct S D' E : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single D]
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun D' hD' => ?_
    have hne : D' ≠ E := fun hEq => hnotE (hEq ▸ hD')
    rw [show Finsupp.single D' (D D') = D D' • Finsupp.single D' (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_single_single S D' E, primeInter_of_ne S hne]; ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun D' hD' => ?_
  have hne : D' ≠ E := fun hEq => hnotE (hEq ▸ hD')
  rw [dite_eq_right hne, deg_finset_sum C (IsLocalRing.ResidueField E.1)]
  have hsum_att : (∑ P ∈ (finite_common_closedPt S hne).toFinset.attach,
      CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
        (Finsupp.single (e ⟨P.1, ((finite_common_closedPt S hne).mem_toFinset.mp P.2).2⟩)
          (D D' * (localInter S P.1 D' E : ℤ)))) =
      ∑ P ∈ (finite_common_closedPt S hne).toFinset, D D' * (localInter S P D' E : ℤ) := by
    rw [← Finset.sum_attach (finite_common_closedPt S hne).toFinset]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [CurveRR7000.Divisor.deg_single,
      CurveRR7000.Place.deg_eq_one_of_isAlgClosed C (IsLocalRing.ResidueField E.1), Nat.cast_one, mul_one]
  rw [hsum_att, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 1; unfold primeInterDistinct; rw [dite_eq_right hne]

omit [IsAlgClosed C] in
private lemma ordVal_pos_iff_res_zero (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {x : K} (hx : x ≠ 0) :
    0 < S.ordVal E x ↔ ∃ h : x ∈ E.1, IsLocalRing.residue E.1 ⟨x, h⟩ = 0 := by
  constructor
  · intro hpos
    have h := (dvrOrd_pos_iff E.1 hx).mp hpos
    exact ⟨h.1, Ideal.Quotient.eq_zero_iff_mem.mpr h.2⟩
  · rintro ⟨hm, hres⟩
    exact (dvrOrd_pos_iff E.1 hx).mpr ⟨hm, Ideal.Quotient.eq_zero_iff_mem.mp hres⟩

private lemma smooth_localDivEq_unit_ord (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) (a : P.1.1),
      a ≠ 0 → S.ordVal E a.1 = 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E) : ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D : S.Div} (hnotE : E ∉ D.support)
    (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) :
    ∃ hmem : localDivEq S P.1 D ∈ E.1,
      IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hmem⟩ ≠ 0 ∧
      CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
        (IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hmem⟩) = -restrictDiv S E e D (e P) := by
  have hDE0 : D E = 0 := Finsupp.notMem_support_iff.mp hnotE
  have hld0 := localDivEq_ne_zero S P.1 D
  have hordE0 : S.ordVal E (localDivEq S P.1 D) = 0 := by rw [ordVal_localDivEq S P.1 D E P.2, hDE0, neg_zero]
  have hmem : localDivEq S P.1 D ∈ E.1 := (ordVal_nonneg_iff S E hld0).mp hordE0.ge
  have hne : IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hmem⟩ ≠ 0 := fun h0 => by
    have hpos : 0 < S.ordVal E (localDivEq S P.1 D) :=
      (ordVal_pos_iff_res_zero S E hld0).mpr ⟨hmem, h0⟩
    omega
  refine ⟨hmem, hne, ?_⟩
  rw [restrictDiv_apply S E e hnotE P]
  have hprod_ord : ∀ T : Finset S.toProjModel.PrimeDiv, E ∉ T →
      ∃ (hm : (∏ D' ∈ T, (localEq S P.1 D').1 ^ (-D D')) ∈ E.1),
        IsLocalRing.residue E.1 ⟨∏ D' ∈ T, (localEq S P.1 D').1 ^ (-D D'), hm⟩ ≠ 0 ∧
        CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
          (IsLocalRing.residue E.1 ⟨∏ D' ∈ T, (localEq S P.1 D').1 ^ (-D D'), hm⟩) =
          ∑ D' ∈ T, (-D D') * (localInter S P.1 D' E : ℤ) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨E.1.one_mem, by change IsLocalRing.residue E.1 1 ≠ 0; rw [map_one]; exact one_ne_zero, ?_⟩
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact CurveRR7000.Place.ord_one C (IsLocalRing.ResidueField E.1) (e P)
    | insert D' T hD'T ih =>
      intro hEn
      have hD'E : D' ≠ E := fun hEq => hEn (hEq ▸ Finset.mem_insert_self _ _)
      obtain ⟨hmT, hresT, hordT⟩ := ih (fun h => hEn (Finset.mem_insert_of_mem h))
      have hloc_ord0 : S.ordVal E (localEq S P.1 D').1 = 0 := ordVal_localEq_ne S P.1 P.2 hD'E
      have hloc_ne0 := localEq_val_ne_zero S P.1 D'
      have hpow_ne0 : (localEq S P.1 D').1 ^ (-D D') ≠ 0 := zpow_ne_zero _ hloc_ne0
      have hpow_ord0 : S.ordVal E ((localEq S P.1 D').1 ^ (-D D')) = 0 := by
        rw [ordVal_zpow_S S E hloc_ne0 (-D D'), hloc_ord0, mul_zero]
      have hmPow : (localEq S P.1 D').1 ^ (-D D') ∈ E.1 := (ordVal_nonneg_iff S E hpow_ne0).mp hpow_ord0.ge
      have hresLoc_ne0 : IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩ ≠ 0 := fun h0 => by
        have hpos := (ordVal_pos_iff_res_zero S E hloc_ne0).mpr ⟨P.2 (localEq S P.1 D').2, h0⟩
        omega
      have hresPow_gen : ∀ (k : ℤ) (hk : (localEq S P.1 D').1 ^ k ∈ E.1),
          IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1 ^ k, hk⟩ =
            (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩) ^ k := fun k => by
        cases k with
        | ofNat n =>
          intro hk
          have heq : (⟨(localEq S P.1 D').1 ^ (Int.ofNat n), hk⟩ : E.1) =
              ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩ ^ n :=
            Subtype.ext (by change (localEq S P.1 D').1 ^ (n : ℤ) = _; rw [zpow_natCast, Subalgebra.coe_pow])
          rw [heq, map_pow]
          exact (zpow_natCast _ n).symm
        | negSucc n =>
          intro hk
          rw [show (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩) ^ Int.negSucc n =
              ((IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩) ^ (n + 1))⁻¹ from
            zpow_negSucc _ n]
          apply mul_right_cancel₀ (pow_ne_zero (n + 1) hresLoc_ne0)
          rw [inv_mul_cancel₀ (pow_ne_zero (n + 1) hresLoc_ne0), ← map_pow, ← map_mul]
          have h1 : (⟨(localEq S P.1 D').1 ^ Int.negSucc n, hk⟩ : E.1) *
              ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩ ^ (n + 1) = 1 := by
            apply Subtype.ext; change (localEq S P.1 D').1 ^ Int.negSucc n * (localEq S P.1 D').1 ^ (n + 1) = 1
            rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hloc_ne0)]
          rw [h1, map_one]
      have hresPow_eq := hresPow_gen (-D D') hmPow
      have hresPow_ne0 : IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1 ^ (-D D'), hmPow⟩ ≠ 0 := by
        rw [hresPow_eq]; exact zpow_ne_zero _ hresLoc_ne0
      have hmIns : (∏ x ∈ insert D' T, (localEq S P.1 x).1 ^ (-D x)) ∈ E.1 := by
        rw [Finset.prod_insert hD'T]; exact E.1.mul_mem hmPow hmT
      have hresIns : IsLocalRing.residue E.1 ⟨∏ x ∈ insert D' T, (localEq S P.1 x).1 ^ (-D x), hmIns⟩ =
          IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1 ^ (-D D'), hmPow⟩ *
          IsLocalRing.residue E.1 ⟨∏ x ∈ T, (localEq S P.1 x).1 ^ (-D x), hmT⟩ := by
        rw [← map_mul]; congr 1; apply Subtype.ext; exact Finset.prod_insert hD'T
      refine ⟨hmIns, by rw [hresIns]; exact mul_ne_zero hresPow_ne0 hresT, ?_⟩
      rw [hresIns, CurveRR7000.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hresPow_ne0 hresT,
        hordT, hresPow_eq, place_ord_zpow C (IsLocalRing.ResidueField E.1) (e P) hresLoc_ne0 (-D D'),
        ← he_len P (localEq S P.1 D') (localEq_ne_zero S P.1 D') hloc_ord0, Finset.sum_insert hD'T]
      rfl
  obtain ⟨hm, _, hord⟩ := hprod_ord D.support hnotE
  have hEq : (⟨localDivEq S P.1 D, hmem⟩ : E.1) = ⟨∏ D' ∈ D.support, (localEq S P.1 D').1 ^ (-D D'), hm⟩ := rfl
  rw [hEq, hord, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun D' _ => by ring

private lemma smooth_pt_lift_of_ord_nonneg (S : SmoothProjSurface C K)
    (E : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) (a : P.1.1),
      a ≠ 0 → S.ordVal E a.1 = 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E) : ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) (g : IsLocalRing.ResidueField E.1)
    (hg : g = 0 ∨ 0 ≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g) :
    ∃ r : P.1.1, IsLocalRing.residue E.1 ⟨r.1, P.2 r.2⟩ = g := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨0, map_zero _⟩
  · have hord_nn : 0 ≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g := hg.resolve_left hg0
    obtain ⟨hdom, hdvr, φ, hφ_inj, hφ_mk, hfrac, _⟩ := smooth_local_dvr S E P.1 P.2 (hsmooth P.1 P.2)
    let I_P : Ideal P.1.1 := Ideal.span ({localEq S P.1 E} : Set P.1.1)
    let A_P := P.1.1 ⧸ I_P
    let : Algebra A_P (IsLocalRing.ResidueField E.1) := φ.toRingHom.toAlgebra
    have : IsFractionRing A_P (IsLocalRing.ResidueField E.1) := hfrac
    obtain ⟨a, b, hb_nzd, hgab⟩ := IsFractionRing.div_surjective (A := A_P) g
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
    have ha0 : a ≠ 0 := fun h0 => hg0 (by rw [← hgab, h0, map_zero, zero_div])
    have hba_or : b ∣ a ∨ a ∣ b := by
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A_P
      obtain ⟨na, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
      obtain ⟨nb, ub, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      by_cases hle : nb ≤ na
      · left; refine ⟨(ua : A_P) * (ub⁻¹ : A_Pˣ) * ϖ ^ (na - nb), ?_⟩
        have : (ub : A_P) * ϖ ^ nb * ((ua : A_P) * (ub⁻¹ : A_Pˣ) * ϖ ^ (na - nb)) =
            ((ub : A_P) * (ub⁻¹ : A_Pˣ)) * (ua : A_P) * (ϖ ^ nb * ϖ ^ (na - nb)) := by ring
        rw [this, Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le hle]
      · right; refine ⟨(ub : A_P) * (ua⁻¹ : A_Pˣ) * ϖ ^ (nb - na), ?_⟩
        have : (ua : A_P) * ϖ ^ na * ((ub : A_P) * (ua⁻¹ : A_Pˣ) * ϖ ^ (nb - na)) =
            ((ua : A_P) * (ua⁻¹ : A_Pˣ)) * (ub : A_P) * (ϖ ^ na * ϖ ^ (nb - na)) := by ring
        rw [this, Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
    rcases hba_or with ⟨c, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨r, ?_⟩
      rw [← hφ_mk r, ← hgab, map_mul]
      have hφb0 : algebraMap A_P (IsLocalRing.ResidueField E.1) b ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hb0
      exact (mul_div_cancel_left₀ _ hφb0).symm
    · by_cases ht_u : IsUnit t
      · obtain ⟨u, rfl⟩ := ht_u
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : A_Pˣ).1
        refine ⟨r, ?_⟩
        rw [← hφ_mk r, hr, ← hgab, map_mul]
        have hφa0 : φ a ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr ha0
        have hφu0 : φ (u : A_P) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr u.ne_zero
        change φ (u⁻¹ : A_Pˣ).1 = φ a / (φ a * φ (u : A_P))
        rw [div_mul_eq_div_div, div_self hφa0, one_div]
        apply mul_right_cancel₀ hφu0
        rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hφu0]
      · exfalso
        obtain ⟨rt, rfl⟩ := Ideal.Quotient.mk_surjective t
        have ht0 : Ideal.Quotient.mk I_P rt ≠ 0 := fun h0 => hb0 (by rw [h0, mul_zero])
        have hrt_ordE0 : S.ordVal E rt.1 = 0 := by
          have hrt_notI : rt ∉ I_P := fun h => ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
          have hrt0 : rt.1 ≠ 0 := fun h0 => hrt_notI (by rw [show rt = 0 from Subtype.ext h0]; exact I_P.zero_mem)
          have hnn := (ordVal_nonneg_iff S E hrt0).mpr (P.2 rt.2)
          have hnotpos : ¬ (0 < S.ordVal E rt.1) := fun hpos => hrt_notI (by
            dsimp only [I_P]
            rw [← localEq_span_of_onDiv S P.1 E P.2]; exact ((dvrOrd_pos_iff E.1 hrt0).mp hpos).2)
          omega
        have hrt_ne0 : rt ≠ 0 := fun h0 => ht0 (by rw [h0, map_zero])
        have hrt_m : rt ∈ maximalIdeal P.1.1 := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu; exact ht_u (hu.map (Ideal.Quotient.mk I_P))
        have hlen_pos : 1 ≤ LocalSurface2D7000.localInterLength P.1.1 rt (localEq S P.1 E) := by
          have hspan_le : Ideal.span ({rt, localEq S P.1 E} : Set P.1.1) ≤ maximalIdeal P.1.1 := by
            rw [Ideal.span_le]; rintro z (rfl | rfl)
            · exact hrt_m
            · exact IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P.1 E P.2 ▸
                (primeDiv_comap_height_one S P.1 E P.2).1).ne_top (Ideal.subset_span rfl)
          have hnt : Nontrivial (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E} : Set P.1.1)) :=
            Ideal.Quotient.nontrivial_iff.mpr fun htop =>
              (IsLocalRing.maximalIdeal.isMaximal P.1.1).ne_top (eq_top_iff.mpr (htop ▸ hspan_le))
          have hfin : Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E} : Set P.1.1)) ≠ ⊤ :=
            LocalSurface2D7000.length_quotient_span_pair_ne_top hrt_ne0 (by
              intro p hp hp_ht ⟨hrt_p, hu_p⟩
              have hI_le : I_P ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hu_p
              let qE : Ideal P.1.1 := (maximalIdeal E.1).comap (Subalgebra.inclusion P.2).toRingHom
              have hqE_info := primeDiv_comap_height_one S P.1 E P.2
              have : qE.IsPrime := hqE_info.1
              have hqE_eq_I : qE = I_P := localEq_span_of_onDiv S P.1 E P.2
              have hp_lt : p < maximalIdeal P.1.1 :=
                lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top)
                  ((IsSmoothLocal2D.height_eq_one_iff p).mp hp_ht).2
              have hq_eq : qE = p := IsSmoothLocal2D.eq_of_prime_lt_prime hqE_info.2.1 hp_lt (hqE_eq_I ▸ hI_le)
              have hrt_I : rt ∈ I_P := hqE_eq_I ▸ hq_eq.symm ▸ hrt_p
              exact ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr hrt_I))
          have hposE : 0 < Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E} : Set P.1.1)) :=
            Module.length_pos_iff.mpr hnt
          by_contra h0; push Not at h0
          unfold LocalSurface2D7000.localInterLength at h0
          have hzero : Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E} : Set P.1.1)) = 0 := by
            rw [← ENat.natCast_toNat hfin, Nat.lt_one_iff.mp h0]; rfl
          exact (ne_of_gt hposE) hzero
        have hφa0 : algebraMap A_P (IsLocalRing.ResidueField E.1) a ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr ha0
        have hφt0 : algebraMap A_P (IsLocalRing.ResidueField E.1) (Ideal.Quotient.mk I_P rt) ≠ 0 :=
          (map_ne_zero_iff φ hφ_inj).mpr ht0
        have hg_inv : g = (IsLocalRing.residue E.1 ⟨rt.1, P.2 rt.2⟩)⁻¹ := by
          rw [← hgab, map_mul, div_mul_eq_div_div, div_self hφa0, one_div, ← hφ_mk rt]; rfl
        have hord_t : 1 ≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨rt.1, P.2 rt.2⟩) := by
          rw [← he_len P rt hrt_ne0 hrt_ordE0]; exact_mod_cast hlen_pos
        rw [hg_inv, CurveRR7000.Place.ord_inv C (IsLocalRing.ResidueField E.1) (e P)
          (by rw [← hφ_mk rt]; exact hφt0)] at hord_nn
        omega

private lemma smooth_chart_lift_of_rrSpace {S : SmoothProjSurface C K} (π : P2Projection S)
    (E : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) (a : P.1.1),
      a ≠ 0 → S.ordVal E a.1 = 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E) : ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D : S.Div} (hnotE : E ∉ D.support)
    (f : CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D))
    (a : Fin 3) (hBa : π.B a ≤ E.1) :
    ∃ (x : K) (_ : chartSectPred π a D x) (hxE : x ∈ E.1),
      IsLocalRing.residue E.1 ⟨x, hxE⟩ = f.1 := by
  have hDE0 : D E = 0 := Finsupp.notMem_support_iff.mp hnotE
  have hmemE : ∀ x : K, chartSectPred π a D x → x ∈ E.1 := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact E.1.zero_mem
    · exact (ordVal_nonneg_iff S E hx0).mp (by have := hx.resolve_left hx0 E hBa; rwa [hDE0, neg_zero] at this)
  let I_a : Ideal (π.B a) :=
    { carrier := {b : π.B a | ∃ (x : K) (hx : chartSectPred π a D x),
        IsLocalRing.residue E.1 ⟨x, hmemE x hx⟩ = IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ * f.1}
      add_mem' := by
        rintro b₁ b₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        refine ⟨x₁ + x₂, chartSectPred_add π a D hx₁ hx₂, ?_⟩
        have hadd1 : IsLocalRing.residue E.1 ⟨x₁ + x₂, hmemE (x₁ + x₂) (chartSectPred_add π a D hx₁ hx₂)⟩ =
            IsLocalRing.residue E.1 ⟨x₁, hmemE x₁ hx₁⟩ + IsLocalRing.residue E.1 ⟨x₂, hmemE x₂ hx₂⟩ := by
          change IsLocalRing.residue E.1 ((⟨x₁, hmemE x₁ hx₁⟩ : E.1) + ⟨x₂, hmemE x₂ hx₂⟩) = _
          exact map_add (IsLocalRing.residue E.1) _ _
        have hadd2 : IsLocalRing.residue E.1 ⟨(b₁ + b₂).1, hBa (b₁ + b₂).2⟩ =
            IsLocalRing.residue E.1 ⟨b₁.1, hBa b₁.2⟩ + IsLocalRing.residue E.1 ⟨b₂.1, hBa b₂.2⟩ := by
          change IsLocalRing.residue E.1 ((⟨b₁.1, hBa b₁.2⟩ : E.1) + ⟨b₂.1, hBa b₂.2⟩) = _
          exact map_add (IsLocalRing.residue E.1) _ _
        rw [hadd1, h₁, h₂, hadd2, add_mul]
      zero_mem' := ⟨0, Or.inl rfl, by
        change IsLocalRing.residue E.1 0 = IsLocalRing.residue E.1 0 * f.1; simp⟩
      smul_mem' := by
        rintro r b ⟨x, hx, h⟩
        refine ⟨r.1 * x, chartSectPred_mul_B π a D r hx, ?_⟩
        have hm1 : IsLocalRing.residue E.1 ⟨r.1 * x, hmemE (r.1 * x) (chartSectPred_mul_B π a D r hx)⟩ =
            IsLocalRing.residue E.1 ⟨r.1, hBa r.2⟩ * IsLocalRing.residue E.1 ⟨x, hmemE x hx⟩ := by
          change IsLocalRing.residue E.1 ((⟨r.1, hBa r.2⟩ : E.1) * ⟨x, hmemE x hx⟩) = _
          exact map_mul (IsLocalRing.residue E.1) _ _
        have hm2 : IsLocalRing.residue E.1 ⟨(r * b).1, hBa (r * b).2⟩ =
            IsLocalRing.residue E.1 ⟨r.1, hBa r.2⟩ * IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ := by
          change IsLocalRing.residue E.1 ((⟨r.1, hBa r.2⟩ : E.1) * ⟨b.1, hBa b.2⟩) = _
          exact map_mul (IsLocalRing.residue E.1) _ _
        rw [hm1, h, smul_eq_mul, hm2, mul_assoc] }
  have hIa_top : I_a = ⊤ := by
    by_contra hne_top
    obtain ⟨m, hm_max, hI_le⟩ := Ideal.exists_le_maximal I_a hne_top
    obtain ⟨P, hP_loc⟩ := π.closedPt_of_maximal_B a m hm_max
    have hBaP : π.B a ≤ P.1 := hP_loc.symm ▸ fun z hz => le_locSubalgebra _ m hz
    have hm_eq : m = (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom := by
      apply hm_max.eq_of_le (locSubalgebra_B_eq_closedPt π a P hBaP).1.ne_top
      intro z hz
      change (⟨z.1, hBaP z.2⟩ : P.1) ∈ maximalIdeal P.1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hnu := (mem_prime_iff_not_isUnit_locSubalgebra (π.B a) m z).mp hz
      apply hnu; obtain ⟨u, hu'⟩ := hu
      exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (P.1)ˣ).1.1, hP_loc ▸ (u⁻¹ : (P.1)ˣ).1.2⟩, Subtype.ext (by
        have h1 := congr_arg Subtype.val u.mul_inv
        have h2 : u.1.1 = z.1 := congr_arg Subtype.val hu'
        change z.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1; rw [← h2]; exact h1)⟩
    let q_E : Ideal (π.B a) := (maximalIdeal E.1).comap (Subalgebra.inclusion hBa).toRingHom
    have hqE_le_I : q_E ≤ I_a := fun b hb => ⟨0, Or.inl rfl, by
      have hb0 : IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
      rw [hb0, zero_mul]; exact map_zero _⟩
    have hqE_le : q_E ≤ m := le_trans hqE_le_I hI_le
    have hPE : P.onDiv E := by
      obtain ⟨_, _, hEloc⟩ := locSubalgebra_B_eq_primeDiv π a E hBa
      change P.1 ≤ E.1; rw [hP_loc, hEloc]
      rintro z ⟨r, s, hs, rfl⟩; exact ⟨r, s, fun hq => hs (hqE_le hq), rfl⟩
    let P' : { P : S.toProjModel.ClosedPt // P.onDiv E } := ⟨P, hPE⟩
    obtain ⟨hld_E, hld_res_ne0, hld_ord⟩ := smooth_localDivEq_unit_ord S E e he_len hnotE P'
    let g : IsLocalRing.ResidueField E.1 := f.1 / IsLocalRing.residue E.1 ⟨localDivEq S P D, hld_E⟩
    have hg_ord : g = 0 ∨ 0 ≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P') g := by
      by_cases hf0 : f.1 = 0
      · exact Or.inl (by simp [g, hf0])
      · right
        have hle := (CurveRR7000.Place.val_le_exp_iff C (IsLocalRing.ResidueField E.1) (e P') hf0 _).mp (f.2 (e P'))
        dsimp only [g]
        rw [CurveRR7000.Place.ord_div C (IsLocalRing.ResidueField E.1) (e P') hf0 hld_res_ne0, hld_ord]; omega
    obtain ⟨r, hr_res⟩ := smooth_pt_lift_of_ord_nonneg S E hsmooth e he_len P' g hg_ord
    let y : K := r.1 * localDivEq S P D
    have hy_P : y = 0 ∨ ∀ D', P.onDiv D' → -D D' ≤ S.ordVal D' y := by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right; intro D' hPD'
        have hr0 : r.1 ≠ 0 := left_ne_zero_of_mul hy0
        rw [ordVal_mul S D' hr0 (localDivEq_ne_zero S P D), ordVal_localDivEq S P D D' hPD']
        have hnn := (ordVal_nonneg_iff S D' hr0).mpr (hPD' r.2); omega
    obtain ⟨u, hu_notm, hu_sect⟩ := exists_clear_outside_pt π a P hBaP D y hy_P
    have hu_Ia : u ∈ I_a := by
      refine ⟨u.1 * y, hu_sect, ?_⟩
      have heq : (⟨u.1 * y, hmemE (u.1 * y) hu_sect⟩ : E.1) =
          ⟨u.1, hBa u.2⟩ * (⟨r.1, hPE r.2⟩ * ⟨localDivEq S P D, hld_E⟩) := Subtype.ext rfl
      rw [heq, map_mul, map_mul, hr_res, div_mul_cancel₀ _ hld_res_ne0]
    exact hu_notm (show u ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le hu_Ia)
  have h1_Ia : (1 : π.B a) ∈ I_a := hIa_top ▸ Submodule.mem_top
  obtain ⟨x, hx, hres⟩ := h1_Ia
  refine ⟨x, hx, hmemE x hx, ?_⟩
  rw [hres]; change IsLocalRing.residue E.1 1 * f.1 = f.1; rw [map_one, one_mul]

/-- **Smooth-Curve `QSheaf` Global Section Isomorphism**:
On any smooth prime divisor `E` and any divisor `D` with `E ∉ D.support`,
`H⁰(QSheaf π E D) ≃ₗ[C] CurveRR7000.rrSpace C (ResidueField E.1) (restrictDiv S E e D)`,
compatibly with the residue map `g ↦ residue E.1 g` on global sections `divSpace S D`! -/
lemma H0_QSheaf_equiv_rrSpace {S : SmoothProjSurface C K} (π : P2Projection S)
    (E : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv E }) (a : P.1.1),
      a ≠ 0 → S.ordVal E a.1 = 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E) : ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D : S.Div} (hnotE : E ∉ D.support) :
    ∃ Φ : P2Coh.H0 (QSheaf π E D) ≃ₗ[C] CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D),
      ∀ (g : divSpace S D),
        (Φ (P2Coh.H0_map (cokerProj (incDivHom π D E)) ((H0_OSheaf_equiv_divSpace π D).symm g))).1 =
          IsLocalRing.residue E.1 ⟨g.1, by
            by_cases hg0 : g.1 = 0
            · rw [hg0]; exact E.1.zero_mem
            · exact (ordVal_nonneg_iff S E hg0).mp (by
                have h := (mem_divSpace_iff.mp g.2).resolve_left hg0 E
                rwa [Finsupp.notMem_support_iff.mp hnotE, neg_zero] at h)⟩ := by
  have hDE0 : D E = 0 := Finsupp.notMem_support_iff.mp hnotE
  have hmemE : ∀ (a : Fin 3) (hBa : π.B a ≤ E.1) (x : K), chartSectPred π a D x → x ∈ E.1 := fun a hBa x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact E.1.zero_mem
    · exact (ordVal_nonneg_iff S E hx0).mp (by have := hx.resolve_left hx0 E hBa; rwa [hDE0, neg_zero] at this)
  have hres0_iff : ∀ (a : Fin 3) (hBa : π.B a ≤ E.1) (x : K) (hx : chartSectPred π a D x),
      IsLocalRing.residue E.1 ⟨x, hmemE a hBa x hx⟩ = 0 ↔
        chartSectPred π a (D - Finsupp.single E 1) x := fun a hBa x hx => by
    constructor
    · intro h0
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right; intro D' hBa'
        by_cases hEq : D' = E
        · subst hEq
          have hpos : 0 < S.ordVal D' x := (ordVal_pos_iff_res_zero S D' hx0).mpr ⟨hmemE a hBa x hx, h0⟩
          rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0]; omega
        · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hEq, sub_zero]
          exact hx.resolve_left hx0 D' hBa'
    · intro hx'
      by_cases hx0 : x = 0
      · have : (⟨x, hmemE a hBa x hx⟩ : E.1) = 0 := Subtype.ext hx0; rw [this, map_zero]
      · have h1 := hx'.resolve_left hx0 E hBa
        rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0] at h1
        exact ((ordVal_pos_iff_res_zero S E hx0).mp (by omega)).2
  have hres_smul : ∀ (c : C) (x : K) (hx : x ∈ E.1) (hcx : algebraMap C K c * x ∈ E.1),
      IsLocalRing.residue E.1 ⟨algebraMap C K c * x, hcx⟩ = c • IsLocalRing.residue E.1 ⟨x, hx⟩ := fun c x hx hcx => by
    have hmul : (⟨algebraMap C K c * x, hcx⟩ : E.1) = algebraMap C E.1 c * ⟨x, hx⟩ := Subtype.ext rfl
    rw [hmul, map_mul, Algebra.smul_def]; rfl
  let mkRes0 (hBa : π.B 0 ≤ E.1) : (QSheaf π E D).M0 →ₗ[C] IsLocalRing.ResidueField E.1 :=
    Submodule.liftQ ((LinearMap.range (incDivHom π D E).f0).restrictScalars C)
      { toFun := fun x => IsLocalRing.residue E.1 ⟨x.1.val, hmemE 0 hBa x.1.val x.2⟩
        map_add' := fun _ _ => by rw [← map_add]; rfl
        map_smul' := fun c x => hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact (hres0_iff 0 hBa y.1.val ((incDivHom π D E).f0 y).2).mpr y.2)
  let mkRes1 (hBa : π.B 1 ≤ E.1) : (QSheaf π E D).M1 →ₗ[C] IsLocalRing.ResidueField E.1 :=
    Submodule.liftQ ((LinearMap.range (incDivHom π D E).f1).restrictScalars C)
      { toFun := fun x => IsLocalRing.residue E.1 ⟨x.1.val, hmemE 1 hBa x.1.val x.2⟩
        map_add' := fun _ _ => by rw [← map_add]; rfl
        map_smul' := fun c x => hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact (hres0_iff 1 hBa y.1.val ((incDivHom π D E).f1 y).2).mpr y.2)
  let mkRes2 (hBa : π.B 2 ≤ E.1) : (QSheaf π E D).M2 →ₗ[C] IsLocalRing.ResidueField E.1 :=
    Submodule.liftQ ((LinearMap.range (incDivHom π D E).f2).restrictScalars C)
      { toFun := fun x => IsLocalRing.residue E.1 ⟨x.1.val, hmemE 2 hBa x.1.val x.2⟩
        map_add' := fun _ _ => by rw [← map_add]; rfl
        map_smul' := fun c x => hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact (hres0_iff 2 hBa y.1.val ((incDivHom π D E).f2 y).2).mpr y.2)
  have hagree_aux : ∀ (x y : K) (hx : x ∈ E.1) (hy : y ∈ E.1)
      (hd : x - y = 0 ∨ -(D - Finsupp.single E (1 : ℤ)) E ≤ S.ordVal E (x - y)),
      IsLocalRing.residue E.1 ⟨y, hy⟩ = IsLocalRing.residue E.1 ⟨x, hx⟩ := fun x y hx hy hd => by
    have hsub0 : IsLocalRing.residue E.1 ⟨x - y, E.1.sub_mem hx hy⟩ = 0 := by
      rcases hd with h0 | hord
      · have : (⟨x - y, E.1.sub_mem hx hy⟩ : E.1) = 0 := Subtype.ext h0; rw [this, map_zero]
      · by_cases hxy0 : x - y = 0
        · have : (⟨x - y, E.1.sub_mem hx hy⟩ : E.1) = 0 := Subtype.ext hxy0; rw [this, map_zero]
        · rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0] at hord
          exact ((ordVal_pos_iff_res_zero S E hxy0).mp (by omega)).2
    have hsub_map : IsLocalRing.residue E.1 ⟨x, hx⟩ - IsLocalRing.residue E.1 ⟨y, hy⟩ = 0 := by
      rw [← map_sub]; exact hsub0
    exact (sub_eq_zero.mp hsub_map).symm
  have hagree01 : ∀ (h0 : π.B 0 ≤ E.1) (h1 : π.B 1 ≤ E.1) (s : P2Coh.H0 (QSheaf π E D)),
      mkRes0 h0 s.1.1 = mkRes1 h1 s.1.2.1 := fun h0 h1 s => by
    obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective _ s.1.1
    obtain ⟨x1, hx1⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
    have hker := sub_eq_zero.mp (congr_arg Prod.fst (LinearMap.mem_ker.mp s.2))
    rw [← hx0, ← hx1] at hker ⊢
    change Submodule.Quotient.mk ((OSheaf π D).r1_01 x1) = Submodule.Quotient.mk ((OSheaf π D).r0_01 x0) at hker
    rw [Submodule.Quotient.eq] at hker
    obtain ⟨y, hy⟩ := hker
    have hdiff : x1.1.val - x0.1.val = y.1.val := (congr_arg (fun z : (OSheaf π D).M01 => z.1.val) hy).symm
    exact hagree_aux x1.1.val x0.1.val _ _ (y.2.imp (fun h => hdiff.trans h) (fun h => hdiff ▸ h E ⟨h0, h1⟩))
  have hagree02 : ∀ (h0 : π.B 0 ≤ E.1) (h2 : π.B 2 ≤ E.1) (s : P2Coh.H0 (QSheaf π E D)),
      mkRes0 h0 s.1.1 = mkRes2 h2 s.1.2.2 := fun h0 h2 s => by
    obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective _ s.1.1
    obtain ⟨x2, hx2⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
    have hker := sub_eq_zero.mp (congr_arg (fun p => p.2.1) (LinearMap.mem_ker.mp s.2))
    rw [← hx0, ← hx2] at hker ⊢
    change Submodule.Quotient.mk ((OSheaf π D).r2_02 x2) = Submodule.Quotient.mk ((OSheaf π D).r0_02 x0) at hker
    rw [Submodule.Quotient.eq] at hker
    obtain ⟨y, hy⟩ := hker
    have hdiff : x2.1.val - x0.1.val = y.1.val := (congr_arg (fun z : (OSheaf π D).M02 => z.1.val) hy).symm
    exact hagree_aux x2.1.val x0.1.val _ _ (y.2.imp (fun h => hdiff.trans h) (fun h => hdiff ▸ h E ⟨h0, h2⟩))
  have hagree12 : ∀ (h1 : π.B 1 ≤ E.1) (h2 : π.B 2 ≤ E.1) (s : P2Coh.H0 (QSheaf π E D)),
      mkRes1 h1 s.1.2.1 = mkRes2 h2 s.1.2.2 := fun h1 h2 s => by
    obtain ⟨x1, hx1⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
    obtain ⟨x2, hx2⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
    have hker := sub_eq_zero.mp (congr_arg (fun p => p.2.2) (LinearMap.mem_ker.mp s.2))
    rw [← hx1, ← hx2] at hker ⊢
    change Submodule.Quotient.mk ((OSheaf π D).r2_12 x2) = Submodule.Quotient.mk ((OSheaf π D).r1_12 x1) at hker
    rw [Submodule.Quotient.eq] at hker
    obtain ⟨y, hy⟩ := hker
    have hdiff : x2.1.val - x1.1.val = y.1.val := (congr_arg (fun z : (OSheaf π D).M12 => z.1.val) hy).symm
    exact hagree_aux x2.1.val x1.1.val _ _ (y.2.imp (fun h => hdiff.trans h) (fun h => hdiff ▸ h E ⟨h1, h2⟩))
  have hcovE : π.B 0 ≤ E.1 ∨ π.B 1 ≤ E.1 ∨ π.B 2 ≤ E.1 := by
    obtain ⟨a, ha⟩ := π.cover_primeDiv E
    match a, ha with
    | 0, ha => exact Or.inl ha
    | 1, ha => exact Or.inr (Or.inl ha)
    | 2, ha => exact Or.inr (Or.inr ha)
  let proj0 : P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M0 :=
    { toFun := fun s => s.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let proj1 : P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M1 :=
    { toFun := fun s => s.1.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let proj2 : P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M2 :=
    { toFun := fun s => s.1.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let toL : P2Coh.H0 (QSheaf π E D) →ₗ[C] IsLocalRing.ResidueField E.1 :=
    if h0 : π.B 0 ≤ E.1 then (mkRes0 h0).comp proj0
    else if h1 : π.B 1 ≤ E.1 then (mkRes1 h1).comp proj1
    else (mkRes2 ((hcovE.resolve_left h0).resolve_left h1)).comp proj2
  have htoL0 : ∀ (h0 : π.B 0 ≤ E.1) (s : P2Coh.H0 (QSheaf π E D)), toL s = mkRes0 h0 s.1.1 := fun h0 s => by
    dsimp only [toL]; rw [dite_eq_left h0]; rfl
  have htoL1 : ∀ (h1 : π.B 1 ≤ E.1) (s : P2Coh.H0 (QSheaf π E D)), toL s = mkRes1 h1 s.1.2.1 := fun h1 s => by
    dsimp only [toL]; split_ifs with h0
    · exact hagree01 h0 h1 s
    · rfl
  have htoL2 : ∀ (h2 : π.B 2 ≤ E.1) (s : P2Coh.H0 (QSheaf π E D)), toL s = mkRes2 h2 s.1.2.2 := fun h2 s => by
    dsimp only [toL]; split_ifs with h0 h1
    · exact hagree02 h0 h2 s
    · exact hagree12 h1 h2 s
    · rfl
  have htoL_mem : ∀ s : P2Coh.H0 (QSheaf π E D),
      toL s ∈ CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D) := by
    intro s v
    let P := e.symm v
    have heP : e P = v := e.apply_symm_apply v
    rw [← heP]
    by_cases hf0 : toL s = 0
    · rw [hf0, map_zero]; exact zero_le
    · rw [CurveRR7000.Place.val_le_exp_iff C (IsLocalRing.ResidueField E.1) (e P) hf0]
      obtain ⟨a, hBaP⟩ := π.cover_closedPt P.1
      have hBaE : π.B a ≤ E.1 := le_trans hBaP P.2
      have hex_x : ∃ (x : K) (hx : chartSectPred π a D x),
          toL s = IsLocalRing.residue E.1 ⟨x, hmemE a hBaE x hx⟩ := by
        fin_cases a
        · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.1
          exact ⟨x.1.val, x.2, by rw [htoL0 hBaE s, ← hx]; rfl⟩
        · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
          exact ⟨x.1.val, x.2, by rw [htoL1 hBaE s, ← hx]; rfl⟩
        · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
          exact ⟨x.1.val, x.2, by rw [htoL2 hBaE s, ← hx]; rfl⟩
      obtain ⟨x, hx, hres_x⟩ := hex_x
      have hq_memP : x / localDivEq S P.1 D ∈ P.1.1 := div_localDivEq_mem π a P.1 hBaP D hx
      let qP : P.1.1 := ⟨x / localDivEq S P.1 D, hq_memP⟩
      obtain ⟨hld_E, hld_res_ne0, hld_ord⟩ := smooth_localDivEq_unit_ord S E e he_len hnotE P
      have hx_eq_mul : (⟨x, hmemE a hBaE x hx⟩ : E.1) = ⟨qP.1, P.2 qP.2⟩ * ⟨localDivEq S P.1 D, hld_E⟩ :=
        Subtype.ext (div_mul_cancel₀ x (localDivEq_ne_zero S P.1 D)).symm
      have hres_mul : toL s = IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩ *
          IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hld_E⟩ := by
        rw [hres_x, hx_eq_mul, map_mul]
      have hq_res_ne0 : IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩ ≠ 0 := fun h0 =>
        hf0 (by rw [hres_mul, h0, zero_mul])
      have hq_ne0 : qP ≠ 0 := fun h0 => hq_res_ne0 (by
        have : (⟨qP.1, P.2 qP.2⟩ : E.1) = 0 := Subtype.ext (congr_arg (fun z : P.1.1 => z.1) h0)
        rw [this, map_zero])
      have hq_ordE0 : S.ordVal E qP.1 = 0 := by
        have hq0 : qP.1 ≠ 0 := fun h0 => hq_ne0 (Subtype.ext h0)
        have hnn := (ordVal_nonneg_iff S E hq0).mpr (P.2 qP.2)
        have hnotpos : ¬ (0 < S.ordVal E qP.1) := fun hpos =>
          hq_res_ne0 ((ordVal_pos_iff_res_zero S E hq0).mp hpos).2
        omega
      have hq_ord_nn : 0 ≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
          (IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩) := by
        rw [← he_len P qP hq_ne0 hq_ordE0]; exact Nat.cast_nonneg _
      rw [hres_mul, CurveRR7000.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hq_res_ne0 hld_res_ne0, hld_ord]
      omega
  let toRR : P2Coh.H0 (QSheaf π E D) →ₗ[C] CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D) :=
    { toFun := fun s => ⟨toL s, htoL_mem s⟩
      map_add' := fun _ _ => Subtype.ext (map_add toL _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul toL _ _) }
  have htoRR_inj : Function.Injective toRR := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have hsL : toL s = 0 := congr_arg Subtype.val hs
    have hkill : ∀ (a : Fin 3) (x : K), ¬ π.B a ≤ E.1 → chartSectPred π a D x →
        chartSectPred π a (D - Finsupp.single E 1) x := fun a x hnot hx =>
      hx.imp id fun h D' hBa' => by
        have hne : D' ≠ E := fun hEq => hnot (hEq ▸ hBa')
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]
        exact h D' hBa'
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.1
      rw [← hx]; change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
      by_cases h0 : π.B 0 ≤ E.1
      · have h0' := htoL0 h0 s; rw [hsL, ← hx] at h0'
        exact ⟨⟨x.1, (hres0_iff 0 h0 x.1.val x.2).mp h0'.symm⟩, rfl⟩
      · exact ⟨⟨x.1, hkill 0 x.1.val h0 x.2⟩, rfl⟩
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
      rw [← hx]; change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
      by_cases h1 : π.B 1 ≤ E.1
      · have h1' := htoL1 h1 s; rw [hsL, ← hx] at h1'
        exact ⟨⟨x.1, (hres0_iff 1 h1 x.1.val x.2).mp h1'.symm⟩, rfl⟩
      · exact ⟨⟨x.1, hkill 1 x.1.val h1 x.2⟩, rfl⟩
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
      rw [← hx]; change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
      by_cases h2 : π.B 2 ≤ E.1
      · have h2' := htoL2 h2 s; rw [hsL, ← hx] at h2'
        exact ⟨⟨x.1, (hres0_iff 2 h2 x.1.val x.2).mp h2'.symm⟩, rfl⟩
      · exact ⟨⟨x.1, hkill 2 x.1.val h2 x.2⟩, rfl⟩
  have htoRR_surj : Function.Surjective toRR := by
    intro f
    have hchart_lift := fun a hBa => smooth_chart_lift_of_rrSpace π E hsmooth e he_len hnotE f a hBa
    have hdiff_mem : ∀ {a b : Fin 3} (ha : π.B a ≤ E.1) (hb : π.B b ≤ E.1)
        (xa xb : K) (hxa : chartSectPred π a D xa) (hxb : chartSectPred π b D xb)
        (hra : IsLocalRing.residue E.1 ⟨xa, hmemE a ha xa hxa⟩ = f.1)
        (hrb : IsLocalRing.residue E.1 ⟨xb, hmemE b hb xb hxb⟩ = f.1),
        xb - xa = 0 ∨ ∀ D', (π.B a ≤ D'.1 ∧ π.B b ≤ D'.1) → -(D - Finsupp.single E (1 : ℤ)) D' ≤ S.ordVal D' (xb - xa) :=
      fun ha hb xa xb hxa hxb hra hrb => by
        by_cases hd0 : xb - xa = 0
        · exact Or.inl hd0
        · right; intro D' ⟨hDa, hDb⟩
          by_cases hDE : D' = E
          · subst hDE
            have hres_sub : IsLocalRing.residue D'.1 ⟨xb - xa, D'.1.sub_mem (hmemE _ hb xb hxb) (hmemE _ ha xa hxa)⟩ = 0 := by
              have := map_sub (IsLocalRing.residue D'.1) ⟨xb, hmemE _ hb xb hxb⟩ ⟨xa, hmemE _ ha xa hxa⟩
              rw [hrb, hra, sub_self] at this; exact this
            have hpos := (ordVal_pos_iff_res_zero S D' hd0).mpr ⟨_, hres_sub⟩
            rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0]; omega
          · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hDE, sub_zero]
            have hordb : xb = 0 ∨ -D D' ≤ S.ordVal D' xb := hxb.imp id fun h => h D' hDb
            have horda : xa = 0 ∨ -D D' ≤ S.ordVal D' xa := hxa.imp id fun h => h D' hDa
            by_cases hbz : xb = 0
            · rw [hbz, zero_sub, SurfaceCanonical7000.ordVal_neg]; exact horda.resolve_left (by simpa [hbz] using hd0)
            · by_cases haz : xa = 0
              · rw [haz, sub_zero]; exact hordb.resolve_left hbz
              · rw [sub_eq_add_neg]
                exact le_trans (le_min (hordb.resolve_left hbz) (by rw [SurfaceCanonical7000.ordVal_neg]; exact horda.resolve_left haz))
                  (ordVal_add_ge_min S D' hbz (neg_ne_zero.mpr haz) (by rwa [← sub_eq_add_neg]))
    let q0 : (QSheaf π E D).M0 :=
      if h0 : π.B 0 ≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 0 h0).choose⟩, (hchart_lift 0 h0).choose_spec.choose⟩ else 0
    let q1 : (QSheaf π E D).M1 :=
      if h1 : π.B 1 ≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 1 h1).choose⟩, (hchart_lift 1 h1).choose_spec.choose⟩ else 0
    let q2 : (QSheaf π E D).M2 :=
      if h2 : π.B 2 ≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 2 h2).choose⟩, (hchart_lift 2 h2).choose_spec.choose⟩ else 0
    have hglue : P2Coh.d0 (QSheaf π E D) (q0, q1, q2) = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (QSheaf π E D).r1_01 q1 - (QSheaf π E D).r0_01 q0 = 0; rw [sub_eq_zero]
        by_cases h0 : π.B 0 ≤ E.1
        · by_cases h1 : π.B 1 ≤ E.1
          · simp only [q0, q1, h0, h1, ↓reduceDIte]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            rw [Submodule.Quotient.eq]
            exact ⟨⟨⟨(hchart_lift 1 h1).choose - (hchart_lift 0 h0).choose⟩,
              hdiff_mem h0 h1 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 1 h1).choose_spec.choose
                (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
                (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub01 : ∀ q : (QSheaf π E D).M01, q = 0 := fun q => by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD1⟩ => ?_⟩, rfl⟩
              have hne : D' ≠ E := fun hEq => h1 (hEq ▸ hD1)
              rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD1⟩
            exact (hsub01 _).trans (hsub01 _).symm
        · have hsub01 : ∀ q : (QSheaf π E D).M01, q = 0 := fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD1⟩ => ?_⟩, rfl⟩
            have hne : D' ≠ E := fun hEq => h0 (hEq ▸ hD0)
            rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD1⟩
          exact (hsub01 _).trans (hsub01 _).symm
      · change (QSheaf π E D).r2_02 q2 - (QSheaf π E D).r0_02 q0 = 0; rw [sub_eq_zero]
        by_cases h0 : π.B 0 ≤ E.1
        · by_cases h2 : π.B 2 ≤ E.1
          · simp only [q0, q2, h0, h2, ↓reduceDIte]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            rw [Submodule.Quotient.eq]
            exact ⟨⟨⟨(hchart_lift 2 h2).choose - (hchart_lift 0 h0).choose⟩,
              hdiff_mem h0 h2 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
                (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
                (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub02 : ∀ q : (QSheaf π E D).M02, q = 0 := fun q => by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD2⟩ => ?_⟩, rfl⟩
              have hne : D' ≠ E := fun hEq => h2 (hEq ▸ hD2)
              rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD2⟩
            exact (hsub02 _).trans (hsub02 _).symm
        · have hsub02 : ∀ q : (QSheaf π E D).M02, q = 0 := fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD2⟩ => ?_⟩, rfl⟩
            have hne : D' ≠ E := fun hEq => h0 (hEq ▸ hD0)
            rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD2⟩
          exact (hsub02 _).trans (hsub02 _).symm
      · change (QSheaf π E D).r2_12 q2 - (QSheaf π E D).r1_12 q1 = 0; rw [sub_eq_zero]
        by_cases h1 : π.B 1 ≤ E.1
        · by_cases h2 : π.B 2 ≤ E.1
          · simp only [q1, q2, h1, h2, ↓reduceDIte]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            rw [Submodule.Quotient.eq]
            exact ⟨⟨⟨(hchart_lift 2 h2).choose - (hchart_lift 1 h1).choose⟩,
              hdiff_mem h1 h2 _ _ (hchart_lift 1 h1).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
                (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
                (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub12 : ∀ q : (QSheaf π E D).M12, q = 0 := fun q => by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD1, hD2⟩ => ?_⟩, rfl⟩
              have hne : D' ≠ E := fun hEq => h2 (hEq ▸ hD2)
              rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD1, hD2⟩
            exact (hsub12 _).trans (hsub12 _).symm
        · have hsub12 : ∀ q : (QSheaf π E D).M12, q = 0 := fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD1, hD2⟩ => ?_⟩, rfl⟩
            have hne : D' ≠ E := fun hEq => h1 (hEq ▸ hD1)
            rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD1, hD2⟩
          exact (hsub12 _).trans (hsub12 _).symm
    refine ⟨⟨(q0, q1, q2), LinearMap.mem_ker.mpr hglue⟩, Subtype.ext ?_⟩
    rcases hcovE with h0 | h1 | h2
    · change toL ⟨(q0, q1, q2), _⟩ = f.1
      rw [htoL0 h0]; simp only [q0, h0, ↓reduceDIte]
      exact (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
    · change toL ⟨(q0, q1, q2), _⟩ = f.1
      rw [htoL1 h1]; simp only [q1, h1, ↓reduceDIte]
      exact (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
    · change toL ⟨(q0, q1, q2), _⟩ = f.1
      rw [htoL2 h2]; simp only [q2, h2, ↓reduceDIte]
      exact (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec
  refine ⟨LinearEquiv.ofBijective toRR ⟨htoRR_inj, htoRR_surj⟩, fun g => ?_⟩
  rcases hcovE with h0 | h1 | h2
  · exact (htoL0 h0 _).trans rfl
  · exact (htoL1 h1 _).trans rfl
  · exact (htoL2 h2 _).trans rfl

/-- Exact Euler characteristic of `O_E = QSheaf π E 0` on any smooth curve `E`:
`χ(QSheaf π E 0) = 1 - g(E)`! -/
theorem chi_QSheaf_zero_eq_one_sub_genus {S : SmoothProjSurface C K} (π : P2Projection S)
    (E : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)] :
    P2Coh.chi (QSheaf π E 0) = 1 - (CurveRR7000.genus C (IsLocalRing.ResidueField E.1) : ℤ) := by
  obtain ⟨e, _, he_len⟩ := SmoothAdjunction7000.smooth_place_bijection S E hsmooth
  obtain ⟨a, hBaE⟩ := π.cover_primeDiv E
  obtain ⟨m₀, hm₀⟩ := exists_serre_vanishing_QSheaf π E 0
  let d : ℤ := inter S (π.hyperplaneDiv 0) (Finsupp.single E 1)
  have hd_pos : 0 < d := π.inter_hyperplaneDiv_primeDiv_pos E
  let m : ℕ := max m₀ (2 * CurveRR7000.genus C (IsLocalRing.ResidueField E.1) + 1)
  have hm_ge : m₀ ≤ m := le_max_left _ _
  obtain ⟨hH1_0, hH2_0⟩ := hm₀ m hm_ge
  rw [zero_add] at hH1_0 hH2_0
  have hlin : (m : ℤ) • π.hyperplaneDiv a = (m : ℤ) • π.hyperplaneDiv 0 +
      S.principalDiv ((π.y a / π.y 0) ^ m) := by
    have h1 := π.hyperplaneDiv_eq_add_principalDiv 0 a
    have hpow : S.principalDiv ((π.y a / π.y 0) ^ m) = (m : ℤ) • S.principalDiv (π.y a / π.y 0) := by
      ext D'
      rw [S.principalDiv_apply (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))),
        ordVal_pow S D' (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)) m,
        Finsupp.smul_apply, S.principalDiv_apply (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)), smul_eq_mul]
    rw [h1, smul_add, hpow]
  let eShift := mulIsoQSheaf π E ((m : ℤ) • π.hyperplaneDiv 0) (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)))
  have hH1_a : Subsingleton (P2Coh.H1 (QSheaf π E ((m : ℤ) • π.hyperplaneDiv a))) := by
    rw [hlin]; exact eShift.H1_equiv.toEquiv.subsingleton_congr.mpr hH1_0
  have hH2_a : Subsingleton (P2Coh.H2 (QSheaf π E ((m : ℤ) • π.hyperplaneDiv a))) := by
    rw [hlin]; exact eShift.H2_equiv.toEquiv.subsingleton_congr.mpr hH2_0
  have hnotE : E ∉ ((m : ℤ) • π.hyperplaneDiv a).support := by
    rw [Finsupp.notMem_support_iff, Finsupp.smul_apply, (π.hyperplaneDiv_eq_zero_iff a E).mpr hBaE, smul_zero]
  obtain ⟨Φ, _⟩ := H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
  let Δ := restrictDiv S E e ((m : ℤ) • π.hyperplaneDiv a)
  have hdegΔ : CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ = (m : ℤ) * d := by
    rw [deg_restrictDiv S E e hnotE, hlin, map_add, LinearMap.add_apply,
      inter_principalDiv_left S _, add_zero, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have hrr := CurveRR7000.riemannRoch C (IsLocalRing.ResidueField E.1) Δ
  have hKsub_neg : CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
      (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ) < 0 := by
    rw [CurveRR7000.Divisor.deg_sub, CurveRR7000.deg_canonicalDiv C (IsLocalRing.ResidueField E.1), hdegΔ]
    have hm_gt : (2 * CurveRR7000.genus C (IsLocalRing.ResidueField E.1) + 1 : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast le_max_right m₀ _
    nlinarith
  have hrrK0 : CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1)
      (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ) = 0 :=
    CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C (IsLocalRing.ResidueField E.1) hKsub_neg
  have hfin0 : (Module.finrank C (P2Coh.H0 (QSheaf π E ((m : ℤ) • π.hyperplaneDiv a))) : ℤ) =
      (m : ℤ) * d + 1 - (CurveRR7000.genus C (IsLocalRing.ResidueField E.1) : ℤ) := by
    rw [Φ.finrank_eq]
    change (CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1) Δ : ℤ) = _
    rw [hrrK0, hdegΔ] at hrr; omega
  have hchi_a : P2Coh.chi (QSheaf π E ((m : ℤ) • π.hyperplaneDiv a)) =
      (m : ℤ) * d + 1 - (CurveRR7000.genus C (IsLocalRing.ResidueField E.1) : ℤ) := by
    unfold P2Coh.chi
    rw [Module.finrank_zero_of_subsingleton (M := P2Coh.H1 _),
      Module.finrank_zero_of_subsingleton (M := P2Coh.H2 _), hfin0]; omega
  have hchi_step := chi_QSheaf_add π E 0 ((m : ℤ) • π.hyperplaneDiv a)
  rw [zero_add, hlin, map_add, LinearMap.add_apply, inter_principalDiv_left S _, add_zero,
    map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hchi_step
  rw [← hlin] at hchi_step
  linarith

/-- Whenever `(M - D) · H₀ < 0` (where `M` is the Laurent-duality divisor of `π`),
`H²(OSheaf π D) = 0`! -/
lemma subsingleton_H2_OSheaf_of_dual_inter_neg {S : SmoothProjSurface C K} (π : P2Projection S)
    {M D : S.Div} (hM : ∀ E : S.Div, Module.finrank C (P2Coh.H2 (OSheaf π E)) ≤ Module.finrank C (divSpace S (M - E)))
    (hneg : inter S (M - D) (π.hyperplaneDiv 0) < 0) :
    Subsingleton (P2Coh.H2 (OSheaf π D)) := by
  have hbot : divSpace S (M - D) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    by_contra hf0
    have heff : ∀ D', 0 ≤ (M - D + S.principalDiv f) D' := fun D' => by
      have hord := (mem_divSpace_iff.mp hf).resolve_left hf0 D'
      rw [Finsupp.add_apply, S.principalDiv_apply hf0]; omega
    have hnn := effective_inter_hyperplane_nonneg π heff
    rw [map_add, LinearMap.add_apply, inter_principalDiv_left S f, add_zero] at hnn
    omega
  have hfin0 : Module.finrank C (P2Coh.H2 (OSheaf π D)) = 0 := by
    have hle := hM D; rw [hbot, finrank_bot] at hle; omega
  have : FiniteDimensional C (P2Coh.H2 (OSheaf π D)) := P2CechCore7000.finiteDimensional_H2 _
  exact Module.finrank_zero_iff.mp hfin0

/-- **Castelnuovo Inductive `H¹`-Vanishing & Restriction Surjectivity on a Smooth Rational `(-1)`-Curve**:
Given a smooth curve `E` with `E² = -1` and `genus(E) = 0` (`(K_S + E) · E = -2`), and a base divisor
`D` with `H¹(OSheaf π D) = 0`, `H²(OSheaf π (D + r • E)) = 0` for all `r ≤ k` (`k = (D · E).toNat`,
`0 ≤ D · E`), we have for ALL `r ≤ k`:
1. `Subsingleton (P2Coh.H1 (OSheaf π (D + (r : ℤ) • E)))`, and
2. `P2Coh.H0_map (cokerProj (incDivHom π (D + (r : ℤ) • E) E))` is SURJECTIVE for `1 ≤ r ≤ k`! -/
theorem castelnuovo_inductive_vanishing {S : SmoothProjSurface C K} (π : P2Projection S)
    (E : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S E)
    (hE2 : inter S (Finsupp.single E 1) (Finsupp.single E 1) = -1)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (hg0 : CurveRR7000.genus C (IsLocalRing.ResidueField E.1) = 0)
    (D : S.Div) (k : ℕ) (hk : inter S D (Finsupp.single E 1) = (k : ℤ))
    (hH1_base : Subsingleton (P2Coh.H1 (OSheaf π D)))
    (hH2_all : ∀ r : ℕ, r ≤ k → Subsingleton (P2Coh.H2 (OSheaf π (D + (r : ℤ) • Finsupp.single E 1)))) :
    (∀ r : ℕ, r ≤ k → Subsingleton (P2Coh.H1 (OSheaf π (D + (r : ℤ) • Finsupp.single E 1)))) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ k →
      Function.Surjective (P2Coh.H0_map (cokerProj (incDivHom π (D + (r : ℤ) • Finsupp.single E 1) E)))) := by
  obtain ⟨e, _, he_len⟩ := SmoothAdjunction7000.smooth_place_bijection S E hsmooth
  have hchi0 : P2Coh.chi (QSheaf π E 0) = 1 := by
    rw [chi_QSheaf_zero_eq_one_sub_genus π E hsmooth, hg0]; simp
  -- Step A: For every `r ≤ k`, `H¹(QSheaf π E (D + r • E)) = 0`!
  have hH1_Q : ∀ r : ℕ, r ≤ k →
      Subsingleton (P2Coh.H1 (QSheaf π E (D + (r : ℤ) • Finsupp.single E 1))) := by
    intro r hr
    let Dr := D + (r : ℤ) • Finsupp.single E 1
    let sesR := sesOfInj (incDivHom π Dr E)
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M0 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M1 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M2 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M01 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M02 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M12 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M012 => w.1) h))
    have hH2_Q : Subsingleton (P2Coh.H2 (QSheaf π E Dr)) := ⟨fun q₁ q₂ => by
      obtain ⟨a₁, rfl⟩ := P2Coh.H2_π_surj sesR q₁
      obtain ⟨a₂, rfl⟩ := P2Coh.H2_π_surj sesR q₂
      rw [(hH2_all r hr).elim a₁ a₂]⟩
    -- Shift `Dr` away from `E` using `exists_ordVal_eq_one S E`:
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := SurfaceInter7000.exists_ordVal_eq_one S E
    let g : K := ϖ ^ (-Dr E)
    have hg_ne0 : g ≠ 0 := zpow_ne_zero _ hϖ0
    have hnotE : E ∉ (Dr + S.principalDiv g).support := by
      rw [Finsupp.notMem_support_iff, Finsupp.add_apply, S.principalDiv_apply hg_ne0,
        ordVal_zpow_S S E hϖ0 (-Dr E), hϖ1]; ring
    let eShift := mulIsoQSheaf π E Dr hg_ne0
    obtain ⟨Φ, _⟩ := H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
    let Δ := restrictDiv S E e (Dr + S.principalDiv g)
    have hdegΔ : CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ = (k : ℤ) - (r : ℤ) := by
      rw [deg_restrictDiv S E e hnotE, map_add, LinearMap.add_apply, inter_principalDiv_left S g, add_zero]
      dsimp only [Dr]
      rw [map_add, LinearMap.add_apply, hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hE2]; ring
    have hrr := CurveRR7000.riemannRoch C (IsLocalRing.ResidueField E.1) Δ
    have hKsub_neg : CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
        (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ) < 0 := by
      rw [CurveRR7000.Divisor.deg_sub, CurveRR7000.deg_canonicalDiv C (IsLocalRing.ResidueField E.1), hg0, hdegΔ]; omega
    have hrrK0 : CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1)
        (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ) = 0 :=
      CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C (IsLocalRing.ResidueField E.1) hKsub_neg
    have hh0 : (Module.finrank C (P2Coh.H0 (QSheaf π E Dr)) : ℤ) = (k : ℤ) - (r : ℤ) + 1 := by
      rw [← eShift.H0_equiv.finrank_eq, Φ.finrank_eq]
      change (CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1) Δ : ℤ) = _
      rw [hrrK0, hdegΔ, hg0] at hrr; omega
    have hchi_Dr : P2Coh.chi (QSheaf π E Dr) = (k : ℤ) - (r : ℤ) + 1 := by
      have hadd := chi_QSheaf_add π E 0 Dr
      rw [zero_add, hchi0] at hadd
      have hinter : inter S Dr (Finsupp.single E 1) = (k : ℤ) - (r : ℤ) := by
        dsimp only [Dr]
        rw [map_add, LinearMap.add_apply, hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hE2]; ring
      linarith
    have hfin1 : Module.finrank C (P2Coh.H1 (QSheaf π E Dr)) = 0 := by
      unfold P2Coh.chi at hchi_Dr
      rw [Module.finrank_zero_of_subsingleton (M := P2Coh.H2 (QSheaf π E Dr)), hh0] at hchi_Dr
      omega
    have : FiniteDimensional C (P2Coh.H1 (QSheaf π E Dr)) := P2CechCore7000.finiteDimensional_H1 _
    exact Module.finrank_zero_iff.mp hfin1
  -- Step B: Induction on `r ≤ k` for `Subsingleton (H¹(OSheaf π (D + r • E)))`!
  have hH1_O : ∀ r : ℕ, r ≤ k →
      Subsingleton (P2Coh.H1 (OSheaf π (D + (r : ℤ) • Finsupp.single E 1))) := by
    intro r; induction r with
    | zero => intro _; simpa using hH1_base
    | succ m ih =>
      intro hmk
      have hm_le : m ≤ k := Nat.le_of_succ_le hmk
      have hprev := ih hm_le
      have hQ := hH1_Q (m + 1) hmk
      let Dsucc := D + ((m + 1 : ℕ) : ℤ) • Finsupp.single E 1
      have hsub_eq : Dsucc - Finsupp.single E 1 = D + (m : ℤ) • Finsupp.single E 1 := by
        dsimp only [Dsucc]; push_cast; rw [add_smul, one_smul]; abel
      let sesM := sesOfInj (incDivHom π Dsucc E)
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M0 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M1 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M2 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M01 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M02 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M12 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dsucc).M012 => w.1) h))
      refine ⟨fun q₁ q₂ => ?_⟩
      suffices h0 : ∀ q : P2Coh.H1 (OSheaf π Dsucc), q = 0 by rw [h0 q₁, h0 q₂]
      intro q
      have hker : q ∈ LinearMap.ker (P2Coh.H1_map sesM.π) := by
        rw [LinearMap.mem_ker]; exact hQ.elim _ 0
      rw [P2Coh.exact_H1B sesM] at hker
      obtain ⟨a, rfl⟩ := hker
      have hsub_prev : Subsingleton (P2Coh.H1 (OSheaf π (Dsucc - Finsupp.single E 1))) := by
        rw [hsub_eq]; exact hprev
      rw [hsub_prev.elim a 0, map_zero]
  refine ⟨hH1_O, fun r hr1 hrk => ?_⟩
  let Dr := D + (r : ℤ) • Finsupp.single E 1
  have hsub_eq : Dr - Finsupp.single E 1 = D + ((r - 1 : ℕ) : ℤ) • Finsupp.single E 1 := by
    dsimp only [Dr]
    have h1 : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
    rw [h1, add_smul, one_smul]; abel
  let sesR := sesOfInj (incDivHom π Dr E)
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M0 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M1 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M2 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M01 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M02 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M12 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π Dr).M012 => w.1) h))
  have hprev_sub : Subsingleton (P2Coh.H1 (OSheaf π (Dr - Finsupp.single E 1))) := by
    rw [hsub_eq]; exact hH1_O (r - 1) (by omega)
  intro z
  have hker : z ∈ LinearMap.ker (P2Coh.delta0 sesR) := by
    rw [LinearMap.mem_ker]; exact hprev_sub.elim _ 0
  rw [P2Coh.exact_H0D sesR] at hker
  exact hker

end SmoothCurveQSheaf

end

end SerreVanish7000
