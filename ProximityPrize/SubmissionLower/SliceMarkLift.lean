-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.SliceParameterRing
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_4_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g : ℕ}
abbrev rootEquation (R : PrimitiveRoot C₀ J g) := R.equation.map (insertX C₀)
instance (R : PrimitiveRoot C₀ J g) : Fact (Irreducible (rootEquation (C₀ := C₀) R)) := ⟨R.irreducible⟩
abbrev RootField (R : PrimitiveRoot C₀ J g) := AdjoinRoot (rootEquation (C₀ := C₀) R)
def generic (R : PrimitiveRoot C₀ J g) : RootAmbient →+* RootField (C₀ := C₀) R :=
  (AdjoinRoot.mk (rootEquation (C₀ := C₀) R)).comp (genericRootMap C₀)
def seedInRoot (R : PrimitiveRoot C₀ J g) : ConstantSeedField C₀ →+* RootField (C₀ := C₀) R :=
  (AdjoinRoot.of (rootEquation (C₀ := C₀) R)).comp (insertConstant C₀)
structure MarkLift (R : PrimitiveRoot C₀ J g) (z : K) (S : (Polynomial K)) where
  V : ValuationSubring (RootField (C₀ := C₀) R)
  ambient : RootAmbient →+* V
  generic_eq : V.toSubring.subtype.comp ambient = generic (C₀ := C₀) R
  marked_eq : (IsLocalRing.residue V).comp ambient =
    ((IsLocalRing.residue V).comp (ambient.comp MvPolynomial.C)).comp (rootMarkHom z S)
def MarkLift.fx {R : PrimitiveRoot C₀ J g} {z : K} {S : (Polynomial K)} (M : MarkLift (C₀ := C₀) R z S) :
    FX →+* M.V :=
  M.ambient.comp MvPolynomial.C
def MarkLift.constant {R : PrimitiveRoot C₀ J g} {z : K} {S : (Polynomial K)} (M : MarkLift (C₀ := C₀) R z S) :
    L →+* M.V :=
  M.fx.comp (algebraMap L FX)
def MarkLift.ConstantResidues {R : PrimitiveRoot C₀ J g} {z : K} {S : (Polynomial K)}
    (M : MarkLift (C₀ := C₀) R z S) : Prop :=
  ∀ (a : ConstantSeedField C₀) (ha : seedInRoot (C₀ := C₀) R a ∈ M.V),
    ∃ c : L, IsLocalRing.residue M.V ⟨seedInRoot (C₀ := C₀) R a, ha⟩ =
      IsLocalRing.residue M.V (M.constant c)
end
end K1_14_2_4_1_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5
noncomputable section
open K1_14 K1_14_2_4_1 MvPolynomial
open scoped TensorProduct
abbrev Base {n : ℕ} (B : Ideal (ChartBaseRing n)) := ChartBaseRing n ⧸ B
abbrev SlopeField (n : ℕ) := FractionRing (ParameterGeometry n)
abbrev ExtendedBase {n : ℕ} (B : Ideal (ChartBaseRing n)) :=
  SlopeField n ⊗[FX] Base B
scoped instance extendedBaseCommRing {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    CommRing (ExtendedBase B) :=
  Algebra.TensorProduct.instCommRing (R := FX) (A := SlopeField n) (B := Base B)
scoped instance extendedBaseCommSemiring {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    CommSemiring (ExtendedBase B) :=
  Algebra.TensorProduct.instCommSemiring (R := FX) (A := SlopeField n) (B := Base B)
def extendBase {n : ℕ} (B : Ideal (ChartBaseRing n)) : Base B →ₐ[FX] ExtendedBase B :=
  Algebra.TensorProduct.includeRight
def parameterEval {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    MvPolynomial (Fin n) (SlopeField n) →ₐ[SlopeField n] ExtendedBase B :=
  MvPolynomial.aeval (R := SlopeField n) (S₁ := ExtendedBase B)
    (fun i : Fin n => extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
def parameterDegreeLE {n : ℕ} (B : Ideal (ChartBaseRing n)) (d : ℕ) :
    Submodule (SlopeField n) (ExtendedBase B) :=
  (restrictTotalDegree (Fin n) (SlopeField n) d).map (parameterEval B).toLinearMap
def genericLinear {n : ℕ} (B : Ideal (ChartBaseRing n)) : ExtendedBase B :=
  ∑ i : Fin n, (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) •
    extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i)))
variable {F A : Type} [Field F] [CommRing A] [Algebra F A]
def powerSpan (a : A) (W : Submodule F A) : ℕ → Submodule F A
  | 0 => W
  | k + 1 => W ⊔ (powerSpan a W k).map (LinearMap.mulLeft F a)
instance (a : A) (W : Submodule F A) [Module.Finite F W] (k : ℕ) :
    Module.Finite F (powerSpan a W k) := by
  induction k with
  | zero => exact ‹Module.Finite F W›
  | succ k ih =>
    let := ih
    change Module.Finite F ↥(W ⊔ (powerSpan a W k).map (LinearMap.mulLeft F a))
    infer_instance
instance {n : ℕ} (B : Ideal (ChartBaseRing n)) (d : ℕ) :
    Module.Finite (SlopeField n) (parameterDegreeLE B d) := by
  unfold parameterDegreeLE
  infer_instance
end
end K1_14_2_4_1_5
end
end
