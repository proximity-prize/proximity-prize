import ProximityPrize.SubmissionLower.LegacyPart112
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Data.NNRat.Floor
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.AffineMonoid.UniqueSums

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace K1
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open FrobeniusLocator
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K := Native.K
abbrev I := Native.I
abbrev node := IRSProfile.domain
abbrev p := Native.p
def twist : K →+* K := frobenius K p
end
end K1
end
section
namespace K1_13
noncomputable section
open Polynomial K1
open scoped BigOperators
abbrev Geom := AlgebraicClosure K
abbrev embed := algebraMap K Geom
abbrev extend (S : (Polynomial K)) := S.map embed
abbrev Row (n : ℕ) := MvPolynomial (Fin n) (Polynomial Geom)
def jet (S : (Polynomial Geom)) {n : ℕ} (i : Fin n) : (Polynomial Geom) := hasseDeriv i.val S
def atJet {n : ℕ} (P : Row n) (S : (Polynomial Geom)) : (Polynomial Geom) :=
  MvPolynomial.eval (jet S) P
def shiftJet {n : ℕ} (P : Row n) (S : (Polynomial Geom)) : Row n :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)) P
def OrderAt {n : ℕ} (P : Row n) (S : (Polynomial Geom)) (d : ℕ) : Prop :=
  ∀ m ∈ (shiftJet P S).support, d ≤ m.sum (fun _ a => a)
end
end K1_13
end
end

section
section Merged_PortFoundation
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
abbrev K := FrobeniusLocator.Native.K
abbrev Node := FrobeniusLocator.Native.I
abbrev node := ProximityPrize.Benchmark.IRSProfile.domain
abbrev k : ℕ := 131072
abbrev close (A : ℕ) (w : Node → K) := ReedSolomon.closePolynomialSet node w k A
def ScalarList (A cap : ℕ) : Prop :=
  ∀ w : Node → K, (close A w).Finite ∧ (close A w).ncard ≤ cap
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P0
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open FrobeniusLocator
open ProximityPrize.Benchmark
open scoped BigOperators NNReal
abbrev K := Native.K
abbrev I := Native.I
abbrev Words := Fin 2 → I → K
abbrev node := IRSProfile.domain
abbrev p := Native.p
abbrev k : ℕ := 131072
def twist : K →+* K := frobenius K p
def amplitudeDegree (a₀ a₁ : (Polynomial K)) : ℕ := max a₀.natDegree a₁.natDegree
end
end P0
end
end Merged_PortFoundation
end
