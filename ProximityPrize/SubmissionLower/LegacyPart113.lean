-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace K1
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open ieG
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K:=Native.K
abbrev I:=Native.I
abbrev node:=IRSProfile.domain
abbrev p:=Native.p
def twist:K →+* K:=frobenius K p
end
end K1
namespace dZV
set_option autoImplicit true
noncomputable section
open Polynomial K1
open scoped BigOperators
abbrev lEy:=AlgebraicClosure K
abbrev embed:=algebraMap K lEy
abbrev extend(S:(Polynomial K)):=S.map embed
abbrev Row(n:ℕ):=MvPolynomial (Fin n) (Polynomial lEy)
def jet(S:(Polynomial lEy)){n:ℕ}(i:Fin n):(Polynomial lEy):=hasseDeriv i.val S
def j4k{n:ℕ}(P:Row n)(S:(Polynomial lEy)):(Polynomial lEy):=
 MvPolynomial.eval (jet S) P
def lEA{n:ℕ}(P:Row n)(S:(Polynomial lEy)):Row n:=
 MvPolynomial.eval₂ MvPolynomial.C (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P
def dZZ{n:ℕ}(P:Row n)(S:(Polynomial lEy))(d:ℕ):Prop:=
 ∀m∈(lEA P S).support,d≤ m.sum (fun _ a=>a)
end
end dZV
section
section Merged_PortFoundation
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
abbrev K:=ieG.Native.K
abbrev Node:=ieG.Native.I
abbrev node:=ProximityPrize.Benchmark.IRSProfile.domain
abbrev k:ℕ:=131072
abbrev close(A:ℕ) (w:Node→K):=ReedSolomon.closePolynomialSet node w k A
def ieM(A cap:ℕ):Prop:=
 ∀w:Node→K,(close A w).Finite∧(close A w).ncard≤cap
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P0
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open ieG
open ProximityPrize.Benchmark
open scoped BigOperators NNReal
abbrev K:=Native.K
abbrev I:=Native.I
abbrev dNw:=Fin 2→I→K
abbrev node:=IRSProfile.domain
abbrev p:=Native.p
abbrev k:ℕ:=131072
def twist:K →+* K:=frobenius K p
def lEz(a₀ a₁:(Polynomial K)):ℕ:=max a₀.natDegree a₁.natDegree
end
end P0
end
end Merged_PortFoundation
end
