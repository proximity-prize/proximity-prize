-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart204

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
structure Post (F : Type*) [Field F] where
  D : F[X]
  α : Polynomial (Polynomial F)
  β : Polynomial (Polynomial F)
structure Works (P : Post F) (w : ℕ) (S t : Finset F) (g : F → F[X]) : Prop where
  nonzero : P.D ≠ 0
  free : IsCoprime P.D (nodes S)
  first : narrow P.α w
  second : narrow P.β w
  clean : ∀ z ∈ t, IsCoprime P.D (P.α.map (evalRingHom z))
  residue : ∀ z ∈ t, P.D ∣ P.α.map (evalRingHom z)*g z - P.β.map (evalRingHom z)
variable {P Q : Post F}
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
def fieldSize73 := (2130706433 : ℕ)^6
end Koala73.Polar
end
end
