import ProximityPrize.SubmissionLower.Final50Price
import ProximityPrize.SubmissionLower.Low48BentSupport

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

namespace Final50SharedPrice

open K1_13 (Shape)
open Final50Price (BentCap addBent bentIntegral)
open Low48BentLattice (Chamber)

private def δ (v : BentCap) (g : BentCap → ℤ) (x : BentCap) : ℤ :=
  g (addBent x v) - g x

private structure LinForm where
  fn : BentCap → ℤ
  add_map : ∀ x y : BentCap, fn (addBent x y) = fn x + fn y
  zero_map : fn (⟨0,0,0⟩, 0) = 0

private def fB : LinForm := ⟨fun x => (x.1.b : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fT : LinForm := ⟨fun x => (x.1.t : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fH : LinForm := ⟨fun x => (x.2 : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fU : LinForm := ⟨fun x => (x.1.b : ℤ) - (x.1.j : ℤ), fun _ _ => by simp [addBent, Shape.plus]; ring, by simp⟩
private def fV : LinForm := ⟨fun x => (x.1.j : ℤ) - 3 * (x.1.t : ℤ), fun _ _ => by simp [addBent, Shape.plus]; ring, by simp⟩
private def fW : LinForm := ⟨fun x => (x.1.t : ℤ) - 2 * (x.2 : ℤ), fun _ _ => by simp [addBent, Shape.plus]; ring, by simp⟩

private def perm4 (L1 L2 L3 L4 : LinForm) (p r s t : BentCap) : ℤ :=
  let a1 := L1.fn p; let b1 := L1.fn r; let c1 := L1.fn s; let d1 := L1.fn t
  let a2 := L2.fn p; let b2 := L2.fn r; let c2 := L2.fn s; let d2 := L2.fn t
  let a3 := L3.fn p; let b3 := L3.fn r; let c3 := L3.fn s; let d3 := L3.fn t
  let a4 := L4.fn p; let b4 := L4.fn r; let c4 := L4.fn s; let d4 := L4.fn t
  a1 * (b2 * (c3 * d4 + d3 * c4) + c2 * (b3 * d4 + d3 * b4) + d2 * (b3 * c4 + c3 * b4)) +
  b1 * (a2 * (c3 * d4 + d3 * c4) + c2 * (a3 * d4 + d3 * a4) + d2 * (a3 * c4 + c3 * a4)) +
  c1 * (a2 * (b3 * d4 + d3 * b4) + b2 * (a3 * d4 + d3 * a4) + d2 * (a3 * b4 + b3 * a4)) +
  d1 * (a2 * (b3 * c4 + c3 * b4) + b2 * (a3 * c4 + c3 * a4) + c2 * (a3 * b4 + b3 * a4))

private def cB (p r s t : BentCap) : ℤ :=
  (4160 : ℤ) * perm4 fH fH fH fH p r s t
  + (8320 : ℤ) * perm4 fW fH fH fH p r s t
  + (5760 : ℤ) * perm4 fW fW fH fH p r s t
  + (1440 : ℤ) * perm4 fW fW fW fH p r s t
  + (2560 : ℤ) * perm4 fV fH fH fH p r s t
  + (3840 : ℤ) * perm4 fV fW fH fH p r s t
  + (1440 : ℤ) * perm4 fV fW fW fH p r s t
  + (480 : ℤ) * perm4 fV fV fH fH p r s t
  + (480 : ℤ) * perm4 fV fV fW fH p r s t

private def cJ (p r s t : BentCap) : ℤ :=
  (7040 : ℤ) * perm4 fH fH fH fH p r s t
  + (14080 : ℤ) * perm4 fW fH fH fH p r s t
  + (8880 : ℤ) * perm4 fW fW fH fH p r s t
  + (1680 : ℤ) * perm4 fW fW fW fH p r s t
  + (3520 : ℤ) * perm4 fV fH fH fH p r s t
  + (5280 : ℤ) * perm4 fV fW fH fH p r s t
  + (1680 : ℤ) * perm4 fV fW fW fH p r s t
  + (240 : ℤ) * perm4 fV fV fH fH p r s t
  + (240 : ℤ) * perm4 fV fV fW fH p r s t
  + (2560 : ℤ) * perm4 fU fH fH fH p r s t
  + (3840 : ℤ) * perm4 fU fW fH fH p r s t
  + (1440 : ℤ) * perm4 fU fW fW fH p r s t
  + (960 : ℤ) * perm4 fU fV fH fH p r s t
  + (960 : ℤ) * perm4 fU fV fW fH p r s t

end Final50SharedPrice
