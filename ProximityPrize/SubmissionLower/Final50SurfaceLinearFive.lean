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

private def cube (F : ℤ → ℤ → ℤ → ℤ → ℤ) (p q r s t : BentCap) : ℤ :=
  ([p,q,r,s,t].sublists.foldl (fun acc boxes =>
    let x := boxes.foldl addBent (⟨0,0,0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) * F x.1.b x.1.j x.1.t x.2) 0)

def signedFive := cube bentIntegral

private def δ (v : BentCap) (g : BentCap → ℤ) (x : BentCap) : ℤ :=
  g (addBent x v) - g x

private def diff4 (g : BentCap → ℤ) (p r s t : BentCap) : ℤ :=
  δ p (δ r (δ s (δ t g))) (⟨0,0,0⟩, 0)































































private structure LinForm where
  fn : BentCap → ℤ
  add_map : ∀ x y : BentCap, fn (addBent x y) = fn x + fn y
  zero_map : fn (⟨0,0,0⟩, 0) = 0

private def fB : LinForm := ⟨fun x => (x.1.b : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fJ : LinForm := ⟨fun x => (x.1.j : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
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





































private def polyB (x : BentCap) : ℤ :=
  (4160 : ℤ) * (fH.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (8320 : ℤ) * (fW.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (5760 : ℤ) * (fW.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1440 : ℤ) * (fW.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (2560 : ℤ) * (fV.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (3840 : ℤ) * (fV.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1440 : ℤ) * (fV.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (480 : ℤ) * (fV.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (480 : ℤ) * (fV.fn x * fV.fn x * fW.fn x * fH.fn x)

private def polyJ (x : BentCap) : ℤ :=
  (7040 : ℤ) * (fH.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (14080 : ℤ) * (fW.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (8880 : ℤ) * (fW.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1680 : ℤ) * (fW.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (3520 : ℤ) * (fV.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (5280 : ℤ) * (fV.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1680 : ℤ) * (fV.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (240 : ℤ) * (fV.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (240 : ℤ) * (fV.fn x * fV.fn x * fW.fn x * fH.fn x)
  + (2560 : ℤ) * (fU.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (3840 : ℤ) * (fU.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1440 : ℤ) * (fU.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (960 : ℤ) * (fU.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (960 : ℤ) * (fU.fn x * fV.fn x * fW.fn x * fH.fn x)

private def polyT (x : BentCap) : ℤ :=
  (2560 : ℤ) * (fH.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (1280 : ℤ) * (fW.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (4160 : ℤ) * (fV.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (1920 : ℤ) * (fV.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (2400 : ℤ) * (fV.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (960 : ℤ) * (fV.fn x * fV.fn x * fW.fn x * fH.fn x)
  + (240 : ℤ) * (fV.fn x * fV.fn x * fV.fn x * fH.fn x)
  + (640 : ℤ) * (fU.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (960 : ℤ) * (fU.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (480 : ℤ) * (fU.fn x * fV.fn x * fV.fn x * fH.fn x)

private def rem3 (qb qj qt : ℤ) (x : BentCap) : ℤ :=
  (540 * qt^4 + -1200 * qj * qt^3 + 840 * qj^2 * qt^2 + -240 * qj^3 * qt + 1440 * qb * qt^3 + -1440 * qb * qj * qt^2 + 480 * qb * qj^2 * qt) * (fH.fn x)
  + (-480 * qt^3 + 960 * qj * qt^2 + -480 * qj^2 * qt + 240 * qj^3 + -1440 * qb * qt^2 + 960 * qb * qj * qt + -480 * qb * qj^2) * (fH.fn x * fH.fn x)
  + (160 * qt^2 + -320 * qj * qt + -480 * qj^2 + 640 * qb * qt + 640 * qb * qj) * (fH.fn x * fH.fn x * fH.fn x)
  + (2160 * qt^3 + -3600 * qj * qt^2 + 1680 * qj^2 * qt + -240 * qj^3 + 4320 * qb * qt^2 + -2880 * qb * qj * qt + 480 * qb * qj^2) * (fT.fn x * fH.fn x)
  + (-1440 * qt^2 + 1920 * qj * qt + -480 * qj^2 + -2880 * qb * qt + 960 * qb * qj) * (fT.fn x * fH.fn x * fH.fn x)
  + (3240 * qt^2 + -3600 * qj * qt + 840 * qj^2 + 4320 * qb * qt + -1440 * qb * qj) * (fT.fn x * fT.fn x * fH.fn x)
  + (-1200 * qt^3 + 1680 * qj * qt^2 + -720 * qj^2 * qt + -1440 * qb * qt^2 + 960 * qb * qj * qt) * (fJ.fn x * fH.fn x)
  + (960 * qt^2 + -960 * qj * qt + 720 * qj^2 + 960 * qb * qt + -960 * qb * qj) * (fJ.fn x * fH.fn x * fH.fn x)
  + (-3600 * qt^2 + 3360 * qj * qt + -720 * qj^2 + -2880 * qb * qt + 960 * qb * qj) * (fJ.fn x * fT.fn x * fH.fn x)
  + (840 * qt^2 + -720 * qj * qt + 480 * qb * qt) * (fJ.fn x * fJ.fn x * fH.fn x)
  + (1440 * qt^3 + -1440 * qj * qt^2 + 480 * qj^2 * qt) * (fB.fn x * fH.fn x)
  + (-1440 * qt^2 + 960 * qj * qt + -480 * qj^2) * (fB.fn x * fH.fn x * fH.fn x)
  + (4320 * qt^2 + -2880 * qj * qt + 480 * qj^2) * (fB.fn x * fT.fn x * fH.fn x)
  + (-1440 * qt^2 + 960 * qj * qt) * (fB.fn x * fJ.fn x * fH.fn x)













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

private def cT (p r s t : BentCap) : ℤ :=
  (2560 : ℤ) * perm4 fH fH fH fH p r s t
  + (1280 : ℤ) * perm4 fW fH fH fH p r s t
  + (4160 : ℤ) * perm4 fV fH fH fH p r s t
  + (1920 : ℤ) * perm4 fV fW fH fH p r s t
  + (2400 : ℤ) * perm4 fV fV fH fH p r s t
  + (960 : ℤ) * perm4 fV fV fW fH p r s t
  + (240 : ℤ) * perm4 fV fV fV fH p r s t
  + (640 : ℤ) * perm4 fU fH fH fH p r s t
  + (960 : ℤ) * perm4 fU fV fH fH p r s t
  + (480 : ℤ) * perm4 fU fV fV fH p r s t
































































end Final50SharedPrice
