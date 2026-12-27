import ProximityPrize.SubmissionLower.DoubleBand
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneDepth (a p r : ℤ) :=
  let q := a-p
  80*(r + 1)*(r + 2)*(6*p*q - 2*p*r + 6*p + 2*q*r - r^2 + r)

def arcDepth (a w r : ℤ) :=
  let q := 2*a-w+2
  (-(r + 2)*(r + 4)*(5*q*r^2 - 20*q*r*w + 10*q*r - 30*q*w + 4*r^3 - 5*r^2*w + 21*r^2 - 10*r*w + 22*r))

theorem zoneDepth_eq (ha : 2*p+r≤a) (hr : r≤p) :
    960*(Hinge.band a p r faceDepth:ℤ) = zoneDepth a p r := by
  refine cross_section (zoneDepth a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDepth] <;> ring
  · simp [zoneDepth] <;> ring
  intro d b hd
  rw [innerDepth _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneDepth
  ring

theorem arcDepth_eq (ha : 2*p+r≤a) (hr : r≤p) :
    960*(Hinge.band a p r faceDepth:ℤ) =
      arcDepth a (2*p+r:ℕ) r - arcDepth a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneDepth_eq ha hr]
  push_cast
  unfold zoneDepth arcDepth
  ring

def fastDepth (a w z p : ℕ) :=
  Clipped.partC a w z - removed w p (arcDepth a w) 960

theorem fastDepth_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    depth a w z p=fastDepth a w z p := by
  have he (p : ℕ) : depth a w z p = agg a w z p faceDepth := by
    rfl
  rw [he,layer_count hp hk hw hf.tall faceDepth (arcDepth a w) 960 (by decide) ?_,
    ←he,(core_depth a w z),hf.partC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcDepth_eq (by omega) (by omega)

end Aster71.DoubleCut
end
end
