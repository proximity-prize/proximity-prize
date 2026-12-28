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
def zonePoles (a p r : ℤ) :=
  let q := a-p
  96*(r + 1)*(r + 2)*(10*q^3 - 10*q^2*r + 30*q^2 + 5*q*r^2 - 15*q*r + 20*q - r^3 + 3*r^2 - 2*r)

def arcPoles (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(20*q^3*r + 30*q^3 + 15*q^2*r^2 + 30*q^2*r + 12*q*r^3 + 63*q*r^2 - 14*q*r - 120*q + 2*r^4 + 12*r^3 - 8*r^2 - 48*r)

theorem zonePoles_eq (ha : 2*p+r≤a) (hr : r≤p) :
    11520*(Hinge.band a p r facePoles:ℤ) = zonePoles a p r := by
  refine cross_section (zonePoles a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zonePoles] <;> ring
  · simp [zonePoles] <;> ring
  intro d b hd
  rw [show (11520:ℤ)=1920*6 by rfl,mul_assoc,innerPoles _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zonePoles
  ring

theorem arcPoles_eq (ha : 2*p+r≤a) (hr : r≤p) :
    11520*(Hinge.band a p r facePoles:ℤ) =
      arcPoles a (2*p+r:ℕ) r - arcPoles a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zonePoles_eq ha hr]
  push_cast
  unfold zonePoles arcPoles
  ring

def fastPoles (a w z p : ℕ) :=
  Clipped.extraC a w z - removed w p (arcPoles a w) 11520

theorem fastPoles_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    poles a w z p=fastPoles a w z p := by
  have he (p : ℕ) : poles a w z p = agg a w z p facePoles := by
    rfl
  rw [he,layer_count hp hk hw hf.tall facePoles (arcPoles a w) 11520 (by decide) ?_,
    ←he,(core_poles hf),hf.extraC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcPoles_eq (by omega) (by omega)

end Aster71.DoubleCut
end
end
