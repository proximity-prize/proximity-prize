-- Pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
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


private theorem nat_div_eq_pl (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq_pl (a b : ℕ) : Nat.mod a b = a % b := rfl

def remPolesNat (a w p : ℕ) : ℕ :=
  let q := Nat.add (Nat.sub (Nat.mul 2 a) w) 2
  let r := Nat.sub (Nat.sub w (Nat.mul 2 p)) 2
  let q2 := Nat.mul q q
  let q3 := Nat.mul q2 q
  let r2 := Nat.mul r r
  let r3 := Nat.mul r2 r
  let pos := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul 20 q3) r)
    (Nat.mul 30 q3))
    (Nat.mul (Nat.mul 15 q2) r2))
    (Nat.mul (Nat.mul 30 q2) r))
    (Nat.mul (Nat.mul 12 q) r3))
    (Nat.mul (Nat.mul 63 q) r2))
    (Nat.mul (Nat.mul 2 r2) r2))
    (Nat.mul 12 r3)
  let neg := Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul 14 q) r)
    (Nat.mul 120 q))
    (Nat.mul 8 r2))
    (Nat.mul 48 r)
  let hi := Nat.mul (Nat.mul (Nat.add r 2) (Nat.add r 4)) (Nat.sub pos neg)
  let lo := cond (Nat.beq (Nat.mod w 2) 0) 0
    (Nat.mul 15 (Nat.sub (Nat.add (Nat.mul 2 q3) 6) (Nat.add (Nat.mul 3 q2) (Nat.mul 11 q))))
  Nat.div (Nat.sub hi lo) 11520

def fastPolesNat (a w z p : ℕ) : ℕ :=
  Nat.sub (Clipped.extraC a w z) (remPolesNat a w p)

theorem remPolesNat_eq (ha : w ≤ a) (hp : 2 * p + 2 ≤ w) :
    remPolesNat a w p = removed w p (arcPoles a w) 11520 := by
  have hmod : w % 2 = 0 ∨ w % 2 = 1 := by omega
  unfold remPolesNat removed Hinge.atEnd arcPoles
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_pl, nat_mod_eq_pl]
  set q : ℕ := 2 * a - w + 2
  set r : ℕ := w - 2 * p - 2
  have hq : 4 ≤ q := by omega
  have hq2 : 16 ≤ q * q := by nlinarith
  have hpos : 14 * q * r + 120 * q + 8 * (r * r) + 48 * r ≤
      20 * (q * q * q) * r + 30 * (q * q * q) + 15 * (q * q) * (r * r) + 30 * (q * q) * r +
        12 * q * (r * r * r) + 63 * q * (r * r) + 2 * (r * r) * (r * r) + 12 * (r * r * r) := by
    have h1 : 120 * q ≤ 30 * (q * q * q) := by nlinarith
    have h2 : 14 * q * r + 48 * r ≤ 30 * (q * q) * r := by nlinarith
    have h3 : 8 * (r * r) ≤ 63 * q * (r * r) := by nlinarith
    omega
  have hcast : (q : ℤ) = 2 * (a : ℤ) - (w : ℤ) + 2 := by omega
  have hrcast : (r : ℤ) = (w : ℤ) - 2 * (p : ℤ) - 2 := by omega
  have hdiv : ∀ (x : ℕ), x / 11520 = ((x : ℤ) / 11520).toNat := by
    intro x; have h : (x : ℤ) / 11520 = ((x / 11520 : ℕ) : ℤ) := by omega
    rw [h]; rfl
  rcases hmod with he | ho
  · have hb : Nat.beq (w % 2) 0 = true := Nat.beq_eq.mpr he
    have hw2 : (w : ℤ) - 2 * ((w / 2 : ℕ) : ℤ) - 2 = -2 := by omega
    rw [hb, cond_true, Nat.sub_zero, hw2, hdiv]
    congr 1; congr 1
    simp only [Nat.cast_mul, Nat.cast_sub hpos, ← hrcast, ← hcast]; push_cast; ring
  · have hb : Nat.beq (w % 2) 0 = false := by
      cases h : Nat.beq (w % 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp h; omega
    have hw2 : (w : ℤ) - 2 * ((w / 2 : ℕ) : ℤ) - 2 = -1 := by omega
    have hlo_sub : 3 * (q * q) + 11 * q ≤ 2 * (q * q * q) + 6 := by nlinarith
    have hle : 15 * (2 * (q * q * q) + 6 - (3 * (q * q) + 11 * q)) ≤
        (r + 2) * (r + 4) *
          (20 * (q * q * q) * r + 30 * (q * q * q) + 15 * (q * q) * (r * r) + 30 * (q * q) * r +
            12 * q * (r * r * r) + 63 * q * (r * r) + 2 * (r * r) * (r * r) + 12 * (r * r * r) -
            (14 * q * r + 120 * q + 8 * (r * r) + 48 * r)) := by
      have hdiff : 15 * (q * q * q) ≤
          20 * (q * q * q) * r + 30 * (q * q * q) + 15 * (q * q) * (r * r) + 30 * (q * q) * r +
            12 * q * (r * r * r) + 63 * q * (r * r) + 2 * (r * r) * (r * r) + 12 * (r * r * r) -
            (14 * q * r + 120 * q + 8 * (r * r) + 48 * r) := by
        apply Nat.le_sub_of_add_le
        have h1 : 120 * q ≤ 15 * (q * q * q) := by nlinarith
        have h2 : 14 * q * r + 48 * r ≤ 30 * (q * q) * r := by nlinarith
        have h3 : 8 * (r * r) ≤ 63 * q * (r * r) := by nlinarith
        have h30 : 15 * (q * q * q) + 15 * (q * q * q) = 30 * (q * q * q) := by ring
        omega
      have h8 : 8 * (15 * (q * q * q)) ≤ (r + 2) * (r + 4) *
          (20 * (q * q * q) * r + 30 * (q * q * q) + 15 * (q * q) * (r * r) + 30 * (q * q) * r +
            12 * q * (r * r * r) + 63 * q * (r * r) + 2 * (r * r) * (r * r) + 12 * (r * r * r) -
            (14 * q * r + 120 * q + 8 * (r * r) + 48 * r)) := by
        have hm : 8 ≤ (r + 2) * (r + 4) := by nlinarith
        exact Nat.mul_le_mul hm hdiff
      have hlo_le : 15 * (2 * (q * q * q) + 6 - (3 * (q * q) + 11 * q)) ≤
          8 * (15 * (q * q * q)) := by
        have hq3 : 64 ≤ q * q * q := by nlinarith
        have := Nat.sub_le (2 * (q * q * q) + 6) (3 * (q * q) + 11 * q)
        nlinarith
      exact le_trans hlo_le h8
    rw [hb, cond_false, hw2, hdiv]
    congr 1; congr 1
    simp only [Nat.cast_sub hle, Nat.cast_sub hpos, Nat.cast_sub hlo_sub, Nat.cast_mul,
      ← hrcast, ← hcast]
    push_cast; ring

theorem fastPolesNat_eq (hp : 2 * p + 2 ≤ w) (hk : 3 * z ≤ w ∧ z + 2 ≤ p ∧ 2 * w ≤ 5 * p + 4)
    (hw : w ≤ 2 * p + z) (hf : Clipped.Fits a w z) :
    poles a w z p = fastPolesNat a w z p := by
  rw [fastPoles_eq (by omega) hk hw hf, fastPoles, fastPolesNat, Nat.sub_eq, remPolesNat_eq hf.tall hp]

end Aster71.DoubleCut
end
end
