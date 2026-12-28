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


private theorem nat_div_eq_dp (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq_dp (a b : ℕ) : Nat.mod a b = a % b := rfl

def remDepthNat (a w p : ℕ) : ℕ :=
  let q := Nat.add (Nat.sub (Nat.mul 2 a) w) 2
  let r := Nat.sub (Nat.sub w (Nat.mul 2 p)) 2
  let r2 := Nat.mul r r
  let pos := Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul (Nat.mul 20 q) r) w)
    (Nat.mul (Nat.mul 30 q) w))
    (Nat.mul (Nat.mul 5 r2) w))
    (Nat.mul (Nat.mul 10 r) w)
  let neg := Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul 5 q) r2)
    (Nat.mul (Nat.mul 10 q) r))
    (Nat.mul (Nat.mul 4 r2) r))
    (Nat.mul 21 r2))
    (Nat.mul 22 r)
  let hi := Nat.mul (Nat.mul (Nat.add r 2) (Nat.add r 4)) (Nat.sub pos neg)
  let lo := cond (Nat.beq (Nat.mod w 2) 0) 0
    (Nat.mul 15 (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 q) w) q) 1) w))
  Nat.div (Nat.sub hi lo) 960

def fastDepthNat (a w z p : ℕ) : ℕ :=
  Nat.sub (Clipped.partC a w z) (remDepthNat a w p)

theorem remDepthNat_eq (ha : w ≤ a) (hp : 2 * p + 2 ≤ w) :
    remDepthNat a w p = removed w p (arcDepth a w) 960 := by
  have hmod : w % 2 = 0 ∨ w % 2 = 1 := by omega
  unfold remDepthNat removed Hinge.atEnd arcDepth
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_dp, nat_mod_eq_dp]
  set q : ℕ := 2 * a - w + 2
  set r : ℕ := w - 2 * p - 2
  have hq : w + 2 ≤ q := by omega
  have hrw : r + 2 ≤ w := by omega
  have hpos : 5 * q * (r * r) + 10 * q * r + 4 * (r * r) * r + 21 * (r * r) + 22 * r ≤
      20 * q * r * w + 30 * q * w + 5 * (r * r) * w + 10 * r * w := by
    have h1 : 5 * q * (r * r) + 10 * q * r ≤ 20 * q * r * w := calc
      5 * q * (r * r) + 10 * q * r = 5 * q * r * (r + 2) := by ring
      _ ≤ 5 * q * r * w := Nat.mul_le_mul_left _ hrw
      _ ≤ 20 * q * r * w := by rw [show 20 * q * r * w = 4 * (5 * q * r * w) by ring]; omega
    have h2 : 4 * (r * r) * r ≤ 5 * (r * r) * w := calc
      4 * (r * r) * r ≤ 5 * (r * r) * (r + 2) := by
        rw [show 5 * (r * r) * (r + 2) = 4 * (r * r) * r + (r * r) * r + 10 * (r * r) by ring]; omega
      _ ≤ 5 * (r * r) * w := Nat.mul_le_mul_left _ hrw
    have h3 : 21 * (r * r) + 22 * r ≤ 30 * q * w + 10 * r * w := by nlinarith
    omega
  have hcast : (q : ℤ) = 2 * (a : ℤ) - (w : ℤ) + 2 := by omega
  have hrcast : (r : ℤ) = (w : ℤ) - 2 * (p : ℤ) - 2 := by omega
  have hdiv : ∀ (x : ℕ), x / 960 = ((x : ℤ) / 960).toNat := by
    intro x; have h : (x : ℤ) / 960 = ((x / 960 : ℕ) : ℤ) := by omega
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
    have hlo_sub : w ≤ 2 * q * w + q + 1 := by nlinarith
    have hle : 15 * (2 * q * w + q + 1 - w) ≤
        (r + 2) * (r + 4) *
          (20 * q * r * w + 30 * q * w + 5 * (r * r) * w + 10 * r * w -
            (5 * q * (r * r) + 10 * q * r + 4 * (r * r) * r + 21 * (r * r) + 22 * r)) := by
      have hdiff : 15 * q * w ≤
          20 * q * r * w + 30 * q * w + 5 * (r * r) * w + 10 * r * w -
            (5 * q * (r * r) + 10 * q * r + 4 * (r * r) * r + 21 * (r * r) + 22 * r) := by
        apply Nat.le_sub_of_add_le
        have ha1 : 5 * q * (r * r) + 10 * q * r ≤ 20 * q * r * w := calc
          5 * q * (r * r) + 10 * q * r = 5 * q * r * (r + 2) := by ring
          _ ≤ 5 * q * r * w := Nat.mul_le_mul_left _ hrw
          _ ≤ 20 * q * r * w := by rw [show 20 * q * r * w = 4 * (5 * q * r * w) by ring]; omega
        have ha2 : 4 * (r * r) * r ≤ 5 * (r * r) * w := calc
          4 * (r * r) * r ≤ 5 * (r * r) * (r + 2) := by
            rw [show 5 * (r * r) * (r + 2) = 4 * (r * r) * r + (r * r) * r + 10 * (r * r) by ring]; omega
          _ ≤ 5 * (r * r) * w := Nat.mul_le_mul_left _ hrw
        have ha3 : 21 * (r * r) + 22 * r ≤ 15 * q * w + 10 * r * w := by nlinarith
        have h30 : 15 * q * w + 15 * q * w = 30 * q * w := by ring
        omega
      have h8 : 8 * (15 * q * w) ≤ (r + 2) * (r + 4) *
          (20 * q * r * w + 30 * q * w + 5 * (r * r) * w + 10 * r * w -
            (5 * q * (r * r) + 10 * q * r + 4 * (r * r) * r + 21 * (r * r) + 22 * r)) := by
        have hm : 8 ≤ (r + 2) * (r + 4) := by nlinarith
        exact Nat.mul_le_mul hm hdiff
      have hlo_le : 15 * (2 * q * w + q + 1 - w) ≤ 8 * (15 * q * w) := by
        have := Nat.sub_le (2 * q * w + q + 1) w
        nlinarith
      exact le_trans hlo_le h8
    rw [hb, cond_false, hw2, hdiv]
    congr 1; congr 1
    simp only [Nat.cast_sub hle, Nat.cast_sub hpos, Nat.cast_sub hlo_sub, Nat.cast_mul,
      ← hrcast, ← hcast]
    push_cast; ring

theorem fastDepthNat_eq (hp : 2 * p + 2 ≤ w) (hk : 3 * z ≤ w ∧ z + 2 ≤ p ∧ 2 * w ≤ 5 * p + 4)
    (hw : w ≤ 2 * p + z) (hf : Clipped.Fits a w z) :
    depth a w z p = fastDepthNat a w z p := by
  rw [fastDepth_eq (by omega) hk hw hf, fastDepth, fastDepthNat, Nat.sub_eq, remDepthNat_eq hf.tall hp]

end Aster71.DoubleCut
end
end
