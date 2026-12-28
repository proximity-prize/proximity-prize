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
def zoneDegree (a p r : ℤ) :=
  let q := a-p
  80*(r + 1)*(r + 2)*(12*p*q - 4*p*r + 12*p + 6*q^2 + 6*q - r^2 + r)

def arcDegree (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(20*q^2*r + 30*q^2 + 40*q*r*w - 40*q*r + 60*q*w - 60*q - 4*r^3 + 10*r^2*w - 31*r^2 + 20*r*w - 42*r)

theorem zoneDegree_eq (ha : 2*p+r≤a) (hr : r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) = zoneDegree a p r := by
  refine cross_section (zoneDegree a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDegree] <;> ring
  · simp [zoneDegree] <;> ring
  intro d b hd
  rw [show (1920:ℤ)=960*2 by rfl,mul_assoc,innerDegree _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneDegree
  ring

theorem arcDegree_eq (ha : 2*p+r≤a) (hr : r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) =
      arcDegree a (2*p+r:ℕ) r - arcDegree a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneDegree_eq ha hr]
  push_cast
  unfold zoneDegree arcDegree
  ring

def fastDegree (a w z p : ℕ) :=
  Clipped.fullC a w z - removed w p (arcDegree a w) 1920

theorem fastDegree_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    degree a w z p=fastDegree a w z p := by
  have he (p : ℕ) : degree a w z p = agg a w z p faceDegree := by
    rfl
  rw [he,layer_count hp hk hw hf.tall faceDegree (arcDegree a w) 1920 (by decide) ?_,
    ←he,(core_degree a w z),hf.fullC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcDegree_eq (by omega) (by omega)


private theorem nat_div_eq_dg (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq_dg (a b : ℕ) : Nat.mod a b = a % b := rfl

def remDegreeNat (a w p : ℕ) : ℕ :=
  let q := Nat.add (Nat.sub (Nat.mul 2 a) w) 2
  let r := Nat.sub (Nat.sub w (Nat.mul 2 p)) 2
  let q2 := Nat.mul q q
  let r2 := Nat.mul r r
  let pos := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul 20 q2) r)
    (Nat.mul 30 q2))
    (Nat.mul (Nat.mul (Nat.mul 40 q) r) w))
    (Nat.mul (Nat.mul 60 q) w))
    (Nat.mul (Nat.mul 10 r2) w))
    (Nat.mul (Nat.mul 20 r) w)
  let neg := Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul 40 q) r)
    (Nat.mul 60 q))
    (Nat.mul (Nat.mul 4 r2) r))
    (Nat.mul 31 r2))
    (Nat.mul 42 r)
  let hi := Nat.mul (Nat.mul (Nat.add r 2) (Nat.add r 4)) (Nat.sub pos neg)
  let lo := cond (Nat.beq (Nat.mod w 2) 0) 0
    (Nat.mul 15 (Nat.sub (Nat.add (Nat.add (Nat.mul 2 q2) (Nat.mul (Nat.mul 4 q) w)) 3)
      (Nat.add (Nat.mul 4 q) (Nat.mul 2 w))))
  Nat.div (Nat.sub hi lo) 1920

def fastDegreeNat (a w z p : ℕ) : ℕ :=
  Nat.sub (Clipped.fullC a w z) (remDegreeNat a w p)

theorem remDegreeNat_eq (ha : w ≤ a) (hp : 2 * p + 2 ≤ w) :
    remDegreeNat a w p = removed w p (arcDegree a w) 1920 := by
  have hmod : w % 2 = 0 ∨ w % 2 = 1 := by omega
  unfold remDegreeNat removed Hinge.atEnd arcDegree
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_dg, nat_mod_eq_dg]
  set q : ℕ := 2 * a - w + 2
  set r : ℕ := w - 2 * p - 2
  have hq : w + 2 ≤ q := by omega
  have hrw : r + 2 ≤ w := by omega
  have hpos : 40 * q * r + 60 * q + 4 * (r * r) * r + 31 * (r * r) + 42 * r ≤
      20 * (q * q) * r + 30 * (q * q) + 40 * q * r * w + 60 * q * w + 10 * (r * r) * w + 20 * r * w := by
    have h1a : 40 * q * r ≤ 40 * q * r * w := calc
      40 * q * r = (40 * q * r) * 1 := by ring
      _ ≤ (40 * q * r) * w := Nat.mul_le_mul_left _ (by omega)
    have h1b : 60 * q ≤ 60 * q * w := by nlinarith
    have h2 : 4 * (r * r) * r ≤ 10 * (r * r) * w := calc
      4 * (r * r) * r ≤ 10 * (r * r) * (r + 2) := by
        rw [show 10 * (r * r) * (r + 2) = 4 * (r * r) * r + 6 * (r * r) * r + 20 * (r * r) by ring]; omega
      _ ≤ 10 * (r * r) * w := Nat.mul_le_mul_left _ hrw
    have h3 : 31 * (r * r) + 42 * r ≤ 20 * (q * q) * r + 30 * (q * q) + 20 * r * w := by nlinarith
    omega
  have hcast : (q : ℤ) = 2 * (a : ℤ) - (w : ℤ) + 2 := by omega
  have hrcast : (r : ℤ) = (w : ℤ) - 2 * (p : ℤ) - 2 := by omega
  have hdiv : ∀ (x : ℕ), x / 1920 = ((x : ℤ) / 1920).toNat := by
    intro x; have h : (x : ℤ) / 1920 = ((x / 1920 : ℕ) : ℤ) := by omega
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
    have hlo_sub : 4 * q + 2 * w ≤ 2 * (q * q) + 4 * q * w + 3 := by nlinarith
    have hle : 15 * (2 * (q * q) + 4 * q * w + 3 - (4 * q + 2 * w)) ≤
        (r + 2) * (r + 4) *
          (20 * (q * q) * r + 30 * (q * q) + 40 * q * r * w + 60 * q * w + 10 * (r * r) * w + 20 * r * w -
            (40 * q * r + 60 * q + 4 * (r * r) * r + 31 * (r * r) + 42 * r)) := by
      have hdiff : 15 * (q * q) + 30 * q * w ≤
          20 * (q * q) * r + 30 * (q * q) + 40 * q * r * w + 60 * q * w + 10 * (r * r) * w + 20 * r * w -
            (40 * q * r + 60 * q + 4 * (r * r) * r + 31 * (r * r) + 42 * r) := by
        apply Nat.le_sub_of_add_le
        have ha1a : 40 * q * r ≤ 40 * q * r * w := calc
          40 * q * r = (40 * q * r) * 1 := by ring
          _ ≤ (40 * q * r) * w := Nat.mul_le_mul_left _ (by omega)
        have ha1b : 60 * q ≤ 30 * q * w := by nlinarith
        have ha2 : 4 * (r * r) * r ≤ 10 * (r * r) * w := calc
          4 * (r * r) * r ≤ 10 * (r * r) * (r + 2) := by
            rw [show 10 * (r * r) * (r + 2) = 4 * (r * r) * r + 6 * (r * r) * r + 20 * (r * r) by ring]; omega
          _ ≤ 10 * (r * r) * w := Nat.mul_le_mul_left _ hrw
        have ha3 : 31 * (r * r) + 42 * r ≤ 20 * (q * q) * r + 15 * (q * q) + 20 * r * w := by nlinarith
        have h30 : 15 * (q * q) + 15 * (q * q) = 30 * (q * q) := by ring
        have h60 : 30 * q * w + 30 * q * w = 60 * q * w := by ring
        omega
      have h8 : 8 * (15 * (q * q) + 30 * q * w) ≤ (r + 2) * (r + 4) *
          (20 * (q * q) * r + 30 * (q * q) + 40 * q * r * w + 60 * q * w + 10 * (r * r) * w + 20 * r * w -
            (40 * q * r + 60 * q + 4 * (r * r) * r + 31 * (r * r) + 42 * r)) := by
        have hm : 8 ≤ (r + 2) * (r + 4) := by nlinarith
        exact Nat.mul_le_mul hm hdiff
      have hlo_le : 15 * (2 * (q * q) + 4 * q * w + 3 - (4 * q + 2 * w)) ≤
          8 * (15 * (q * q) + 30 * q * w) := by
        have := Nat.sub_le (2 * (q * q) + 4 * q * w + 3) (4 * q + 2 * w)
        nlinarith
      exact le_trans hlo_le h8
    rw [hb, cond_false, hw2, hdiv]
    congr 1; congr 1
    simp only [Nat.cast_sub hle, Nat.cast_sub hpos, Nat.cast_sub hlo_sub, Nat.cast_mul,
      ← hrcast, ← hcast]
    push_cast; ring

theorem fastDegreeNat_eq (hp : 2 * p + 2 ≤ w) (hk : 3 * z ≤ w ∧ z + 2 ≤ p ∧ 2 * w ≤ 5 * p + 4)
    (hw : w ≤ 2 * p + z) (hf : Clipped.Fits a w z) :
    degree a w z p = fastDegreeNat a w z p := by
  rw [fastDegree_eq (by omega) hk hw hf, fastDegree, fastDegreeNat, Nat.sub_eq, remDegreeNat_eq hf.tall hp]

end Aster71.DoubleCut
end
end
