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
def zoneCount (a p r : ℤ) :=
  let q := a-p
  16*(r + 1)*(r + 2)*(3*q - r + 3)

def arcCount (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(4*q*r + 6*q + r^2 + 2*r)

theorem zoneCount_eq (ha : 2*p+r≤a) (hr : r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) = zoneCount a p r := by
  refine cross_section (zoneCount a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneCount] <;> ring
  · simp [zoneCount] <;> ring
  intro d b hd
  rw [innerCount _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneCount
  ring

theorem arcCount_eq (ha : 2*p+r≤a) (hr : r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) =
      arcCount a (2*p+r:ℕ) r - arcCount a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneCount_eq ha hr]
  push_cast
  unfold zoneCount arcCount
  ring

def fastCount (a w z p : ℕ) :=
  Clipped.massC a w z - removed w p (arcCount a w) 96

theorem fastCount_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    count a w z p=fastCount a w z p := by
  have he (p : ℕ) : count a w z p = agg a w z p faceCount := by
    simp [agg,faceCount,count]
  rw [he,layer_count hp hk hw hf.tall faceCount (arcCount a w) 96 (by decide) ?_,
    ←he,(core_count a w z),hf.massC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcCount_eq (by omega) (by omega)


private theorem nat_div_eq_c (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq_c (a b : ℕ) : Nat.mod a b = a % b := rfl

def remCountNat (a w p : ℕ) : ℕ :=
  let q := Nat.add (Nat.sub (Nat.mul 2 a) w) 2
  let r := Nat.sub (Nat.sub w (Nat.mul 2 p)) 2
  let hi := Nat.mul (Nat.mul (Nat.add r 2) (Nat.add r 4))
    (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 4 q) r) (Nat.mul 6 q)) (Nat.mul r r)) (Nat.mul 2 r))
  let lo := cond (Nat.beq (Nat.mod w 2) 0) 0 (Nat.sub (Nat.mul 6 q) 3)
  Nat.div (Nat.sub hi lo) 96

def fastCountNat (a w z p : ℕ) : ℕ :=
  Nat.sub (Clipped.massC a w z) (remCountNat a w p)

theorem remCountNat_eq (ha : w ≤ a) (hp : 2 * p + 2 ≤ w) :
    remCountNat a w p = removed w p (arcCount a w) 96 := by
  have h1 : 2 * p ≤ w := by omega
  have hq : 2 ≤ 2 * a - w + 2 := by omega
  have hmod : w % 2 = 0 ∨ w % 2 = 1 := by omega
  unfold remCountNat removed Hinge.atEnd arcCount
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_c, nat_mod_eq_c]
  have hcast : ((2 * a - w + 2 : ℕ) : ℤ) = 2 * (a : ℤ) - (w : ℤ) + 2 := by omega
  have hr : ((w - 2 * p - 2 : ℕ) : ℤ) = (w : ℤ) - 2 * (p : ℤ) - 2 := by omega
  have hdiv : ∀ (x : ℕ), x / 96 = ((x : ℤ) / 96).toNat := by
    intro x; have h : (x : ℤ) / 96 = ((x / 96 : ℕ) : ℤ) := by omega
    rw [h]; rfl
  rcases hmod with he | ho
  · have hb : Nat.beq (w % 2) 0 = true := Nat.beq_eq.mpr he
    have hw2 : (w : ℤ) - 2 * ((w / 2 : ℕ) : ℤ) - 2 = -2 := by omega
    rw [hb, cond_true, Nat.sub_zero, hw2, hdiv]
    congr 1; congr 1
    rw [← hr, ← hcast]; push_cast; ring
  · have hb : Nat.beq (w % 2) 0 = false := by
      cases h : Nat.beq (w % 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp h; omega
    have hw2 : (w : ℤ) - 2 * ((w / 2 : ℕ) : ℤ) - 2 = -1 := by omega
    have hle : 6 * (2 * a - w + 2) - 3 ≤
        (w - 2 * p - 2 + 2) * (w - 2 * p - 2 + 4) *
          (4 * (2 * a - w + 2) * (w - 2 * p - 2) + 6 * (2 * a - w + 2) +
            (w - 2 * p - 2) * (w - 2 * p - 2) + 2 * (w - 2 * p - 2)) := by
      have h0 : 8 * (6 * (2 * a - w + 2)) ≤
          (w - 2 * p - 2 + 2) * (w - 2 * p - 2 + 4) *
            (4 * (2 * a - w + 2) * (w - 2 * p - 2) + 6 * (2 * a - w + 2) +
              (w - 2 * p - 2) * (w - 2 * p - 2) + 2 * (w - 2 * p - 2)) :=
        Nat.mul_le_mul (by nlinarith) (by omega)
      omega
    rw [hb, cond_false, hw2, hdiv]
    congr 1; congr 1
    simp only [Nat.cast_sub hle, Nat.cast_sub (by omega : 3 ≤ 6 * (2 * a - w + 2)),
      Nat.cast_mul, ← hr, ← hcast]
    push_cast; ring

theorem fastCountNat_eq (hp : 2 * p + 2 ≤ w) (hk : 3 * z ≤ w ∧ z + 2 ≤ p ∧ 2 * w ≤ 5 * p + 4)
    (hw : w ≤ 2 * p + z) (hf : Clipped.Fits a w z) :
    count a w z p = fastCountNat a w z p := by
  rw [fastCount_eq (by omega) hk hw hf, fastCount, fastCountNat, Nat.sub_eq, remCountNat_eq hf.tall hp]

end Aster71.DoubleCut
end
end
