-- Pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.CroppedPages
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.HingeStack
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

def modelTest (a w z p : ℕ) : Bool :=
  cond (Nat.ble w z)
    (Nat.ble w a && Nat.ble w (2*p+1))
    (fitsTest a w z &&
      (Nat.ble w (2*p+1) ||
        (Nat.ble (2*p) w && Nat.ble (3*z) w && Nat.ble (z+2) p && Nat.ble (2*w) (5*p+4) && Nat.ble w (2*p+z))))

theorem modelTest_sound (hh : modelTest a w z p=true) : Model a w z p := by
  unfold modelTest at hh
  by_cases h : w ≤ z
  · rw [Nat.ble_eq.mpr h, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hh
    exact .plain hh.1 hh.2 h
  · have hf : Nat.ble w z = false := by
      cases hb : Nat.ble w z
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf, cond_false, Bool.and_eq_true, Bool.or_eq_true] at hh
    rcases hh.2 with hp | hrest
    · exact .cropped (Nat.ble_eq.mp hp) (fits_sound hh.1)
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hrest
      exact .both hrest.1.1.1.1 ⟨hrest.1.1.1.2, hrest.1.1.2, hrest.1.2⟩ hrest.2 (fits_sound hh.1)

def hotTest (a w z p m : ℕ) :=
  if w≤z then decide (w≤a ∧ w≤2*p+1) && hot a w m
  else decide (m≤a+2*w ∧ (w≤2*p+1 ∨ (2*p≤w ∧ (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) ∧ w≤2*p+z))) &&
    hotC a w z

theorem hotTest_sound (hh : hotTest a w z p m=true) :
    ∃ n, m≤n ∧ DoubleCut.BalancedC a w z p n := by
  unfold hotTest at hh
  split at hh
  next hz =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨n,hm,hb⟩ := hot_sound hh.1.1 hh.2
    exact ⟨n,hm,full_balance hh.1.2 hz hb⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hm,hp⟩,hc⟩ := hh
  have h := hotC_sound hc
  refine ⟨_,hm,?_⟩
  rcases hp with hp|⟨h₁,h₂,h₃⟩
  · exact crop_balance hp h
  simp only [hotC,decide_eq_true_eq] at hc
  refine ⟨le_rfl,?_⟩
  rw [DoubleCut.amount,←Hinge.bill_eq (by omega)]
  exact Hinge.balanced hc.1 le_rfl h₂ h₁ h₃ h.2

def bulkTest (b u a w z p t₀ r₀ m j δ : ℕ) : Bool :=
  if w≤z then
    decide (w≤a ∧ w-u≤a-b ∧ w≤2*p+1 ∧ w-u≤2*(p-r₀)+1 ∧ w-u≤z-t₀ ∧
      costFast a w m ≤ δ + costFast (a-b) (w-u) (m-j))
  else if w≤2*p+1 then
    decide (t₀=2 ∧ w-u≤2*(p-r₀)+1) && Trim.testStep a w z b u m 0 δ j
  else
    decide (t₀=2 ∧ u=6 ∧ 3*z≤w ∧ 3*(z-2)≤w-6) && Hinge.approved a w z p b r₀ m δ j

theorem bulkTest_sound (hh : bulkTest b u a w z p t₀ r₀ m j δ=true) :
    bulk a w z p m ≤ δ + bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j) := by
  unfold bulkTest at hh
  split at hh
  next hz =>
    rw [decide_eq_true_eq] at hh
    obtain ⟨ha,ht,hp,hq,hk,he⟩ := hh
    rw [full_bulk hp hz,full_bulk hq hk,cost_fast ha,cost_fast ht]
    exact he
  split at hh
  next hp =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨rfl,hr⟩,hh⟩ := hh
    rw [wide_bulk hp,wide_bulk hr]
    simpa only [zero_mul,Nat.sub_zero,zero_add,one_mul] using Trim.checked_step hh
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨rfl,rfl,hz,hk⟩,hh⟩ := hh
  rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
  exact Hinge.approved_le hh


def hotTestFast (a w z p m : ℕ) : Bool :=
  cond (Nat.ble w z)
    (Nat.ble w a && Nat.ble w (2*p+1) && hot a w m)
    (Nat.ble m (a+2*w) &&
      (Nat.ble w (2*p+1) ||
        (Nat.ble (2*p) w && Nat.ble (3*z) w && Nat.ble (z+2) p && Nat.ble (2*w) (5*p+4) && Nat.ble w (2*p+z))) &&
      hotCFast a w z)

theorem hotTestFast_eq (a w z p m : ℕ) : hotTestFast a w z p m = hotTest a w z p m := by
  unfold hotTestFast hotTest
  rw [hotCFast_eq]
  by_cases h : w ≤ z
  · rw [if_pos h, Nat.ble_eq.mpr h, cond_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]
  · have hf : Nat.ble w z = false := by
      cases hb : Nat.ble w z
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [if_neg h, hf, cond_false]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]

def bulkTestFast (b u a w z p t₀ r₀ m j δ : ℕ) : Bool :=
  cond (Nat.ble w z)
    (Nat.ble w a && Nat.ble (w-u) (a-b) && Nat.ble w (2*p+1) &&
      Nat.ble (w-u) (2*(p-r₀)+1) && Nat.ble (w-u) (z-t₀) &&
      Nat.ble (costFast a w m) (δ + costFast (a-b) (w-u) (m-j)))
    (cond (Nat.ble w (2*p+1))
      (Nat.beq t₀ 2 && Nat.ble (w-u) (2*(p-r₀)+1) && Trim.testStep a w z b u m 0 δ j)
      (Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (3*z) w && Nat.ble (3*(z-2)) (w-6) &&
        Hinge.approved a w z p b r₀ m δ j))

theorem bulkTestFast_eq (b u a w z p t₀ r₀ m j δ : ℕ) :
    bulkTestFast b u a w z p t₀ r₀ m j δ = bulkTest b u a w z p t₀ r₀ m j δ := by
  unfold bulkTestFast bulkTest
  by_cases hz : w ≤ z
  · rw [if_pos hz, Nat.ble_eq.mpr hz, cond_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]
  · have hzf : Nat.ble w z = false := by
      cases hb : Nat.ble w z
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hz
    rw [if_neg hz, hzf, cond_false]
    by_cases hp : w ≤ 2*p+1
    · rw [if_pos hp, Nat.ble_eq.mpr hp, cond_true]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq, and_assoc]
    · have hpf : Nat.ble w (2*p+1) = false := by
        cases hb : Nat.ble w (2*p+1)
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hp
      rw [if_neg hp, hpf, cond_false]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq, and_assoc]

end Aster71.Bevel
end
end
