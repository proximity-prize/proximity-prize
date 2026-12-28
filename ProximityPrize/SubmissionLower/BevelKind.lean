import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.CroppedPages
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.PairShift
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
  if w≤z then decide (w≤a ∧ w≤2*p+1)
  else fitsTest a w z && decide (w≤2*p+1 ∨ (2*p≤w ∧ (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) ∧ w≤2*p+z))

theorem modelTest_sound (hh : modelTest a w z p=true) : Model a w z p := by
  unfold modelTest at hh
  split at hh
  next h =>
    rw [decide_eq_true_eq] at hh
    exact .plain hh.1 hh.2 h
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨h,hp|⟨h₁,h₂,h₃⟩⟩ := hh
  · exact .cropped hp (fits_sound h)
  exact .both h₁ h₂ h₃ (fits_sound h)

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
    decide (w-u≤2*(p-r₀)+1) && Trim.testStepAt t₀ a w z b u m 0 δ j
  else if t₀=2 ∧ u=6 then
    decide (t₀=2 ∧ u=6 ∧ 3*z≤w ∧ 3*(z-2)≤w-6) && Hinge.approved a w z p b r₀ m δ j
  else decide (3*z≤w ∧ 3*(z-t₀)≤w-u) && Hinge.pairApproved a w z p b u t₀ r₀ m δ j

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
    obtain ⟨hr,hh⟩ := hh
    rw [wide_bulk hp,wide_bulk hr]
    simpa only [zero_mul,Nat.sub_zero,zero_add,one_mul] using Trim.checked_stepAt hh
  split at hh
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨rfl,rfl,hz,hk⟩,hh⟩ := hh
    rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
    exact Hinge.approved_le hh
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hz,hk⟩,hh⟩ := hh
  rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
  exact Hinge.pairApproved_le hh

end Aster71.Bevel
end
end
