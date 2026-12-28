import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.CroppedPages
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.PairShift
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section FastHinge
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Hinge
open Finset Contact
variable {a w k p m b u t r j δ : ℕ}
structure HingeSide where
  a : ℕ
  w : ℕ
  n : ℕ
  aSub : ℕ
  C2 : ℕ
  C1 : ℕ
  C0 : ℕ
  D2 : ℕ
  D1 : ℕ
  D0 : ℕ

def makeSide (a w k p : ℕ) : HingeSide :=
  let K := k + 1
  let n := w - 3 * K
  let t := Biv.momentN 0 n
  let m1 := Biv.momentN 1 n
  match Nat.ble (2 * (p + 1)) w with
  | true =>
    let r := w - 2 * (p + 1)
    let aa := (r + 2) * (r + 4)
    let u := w % 2
    let P2 := aa * (40 * r + 60)
    let P1 := aa * (10 * r * r + 60 * r + 60) + u * 60 * w
    let P0 := aa * (28 * r * r * r + 97 * r * r + 20 * r * w * w + 54 * r + 30 * w * w)
    let N2 := u * 60
    let N1 := aa * (40 * r * w + 60 * w) + u * 30
    let N0 := aa * (30 * r * r * w + 60 * r * w) + u * 15 * (2 * w * w + 6 * w + 3)
    ⟨a, w, n, a - K, N2, 960 * K * t + N1, 960 * K * m1 + N0, P2, P1, 960 * K * ((K + n) * t) + P0⟩
  | false =>
    ⟨a, w, n, a - K, 0, 960 * K * t, 960 * K * m1, 0, 0, 960 * K * ((K + n) * t)⟩

def evalSide (s : HingeSide) (m : ℕ) : ℕ × ℕ :=
  match s with
  | ⟨a, w, n, aSub, C2, C1, C0, D2, D1, D0⟩ =>
    (960 * Biv.costFast a w m + (C2 * m + C1) * m + C0,
     960 * Biv.costFast aSub n m + (D2 * m + D1) * m + D0)

theorem evalSide_value (hp : 2 * p ≤ w) (m : ℕ) :
    ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
    80 * value a w k p m := by
  have h80 : 80 * rebate w p m = residualFee w p m := by
    have h : 80 * refund w p m = atEnd w p (antiderivative w m) := by
      exact boundary (fun P R => stepPoly m P R) _ _ (by
        intro P R he
        rw [he]
        push_cast
        unfold stepPoly antiderivative
        ring) hp
    rw [← rebate_eq hp, ← residualFee_eq hp] at h
    exact h
  have hdiff :
      ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
      960 * Trim.price a w k m - residualFee w p m := by
    unfold evalSide makeSide Trim.price residualFee
    dsimp only
    by_cases h : 2 * (p + 1) ≤ w
    · rw [Nat.ble_eq.mpr h, if_pos h]
      dsimp only
      push_cast
      ring
    · have hf : Nat.ble (2 * (p + 1)) w = false := by
        cases hq : Nat.ble (2 * (p + 1)) w
        · rfl
        · exact absurd (Nat.ble_eq.mp hq) h
      rw [hf, if_neg h]
      dsimp only
      push_cast
      ring
  unfold value
  omega


def paySide (a w k p m a' w' k' p' m' fee δ : ℕ) : Bool :=
  let f := evalSide (makeSide a w k p) m
  let g := evalSide (makeSide a' w' k' p') m'
  Nat.ble (Nat.mul 2 p) w && Nat.ble (Nat.mul 2 p') w' &&
    Nat.ble (Nat.add (Nat.add f.1 g.2) (Nat.mul 960 fee))
      (Nat.add (Nat.add f.2 g.1) (Nat.mul 960 δ))

theorem paySide_sound {a' w' k' p' m' fee : ℕ}
    (h : paySide a w k p m a' w' k' p' m' fee δ = true) :
    value a w k p m + 12*(fee:ℤ) ≤ 12*(δ:ℤ) + value a' w' k' p' m' := by
  have ad (x y : ℕ) : Nat.add x y = x+y := rfl
  have mu (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [paySide,Bool.and_eq_true,Nat.ble_eq,ad,mu] at h
  have h₁ := evalSide_value (a:=a) (k:=k) h.1.1 m
  have h₂ := evalSide_value (a:=a') (k:=k') h.1.2 m'
  omega

def approvedN (a w k p b r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 2≤k ∧ 3≤p ∧ 2*(p+1)≤w ∧ (r=2 ∨ r=3)) &&
    paySide a w k p m (a-b) (w-6) (k-2) (p-r) (m-j) (penalty a w k m b j + budgetTail a w p m b r j) δ

theorem approvedN_sound (h : approvedN a w k p b r m δ j=true) :
    approved a w k p b r m δ j=true := by
  simp only [approvedN,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,
    h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2,paySide_sound h.2⟩

def pairApprovedN (a w k p b u t r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ w-u-3*(k-t+1)≤w-3*(k+1) ∧ 3≤p ∧ 2*(p+1)+1≤w ∧
      (u=6 ∨ u=7 ∧ w%2=1) ∧ (r=2 ∨ r=3)) &&
    paySide a w k p m (a-b) (w-u) (k-t) (p-r) (m-j) (pairFee a w k m b u t j + budgetPair a w p m b u r j) δ

theorem pairApprovedN_sound (h : pairApprovedN a w k p b u t r m δ j=true) :
    pairApproved a w k p b u t r m δ j=true := by
  simp only [pairApprovedN,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [pairApproved,Bool.and_eq_true,decide_eq_true_eq]
  obtain ⟨⟨ha,hb,hj,hk,hp,hw,hu,hr⟩,hf⟩ := h
  exact ⟨ha,hb,hj,hk,hp,hw,hu,hr,paySide_sound hf⟩

end Aster71.Hinge
end
end FastHinge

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
    decide (t₀=2 ∧ u=6 ∧ 3*z≤w ∧ 3*(z-2)≤w-6) && Hinge.approvedN a w z p b r₀ m δ j
  else decide (3*z≤w ∧ 3*(z-t₀)≤w-u) && Hinge.pairApprovedN a w z p b u t₀ r₀ m δ j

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
    exact Hinge.approved_le (Hinge.approvedN_sound hh)
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hz,hk⟩,hh⟩ := hh
  rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
  exact Hinge.pairApproved_le (Hinge.pairApprovedN_sound hh)

end Aster71.Bevel
end
end
