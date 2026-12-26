import ProximityPrize.SubmissionLower.BevelFund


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

variable {g₀ g₁ g₂ i' : ℕ}

def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤955 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c g L h

def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem agree {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.sound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk

theorem Coverage.join (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁) :
    Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem Coverage.stack (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

def MapReady (b u a w z q₀ t₀ r₀ l d c : ℕ) :=
  Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178392+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c)
    (hh : h≤955) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178392) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ L₀ L₁ m e δ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
      allowed (131071+h) L m e ∧ Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Aster71.Bevel
end
end
