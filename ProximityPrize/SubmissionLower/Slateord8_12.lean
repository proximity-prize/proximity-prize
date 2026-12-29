import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.Slateord8_14
import ProximityPrize.SubmissionLower.Slateord8_16
import ProximityPrize.SubmissionLower.Slateord8_15
set_option Elab.async false
set_option linter.all false
-- TiltCoverage
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TiltCoverage
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {χ : ℕ}
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ : ℕ}

structure Ticket where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ
  trim : ℕ
  slope : ℕ
  weight : ℕ
  refund : ℕ
  bonus : ℕ
  rate : ℕ
  cost : ℕ

def Ticket.check (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d+5*x.rate≤e ∧ (x.rate=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧ (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178334-131071)+j+131071*(a-b)≤m*178334) &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1007*x.cost) c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132078*b)) 1007 &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1007*x.cost) c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1007 &&
    slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j x.bonus x.rate χ x.cost


def FundsB (b u a w z q₀ t₀ r₀ l d c χ g L h : ℕ) :=
  ∃ L₀ L₁ m e δ ξ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
    allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c χ g L h := by
  rcases x with ⟨m,e,j,δ,Y₀,M,V,C,B,R,Z₁⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178334-(131071+h)≤j+178334-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Y₀,b+g₁,m,e,δ+(1007-h)*Z₁,R,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,hopt,tilt_down ha hr hh,
    slide_sound hm hr hh,hL,hL₀,hL₁,hw,
    by exact (changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩

end Aster71.Bevel.Tilt
end
end


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {χ : ℕ}
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

variable {g₀ g₁ g₂ i' : ℕ}

def Coverage (b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c χ g L h

def pack (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i &&
      pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j (x.top+1) xs

theorem agree {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁ := by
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

theorem Coverage.join (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c χ j i' g₀ g₁) :
    Coverage b u a w z q₀ t₀ r₀ l d c χ i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem Coverage.stack (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c χ i j (g₁+1) g₂) :
    Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

def MapReady (b u a w z q₀ t₀ r₀ l d c χ : ℕ) :=
  Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178334+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c χ)
    (hh : h≤1007) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178334) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ L₀ L₁ m e δ ξ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
      allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

def firstSlope (χ i : ℕ) := if (χ=14 ∨ χ=16) then 3 else 0

theorem choose_funds_at (hm : Coverage b u a w z q₀ t₀ r₀ l d c χ L (L+1) (firstSlope χ (L+1)) u)
    (hh : h≤1007) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178334) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (h14 : (χ=14 ∨ χ=16) → b+3 ≤ topSlope H) :
    ∃ L₀ L₁ m e δ ξ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
      allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd le_rfl
    (Nat.lt_succ_self L) (by unfold firstSlope;split <;> omega) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Aster71.Bevel.Tilt
end
end
end TiltCoverage

section TiltPlans
namespace Aster71.Bevel.Tilt
def PlanD (b u r : ℕ) := ∃ a w z p l d c, Swell.Tilt.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c 0 ∧
  (b=11 → MapReady b u a w z p 2 r l d c 1)
end Aster71.Bevel.Tilt
end TiltPlans

namespace Aster71.Swell

def Affine.Span (b u r χ i j : ℕ) := ∃ a w z p l d c,
    (∀ q cut : Bool, Affine.CardD ((χ,r,if q=true ∧ r=2 then cut else false),q) b u a w z p r l d c) ∧ Bevel.Tilt.Coverage b u a w z p 2 r l d c χ i j (Bevel.Tilt.firstSlope χ j) u

def Affine.Window (b u r χ i j : ℕ) :=
  ∀ L, i≤L → L<j → Affine.Span b u r χ L (L+1)

def Affine.Plan (b u r χ : ℕ) :=
  Affine.Window b u r χ (131071*b) ((b+u)*178334+1)

theorem Affine.Span.window {b u r χ i j : ℕ} (h : Affine.Span b u r χ i j) :
    Affine.Window b u r χ i j := by
  obtain ⟨a,w,z,p,l,d,c,hs,hf⟩ := h
  intro L hlo hhi
  refine ⟨a,w,z,p,l,d,c,hs,?_⟩
  intro h M g hh hd hl hr hg hx
  apply hf h M g hh hd (by omega) (by omega) _ hx
  unfold Bevel.Tilt.firstSlope at hg ⊢
  split_ifs at * <;> omega

theorem Affine.Window.join {b u r χ i j k : ℕ}
    (h : Affine.Window b u r χ i j) (h' : Affine.Window b u r χ j k) :
    Affine.Window b u r χ i k := by
  intro L hlo hhi
  rcases lt_or_ge L j with ht|ht
  · exact h L hlo ht
  exact h' L ht hhi

end Aster71.Swell
