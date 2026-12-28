import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.Slateord8_17

set_option linter.all false
set_option Elab.async false

section UnitSlateord7_14
-- SpotMeter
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
namespace Aster71.Bevel.Spot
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

variable {M B C J : ℕ}

def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J : ℕ) :=
  decide (262144*C ≤ B*(quota b (threshold b u a w L₀ L₁) M-J)) &&
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  (if a+w≤L₀ then
     decide (a-b+(w-u)≤L₀-L₁) &&
     Tests.check (fun j => decide (B*(M-j)≤δ+C) &&
       bulkTest b u a w z p t₀ r₀ (m-e*j) j (δ+C-B*(M-j))) (b+u+1)
   else
     let y := a+w-L₀
     let v := a-b+(w-u)-(L₀-L₁)
     decide (L₀-L₁≤a-b+(w-u) ∧ v≤y) &&
     checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
     Tests.check (fun j => decide (B*(M-j)≤δ+C) &&
       rebateTest b u a w z p t₀ r₀ y v (m-e*j) j (δ+C-B*(M-j))) (b+u+1))

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J=true)
    (hl : L ≤ J) : Sliding b u a w z p L₀ t₀ r₀ L₁ m e δ L := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,M,B,C,he.trans
    (Nat.mul_le_mul_left B (Nat.sub_le_sub_left hl _)),fun j hj => ?_⟩
  rw [Nat.add_mul,one_mul,Nat.sub_add_eq]
  split at h
  next h₀ =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [bill_full h₀,bill_full h.1]
    have hv := Tests.checked h.2 (Nat.lt_succ_of_le hj)
    rw [Bool.and_eq_true,decide_eq_true_eq] at hv
    have hh := bulkTest_sound hv.2
    omega
  next h₀ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩ := h
    have he := Tests.checked h (Nat.lt_succ_of_le hj)
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    have hh := rebate_sound (δ:=δ+C-B*(M-j)) (j:=j) hy ((fit_sound h₁).lower (Nat.sub_le m (e*j)))
      ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
      he.2
    rw [Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
    omega

end Aster71.Bevel.Spot
end
end
end UnitSlateord7_14

section UnitSlateord7_13
-- SpotCoverage
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {K₀ : Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form K₀} {x y : Shape} {α β : K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

open Banner
variable {k i' h' k' : ℕ}
theorem allowed_page (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1007) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem page_line (hh : h≤1007) (hline : OnLine p q 0 h 1007) (hi : i=131071*b ∨ 132078*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132078*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132078))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

def GoodB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c < creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h

theorem GoodB.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k') :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
    (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Bevel.poles a w z q₀ L₀))
  have hs := (((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

theorem GoodB.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132078*b)) 1007)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_page hs (hh₀.trans hr) hh
  have hy := allowed_page hs le_rfl hh
  have hA := GoodB.linear hp (page_line hh hq hi) hq
    (allowed_page hs (hl.trans hr) (by decide)) hx
    (allowed_page hs hj le_rfl) h₀ h₁
  have hB := GoodB.linear hp (OnLine.fixed p q j) hq
    (allowed_page hs le_rfl (by decide)) hy
    (allowed_page hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr hh) hy hA hB

def cornerB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
    +h*valuePoles a w z q₀ L₀ <
    (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
      h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))


theorem corner_soundB (ha : Model a w z q₀) (ht : Model (a-b) (w-u) (z-t₀) (q₀-r₀))
    (h₁ : Fit a w z q₀ (a+w-L₀))
    (h₂ : Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
    (hc : cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  unfold GoodB
  dsimp only [debitC,creditC]
  rw [←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
    ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
    ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
  exact of_decide_eq_true hc

end Aster71.Bevel.Spot
end
end



set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ : ℕ}

def ready (a w z p L : ℕ) :=
  modelTest a w z p && checksFit a w z p (a+w-L) 0

theorem ready_sound (hh : ready a w z p L=true) :
    Model a w z p ∧ Fit a w z p (a+w-L) := by
  rw [ready,Bool.and_eq_true] at hh
  exact ⟨modelTest_sound hh.1,(fit_sound hh.2).toFit⟩

end Aster71.Bevel.Spot
end
end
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
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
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

def Ticket.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178344-131071)+j+131071*(a-b)≤m*178344) &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132078*b)) 1007 &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1007 &&
    slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j


def FundsB (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,Y₀,M,V,C⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Y₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,Spot.allowed_page ha hr hh,
    slide_sound hm hr,hL,hL₀,hL₁,hw,
    Spot.GoodB.trapezoid ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel.Spot
end
end


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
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
  ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
  Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178344+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c)
    (hh : h≤1007) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178344) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ L₀ L₁ m e δ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
      allowed (131071+h) L m e ∧ Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Aster71.Bevel.Spot
end
end
end UnitSlateord7_13

section UnitSlateord8_14
-- TiltMoving
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {K₀ : Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form K₀} {x y : Shape} {α β : K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

open Banner
variable {k i' h' k' : ℕ}
theorem tilt_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1007) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem tilt_line (hh : h≤1007) (hline : OnLine p q 0 h 1007) (hi : i=131071*b ∨ 132078*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132078*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132078))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

variable {R δ₀ δ₁ : ℕ}

theorem moving (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hm : OnLine p q δ₀ δ δ₁)
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i') (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k') :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
    (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Bevel.poles a w z q₀ L₀))
  have hs := (((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

theorem changing (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1007*R) c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132078*b)) 1007)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1007*R) c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1007-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hx₀ : OnLine p q (δ+1007*R) (δ+(1007-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1007).sub hq (by decide) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hh₀ := (max_le hl hd)
  have hx := tilt_down hs (hh₀.trans hr) hh
  have hy := tilt_down hs le_rfl hh
  have hA := moving hp (tilt_line hh hq hi) hq hx₀
    (tilt_down hs (hl.trans hr) (by decide)) hx
    (tilt_down hs hj le_rfl) h₀ h₁
  have hB := moving hp (OnLine.fixed p q j) hq hx₀
    (tilt_down hs le_rfl (by decide)) hy
    (tilt_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moving hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (tilt_down hs hr hh) hy hA hB

end Aster71.Bevel.Tilt
end
end
end UnitSlateord8_14

section UnitSlateord8_12
-- TiltCoverage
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
    e*(j+178344-131071)+j+131071*(a-b)≤m*178344) &&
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
    have hv := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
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
  Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178344+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c χ)
    (hh : h≤1007) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178344) (H : Form k)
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
    (hh : h≤1007) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178344) (H : Form k)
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
  Affine.Window b u r χ (131071*b) ((b+u)*178344+1)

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
end UnitSlateord8_12

section UnitReduction7101
section
namespace Aster71.Bevel.Tilt
def Tidal (b u r χ : ℕ) := ∃ a w z p l d c, Swell.Tilt.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c χ
end Aster71.Bevel.Tilt
end

section
-- QuadEdge


set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem edge_four (h : lineX α^m ∣ tube α β H) (hm : n+2 ≤ m) (hn : n+4≤14)
    (ho : Raw.index H ≤ 6) :
    Sharp α β (pd 2 (pd 2 H)) 2 (n+2) ∧
      Sharp α β (pd 3 H) 3 (n+3) := by
  have s11_ : Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+2) := front (r:=2) (n:=(n+2)) (partial_local 1 (partial_local 1 h)) (by omega)
  have s_ : Sharp α β (H) 6 (n+4) := front (r:=6) (n:=(n+4)) h (by omega)
  have s_0 : Sharp α β (pd 0 (H)) 6 (n+3) := Sharp.down (n:=(n+3)) (r:=6) s_ ho (by omega)
  have s_00 : Sharp α β (pd 0 (pd 0 (H))) 6 (n+2) := Sharp.down (n:=(n+2)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s1_ : Back α (pd 1 (tube α β (H))) 4 (n+3) := front (r:=4) (n:=(n+3)) (partial_local 1 h) (by omega)
  have s_2 : Sharp α β (pd 2 (H)) 4 (n+3) := back2_ (r:=4) (n:=(n+3)) s1_ s_0
  have s_02 : Sharp α β (pd 0 (pd 2 (H))) 4 (n+2) := Sharp.down (n:=(n+2)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_20 : Sharp α β (pd 2 (pd 0 (H))) 4 (n+2) := by rw [pderiv_comm 2 0 (H)];exact s_02
  have s1_0 : Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+2) := merge2 (r:=4) (n:=(n+2)) s_00 s_20
  have s1_2 : Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+2) := back2_1 (r:=2) (n:=(n+2)) s11_ s1_0
  have s_22 : Sharp α β (pd 2 (pd 2 (H))) 2 (n+2) := back2_ (r:=2) (n:=(n+2)) s1_2 s_02
  have s2_ : Back α (pd 2 (tube α β (H))) 3 (n+3) := front (r:=3) (n:=(n+3)) (partial_local 2 h) (by omega)
  have s_3 : Sharp α β (pd 3 (H)) 3 (n+3) := back3_ (r:=3) (n:=(n+3)) s2_ s_0
  exact ⟨s_22,s_3⟩

theorem fourth_extract (h : lineX α^m ∣ tube α β H) (hm : n+2 ≤ m) (hn : n+4≤14)
    (ho : Raw.index H ≤ 6) (hz : fourth H = 0) :
    lineX α ∣ tube α β (iter 0 (n+2) (pd 3 (pd 3 H))) := by
  obtain ⟨ha,hb⟩ := edge_four h hm hn ho
  obtain ⟨hc,hd⟩ := edge (n:=n+1) h hm hn ho
  have h₂ : Raw.index (pd 2 H) ≤ 4 := index_lo 2 ho
  have h₂₂ : Raw.index (pd 2 (pd 2 H)) ≤ 2 := index_lo 2 h₂
  have h₂₂₂ : Raw.index (pd 2 (pd 2 (pd 2 H))) ≤ 0 := index_lo 2 h₂₂
  have h₃ : Raw.index (pd 3 H) ≤ 3 := index_lo 3 ho
  have h₂₃ : Raw.index (pd 2 (pd 3 H)) ≤ 1 := index_lo 2 h₃
  have ea := (at_top h₂₂ (show n+2≤14 by omega) (by omega)).mp (ha _ le_rfl)
  have eb := (at_top h₃ (show n+3≤14 by omega) (by omega)).mp (hb _ le_rfl)
  have ec := (at_top h₂₂₂ (show n+1≤14 by omega) (by omega)).mp (hc _ le_rfl)
  have ed := (at_top h₂₃ (show n+1+1≤14 by omega) (by omega)).mp (hd _ le_rfl)
  rw [Nat.add_sub_cancel] at ea eb ed
  rw [Nat.sub_zero,iter_zero] at ec
  rw [fourth] at hz
  have eq := congrArg (fun P : Form k => tube α β (iter 0 n P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0] at eq
  apply strip_unit (small_unit (n:=216) (by decide) (by decide))
  rw [Nat.cast_ofNat,eq_neg_of_add_eq_zero_right eq]
  exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _))
    (dvd_mul_of_dvd_right eb _)) (dvd_mul_of_dvd_right ed _))

theorem fourth_flat (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₄ : 4≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : fourth H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ n) :
    lineX α ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  rw [←pow_one (lineX α)]
  apply lift_dvd (β:=β) hr hd (by omega)
  intro j hj
  rw [pow_one]
  by_cases he : j<2
  · have ht := (at_top hr (show j≤14 by omega) (Nat.zero_le j)).mp
      (from_order (partial_drop (partial_drop h)) (by omega))
    simpa only [Nat.sub_zero,iter_zero] using ht
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  exact fourth_extract h (hj.trans hm) (by omega) ho hz

end Triple
end Aster71.Contact
end
end

section
-- QuadToll


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem row11 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 4+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + (-4) * pair α β (pd 0 (pd 2 (H))) n 4 + 4 * pair α β (pd 2 (pd 2 (H))) n 2 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^4 * iter 0 n (pd 1 (pd 1 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b22,e22⟩ := twice (α:=α) (β:=β) n 2 (pd 2 (pd 2 (H))) ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))
  apply clean_row (H:=1 * b00 + (-4) * b02 + 4 * b22) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero4 2 2 2 2 ho (by decide) (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + (-4) * lineX α^2 * e02 + 4 * lineX α^2 * e22

theorem row1111 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+4+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) n 6 + (-8) * pair α β (pd 0 (pd 0 (pd 0 (pd 2 (H))))) n 4 + 24 * pair α β (pd 0 (pd 0 (pd 2 (pd 2 (H))))) n 2 + (-32) * pair α β (pd 0 (pd 2 (pd 2 (pd 2 (H))))) n 0 := by
  have hd : lineX α^(n+4+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 1 (pd 1 (pd 1 (tube α β H))))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h)))))
  obtain ⟨b0000,e0000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (pd 0 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b0002,e0002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 0 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b0022,e0022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 0 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  obtain ⟨b0222,e0222⟩ := twice (α:=α) (β:=β) n 0 (pd 0 (pd 2 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (2:Coord).val ≤ 0))).trans (by decide : 0 - (0:Coord).val ≤ 0))
  apply clean_row (H:=1 * b0000 + (-8) * b0002 + 24 * b0022 + (-32) * b0222) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero4 2 2 2 2 ho (by decide) (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 4]
  linear_combination 1 * lineX α^4 * e0000 + (-8) * lineX α^4 * e0002 + 24 * lineX α^4 * e0022 + (-32) * lineX α^4 * e0222

theorem fourth_row9 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : fourth H = 0) :
    lineX α^2 ∣ tube α β (iter 0 7 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨b11,e11⟩ := row11 (n:=7) ho h (by omega)
  obtain ⟨b1111,e1111⟩ := row1111 (n:=5) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=8) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=6) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=8) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=7) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=7) ho h (by omega)

  rw [fourth] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 5 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  rw [show pd 1 (pd 1 (pd 2 (pd 2 H))) = iter 1 2 (pd 2 (pd 2 H)) by rfl,
    show pd 1 (pd 1 (pd 1 (pd 3 H))) = iter 1 3 (pd 3 H) by rfl] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 1=7 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 2=28 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e11 e1111 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨9 * b + (-20) * b1 + (-84) * b11 + (-14) * b1111 + (-96) * b2 + 112 * b111 + 336 * b12 + 69 * b3 + (-168) * b112 + (-44) * b22 + (-120) * b13,?_⟩
  linear_combination 9 * e + (-20) * e1 + (-84) * e11 + (-14) * e1111 + (-96) * e2 + 112 * e111 + 336 * e12 + 69 * e3 + (-168) * e112 + (-44) * e22 + (-120) * e13 + 14 * ecrest

theorem twice_fourth (h : lineX α^m ∣ tube α β H) (hm : 9 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : fourth H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 7) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=7
  · rw [hj₁]
    exact fourth_row9 ho h hm hz
  by_cases hj₂ : j=6
  · rw [hj₂]
    exact twice8 ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


end Triple
end Aster71.Contact
end
end
end UnitReduction7101

section UnitSlopeLinear
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
variable {a w z p q t y : ℕ}

def linearMark (c d : ℕ) := c+2*d

theorem source_linear (hp : w≤p) (hq : q≤t) :
    sourceCells w z p linearMark q t = ClipLinRows.tails w z (t-q) := by
  ext x
  obtain ⟨i,c,d,s⟩ := x
  rw [sourceCells_mem,ClipLinRows.tails_mem]
  unfold linearMark
  constructor <;> intro h <;> omega

theorem loss_linear_sum (w z t y : ℕ) :
    ∑ x ∈ ClipLinRows.tails w z t,cellLoss y x =
      ∑ i ∈ range (ClipLinRows.length w z t), omitted (ClipLinRows.rem w z t-i) (y-t) := by
  simp_rw [←omit_eq]
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ClipLinRows.plot w z t x) (fun y _ => ⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length,ClipLinRows.rem] at hij
    rw [ClipLinRows.plot,ClipLinRows.tails_mem]
    unfold ClipLinRows.rem
    dsimp only
    have hz := ClipLinRows.bound_le z t
    have ht := ClipLinRows.bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [ClipLinRows.tails_mem] at h
    simp only [mem_sigma,mem_range,ClipLinRows.length,ClipLinRows.rem]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length] at hij
    change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [ClipLinRows.tails_mem] at h
    simp only [ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length] at hij
    unfold cellLoss ClipLinRows.plot
    dsimp only
    have ht := ClipLinRows.bound_mul z t
    omega

def linearLoss (w z q t y : ℕ) :=
  if q≤t then
    let m := ClipLinRows.rem w z (t-q)
    let n := ClipLinRows.length w z (t-q)
    lossInterval (m+1-n) (m+1) (y-(t-q))
  else 0

theorem linear_loss_eq (hp : w≤p) :
    ∑ x ∈ sourceCells w z p linearMark q t,cellLoss y x = linearLoss w z q t y := by
  unfold linearLoss
  split
  · rename_i hq
    rw [source_linear hp hq,loss_linear_sum]
    let m := ClipLinRows.rem w z (t-q)
    let n := ClipLinRows.length w z (t-q)
    let yy := y-(t-q)
    change ∑ i ∈ range n,omitted (m-i) yy=lossInterval (m+1-n) (m+1) yy
    have hn : n≤m+1 := by unfold n m ClipLinRows.length ClipLinRows.rem;omega
    rw [←loss_interval (m+1-n) (m+1) yy (by omega),sum_Ico_eq_sum_range]
    rw [show m+1-(m+1-n)=n by omega]
    rw [←sum_range_reflect (fun i => omitted (m-i) yy) n]
    refine sum_congr rfl fun i hi => ?_
    rw [show m-(n-1-i)=m+1-n+i by have := mem_range.mp hi; omega]
  · rename_i hq
    apply sum_eq_zero
    rintro ⟨j,c,d,s⟩ hx
    rw [sourceCells_mem] at hx
    omega

theorem row_linear_eq (ha : w≤a) (hy : y≤a-w) (hp : w≤p) :
    (row ⟨a,w,z,p,a+w-y⟩ Banner.scaleLin q t).card =
      (if q≤t then ClipLinRows.vol a w z (t-q) else 0)-linearLoss w z q t y := by
  have hmark (i j c d : ℕ) : Finsupp.weight Banner.scaleLin (vec i j c d)=linearMark c d := by
    change Banner.tailLin (vec i j c d)=_
    rw [Banner.tail_eqLin]
    rfl
  rw [row_slope_sub ha hy hmark,linear_loss_eq hp]
  have hb : bareRow a w z p Banner.scaleLin q t=ClipLin.rowC a w z q t := by
    ext x
    rw [bareRow,ClipLin.rowC,mem_filter,mem_filter,Hinge.inside,entry]
    constructor
    · rintro ⟨⟨ha,hw,hz,_⟩,ht⟩
      exact ⟨⟨ha,hw,hz⟩,ht⟩
    · rintro ⟨⟨ha,hw,hz⟩,ht⟩
      refine ⟨⟨ha,hw,hz,?_⟩,ht⟩
      rw [ord_eq] at hw
      omega
  rw [hb,ClipLinRows.slices]
  split
  · rw [ClipLinRows.volume ha]
  · rfl

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Banner Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census
open Aster71.Swell
open scoped Classical
local notation "Coord" => Fin 4
variable {a w z p l d c b g Ycap t i x χ : ℕ} {xs : List Node}

def clippedRank (a w z b g Ycap t : ℕ) :=
  (ClipLinRows.plain a w z t-linearLoss w z 0 t Ycap)-
    ((if 3≤t then ClipLinRows.plain (a-b) (w-6) (z-1) (t-3) else 0)-
      linearLoss (w-6) (z-1) 3 t (Ycap+g-6))

theorem normalize_row (a w z p L : ℕ) (ω : Coord → ℕ) (q t : ℕ) :
    row ⟨a,w,z,p,L⟩ ω q t=row ⟨a,w,z,p,min L (a+w)⟩ ω q t := by
  ext x
  simp only [row,FrameBounds.cells,Bevel.tiles,mem_filter]
  constructor
  · rintro ⟨⟨hx,hL⟩,hr⟩
    refine ⟨⟨hx,le_min hL ?_⟩,hr⟩
    obtain ⟨ha,hw,_,_⟩ := Hinge.inside.mp hx
    rw [Bevel.slope_eq,ord_eq] at *
    omega
  · rintro ⟨⟨hx,hL⟩,hr⟩
    exact ⟨⟨hx,hL.trans (min_le_left ..)⟩,hr⟩

theorem clipped_rank_eq {E : Type} [Field E] {H : MvPolynomial Coord E}
    (ha : w≤a) (hY : Ycap≤a-w) (hb : b≤a) (hw : 6≤w)
    (hr : w-6≤a-b) (hY' : Ycap+g-6≤(a-b)-(w-6)) (hg : g≤6)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H≤6) (hS : Bevel.topSlope H=b+g) (hT : widthLin H=3) :
    increment ⟨a,w,z,w,a+w-Ycap⟩ (FrameBounds.residual ⟨a,w,z,w,a+w-Ycap⟩ H)
      Banner.scaleLin (widthLin H) t=clippedRank a w z b g Ycap t := by
  have hmin : min (a+w-Ycap-(b+g)) ((a-b)+(w-6)) = (a-b)+(w-6)-(Ycap+g-6) := by omega
  unfold increment clippedRank FrameBounds.residual
  simp only [hdg,hind,hZ,hS,hT]
  rw [normalize_row (a-b) (w-6) (z-1) (w-Bevel.topPair H) (a+w-Ycap-(b+g)),hmin]
  rw [row_linear_eq ha hY le_rfl,row_linear_eq hr hY' (Nat.sub_le_sub_left hP _)]
  simp only [if_pos (Nat.zero_le _),Nat.sub_zero,ClipLinRows.plain_eq ha,ClipLinRows.plain_eq hr]

theorem cropRank (i x : ℕ) (xs : List Node) (a w z b g Ycap : ℕ) :
    rowSeries (clippedRank a w z b g Ycap) w 5 9 0 i x xs =
    rowSeries (clippedRank a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hb := ClipLinRows.bound_le z t; omega
  have hz : ClipLinRows.plain a w z t = 0 := by
    simp only [ClipLinRows.plain,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  simp only [clippedRank,hz,Nat.zero_sub,zero_mul]

structure ClipCard (χ b a w z Ycap g l e c : ℕ) extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l e where
  sizeB : b≤a
  width6 : 6≤w
  allowY : Ycap≤a-w
  allowResidual : Ycap+g-6≤(a-b)-(w-6)
  supply : ∃ P : ℕ, LinearPermit b 6 a w P ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),clippedRank a w z b g Ycap t*r t)≤c ∧
    ∀ t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l e t (r t)

theorem clipCard (h : Affine.ClipLin.linearPage χ b 6 a w l d p i x xs=true)
    (hb : b≤a) (hw : 6≤w) (hy : Ycap≤a-w) (hr : Ycap+g-6≤(a-b)-(w-6))
    (hc : rowSeries (clippedRank a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c) :
    ClipCard χ b a w z Ycap g l d c := by
  obtain ⟨ha,hp,hx⟩ := Affine.ClipLin.linearPage_basic h
  refine ⟨ha,hb,hw,hy,hr,p,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRank,rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hc
    exact hc
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := Affine.ClipLin.line_march ha.positive hk hx
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.SlopeTrim
end

set_option autoImplicit false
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
variable {L₀ L₁ t₀ δ Ycap₀₀ Ycap₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ Ycap : ℕ}


def TrimFunds (b u a w z q₀ t₀ r₀ l d c χ Ycap g L h : ℕ) :=
  ∃ L₀ m e δ ξ,L₀≤a+w-Ycap ∧ d+5*ξ≤e ∧
    (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
    allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ (b+g) m e δ c

def TrimCoverage (b u a w z q₀ t₀ r₀ l d c χ Ycap i j g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → i≤L → L<j →
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h
theorem Ticket.soundTrim (x : Ticket) (htrim : Ycap≤x.trim)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g g i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h := by
  rcases x with ⟨m,e,j,δ,Ycap₀,M,V,C,B,R,Z₁⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Ycap₀,m,e,δ+(1007-h)*Z₁,R,Nat.sub_le_sub_left htrim _,he,hopt,tilt_down ha hr hh,
    slide_sound hm hr hh,hL,hL₀,hL₁,hw,
    by exact (changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩

variable {i' : ℕ}

theorem agreeTrim {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c χ g g j i xs=true)
    (hy : xs.all (fun x => decide (Ycap≤x.trim))=true) :
    TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hy
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.soundTrim hy.1 hx.1 hh hl he hd
    exact ih hx.2 hy.2 h L hh hd (by omega) hr

theorem TrimCoverage.join
    (h₀ : TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g)
    (h₁ : TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap j i' g) :
    TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i i' g := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with hj | hj
  · exact h₀ h L hh hd hl hj
  · exact h₁ h L hh hd hj hr

end Aster71.Bevel.Tilt
end
end UnitSlopeLinear
