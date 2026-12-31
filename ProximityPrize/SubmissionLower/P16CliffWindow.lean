import ProximityPrize.SubmissionLower.P16TiltRank7113
import ProximityPrize.SubmissionLower.P16CliffAward

section PackP16Slateord7_14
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
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Bevel.Spot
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
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
theorem allowed_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1031) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem lower_line (hh : h≤1031) (hline : OnLine p q 0 h 1031) (hi : i=131071*b ∨ 132102*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132102*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132102))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132102 by omega)).trans hi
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
    (hi : i=131071*b ∨ 132102*b≤ i) (hj : max i (132102*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031)
    (hh : h≤1031) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := GoodB.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := GoodB.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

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

end Pine71.Bevel.Spot
end
end



set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Bevel.Spot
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
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031 &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031 &&
    slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j


def FundsB (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Y₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,Spot.allowed_down ha hr hh,
    slide_sound hm hr,hL,hL₀,hL₁,hw,
    Spot.GoodB.trapezoid ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Pine71.Bevel.Spot
end
end


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
  ∀ h L g,h≤1031 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
  Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178305+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c)
    (hh : h≤1031) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178305) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ L₀ L₁ m e δ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
      allowed (131071+h) L m e ∧ Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Pine71.Bevel.Spot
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
namespace Pine71.Bevel.Tilt
open Pine71.Bevel.Spot
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
theorem tilt_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1031) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem tilt_line (hh : h≤1031) (hline : OnLine p q 0 h 1031) (hi : i=131071*b ∨ 132102*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132102*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132102))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132102 by omega)).trans hi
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
    (hi : i=131071*b ∨ 132102*b≤ i) (hj : max i (132102*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1031*R) c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1031*R) c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031)
    (hh : h≤1031) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hx₀ : OnLine p q (δ+1031*R) (δ+(1031-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1031).sub hq (by decide) hh le_rfl).right R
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

end Pine71.Bevel.Tilt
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
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
  decide (d+5*x.rate≤e ∧ (x.rate=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1031*x.cost) c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031 &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+1031*x.cost) c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031 &&
    slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j x.bonus x.rate χ x.cost


def FundsB (b u a w z q₀ t₀ r₀ l d c χ g L h : ℕ) :=
  ∃ L₀ L₁ m e δ ξ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
    allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Y₀,b+g₁,m,e,δ+(1031-h)*Z₁,R,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,hopt,tilt_down ha hr hh,
    slide_sound hm hr hh,hL,hL₀,hL₁,hw,
    by exact (changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩

end Pine71.Bevel.Tilt
end
end


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
  ∀ h L g,h≤1031 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
  Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178305+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c χ)
    (hh : h≤1031) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178305) (H : Form k)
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
    (hh : h≤1031) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178305) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (h14 : (χ=14 ∨ χ=16) → b+3 ≤ topSlope H) :
    ∃ L₀ L₁ m e δ ξ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
      allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd le_rfl
    (Nat.lt_succ_self L) (by unfold firstSlope;split <;> omega) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Pine71.Bevel.Tilt
end
end
end TiltCoverage

section TiltPlans
namespace Pine71.Bevel.Tilt
def PlanD (b u r : ℕ) := ∃ a w z p l d c, Swell.Tilt.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c 0 ∧
  (b=11 → MapReady b u a w z p 2 r l d c 1)
end Pine71.Bevel.Tilt
end TiltPlans

namespace Pine71.Swell

def Affine.Span (b u r χ i j : ℕ) := ∃ a w z p l d c,
    (∀ q cut : Bool, Affine.CardD ((χ,r,if q=true ∧ r=2 then cut else false),q) b u a w z p r l d c) ∧ Bevel.Tilt.Coverage b u a w z p 2 r l d c χ i j (Bevel.Tilt.firstSlope χ j) u

def Affine.Window (b u r χ i j : ℕ) :=
  ∀ L, i≤L → L<j → Affine.Span b u r χ L (L+1)

def Affine.Plan (b u r χ : ℕ) :=
  Affine.Window b u r χ (131071*b) ((b+u)*178305+1)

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

end Pine71.Swell
end UnitSlateord8_12

section UnitSlopeLinear
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Pine71.SlopeTrim
open Pine71.Contact Pine71.Biv Finset Koala73.Geometry.HalyardP16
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

end Pine71.SlopeTrim
end

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Pine71.SlopeTrim

open Pine71.Contact Pine71.Banner Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census
open Pine71.Swell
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

end Pine71.SlopeTrim
end

set_option autoImplicit false
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
  ∀ h L,h≤1031 → (131071+h)*b≤L → i≤L → L<j →
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h
theorem Ticket.soundTrim (x : Ticket) (htrim : Ycap≤x.trim)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g g i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Ycap₀,m,e,δ+(1031-h)*Z₁,R,Nat.sub_le_sub_left htrim _,he,hopt,tilt_down ha hr hh,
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

end Pine71.Bevel.Tilt
end
end UnitSlopeLinear

section UnitPairLin
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Pine71.SlopeTrim

open Contact Biv Finset Koala73.Geometry.HalyardP16 Koala73.Geometry MvPolynomial
open scoped Classical
variable {a w z p q t y : ℕ}

def pairedTails (w z p t : ℕ) := (ClipLinRows.tails w z t).filter (fun x => x.2.1+x.2.2.1≤p)
def pairLength (w z p t : ℕ) :=
  min (ClipLinRows.length w z t) (p+ClipLinRows.bound z t+1-t)

theorem pairedTails_mem {b c d s : ℕ} :
    (b,c,d,s) ∈ pairedTails w z p t ↔ b+2*c+3*d+s=w ∧ d≤z ∧ c+2*d=t ∧ c+d≤p := by
  rw [pairedTails,mem_filter,ClipLinRows.tails_mem]
  simp only [and_assoc]

theorem source_paired (hq : q≤t) :
    sourceCells w z p linearMark q t = pairedTails w z p (t-q) := by
  ext x
  obtain ⟨i,c,d,s⟩ := x
  rw [sourceCells_mem,pairedTails_mem]
  unfold linearMark
  constructor <;> intro h <;> omega

theorem sum_paired (f : Cell → ℕ) :
    ∑ x ∈ pairedTails w z p t,f x =
      ∑ i ∈ range (pairLength w z p t),
        ∑ j ∈ range (ClipLinRows.rem w z t-i+1),f (ClipLinRows.plot w z t ⟨i,j⟩) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ClipLinRows.plot w z t x)
    (fun y _ => ⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem] at hij
    rw [ClipLinRows.plot,pairedTails_mem]
    unfold ClipLinRows.rem
    dsimp only
    have hz := ClipLinRows.bound_le z t
    have ht := ClipLinRows.bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [pairedTails_mem] at h
    simp only [mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem]
    obtain ⟨h₀,h₁,h₂,hp⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,pairLength,ClipLinRows.length] at hij
    change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [pairedTails_mem] at h
    simp only [ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂,_⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · intros
    rfl

def pairedLoss (w z p q t y : ℕ) :=
  if q≤t then
    let m := ClipLinRows.rem w z (t-q)
    let n := pairLength w z p (t-q)
    lossInterval (m+1-n) (m+1) (y-(t-q))
  else 0

theorem paired_loss_eq :
    ∑ x ∈ sourceCells w z p linearMark q t,cellLoss y x = pairedLoss w z p q t y := by
  unfold pairedLoss
  split
  · rename_i hq
    rw [source_paired hq,sum_paired]
    let m := ClipLinRows.rem w z (t-q)
    let n := pairLength w z p (t-q)
    let yy := y-(t-q)
    have hn : n≤m+1 := by unfold n m pairLength ClipLinRows.length ClipLinRows.rem; omega
    have hn' : n≤ClipLinRows.length w z (t-q) := min_le_left ..
    have hinner (i : ℕ) (hi : i∈range n) :
        (∑ j ∈ range (m-i+1),
          cellLoss y (ClipLinRows.plot w z (t-q) ⟨i,j⟩)) = omitted (m-i) yy := by
      have hi' := mem_range.mp hi
      rw [←omit_eq]
      refine sum_congr rfl fun j hj => ?_
      unfold cellLoss ClipLinRows.plot
      dsimp only
      have ht := ClipLinRows.bound_mul z (t-q)
      change y-((t-q-2*(ClipLinRows.bound z (t-q)-i))+2*(ClipLinRows.bound z (t-q)-i)+(m-i-j)) = _
      unfold yy
      omega
    change (∑ i ∈ range n,∑ j ∈ range (m-i+1),
      cellLoss y (ClipLinRows.plot w z (t-q) ⟨i,j⟩)) = _
    rw [sum_congr rfl hinner,←loss_interval (m+1-n) (m+1) yy (by omega),
      sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
      ←sum_range_reflect (fun i => omitted (m-i) yy) n]
    refine sum_congr rfl fun i hi => ?_
    rw [show m-(n-1-i)=m+1-n+i by have := mem_range.mp hi; omega]
  · rename_i hq
    apply sum_eq_zero
    rintro ⟨j,c,d,s⟩ hx
    rw [sourceCells_mem] at hx
    omega


def pairedPlain (a w z p t : ℕ) :=
  let m := ClipLinRows.rem w z t
  let n := pairLength w z p t
  let h := 2*(a-ClipLinRows.cut z t)+2
  n*(6*(m+1)*(h-m)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem paired_volume (ha : w≤a) :
    ∑ x ∈ pairedTails w z p t,(a+1-prefixDegree x)=pairedPlain a w z p t := by
  rw [sum_paired]
  have hm (i : ℕ) (hi : i ∈ range (pairLength w z p t)) :
      (∑ j ∈ range (ClipLinRows.rem w z t-i+1),
        (a+1-prefixDegree (ClipLinRows.plot w z t ⟨i,j⟩))) =
      ∑ j ∈ range (ClipLinRows.rem w z t-i+1),(a+1-(j+ClipLinRows.cut z t+i)) := by
    refine sum_congr rfl fun j hj => ?_
    have hb := ClipLinRows.bound_mul z t
    have hp := (mem_range.mp hi).trans_le (min_le_left .. : pairLength w z p t≤ClipLinRows.length w z t)
    unfold prefixDegree ClipLinRows.plot ClipLinRows.cut
    dsimp only
    unfold ClipLinRows.length at hp
    omega
  rw [sum_congr rfl hm]
  let m := ClipLinRows.rem w z t
  let n := pairLength w z p t
  let h := 2*(a-ClipLinRows.cut z t)+2
  have hbound : n≤ClipLinRows.length w z t := min_le_left ..
  have hz : m≤h := by
    have hb := ClipLinRows.bound_mul z t
    unfold h m ClipLinRows.rem ClipLinRows.cut
    omega
  let L := 6*(m+1)*(h-m)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ) = ↑(h-m) := by unfold h at *;omega
  have he : ClipLinRows.integrated m (↑(h-m:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold ClipLinRows.integrated L R
    by_cases hn : n=0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
      Nat.cast_sub (show 1≤2*n by omega)]
    ring
  have hEq := ClipLinRows.families ha hbound
  rw [hh,he] at hEq
  let B := ∑ i ∈ range n,∑ j ∈ range (m-i+1),(a+1-(j+ClipLinRows.cut z t+i))
  change 12*(B:ℤ) = (↑(n*L):ℤ)-↑(n*R) at hEq
  have hpos : (0:ℤ)≤12*B := by positivity
  have hnon : n*R≤n*L := by
    exact_mod_cast (show (↑(n*R):ℤ)≤↑(n*L) by linarith only [hEq,hpos])
  rw [←Int.ofNat_sub hnon] at hEq
  have hout : 12*B=n*L-n*R := by exact_mod_cast hEq
  change B=n*(L-R)/12
  rw [Nat.mul_sub,←hout]
  omega

theorem paired_bare (ha : w≤a) :
    (bareRow a w z p Banner.scaleLin q t).card =
      if q≤t then pairedPlain a w z p (t-q) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq,←paired_volume ha]
    let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ Banner.tailLin x+q=t then 1 else 0
    have he : bareRow a w z p Banner.scaleLin q t =
        (Contact.entries a w w).filter (fun x => x 3≤z ∧ x 2+x 3≤p ∧ Banner.tailLin x+q=t) := by
      ext x
      simp only [bareRow,mem_filter,Hinge.inside,entry,ord_eq]
      change (x.degree≤a ∧ x 1+2*(x 2)+3*(x 3)≤w ∧ x 3≤z ∧ x 2+x 3≤p) ∧
        Banner.tailLin x+q=t ↔ _
      constructor <;> intro h <;> omega
    rw [he,card_filter]
    simp only [pairedTails,ClipLinRows.tails,←Finset.filter_filter,sum_filter]
    change ∑ x ∈ Contact.entries a w w,f x = _
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if d≤z ∧ c+d≤p ∧ c+2*d+q=t then 1 else 0) = _
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega),and_left_comm, and_assoc, and_comm]
    by_cases hz : d≤z <;> by_cases hc : c+2*d=t-q <;> by_cases hp : c+d≤p <;> simp [hz,hc,hp,prefixDegree]
  · rw [ite_eq_right hq,card_eq_zero]
    refine eq_empty_of_forall_notMem fun x hx => hq ?_
    unfold bareRow at hx
    exact (mem_filter.mp hx).2 ▸ Nat.le_add_left _ _

theorem row_paired_eq (ha : w≤a) (hy : y≤a-w) :
    (row ⟨a,w,z,p,a+w-y⟩ Banner.scaleLin q t).card =
      (if q≤t then pairedPlain a w z p (t-q) else 0)-pairedLoss w z p q t y := by
  have hmark (i j c d : ℕ) : Finsupp.weight Banner.scaleLin (vec i j c d)=linearMark c d := by
    change Banner.tailLin (vec i j c d)=_
    rw [Banner.tail_eqLin]
    rfl
  rw [row_slope_sub ha hy hmark,paired_loss_eq,paired_bare ha]


def pairedRank (a w z p b r g Ycap t : ℕ) :=
  (pairedPlain a w z p t-pairedLoss w z p 0 t Ycap)-
    ((if 3≤t then pairedPlain (a-b) (w-6) (z-1) (p-r) (t-3) else 0)-
      pairedLoss (w-6) (z-1) (p-r) 3 t (Ycap+g-6))

theorem paired_rank_eq {E : Type} [Field E] {H : MvPolynomial (Fin 4) E}
    {b r g Ycap : ℕ}
    (ha : w≤a) (hY : Ycap≤a-w) (hb : b≤a) (hw : 6≤w)
    (hr : w-6≤a-b) (hY' : Ycap+g-6≤(a-b)-(w-6)) (hg : g≤6)
    (hdg : H.totalDegree=b) (hind : Census.idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=r) (hS : Bevel.topSlope H=b+g) (hT : Banner.widthLin H=3) :
    increment ⟨a,w,z,p,a+w-Ycap⟩ (FrameBounds.residual ⟨a,w,z,p,a+w-Ycap⟩ H)
      Banner.scaleLin (Banner.widthLin H) t=pairedRank a w z p b r g Ycap t := by
  have hmin : min (a+w-Ycap-(b+g)) ((a-b)+(w-6)) = (a-b)+(w-6)-(Ycap+g-6) := by omega
  unfold increment pairedRank FrameBounds.residual
  simp only [hdg,hind,hZ,hP,hS,hT]
  rw [normalize_row (a-b) (w-6) (z-1) (p-r) (a+w-Ycap-(b+g)),hmin]
  rw [row_paired_eq ha hY,row_paired_eq hr hY']
  simp only [if_pos (Nat.zero_le _),Nat.sub_zero]


open Swell

theorem cropPairRank (i x : ℕ) (xs : List Node) (a w z p b r g Ycap : ℕ) :
    rowSeries (pairedRank a w z p b r g Ycap) w 5 9 0 i x xs =
    rowSeries (pairedRank a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hz := ClipLinRows.bound_le z t; omega
  have hz : pairedPlain a w z p t=0 := by
    simp only [pairedPlain,pairLength,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_min,
      Nat.zero_mul,Nat.zero_div]
  simp only [pairedRank,hz,Nat.zero_sub,zero_mul]

structure PairCard (χ b a w z p r Ycap g l d c : ℕ)
    : Prop extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l d where
  sizeB : b≤a
  width6 : 6≤w
  allowY : Ycap≤a-w
  allowResidual : Ycap+g-6≤(a-b)-(w-6)
  supply : ∃ P,LinearPermit b 6 a w P ∧ ∃ cost : ℕ→ℕ,
    (∑ t ∈ range (w+1),pairedRank a w z p b r g Ycap t*cost t)≤c ∧
    ∀ t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l d t (cost t)

theorem pairCard {χ b r Ycap g l d c P i x : ℕ} {xs : List Node}
    (h : Affine.ClipLin.linearPage χ b 6 a w l d P i x xs=true)
    (hb : b≤a) (hw : 6≤w) (hy : Ycap≤a-w) (hr : Ycap+g-6≤(a-b)-(w-6))
    (hc : rowSeries (pairedRank a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c) :
    PairCard χ b a w z p r Ycap g l d c := by
  obtain ⟨ha,hp,hx⟩ := Affine.ClipLin.linearPage_basic h
  refine ⟨ha,hb,hw,hy,hr,P,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropPairRank,rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hc
    exact hc
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := Affine.ClipLin.line_march ha.positive hk hx
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩


theorem PairCard.zero_grade {χ b a w z p r g g' l d c : ℕ}
    (h : PairCard χ b a w z p r 0 g l d c) (hg : g≤6) (hg' : g'≤6) :
    PairCard χ b a w z p r 0 g' l d c := by
  obtain ⟨P,hP,cost,hprice,hunit⟩ := h.supply
  have he (t : ℕ) : pairedRank a w z p b r g' 0 t=pairedRank a w z p b r g 0 t := by
    simp [pairedRank,Nat.sub_eq_zero_of_le hg,Nat.sub_eq_zero_of_le hg']
  refine ⟨h.toBasics,h.sizeB,h.width6,h.allowY,?_,P,hP,cost,?_,hunit⟩
  · simp [Nat.sub_eq_zero_of_le hg']
  · simpa only [he] using hprice

end Pine71.SlopeTrim

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
noncomputable section
namespace Pine71.Swell.PairCalc
open Finset
open Pine71.SlopeTrim
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def table (a w z p t : ℕ) :=
  ∑ i ∈ range (pairLength w z p t),∑ j ∈ range (ClipLinRows.rem w z t-i+1),
    (a+1-(j+ClipLinRows.cut z t+i))

theorem plain_table (ha : w ≤ a) : pairedPlain a w z p t = table a w z p t := by
  let m := ClipLinRows.rem w z t
  let n := pairLength w z p t
  let h := 2*(a-ClipLinRows.cut z t)+2
  have hbound : n ≤ ClipLinRows.length w z t := min_le_left ..
  have hz : m ≤ h := by
    have hb := ClipLinRows.bound_mul z t
    unfold h m ClipLinRows.rem ClipLinRows.cut
    omega
  let L := 6*(m+1)*(h-m)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ) = ↑(h-m) := by unfold h at *;omega
  have he : ClipLinRows.integrated m (↑(h-m:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold ClipLinRows.integrated L R
    by_cases hn : n=0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  have hEq := ClipLinRows.families ha hbound
  rw [hh,he] at hEq
  let B := table a w z p t
  change 12*(B:ℤ) = (↑(n*L):ℤ)-↑(n*R) at hEq
  have hnon : n*R ≤ n*L := by
    exact_mod_cast (show (↑(n*R):ℤ)≤↑(n*L) by linarith only [hEq,show (0:ℤ) ≤ 12*B by positivity])
  rw [←Int.ofNat_sub hnon] at hEq
  have hout : 12*B=n*L-n*R := by exact_mod_cast hEq
  change n*(L-R)/12=B
  rw [Nat.mul_sub,←hout]
  omega

def partialRow (a w z p q t : ℕ) := if q ≤ t then pairedPlain a w z p (t-q) else 0

theorem shrink (ha : w ≤ a) (hb : b ≤ a) (hw : 6 ≤ w) (hres : w-6 ≤ a-b)
    (hb₀ : 3 ≤ b) (hz : 1 ≤ z) (hp : 2 ≤ r) (hr : r ≤ p) :
    partialRow (a-b) (w-6) (z-1) (p-r) 3 t ≤ partialRow a w z p 0 t := by
  by_cases ht : 3 ≤ t
  · simp only [partialRow,if_pos ht,if_pos (Nat.zero_le _),Nat.sub_zero,plain_table ha,plain_table hres]
    have hbound : ClipLinRows.bound (z-1) (t-3)+1 ≤ ClipLinRows.bound z t ∧
        ClipLinRows.bound z t ≤ ClipLinRows.bound (z-1) (t-3)+2 := by
      unfold ClipLinRows.bound;omega
    have hlen : pairLength (w-6) (z-1) (p-r) (t-3) ≤ pairLength w z p t := by
      unfold pairLength ClipLinRows.length;omega
    have hm : ClipLinRows.rem (w-6) (z-1) (t-3) ≤ ClipLinRows.rem w z t := by
      unfold ClipLinRows.rem;omega
    unfold table
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun _ _ _ => Nat.zero_le _)) ?_
    refine sum_le_sum fun i _ => ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _ => Nat.zero_le _)) ?_
    refine sum_le_sum fun j _ => ?_
    unfold ClipLinRows.cut
    omega
  · simp [partialRow,ht]

def whole (a w z p q t : ℕ) : ℤ := 12*(partialRow a w z p q t:ℤ)

def gate (w z p q i j : ℕ) : Bool :=
  decide (j ≤ q ∨ q+(w+z)/2 < i ∨
    (q ≤ i ∧ j ≤ q+(w+z)/2+1 ∧
      (j ≤ q+2*z+1 ∨ q+2*z < i) ∧
      (j ≤ q+p+1 ∨ (q+p < i ∧ j ≤ q+(w-p)+1) ∨ q+(w-p) < i)))

theorem integrated_cubic {f g t : ℕ → ℕ}
    (hf : LinearOn n f) (hg : LinearOn n g) (ht : LinearOn n t) :
    Cubic n (fun k => ClipLinRows.integrated (f k) (g k) (t k)) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨e,x,ht⟩ := ht
  let A := 6*(a+1)*c+3*(a+1+c)+1
  let B := 6*((a+1)*d+b*c)+3*(b+d)
  let C := 6*b*d
  let U := -3*(a+1+c)-3
  let V := -3*(b+d)
  refine ⟨A*e+U*e^2+2*e^3,
    A*x+B*e+2*e*x*U+V*e^2+6*e^2*x,
    B*x+C*e+U*x^2+2*e*x*V+6*e*x^2,C*x+V*x^2+2*x^3,fun k hk => ?_⟩
  dsimp only
  rw [hf k hk,hg k hk,ht k hk]
  unfold ClipLinRows.integrated A B C U V
  ring

theorem phase (ha : w ≤ a) (hz : 3*z ≤ w) (hp : 2*p ≤ w) (he : w ≤ 2*p+z)
    (hc : gate w z p q i j=true) : Series (whole a w z p q) 2 i j := by
  intro r hr
  let n := many (j-i) 2 r
  let T := fun k => i+r+2*k-q
  have hT (k) (hk : k < n) : i ≤ i+r+2*k ∧ i+r+2*k < j := by
    have hstep := (within (by decide : 0 < 2) hr).mp hk
    omega
  rw [gate,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj,hf,hl⟩
  · apply Cubic.zero
    intro k hk
    have := hT k hk
    simp [whole,partialRow,show ¬q ≤ i+r+2*k by omega]
  · apply Cubic.zero
    intro k hk
    have := hT k hk
    have he : pairLength w z p (T k)=0 := by
      unfold pairLength ClipLinRows.length ClipLinRows.bound T
      omega
    simp only [whole,partialRow,if_pos (show q ≤ i+r+2*k by omega),pairedPlain]
    change 12*((pairLength w z p (T k)*_/12:ℕ):ℤ)=0
    rw [he];simp
  have hu (k) (hk : k < n) :
      2*T k ≤ w+ClipLinRows.bound z (T k) ∧ T k ≤ p+ClipLinRows.bound z (T k) ∧
      T k ≤ a ∧ ClipLinRows.bound z (T k) ≤ T k := by
    have := hT k hk
    unfold ClipLinRows.bound T
    omega
  have hlin : LinearOn n (fun k => ClipLinRows.bound z (T k)) := by
    rcases hf with h|h
    · refine ⟨↑((i+r-q)/2:ℕ),1,fun k hk => ?_⟩
      have := hT k hk
      unfold ClipLinRows.bound T
      try dsimp only
      omega
    · refine ⟨z,0,fun k hk => ?_⟩
      have := hT k hk
      unfold ClipLinRows.bound T
      try dsimp only
      omega
  obtain ⟨c,d,hlin⟩ := hlin
  have hrem : LinearOn n (fun k => ClipLinRows.rem w z (T k)) := by
    refine ⟨(w:ℤ)+c-2*(i+r-(q:ℤ)),d-4,fun k hk => ?_⟩
    have := hu k hk
    unfold ClipLinRows.rem
    rw [Nat.cast_sub this.1,Nat.cast_add,hlin k hk]
    unfold T
    rw [Nat.cast_mul,Nat.cast_sub (by omega : q ≤ i+r+2*k)]
    push_cast
    ring
  have hht : LinearOn n (fun k => 2*(a-ClipLinRows.cut z (T k))+2-ClipLinRows.rem w z (T k)) := by
    refine ⟨2*(a:ℤ)+2-w+c,d,fun k hk => ?_⟩
    have hv := hu k hk
    have eq : 2*(a-ClipLinRows.cut z (T k))+2-ClipLinRows.rem w z (T k) =
        2*a+2-w+ClipLinRows.bound z (T k) := by
      unfold ClipLinRows.cut ClipLinRows.rem
      omega
    dsimp only
    rw [eq,Nat.cast_add,hlin k hk,Nat.cast_sub (by omega : w≤2*a+2)]
    push_cast
    ring
  have hn : LinearOn n (fun k => pairLength w z p (T k)) := by
    rcases hl with h|⟨h,h'⟩|h
    · refine ⟨c+1,d,fun k hk => ?_⟩
      have hv := hT k hk
      have eq : pairLength w z p (T k) = ClipLinRows.bound z (T k)+1 := by
        unfold pairLength ClipLinRows.length T
        omega
      dsimp only
      rw [eq,Nat.cast_add,hlin k hk]
      push_cast
      ring
    · refine ⟨p+c+1-(i+r-(q:ℤ)),d-2,fun k hk => ?_⟩
      have hv := hT k hk
      have hu' := hu k hk
      have eq : pairLength w z p (T k)=p+ClipLinRows.bound z (T k)+1-T k := by
        unfold pairLength ClipLinRows.length
        have hw : p<T k ∧ T k≤w-p := by unfold T;omega
        omega
      dsimp only
      rw [eq,Nat.cast_sub (by omega : T k≤p+ClipLinRows.bound z (T k)+1),Nat.cast_add,Nat.cast_add,hlin k hk]
      unfold T
      rw [Nat.cast_sub (by omega : q ≤ i+r+2*k)]
      push_cast
      ring
    · obtain ⟨u,v,hrem'⟩ := hrem
      refine ⟨u+1,v,fun k hk => ?_⟩
      have hv := hT k hk
      have hu' := hu k hk
      have eq : pairLength w z p (T k)=ClipLinRows.rem w z (T k)+1 := by
        have hw : w-p<T k := by unfold T;omega
        unfold pairLength ClipLinRows.length ClipLinRows.rem
        omega
      dsimp only
      rw [eq,Nat.cast_add,hrem' k hk]
      push_cast
      ring
  refine (integrated_cubic hrem hht hn).congr ?_
  intro k hk
  have hv := hu k hk
  have hh := hT k hk
  have hlen : pairLength w z p (T k) ≤ ClipLinRows.length w z (T k) := min_le_left ..
  have he := ClipLinRows.families ha hlen
  simp only [whole,partialRow,if_pos (show q ≤ i+r+2*k by omega),plain_table ha,table]
  change 12*((table a w z p (T k)):ℤ) = _
  refine he.trans ?_
  congr 1
  unfold ClipLinRows.rem ClipLinRows.cut
  omega

end Pine71.Swell.PairCalc
end

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 38000
noncomputable section
namespace Pine71.Swell.PairCalc
open Finset
open Pine71.SlopeTrim
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z g : ℕ}

def edges (w z p q : ℕ) := [q,q+p+1,q+(w-p)+1,q+2*z+1,q+(w+z)/2+1]

def addBreak (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::addBreak x ys

def sorted : List ℕ → List ℕ
  | [] => []
  | x::xs => addBreak x (sorted xs)

def plan (a w z p b r : ℕ) : RowPlan where
  eval := fun t => whole a w z p 0 t - whole (a-b) (w-6) (z-1) (p-r) 3 t
  stride := 2
  valid := fun i j => gate w z p 0 i j && gate (w-6) (z-1) (p-r) 3 i j
  breaks := sorted (edges w z p 0 ++ edges (w-6) (z-1) (p-r) 3)

def legal (a w z p b r g : ℕ) := decide
    (w ≤ a ∧ b ≤ a ∧ 6 ≤ w ∧ w-6 ≤ a-b ∧ 3 ≤ b ∧ 1 ≤ z ∧ 2 ≤ r ∧ r ≤ p ∧ g ≤ 6 ∧
     3*z ≤ w ∧ 2*p ≤ w ∧ w ≤ 2*p+z ∧ 3*(z-1) ≤ w-6 ∧ 2*(p-r) ≤ w-6 ∧ w-6 ≤ 2*(p-r)+(z-1))

theorem sound (hl : legal a w z p b r g=true) :
    (plan a w z p b r).Sound (fun t => 2 * pairedRank a w z p b r g 0 t) := by
  rw [legal,decide_eq_true_eq] at hl
  obtain ⟨ha,hb,hw,hres,hb₀,hz,hp,hr,hg,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hl
  refine ⟨by change 0 < 2;decide,?_,?_⟩
  · intro t
    have hzero (w z p q t : ℕ) : pairedLoss w z p q t 0=0 := by
      simp [pairedLoss,lossInterval,lossNumerator]
    have le := shrink (t:=t) ha hb hw hres hb₀ hz hp hr
    change whole a w z p 0 t - whole (a-b) (w-6) (z-1) (p-r) 3 t = _
    rw [pairedRank,hzero,Nat.zero_add,Nat.sub_eq_zero_of_le hg,hzero,Nat.sub_zero,Nat.sub_zero]
    have ht : partialRow a w z p 0 t = pairedPlain a w z p t := by simp [partialRow]
    rw [←ht]
    change _ = 6*((2*(partialRow a w z p 0 t-partialRow (a-b) (w-6) (z-1) (p-r) 3 t):ℕ):ℤ)
    rw [Nat.cast_mul,Nat.cast_sub le]
    unfold whole
    norm_num
    ring
  intro i j hj
  change (_ && _)=true at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha h₁ h₂ h₃ hj.1).sub (phase hres h₄ h₅ h₆ hj.2)

def charge (P : RowPlan) (w s i x : ℕ) : List Node → Option ℕ
  | [] => P.splitSum (w+1) x 0 1 s P.breaks
  | ⟨j,y⟩::xs =>
    if w < s then some 0 else
    let r := max s (stop w 5 9 j)
    let d := j-i
    let b := y-x
    if i < j ∧ 4*i ≤ 3*s then
      RowPlan.add (P.splitSum r (4*((x:ℤ)*d-i*b)) (3*b) (4*d) s P.breaks)
        (charge P w r j y xs) else none

theorem bill {P : RowPlan} {f : ℕ → ℕ} {xs : List Node}
    (h : P.Sound (fun t => 2*f t)) (hs : s ≤ w+1)
    (hc : charge P w s i x xs=some c) :
    2*rowSeries f w 5 9 s i x xs ≤ c := by
  induction xs generalizing s i x c with
  | nil =>
    rw [charge] at hc
    have hv := RowPlan.split_sound h (by decide : 0 < 1) hc (R:=fun _ => x) (by intros;simp)
    rw [sum_Ico_eq_sum_range] at hv
    rw [rowSeries,Contact.loop_eq,mul_sum]
    simp_rw [←mul_assoc]
    exact hv
  | cons v xs ih =>
    obtain ⟨j,y⟩ := v
    by_cases he : w < s
    · rw [rowSeries_eq _ (by decide) hs]
      simp [show Ico s (w+1)=∅ by exact Ico_eq_empty_of_le (by omega)]
    rw [charge,if_neg he] at hc
    dsimp only at hc
    split at hc
    · rename_i ha
      obtain ⟨m,n,hm,hn,rfl⟩ := RowPlan.add_some hc
      let r := max s (stop w 5 9 j)
      have hu : r ≤ w+1 := max_le hs (min_le_left ..)
      rw [rowSeries,mul_add]
      refine add_le_add ?_ (ih hu hn)
      have H : 0 < 4*(j-i) := by omega
      have bound := RowPlan.split_sound h H hm
        (R:=fun k => x+(9*k/12-i)*(y-x)/(j-i)) (by
          intro k hk
          rw [mem_Ico] at hk
          have h₀ : i ≤ 9*k/12 := by omega
          have h₁ : 4*(9*k/12-i) ≤ 3*k-4*i := by omega
          have h₂ := Nat.div_mul_le_self ((9*k/12-i)*(y-x)) (j-i)
          have h₃ : 4*((9*k/12-i)*(y-x)/(j-i))*(j-i) ≤ (3*k-4*i)*(y-x) := by
            rw [mul_assoc]
            exact (Nat.mul_le_mul_left 4 h₂).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ h₁)
          have h₄ := Int.ofNat_le.mpr h₃
          simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (show 4*i ≤ 3*k by omega)] at h₄
          rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
          linear_combination h₄)
      rw [Contact.loop_eq,mul_sum]
      rw [sum_Ico_eq_sum_range] at bound
      simp_rw [←mul_assoc]
      exact bound
    · contradiction

def approved (a w z p b r g i x c : ℕ) (xs : List Node) :=
  legal a w z p b r g &&
    ((charge (plan a w z p b r) (min w ((w+z)/2)) 0 i x xs).any (fun n => decide (n ≤ 2*c)))

theorem enough {xs : List Node} (hc : approved a w z p b r g i x c xs=true) :
    rowSeries (pairedRank a w z p b r g 0) (min w ((w+z)/2)) 5 9 0 i x xs ≤ c := by
  rw [approved,Bool.and_eq_true] at hc
  obtain ⟨h,he⟩ := hc
  cases hs : charge (plan a w z p b r) (min w ((w+z)/2)) 0 i x xs with
  | none => rw [hs] at he;contradiction
  | some n =>
    have hv := bill (sound h) (Nat.zero_le _) hs
    rw [hs] at he
    have hn : n ≤ 2*c := of_decide_eq_true he
    omega

end Pine71.Swell.PairCalc
end

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Pine71.Swell.PairCalc
open Pine71.SlopeTrim Finset
open scoped Classical
variable {a w t y z p q i j k r n : ℕ}

def omittedAt (w z t y i j : ℕ) : ℕ :=
  y-t-(ClipLinRows.rem w z t-i-j)
def netCount (a w z t y i j : ℕ) :=
  a+1-(j+ClipLinRows.cut z t+i)-omittedAt w z t y i j
def netRows (a w z p t y : ℕ) :=
  ∑ i ∈ range (pairLength w z p t),∑ j ∈ range (ClipLinRows.rem w z t-i+1),
    netCount a w z t y i j

theorem net_eq (ha : w+y≤a) (ht : q≤t) :
    partialRow a w z p q t = netRows a w z p (t-q) y + pairedLoss w z p q t y := by
  let u := t-q
  let n := pairLength w z p u
  let m := ClipLinRows.rem w z u
  have hn : n ≤ m+1 := by unfold n m pairLength ClipLinRows.length ClipLinRows.rem;omega
  have hsum : (∑ i ∈ range n,∑ j ∈ range (m-i+1),omittedAt w z u y i j) =
      pairedLoss w z p q t y := by
    rw [pairedLoss,if_pos ht]
    change (∑ i ∈ range n,∑ j ∈ range (m-i+1),(y-u-(m-i-j))) =
      lossInterval (m+1-n) (m+1) (y-u)
    simp_rw [omit_eq]
    rw [←loss_interval (m+1-n) (m+1) (y-u) (by omega),
      sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
      ←sum_range_reflect (fun i => omitted (m-i) (y-u)) n]
    exact sum_congr rfl fun i hi => by rw [show m-(n-1-i)=m+1-n+i by have := mem_range.mp hi; omega]
  rw [partialRow,if_pos ht,plain_table (by omega : w≤a),←hsum]
  change (∑ i ∈ range n,∑ j ∈ range (m-i+1),(a+1-(j+ClipLinRows.cut z u+i))) =
    (∑ i ∈ range n,∑ j ∈ range (m-i+1),netCount a w z u y i j)+_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hb := ClipLinRows.bound_mul z u
  unfold n pairLength ClipLinRows.length at hi'
  unfold m ClipLinRows.rem at hj'
  unfold netCount omittedAt ClipLinRows.cut
  omega

theorem net_le (ht : 3≤t) :
    netRows 1450138 581131 169013 262598 (t-3) 205514 ≤
      netRows 1450149 581137 169014 262600 t 205516 := by
  have hb : ClipLinRows.bound 169013 (t-3)+1 ≤ ClipLinRows.bound 169014 t ∧
      ClipLinRows.bound 169014 t ≤ ClipLinRows.bound 169013 (t-3)+2 := by
    unfold ClipLinRows.bound;omega
  have hn : pairLength 581131 169013 262598 (t-3) ≤ pairLength 581137 169014 262600 t := by
    unfold pairLength ClipLinRows.length;omega
  have hm : ClipLinRows.rem 581131 169013 (t-3) ≤ ClipLinRows.rem 581137 169014 t := by
    unfold ClipLinRows.rem;omega
  unfold netRows
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => Nat.zero_le _)) ?_
  refine sum_le_sum fun i _ => ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _ => Nat.zero_le _)) ?_
  refine sum_le_sum fun j _ => ?_
  unfold netCount omittedAt ClipLinRows.cut
  omega

def lossZ (w z p q y t : ℕ) : ℤ := 12*(pairedLoss w z p q t y:ℤ)
theorem loss_small (hy : 2*y≤w) (hp : y≤p) (hz : y≤2*z)
    (ht : q≤t) (hu : t<q+y) :
    lossZ w z p q y t = 6*((↑((t-q)/2:ℕ):ℤ)+1)*↑(y-(t-q):ℕ)*(↑(y-(t-q):ℕ)+1) := by
  let m := ClipLinRows.rem w z (t-q)
  let u := y-(t-q)
  let n := (t-q)/2+1
  have hn : pairLength w z p (t-q)=n := by
    unfold pairLength ClipLinRows.length ClipLinRows.bound n;omega
  have hm : u+n≤m+1 := by unfold n u m ClipLinRows.rem ClipLinRows.bound;omega
  have he : lossNumerator (m+1) u=lossNumerator (m+1-n) u+3*n*u*(u+1) := by
    unfold lossNumerator
    rw [min_eq_right (by omega : u≤m+1), min_eq_right (by omega : u≤m+1-n)]
    dsimp only
    rw [show m+1-u=(m+1-n-u)+n by omega]
    ring
  rw [lossZ,pairedLoss,if_pos ht]
  change 12*(lossInterval (m+1-pairLength w z p (t-q)) (m+1) u:ℤ)=_
  rw [hn,lossInterval,he,Nat.add_sub_cancel_left]
  have h : 6 ∣ 3*n*u*(u+1) := by
    rcases Nat.even_or_odd u with ⟨k,hk⟩|⟨k,hk⟩ <;> rw [hk]
    · exact ⟨n*k*(k+k+1),by ring⟩
    · exact ⟨n*(2*k+1)*(k+1),by ring⟩
  have hh : 12*(3*n*u*(u+1)/6)=6*n*u*(u+1) := by
    calc
      _ = 2*(6*(3*n*u*(u+1)/6)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' h];ring
  have hZ := congrArg (fun x : ℕ => (x:ℤ)) hh
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at hZ
  unfold n at hZ
  rw [Nat.cast_add,Nat.cast_one] at hZ
  exact hZ

def lossCut (q y i j : ℕ) := decide (j ≤ q ∨ q+y ≤ i ∨ (q ≤ i ∧ j ≤ q+y))
theorem lossSeries (hy : 2*y≤w) (hp : y≤p) (hz : y≤2*z)
    (hc : lossCut q y i j=true) : Series (lossZ w z p q y) 2 i j := by
  intro r hr
  let n := many (j-i) 2 r
  have hT (k) (hk : k<n) : i ≤ i+r+2*k ∧ i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rw [lossCut,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj⟩
  · apply Cubic.zero
    intro k hk
    have := hT k hk
    simp [lossZ,pairedLoss,if_neg (show ¬q ≤ i+r+2*k by omega)]
  · apply Cubic.zero
    intro k hk
    have := hT k hk
    simp [lossZ,pairedLoss,if_pos (show q ≤ i+r+2*k by omega),
      show y-(i+r+2*k-q)=0 by omega,lossInterval,lossNumerator]
  let A : ℤ := ↑((i+r-q)/2:ℕ)+1
  let B : ℤ := (y:ℤ)+q-i-r
  refine ⟨6*A*B*(B+1),6*(B*(B+1)-2*A*(2*B+1)),6*(4*A-2*(2*B+1)),24,fun k hk => ?_⟩
  have := hT k hk
  dsimp only
  rw [loss_small hy hp hz (by omega : q ≤ i+r+2*k) (by omega)]
  have ha : (↑((i+r+2*k-q)/2:ℕ):ℤ)+1=A+k := by unfold A;omega
  have hb : (↑(y-(i+r+2*k-q):ℕ):ℤ)=B-2*k := by unfold B;omega
  rw [ha,hb]
  ring

def kept (a w z p q y t : ℕ) := whole a w z p q t - lossZ w z p q y t
def highPlan : RowPlan where
  eval := fun t => kept 1450149 581137 169014 262600 0 205516 t -
    kept 1450138 581131 169013 262598 3 205514 t
  stride := 2
  valid := fun i j => gate 581137 169014 262600 0 i j && gate 581131 169013 262598 3 i j &&
    lossCut 0 205516 i j && lossCut 3 205514 i j
  breaks := sorted (edges 581137 169014 262600 0 ++ edges 581131 169013 262598 3 ++ [205516,205517])

theorem kept_eq (ha : w+y≤a) (ht : q≤t) :
    kept a w z p q y t = 12*(netRows a w z p (t-q) y:ℤ) := by
  rw [kept,whole,lossZ,net_eq ha ht,Nat.cast_add]
  ring

abbrev highCost := pairedRank 1450149 581137 169014 262600 11 2 4 205516
theorem highSound : highPlan.Sound (fun t => 2*highCost t) := by
  refine ⟨by change 0<2;decide,?_,?_⟩
  · intro t
    change kept 1450149 581137 169014 262600 0 205516 t -
      kept 1450138 581131 169013 262598 3 205514 t = 6*((2*highCost t:ℕ):ℤ)
    rw [kept_eq (by decide : 581137+205516≤1450149) (Nat.zero_le t)]
    have hu := net_eq (z:=169014) (p:=262600) (by decide : 581137+205516≤1450149) (Nat.zero_le t)
    rw [partialRow,if_pos (Nat.zero_le t),Nat.sub_zero] at hu
    unfold highCost pairedRank
    rw [hu,Nat.add_sub_cancel]
    by_cases ht : 3≤t
    · have hv := net_eq (z:=169013) (p:=262598) (by decide : 581131+205514≤1450138) ht
      rw [partialRow,if_pos ht] at hv
      rw [kept_eq (by decide : 581131+205514≤1450138) ht]
      change 12*(netRows 1450149 581137 169014 262600 t 205516:ℤ)-_ =
        6*((2*(netRows 1450149 581137 169014 262600 t 205516-
          ((if 3≤t then pairedPlain 1450138 581131 169013 262598 (t-3) else 0)-
           pairedLoss 581131 169013 262598 3 t 205514)):ℕ):ℤ)
      rw [if_pos ht,hv,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_sub (net_le ht)]
      push_cast
      ring
    · simp [kept,whole,partialRow,lossZ,pairedLoss,ht]
      ring
  intro i j hj
  change (_ && _ && _ && _)=true at hj
  simp only [Bool.and_eq_true] at hj
  exact ((phase (by decide : 581137≤1450149) (by decide) (by decide) (by decide) hj.1.1.1).sub
    (lossSeries (by decide : 2*205516≤581137) (by decide) (by decide) hj.1.2)).sub
    ((phase (by decide : 581131≤1450138) (by decide) (by decide) (by decide) hj.1.1.2).sub
    (lossSeries (by decide : 2*205514≤581131) (by decide) (by decide) hj.2))

def highCheck (i x c : ℕ) (xs : List Node) :=
  (charge highPlan 375075 0 i x xs).any fun n => decide (n ≤ 2*c)
theorem highBound {i x c : ℕ} {xs : List Node} (hc : highCheck i x c xs=true) :
    rowSeries highCost 375075 5 9 0 i x xs ≤ c := by
  unfold highCheck at hc
  cases hs : charge highPlan 375075 0 i x xs with
  | none => rw [hs] at hc;contradiction
  | some n =>
    have hv := bill highSound (Nat.zero_le _) hs
    rw [hs] at hc
    have hn : n ≤ 2*c := of_decide_eq_true hc
    omega

end Pine71.Swell.PairCalc
end
end
end UnitPairLin

section UnitFourthMotion107
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.FourthMotion
open Pine71.Bevel.Tilt Pine71.Bevel.Tilt.Four

open Pine71.Contact Pine71.Bevel Pine71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4

structure FrameBounds where
  degree : ℕ
  index : ℕ
  third : ℕ
  pair : ℕ
  slope : ℕ

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {F H : MvPolynomial Coord E}
  {A : FrameBounds} {ω : Coord → ℕ} {r t : ℕ} {x : Shape}

def FrameBounds.allows (A : FrameBounds) (F : MvPolynomial Coord E) : Prop :=
  F.totalDegree≤A.degree ∧ idx F≤A.index ∧ Clipped.endWeight F≤A.third ∧
    topPair F≤A.pair ∧ topTag F≤A.slope

def FrameBounds.residual (A : FrameBounds) (H : MvPolynomial Coord E) : FrameBounds :=
  ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
    A.pair-topPair H,A.slope-topTag H⟩

def FrameBounds.cells (A : FrameBounds) :=
  physical A.degree A.index A.third A.pair A.slope

def strip (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x<r)

def box (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  restrictSupport E (↑(strip A ω r) : Set Shape)

theorem mem_strip : x∈strip A ω r ↔
    x.degree≤A.degree ∧ ord x≤A.index ∧ Finsupp.weight Clipped.tag x≤A.third ∧
    Finsupp.weight DoubleCut.tag x≤A.pair ∧ Finsupp.weight tag4 x≤A.slope ∧
    Finsupp.weight ω x<r := by
  rw [strip,mem_filter,FrameBounds.cells,Tilt.physical,mem_filter,Hinge.inside,Clipped.tag_eq,DoubleCut.tag_eq,tag4_eq,ord_eq]
  omega

theorem mem_box : F∈box E A ω r ↔ ∀ x∈F.support,x∈strip A ω r :=
  mem_restrictSupport_iff E

theorem box_iff (hn : F≠0) :
    F∈box E A ω r ↔ A.allows F ∧ weightedTotalDegree ω F<r := by
  rw [mem_box]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight ω y)
    refine ⟨⟨Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.2.2.1⟩,?_⟩
    rw [weightedTotalDegree,hg]
    exact (mem_strip.mp (h x hx)).2.2.2.2.2
  rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
  exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
    (highest tag4 F _ hx).trans hs,(highest ω F _ hx).trans_lt ht⟩

theorem box_mono (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (box E A ω) := by
  intro r s hrs F hF
  exact mem_box.mpr fun x hx => by
    obtain ⟨hm,hn⟩ := (Finset.mem_filter.mp (mem_box.mp hF x hx))
    exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩

instance box_finite : Module.Finite E (box E A ω r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem box_size (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :
    finrank E (box E A ω r)=(strip A ω r).card := by
  rw [box,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

def view (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  (box E A ω r).map φ.toLinearMap

instance view_finite : Module.Finite E (view φ A ω r) := by
  unfold view
  infer_instance

theorem box_product (hh : H≠0) (ha : A.allows H) :
    H*F ∈ box E A ω r ↔ F ∈ box E (A.residual H) ω (r-weightedTotalDegree ω H) := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [box_iff (mul_ne_zero hh he),box_iff he]
  unfold FrameBounds.allows FrameBounds.residual at *
  simp only at *
  unfold idx Clipped.endWeight topPair topTag at *
  rw [totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
    weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  omega

theorem box_kernel (hp : principal φ H) (hh : H≠0) (ha : A.allows H) :
    box E A ω r ⊓ LinearMap.ker φ.toLinearMap =
      (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈box E A ω r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(box_product hh ha).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩

theorem rank_sum (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (r : ℕ) :
    finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
      (strip A ω r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
    box_size,box_size] at hg
  exact hg

def row (A : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x+q=t)

theorem row_split (A : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :
    (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card := by
  have he : strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t := by
    ext x
    by_cases hx : x ∈ A.cells <;> simp [row,strip,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_mono (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (view φ A ω) := fun _ _ hrs => Submodule.map_mono (box_mono E A ω hrs)

theorem view_start (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) :
    view φ A ω 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
  rw [hz,map_zero]
  exact zero_mem _

def increment (A B : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :=
  (row A ω 0 t).card-(row B ω q t).card

theorem view_increment (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (t : ℕ) :
    finrank E (view φ A ω (t+1)) = finrank E (view φ A ω t)+
      increment A (A.residual H) ω (weightedTotalDegree ω H) t := by
  have hm := Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := rank_sum (ω:=ω) hp hh ha t
  have h₂ := rank_sum (ω:=ω) hp hh ha (t+1)
  have he := row_split A ω 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  unfold increment
  omega

theorem row_order (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (t : ℕ) :
    (row (A.residual H) ω (weightedTotalDegree ω H) t).card ≤ (row A ω 0 t).card := by
  have hm := Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := rank_sum (ω:=ω) hp hh ha t
  have h₂ := rank_sum (ω:=ω) hp hh ha (t+1)
  have he := row_split A ω 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  omega

def roof (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) (t : ℕ) :=
  Banner.palette l (view φ A ω t)

theorem roof_mono (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (roof φ l A ω) := fun _ _ ht => palette_mono le_rfl (view_mono φ A ω ht)

theorem roof_start (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) :
    roof φ l A ω 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roof,view_start] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finite {l : ℕ} : Module.Finite E (roof φ l A ω t) := palette_finite

theorem roof_increment (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (l t : ℕ) :
    finrank E (roof φ l A ω (t+1)) = finrank E (roof φ l A ω t)+
      (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t := by
  rw [roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]



variable {a w z p R q b u l i j r₀ L₀ : ℕ}

theorem widen {t : ℕ} :
    roof φ l ⟨a,w,z,p,R⟩ Banner.scale t ≤ DoubleCut.roofC φ l a w z p 3 t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  refine DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
    (DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  change Banner.tail x<t at ht
  rw [DoubleCut.mark_eq]
  rw [Banner.tail_eq] at ht
  exact ht

theorem view_top {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
    {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ} {a w z p R : ℕ} {ω : Fin 4 → ℕ} :
    view φ ⟨a,w,z,p,R⟩ ω (w+1) ≤ Banner.tailView φ a w (w+1) := by
  refine Submodule.map_mono ?_
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,_⟩ := mem_strip.mp (mem_box.mp hF x hx)
  change ord x ≤ w at hw
  exact Banner.strip_mem.mpr ⟨ha,hw,by rw [Banner.tail_eq]; rw [ord_eq] at hw; omega⟩

theorem ordinary {t : ℕ} :
    roof φ l ⟨a,w,z,p,R⟩ Banner.scale t ≤ Banner.roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩

variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem base_tag (H : Form k) : topTag (toE H)=topTag H := by
  unfold topTag weightedTotalDegree
  rw [base_support]

theorem into_roof {P : Labels k} (φ : MvPolynomial Coord E →ₐ[E] L)
    (hP : P ∈ Four.shelf k l a w z p R L₀) :
    Banner.project k φ P∈roof φ l ⟨a,w,z,p,R⟩ Banner.scale (w+1) := by
  obtain ⟨hd,hf⟩ := Four.in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨hv,hR,_⟩ := mem_filter.mp (Four.member.mp (hf i) _ hx)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
  have hw := (Hinge.inside.mp hv).2.1
  change Banner.tail x<w+1
  rw [Banner.tail_eq]
  rw [ord_eq] at hw
  omega

def number (a w z p R q t : ℕ) :=
  if q ≤ t ∧ t≤q+2*R then DoubleCut.vol3 a w (min z (2*R-(t-q))) p (t-q) else 0

theorem row_eq (ha : w ≤ a) (z p R q t : ℕ) :
    (row ⟨a,w,z,p,R⟩ Banner.scale q t).card = number a w z p R q t := by
  unfold number
  split
  next hc =>
    have he : row ⟨a,w,z,p,R⟩ Banner.scale q t =
        DoubleCut.rowC a w (min z (2*R-(t-q))) p 3 q t := by
      ext x
      simp only [row,FrameBounds.cells,Tilt.physical,DoubleCut.rowC,mem_filter,Hinge.inside,
        DoubleCut.mark_eq,show (3:ℕ)≠2 by decide,ite_false]
      change (_ ∧ Banner.tail x+q=t) ↔ _
      rw [Banner.tail_eq]
      omega
    rw [he,DoubleCut.volume_eq ha (Or.inr rfl),DoubleCut.volume,if_pos hc.1,
      if_neg (by decide : ¬ (3:ℕ)=2)]
  next hc =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx',ht⟩ := mem_filter.mp hx
    have hr : x 2+2*x 3≤R := (mem_filter.mp hx').2
    change Banner.tail x+q=t at ht
    rw [Banner.tail_eq] at ht
    omega
end Pine71.FourthMotion
end

noncomputable section
namespace Pine71.FourthMotion
open Finset Swell DoubleCut
variable {a b c d e h i j k l m n p q r s t u v w x y z R : ℕ}

def rate6 (a w z p R q t : ℕ) : ℤ := 6*(number a w z p R q t:ℤ)
def zone (a w z p R : ℕ) := w≤a ∧ R=2*z ∧ 3*z≤2*p ∧ p≤R ∧ 2*R≤w
def gate (z p R q i j : ℕ) :=
  decide (j≤q ∨ q+R+p< i ∨ (q≤ i ∧ j≤q+R+p+1 ∧
    (j≤q+3*z+1 ∨ (q+3*z≤ i ∧ j≤q+2*p+1) ∨ q+2*p≤ i)))

theorem zero_rate (hs : q+R+p<t) : rate6 a w z p R q t=0 := by
  unfold rate6 number
  split
  · have he : DoubleCut.length (min z (2*R-(t-q))) p (t-q) = 0 := by
      unfold DoubleCut.length DoubleCut.start
      omega
    simp [DoubleCut.vol3,he]
  simp


theorem first_len (hr : R=2*z) (hz : 3*z≤2*p) (ht : t≤3*z) :
    DoubleCut.length (min z (2*R-t)) p t = (t/3+2-t%2)/2 := by
  unfold DoubleCut.length DoubleCut.start
  rw [min_eq_right (by omega : t/3≤min z (2*R-t)),max_eq_left (by omega)]

theorem second_len (hr : R=2*z) (ht : 3*z≤t) (hp : t≤2*p) :
    DoubleCut.length (min z (2*R-t)) p t = (2*R-t+2-t%2)/2 := by
  unfold DoubleCut.length DoubleCut.start
  rw [min_eq_right (by omega : 2*R-t≤z),min_eq_left (by omega),max_eq_left (by omega)]

theorem last_len (hr : R=2*z) (hz : 3*z≤2*p) (ht : 2*p≤t) (he : t≤R+p) :
    DoubleCut.length (min z (2*R-t)) p t = R+p+1-t := by
  unfold DoubleCut.length DoubleCut.start
  rw [min_eq_right (by omega : 2*R-t≤z),min_eq_left (by omega),max_eq_right (by omega)]
  omega

theorem phase (ha : zone a w z p R) (hc : gate z p R q i j=true) :
    Series (rate6 a w z p R q) 6 i j := by
  obtain ⟨hw,hr₀,hz,hp,hR⟩ := ha
  intro r hr
  let n := many (j-i) 6 r
  have reach (k : ℕ) (hk : k<n) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [gate,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [rate6,number,show ¬ q ≤ i+r+6*k by omega]
  · exact Cubic.zero fun k _ => zero_rate (by omega)
  let f := fun k => i+r+6*k-q
  have A : LinearOn n (fun k => w+1-f k) := by
    refine ⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have L : LinearOn n (fun k => DoubleCut.length (min z (2*R-f k)) p (f k)) := by
    rcases hs with h|⟨h,g⟩|h
    · refine ⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      rw [first_len hr₀ hz (by omega),first_len hr₀ hz (by omega)]
      omega
    · refine ⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),-3,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      rw [second_len hr₀ (by omega) (by omega),second_len hr₀ (by omega) (by omega)]
      omega
    · refine ⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),-6,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      rw [last_len hr₀ hz (by omega) (by omega),last_len hr₀ hz (by omega) (by omega)]
      omega
  have S : LinearOn n (fun k => DoubleCut.start p (f k)) := by
    by_cases h : j≤q+2*p+1
    · refine ⟨↑((i+r-q)%2),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.start]
      omega
    refine ⟨↑(i+r-q-2*p),6,fun k hk => ?_⟩
    dsimp only [f,DoubleCut.start]
    omega
  have F : LinearOn n (fun k => 2*a+1+DoubleCut.start p (f k)+DoubleCut.length (min z (2*R-f k)) p (f k)-w) := by
    obtain ⟨s,t,hs⟩ := S
    obtain ⟨l,m,hl⟩ := L
    refine ⟨2*a+1+s+l-w,t+m,fun k hk => ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
    push_cast
    ring
  refine (A.triple L F).congr fun k hk => ?_

  have ht := reach k hk
  dsimp only [rate6,number,f]
  rw [if_pos (by omega : q≤ i+r+6*k ∧ i+r+6*k≤q+2*R)]
  have he := congrArg (fun m : ℕ => (m:ℤ)) (triple_vol hw (min z (2*R-(i+r+6*k-q))) p (i+r+6*k-q))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  linear_combination 3*he

def edges (z p R q : ℕ) := [q,q+3*z+1,q+2*p+1,q+R+p+1]
def plan (a w z p R b u r q : ℕ) : RowPlan where
  eval := fun t => rate6 a w z p R 0 t - rate6 (a-b) (w-u) (z-2) (p-r) (R-4) q t
  stride := 6
  valid := fun i j => gate z p R 0 i j && gate (z-2) (p-r) (R-4) q i j
  breaks := PairCalc.sorted (edges z p R 0 ++ edges (z-2) (p-r) (R-4) q)

theorem sound (ha : zone a w z p R) (hb : zone (a-b) (w-u) (z-2) (p-r) (R-4))
    (h : ∀ t,(row ⟨a-b,w-u,z-2,p-r,R-4⟩ Banner.scale q t).card ≤
      (row ⟨a,w,z,p,R⟩ Banner.scale 0 t).card) :
    (plan a w z p R b u r q).Sound
      (increment ⟨a,w,z,p,R⟩ ⟨a-b,w-u,z-2,p-r,R-4⟩ Banner.scale q) := by
  refine ⟨Nat.succ_pos 5,?_,?_⟩
  · intro t
    rw [increment,Nat.cast_sub (h t)]
    simp only [plan,row_eq ha.1,row_eq hb.1,rate6,mul_sub]
  intro i j hj
  change (_ && _)=true at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha hj.1).sub (phase hb hj.2)

end Pine71.FourthMotion
end
end UnitFourthMotion107

section UnitFourthVault107
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

structure Sliding (χ : Vault) (ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  fourth : J₁≤J₀
  sloped : L₁≤L₀

  localFee : ∀ j ≤ b+u, ∃ A U θ, a≤A ∧ L₀≤U ∧ payAt m e ξ j ≤ θ ∧ θ ≤ m ∧
    (∃ n,m ≤ n ∧ DoubleCut.BalancedC (A-b) (w-u) (z-t₀) (q₀-r₀) n) ∧
    bill A w z q₀ J₀ U θ + χ.wage*(χ.order-j) ≤ δ + χ.refund +
      bill (A-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (U-L₁) (θ-j)

variable [Fintype ι] {δ L Ht : ℕ}
theorem reserve_sliding [CharP k 2130706433] (h : Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L Ht)
    (bal : χ.paid μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ J₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) := by
  have fee := h.localFee
  choose A U θ ha hu hθ ht₀ hhigh hfee using fun i => fee (μ i) (contact_bound hH (hp i).divides)
  let f (i : ι) := modTestC H (pin i) (msg i) (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
  let T (i : ι) := Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
    (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ J₀ L₀ d n)
    (W:=reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  have hf (i : ι) : finrank k ((stock k a w z q₀ J₀ L₀ d n).map (f i)) +
      χ.wage*(χ.order-μ i) ≤ δ+χ.refund := by
    obtain ⟨u,hcap,hb⟩ := hhigh i
    have hv := payAt_le h.limit m (μ i)
    have hcut : stock k a w z q₀ J₀ L₀ d n ≤ frame k (A i) w z q₀ J₀ (U i) := by
      intro F hF
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := joint_box.mp (stock_le hF)
      exact joint_box.mpr ⟨h₁.trans (ha i),h₂,h₃,h₄,h₅,h₆.trans (hu i)⟩
    have hh' := modTest_boundC (H:=H) hh
      (h.size.trans (ha i)) h.width h.cap h.joint h.fourth (h.sloped.trans (hu i)) (hp i) hb (show θ i-μ i ≤ u by have := ht₀ i;omega)
      (stock k a w z q₀ J₀ L₀ d n) hcut
    have hl := hfee i
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  unfold Vault.paid at bal
  have bound := bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Pine71.Bevel.Tilt.Four
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable [Fintype ι] [CharP k 2130706433]

theorem archive_sliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : χ.paid μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => payAt m e ξ (μ i)) H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ J₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h
  have h₃ := exact_rank (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank (J₀:=J₀-J₁) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.fourth hM.sloped ht hp pin msg (fun i => payAt m e ξ (μ i))
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Pine71.Bevel.Tilt.Four
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

structure Flexible (χ : Vault) (ξ b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c : ℕ) : Prop where
  meter : Sliding χ ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀

theorem interpolateSlidingBands {good : ℕ → ℕ → ℕ → Prop} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hjt : topTag H=J₁) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.paid μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) Banner.scale
        (weightedTotalDegree Banner.scale (toE H)) t*bdr t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Pine71.Swell.Bands (good t) 0 (l+1) (bdr t)) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Banner.Escape (towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      r) (FourthMotion.view φ AB Banner.scale (w+1)) (FourthMotion.view φ AB Banner.scale (t+1)) i i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topTag H≤J₁ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FourthMotion.FrameBounds.allows AB (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
    exact ⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
  have hr (t : ℕ) := FourthMotion.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=Banner.scale)
  obtain ⟨t,hw,j,hj,r,hq,i,hi,esc⟩ := sieveCBands (frame:=FourthMotion.view φ AB Banner.scale) (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
    (FourthMotion.roof_start φ l AB Banner.scale) (FourthMotion.roof_mono φ l AB Banner.scale)
    (fun _ => by infer_instance) (fun t _ => hr t)
    (fun P hP => FourthMotion.into_roof φ (palette_mono le_rfl stock_le (store_le hP))) ht hpay h₁
  refine ⟨t,hw,j,hj,r,hq,i,hi,esc.mono ?_⟩
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel.Tilt.Four
end
end UnitFourthVault107

section UnitVaultFees107
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

def grantVault (M B C Z₀ h : ℕ) : Vault := ⟨M,B,C-(1031-h)*Z₀⟩

theorem grantVault_paid {ι : Type} [Fintype ι] {μ : ι → ℕ} {J Q α : ℕ}
    (hq : Q ≤ (∑ i,(M-μ i)) + L + α*(1031-h)) (hl : L≤J)
    (hc : 262144*C≤B*(Q-J)) (hz : B*α≤262144*Z₀) :
    (grantVault M B C Z₀ h).paid μ := by
  dsimp only [Vault.paid,grantVault]
  have he := Nat.mul_le_mul_left B
    (show Q-J ≤ (∑ i,(M-μ i))+α*(1031-h) by omega)
  have hh := Nat.mul_le_mul_right (1031-h) hz
  rw [mul_add,←mul_assoc] at he
  rw [mul_assoc 262144,mul_comm Z₀] at hh
  rw [Nat.mul_sub]
  omega

def localTrim (a w z p R y m b : ℕ) :=
  let t := min y (min (a-m-b) ((a+4*p-m-w)/3))
  if R=0 then t else min t (min ((a+3*R-m-w)/2) ((2*a+6*R-2*m-2*w-2*z)/3))

def trimAt (b u a w z p R t r s g y m j : ℕ) :=
  if z=w ∧ p=w then y else
  min (localTrim a w z p R y m b)
    (localTrim (a-b) (w-u) (z-t) (p-r) (R-s) (y+g-u) (m-j) 0 + u-g)

def vaultCheck (b u a w z p t r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t≤z ∧ r≤p ∧ b+g≤a+w-y) &&
  hotTest (a-b) (w-u) (z-t) (p-r) m &&
  Tests.check (fun j =>
    let θ := payAt m e 0 j
    let U := a+w-trimAt b u a w z p 0 t r 0 g y θ j
    decide (a+w-y≤U ∧ B*(M-j)≤δ+C) &&
    feeAt b u a w z p t r U (b+g) θ j (δ+C-B*(M-j))) (b+u+1)

theorem vaultCheck_sound (h₀ : vaultCheck b u a w z p t r G y m e δ M B C=true)
    (Z₀ L h : ℕ) :
    VaultSlide (grantVault M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1031-h)*Z₀) L h := by
  simp only [vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hU,hB⟩,hf⟩ := hh
  obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw hf
  refine ⟨U,hU.trans hu,?_⟩
  dsimp only [grantVault]
  omega
end Pine71.Bevel
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

structure Quadratic where
  left : ℤ
  mid : ℤ
  right : ℤ

def Quadratic.cost (Q : Quadratic) (m : ℤ) :=
  (m-1)*(m-2)*Q.left - 2*m*(m-2)*Q.mid + m*(m-1)*Q.right

structure Rates (w z p R : ℕ) (Q : Quadratic) : Prop where
  left : packed36 w z p R 0 = Q.left
  mid : packed36 w z p R 1 = Q.mid
  right : packed36 w z p R 2 = Q.right

variable {X₀ Y₀ : Quadratic}
theorem Rates.price (h : Rates w z p R X₀) (m : ℕ) :
    X₀.cost m = 2*packed36 w z p R m := by
  rw [←Ribbon.curve_eq,Ribbon.curve,h.left,h.mid,h.right]
  rfl

def rimCheck (a w z p R m : ℕ) := decide (
  m+w ≤ a+R ∧ 2*w ≤ m+R ∧ 2*z ≤ R ∧ p ≤ R ∧ 3*z ≤ w ∧ R+1 ≤ p+z ∧ 2*R+2 ≤ w+z)

theorem rim_sound (h : rimCheck a w z p R m = true) : Rim a w z p R m := by
  rw [rimCheck,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩


def samples (w z p R : ℕ) : Quadratic :=
  ⟨quick36 w z p R 0,quick36 w z p R 1,quick36 w z p R 2⟩
theorem sampled (w z p R : ℕ) : Rates w z p R (samples w z p R) :=
  ⟨(quick36_eq ..).symm,(quick36_eq ..).symm,(quick36_eq ..).symm⟩

theorem difference (h : Rim a w z p R m) (hf : Bevel.Fits a w z p y m)
    (hy : y≤R) (hs : Rates w z p R X₀) :
    72*(bill a w z p R (a+w-y) m:ℤ) + X₀.cost m =
      72*(Bevel.bill a w z p (a+w-y) m:ℤ) := by
  have hg : Guards a w z p R y m := by
    have := h.room
    have := h.first
    exact ⟨hf,hy,by omega,by omega,by omega⟩
  have h₁ := balance h
  rw [reindex h] at h₁
  rw [hs.price,packed_eq]
  have h₂ := delta h
  rw [Hinge.bill_eq h.third,Bevel.charge_sum hf,flat,Tilt.charge_sum hg] at h₂
  omega

def fourthTest (X₀ Y₀ : Quadratic) (b u A w z p R r G y θ j δ : ℕ) :=
  let U := A+w-y
  let v := A-b+(w-u)-(U-(b+G))
  let allow := 72*(δ:ℤ) + X₀.cost θ - Y₀.cost (θ-j:ℕ)
  decide (y≤A+w ∧ b+G≤U ∧ U-(b+G)≤A-b+(w-u) ∧ v≤y ∧ y≤R ∧ v≤R-4 ∧ 0≤allow) &&
    rimCheck A w z p R θ && rimCheck (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
    checksFit A w z p y θ && checksFit (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
    brookRebate b u A w z p 2 r y v θ j (allow.toNat / 72)

theorem fourthTest_sound (hx : Rates w z p R X₀) (hy : Rates (w-u) (z-2) (p-r) (R-4) Y₀)
    (h₀ : fourthTest X₀ Y₀ b u a w z p R r G y m j δ=true) :
    bill a w z p R (a+w-y) m ≤ δ +
      bill (a-b) (w-u) (z-2) (p-r) (R-4) (a+w-y-(b+G)) (m-j) := by
  simp only [fourthTest,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨⟨_,_,hv,hvy,hR,hR',hA⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h₀
  have ho := difference (rim_sound h₁) (fit_sound h₃) hR hx
  have hi := difference (rim_sound h₂) (fit_sound h₄) hR' hy
  have hb := brookRebate_sound hvy (fit_sound h₃) (fit_sound h₄) h₅
  rw [Nat.sub_sub_self hv] at hb hi
  omega

def anchor (w u R t j : ℕ) :=
  max (max t ((3*w+1)/2+j+4)) (max (2*w-R) (2*(w-u)-(R-4)+j))
def raisedDegree (a w b u R t j : ℕ) :=
  max a (max (t+w-R) (t-j+(w-u)-(R-4)+b))
def tightened (b u a w z p R r g y θ j : ℕ) :=
  let A := raisedDegree a w b u R θ j
  let k := trimAt b u a w z p R 2 r 4 g y θ j
  adjust b u A w z p 2 r (b+g) k θ j

def barTest (X₀ Y₀ : Quadratic) (b u a w z p R r g y m e δ M B C j : ℕ) :=
  let t := payAt m e 0 j
  let θ := anchor w u R t j
  let A := raisedDegree a w b u R θ j
  let f := tightened b u a w z p R r g y θ j
  decide (a≤A ∧ a+w-y≤A+w-f ∧ t≤θ ∧ θ≤m ∧ B*(M-j)≤δ+C) &&
    hotTest (A-b) (w-u) (z-2) (p-r) m &&
    fourthTest X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*(M-j))

def bars (b u a w z p R r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ 2≤z ∧ r≤p ∧ 4≤R ∧ b+g≤a+w-y) &&
  Tests.check (barTest (samples w z p R) (samples (w-u) (z-2) (p-r) (R-4))
    b u a w z p R r g y m e δ M B C) (b+u+1)

theorem bars_sound (h₀ : bars b u a w z p R r G y m e δ M B C=true) (Z₀ L h : ℕ) :
    Sliding (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1031-h)*Z₀) L h := by
  rw [bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  omega
end Pine71.Bevel.Tilt.Four
end
end UnitVaultFees107

section UnitWindows107
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
theorem heightDown (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1031) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight (hp : 0<p+q)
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

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from (hn : N≤h) (hh : h≤1031) (hline : OnLine p q N h 1031)
    (hi : i≤(131071+N)*b ∨ 132102*b≤ i) :
    OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132102*b)) := by
  rcases hi with hi | hi
  · have hl := hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
    have hu := hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132102 by omega))
    rw [max_eq_right hi,max_eq_right hl,max_eq_right hu]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132102 by omega)).trans hi
    have hy := (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
    rw [max_eq_left hy,max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

theorem changing_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132102*b≤ i) (hj : max i (132102*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-N)*R) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-N)*R) c j N) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031)
    (hh : h≤1031) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1031-N)*R) (δ+(1031-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1031).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs (hh₀.trans hr) hh
  have hy := heightDown hs le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
    (heightDown hs hleft (hn.trans hh)) hx
    (heightDown hs hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq hx₀
    (heightDown hs le_rfl (hn.trans hh)) hy
    (heightDown hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hr hh) hy hA hB

end Pine71.Bevel.Tilt
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {J₀ J₁ : ℕ}
def GoodB (b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c < creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h

theorem heightDown (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1031) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hm : OnLine p q δ₀ δ δ₁)
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₀ c i i') (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₁ c k k') :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Four.degree a w z q₀ J₀ L₀))).add (hh.right (Four.depth a w z q₀ J₀ L₀))).add
    (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Four.poles a w z q₀ J₀ L₀))
  have hs := (((((ht.right (Four.count a w z q₀ J₀ L₀)).add (hj.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Four.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
    (hh.right (Four.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).scale (l+1)).add (hh.right (Four.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from (hn : N≤h) (hh : h≤1031) (hline : OnLine p q N h 1031)
    (hi : i≤(131071+N)*b ∨ 132102*b≤ i) :
    OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132102*b)) := by
  rcases hi with hi | hi
  · have hl := hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
    have hu := hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132102 by omega))
    rw [max_eq_right hi,max_eq_right hl,max_eq_right hu]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132102 by omega)).trans hi
    have hy := (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
    rw [max_eq_left hy,max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

theorem changing_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132102*b≤ i) (hj : max i (132102*b)≤j)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1031-N)*R) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (132102*b)) 1031)
    (h₂ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1031-N)*R) c j N) (h₃ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 1031)
    (hh : h≤1031) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1031-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1031-N)*R) (δ+(1031-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1031).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs (hh₀.trans hr) hh
  have hy := heightDown hs le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
    (heightDown hs hleft (hn.trans hh)) hx
    (heightDown hs hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq hx₀
    (heightDown hs le_rfl (hn.trans hh)) hy
    (heightDown hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hr hh) hy hA hB


def economic (a w z p R₀ L c d h e : ℕ) :=
  rapidFull a w z p R₀ c d h e - fastRows a w (a+w-L) c d h e
def localOK (a w z p R₀ L : ℕ) :=
  checksFit a w z p (a+w-L) 0 &&
    decide (a+w-L≤R₀ ∧ w≤a ∧ R₀=2*z ∧ z≤p ∧ p≤R₀ ∧ 2*R₀≤w)
theorem localOK_sound (hh : localOK a w z p J₀ L=true) :
    Fit a w z p (a+w-L) ∧ a+w-L≤J₀ ∧ Regular a w z p J₀ := by
  rw [localOK,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨(fit_sound hh.1).toFit,hh.2⟩
def cornerB (b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic a w z q₀ J₀ L₀ 0 1 0 0+h*economic a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
    +h*economic a w z q₀ J₀ L₀ 0 0 0 1 <
    (l+1)*(n*economic a w z q₀ J₀ L₀ 1 0 0 0+L*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
      h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)



theorem corner_soundB (ha : localOK a w z q₀ J₀ L₀=true)
    (ht : localOK (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)=true)
    (hc : cornerB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h=true) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h := by
  obtain ⟨hf,hj,hr⟩ := localOK_sound ha
  obtain ⟨hf',hj',hr'⟩ := localOK_sound ht
  dsimp only [GoodB,debitC,creditC]
  rw [count_value hf hj,count_value hf' hj',degree_value hf hj,degree_value hf' hj',
    depth_value hf hj,depth_value hf' hj',poles_value hf hj,poles_value hf' hj']
  simp only [cornerB,economic,rapidFull_eq hr,rapidFull_eq hr',decide_eq_true_eq] at hc
  exact hc

end Pine71.Bevel.Tilt.Four
end

noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ}
structure Stipend where
  floorAt : ℕ → ℕ
  depthAt : ℕ → ℕ
def Stipend.met {ι : Type} [Fintype ι] (T : Stipend) (L h : ℕ) (μ : ι → ℕ) :=
  ∀ M, T.floorAt M ≤ (∑ i,(M-μ i)) + L + T.depthAt M*(1031-h)
variable {T : Stipend}

structure Window where
  lower : ℕ
  upper : ℕ
  trim : ℕ
  level : ℕ
  stride : ℕ
  charge : ℕ
  order : ℕ
  wage : ℕ
  rebate : ℕ
  decay : ℕ

def Window.guard (x : Window) (T : Stipend) (b a d : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    262144*x.rebate≤x.wage*(T.floorAt x.order-j) ∧
    x.wage*T.depthAt x.order≤262144*x.decay)
def Window.fund (x : Window) (h : ℕ) :=
  grantVault x.order x.wage x.rebate x.decay h
def Window.bound (x : Window) (h : ℕ) := x.charge+(1031-h)*x.decay

theorem Window.licensed {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.guard T b a d=true) (hl : L≤x.upper) (ht : T.met L h μ) :
    (x.fund h).paid μ := by
  simp only [guard,decide_eq_true_eq] at hx
  exact grantVault_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.basic (x : Window) (T : Stipend) (b u g a w z p t r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := cornerB b u a w z p L₀ t r L₁ l x.level x.stride
  x.guard T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
  edge (x.bound 0) c x.lower 0 && edge x.charge c (max x.lower (132102*b)) 1031 &&
  edge (x.bound 0) c x.upper 0 && edge x.charge c x.upper 1031 &&
  vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.basic_sound {x : Window}
    (hx : x.basic T b u g a w z p t r l d c=true)
    (hh : h≤1031) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.guard T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    VaultPlan (x.fund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [guard,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-131071 by omega)
    unfold limitAt
    omega
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132102*b≤x.lower := by omega
  have hleft := corner_soundB hM hN hF hG h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,vaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.changing_from (N:=0) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def Window.quad (x : Window) (T : Stipend) (b u g a w z p R r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
  x.guard T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  edge (x.bound 0) c x.lower 0 && edge x.charge c (max x.lower (132102*b)) 1031 &&
  edge (x.bound 0) c x.upper 0 && edge x.charge c x.upper 1031 &&
  Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.quad_sound {x : Window}
    (hx : x.quad T b u g a w z p R r l d c=true)
    (hh : h≤1031) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.guard T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Flexible (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [quad,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [guard,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132102*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.bars_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.Four.changing_from (N:=0) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Pine71.Bevel
end
end UnitWindows107

section UnitCliffVault
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Pine71
def squareAt (M j : ℕ) := (M-j)*(M-j)
def Vault.total {ι : Type} [Fintype ι] (v : Vault) (μ : ι → ℕ) :=
  262144*v.refund ≤ v.wage*∑ i,squareAt v.order (μ i)
end Pine71

noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

structure Flight (χ : Vault) (ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  fourth : J₁≤J₀
  sloped : L₁≤L₀

  localFee : ∀ j ≤ b+u, ∃ A U θ, a≤A ∧ L₀≤U ∧ payAt m e ξ j ≤ θ ∧ θ ≤ m ∧
    (∃ n,m ≤ n ∧ DoubleCut.BalancedC (A-b) (w-u) (z-t₀) (q₀-r₀) n) ∧
    bill A w z q₀ J₀ U θ + χ.wage*squareAt χ.order j ≤ δ + χ.refund +
      bill (A-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (U-L₁) (θ-j)

variable [Fintype ι] {δ L Ht : ℕ}
theorem reserve_flight [CharP k 2130706433] (h : Flight χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L Ht)
    (bal : χ.total μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ J₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) := by
  have fee := h.localFee
  choose A U θ ha hu hθ ht₀ hhigh hfee using fun i => fee (μ i) (contact_bound hH (hp i).divides)
  let f (i : ι) := modTestC H (pin i) (msg i) (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
  let T (i : ι) := Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
    (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ J₀ L₀ d n)
    (W:=reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  have hf (i : ι) : finrank k ((stock k a w z q₀ J₀ L₀ d n).map (f i)) +
      χ.wage*squareAt χ.order (μ i) ≤ δ+χ.refund := by
    obtain ⟨u,hcap,hb⟩ := hhigh i
    have hv := payAt_le h.limit m (μ i)
    have hcut : stock k a w z q₀ J₀ L₀ d n ≤ frame k (A i) w z q₀ J₀ (U i) := by
      intro F hF
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := joint_box.mp (stock_le hF)
      exact joint_box.mpr ⟨h₁.trans (ha i),h₂,h₃,h₄,h₅,h₆.trans (hu i)⟩
    have hh' := modTest_boundC (H:=H) hh
      (h.size.trans (ha i)) h.width h.cap h.joint h.fourth (h.sloped.trans (hu i)) (hp i) hb (show θ i-μ i ≤ u by have := ht₀ i;omega)
      (stock k a w z q₀ J₀ L₀ d n) hcut
    have hl := hfee i
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  unfold Vault.total at bal
  have bound := bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Pine71.Bevel.Tilt.Four
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable [Fintype ι] [CharP k 2130706433]

theorem archive_flight (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Flight χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : χ.total μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => payAt m e ξ (μ i)) H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ J₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h
  have h₃ := exact_rank (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank (J₀:=J₀-J₁) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_flight hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.fourth hM.sloped ht hp pin msg (fun i => payAt m e ξ (μ i))
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Pine71.Bevel.Tilt.Four
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

structure Glide (χ : Vault) (ξ b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c : ℕ) : Prop where
  meter : Flight χ ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀

theorem interpolateFlightBands {good : ℕ → ℕ → ℕ → Prop} {ω : Coord → ℕ} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hjt : topTag H=J₁) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.total μ)
    (hφ : principal φ (toE H))
    (hM : Glide χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
    (home : ∀ P ∈ shelf k l a w z q₀ J₀ L₀, Banner.project k φ P ∈ FourthMotion.roof φ l AB ω (w+1))
    (ht : ∑ t ∈ range (w+1),
      FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) ω
        (weightedTotalDegree ω (toE H)) t*bdr t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Pine71.Swell.Bands (good t) 0 (l+1) (bdr t)) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Banner.Escape (towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      r) (FourthMotion.view φ AB ω (w+1)) (FourthMotion.view φ AB ω (t+1)) i i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topTag H≤J₁ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
  have h₁ := archive_flight hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FourthMotion.FrameBounds.allows AB (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
    exact ⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
  have hr (t : ℕ) := FourthMotion.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,j,hj,r,hq,i,hi,esc⟩ := sieveCBands (frame:=FourthMotion.view φ AB ω) (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
    (FourthMotion.roof_start φ l AB ω) (FourthMotion.roof_mono φ l AB ω)
    (fun _ => by infer_instance) (fun t _ => hr t)
    (fun P hP => home P (palette_mono le_rfl stock_le (store_le hP))) ht hpay h₁
  refine ⟨t,hw,j,hj,r,hq,i,hi,esc.mono ?_⟩
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel.Tilt.Four
end
end UnitCliffVault

section UnitDuoRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.FourthMotion.Duo
open Finset Swell DoubleCut Pine71.Bevel.Tilt Pine71.Bevel
variable {a b c d e h i j k l m n p q r s t u v w x y z R : ℕ}

def amount (a w z p R q t : ℕ) : ℤ :=
  clearRow a w (min z (R-(t-q)/2)) p 2 q t

theorem row_eq (ha : zone a w z p R) (q t : ℕ) :
    amount a w z p R q t = 6*((row ⟨a,w,z,p,R⟩ (rate 2) q t).card : ℤ) := by
  have he : row ⟨a,w,z,p,R⟩ (rate 2) q t =
      DoubleCut.rowC a w (min z (R-(t-q)/2)) p 2 q t := by
    obtain ⟨_,_,_,hp,_⟩ := ha
    ext x
    simp only [row,FrameBounds.cells,Tilt.physical,DoubleCut.rowC,mem_filter,Hinge.inside]
    change (_ ∧ mark 2 x+q=t) ↔ _
    simp only [mark_eq,ite_true]
    omega
  rw [he,DoubleCut.volume_eq ha.1 (Or.inl rfl)]
  rfl

def check (z p q i j : ℕ) :=
  decide (j≤q ∨ q+2*p < i ∨ (q ≤ i ∧ j≤q+2*p+1 ∧
    (j≤q+2*z+1 ∨ q+2*z ≤ i)))

theorem phase (ha : zone a w z p R) (hc : check z p q i j=true) :
    Series (amount a w z p R q) 2 i j := by
  obtain ⟨hw,hr₀,hz,hp,hR⟩ := ha
  intro r hr
  let n := many (j-i) 2 r
  have reach (k : ℕ) (hk : k<n) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rw [check,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [amount,clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+2*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [amount,clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
      show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]
  by_cases he : (i+r-q)%2=0
  · let f := fun k => i+r+2*k-q
    have A : LinearOn n (fun k => w-f k) := by
      refine ⟨(w:ℤ)-↑(i+r-q),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have B : LinearOn n (fun k => a-f k/2) := by
      refine ⟨(a:ℤ)-↑((i+r-q)/2),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have C : LinearOn n (fun k => choices w (min z (R-f k/2)) (f k)) := by
      rcases hs with h|h
      · refine ⟨↑((i+r-q)/2+1),1,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨(R:ℤ)-↑((i+r-q)/2)+1,-1,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
    refine (A.integrate B C).congr fun k hk => ?_
    have := reach k hk
    exact two_formula hw (by omega) (by omega) (by omega) (by omega)
  refine Cubic.zero fun k hk => ?_
  simp only [amount,clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
    show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]

def edges (z p q : ℕ) := [q,q+2*z+1,q+2*p+1]
def plan (a w z p R b u : ℕ) : RowPlan where
  eval := fun t => amount a w z p R 0 t - amount (a-b) (w-u) (z-2) (p-2) (R-4) 4 t
  stride := 2
  valid := fun i j => check z p 0 i j && check (z-2) (p-2) 4 i j
  breaks := PairCalc.sorted (edges z p 0 ++ edges (z-2) (p-2) 4)

theorem sound (ha : zone a w z p R) (hb : zone (a-b) (w-u) (z-2) (p-2) (R-4))
    (h : ∀ t,(row ⟨a-b,w-u,z-2,p-2,R-4⟩ (rate 2) 4 t).card ≤
      (row ⟨a,w,z,p,R⟩ (rate 2) 0 t).card) :
    (plan a w z p R b u).Sound
      (increment ⟨a,w,z,p,R⟩ ⟨a-b,w-u,z-2,p-2,R-4⟩ (rate 2) 4) := by
  refine ⟨Nat.succ_pos 1,?_,?_⟩
  · intro t
    rw [increment,Nat.cast_sub (h t)]
    simp only [plan,row_eq ha,row_eq hb,mul_sub]
  intro i j hj
  change (_ && _)=true at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha hj.1).sub (phase hb hj.2)
end Pine71.FourthMotion.Duo
end
end UnitDuoRows
end PackP16Slateord7_14

section PackP16CliffWindow
set_option linter.all false
set_option Elab.async false

section UnitCliffWindow
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

def liftTest (X₀ Y₀ : Quadratic) (b u a w z p R r g y m e δ M B C j : ℕ) :=
  let t := payAt m e 0 j
  let θ := anchor w u R t j
  let A := raisedDegree a w b u R θ j
  let f := tightened b u a w z p R r g y θ j
  decide (a≤A ∧ a+w-y≤A+w-f ∧ t≤θ ∧ θ≤m ∧ B*squareAt M j≤δ+C) &&
    hotTest (A-b) (w-u) (z-2) (p-r) m &&
    fourthTest X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*squareAt M j)

def lifts (b u a w z p R r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ 2≤z ∧ r≤p ∧ 4≤R ∧ b+g≤a+w-y) &&
  Tests.check (liftTest (samples w z p R) (samples (w-u) (z-2) (p-r) (R-4))
    b u a w z p R r g y m e δ M B C) (b+u+1)

theorem lifts_sound (h₀ : lifts b u a w z p R r G y m e δ M B C=true) (Z₀ L h : ℕ) :
    Flight (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1031-h)*Z₀) L h := by
  rw [lifts,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [liftTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  omega
end Pine71.Bevel.Tilt.Four
end

noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ} {T : Pay}

def Window.rated (x : Window) (T : Pay) (b a d : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    0<T.K ∧ x.order=T.M ∧
    262144*T.K*x.rebate ≤ x.wage*(T.floor-T.rate*(j-132102*b)) ∧
    x.wage*(T.rate*b) ≤ 262144*T.K*x.decay)

theorem Window.granted {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.rated T b a d=true) (hl : L≤x.upper) (hh : h≤1031)
    (ht : award T b L (131071+h) μ) :
    (x.fund h).total μ := by
  simp only [rated,decide_eq_true_eq] at hx
  obtain ⟨_,_,_,_,hk,hm,hc,hz⟩ := hx
  have he : L-(131071+h)*b ≤ x.upper-132102*b+b*(1031-h) := by
    have hu := Nat.mul_le_mul_right b hh
    rw [Nat.mul_sub,add_mul,mul_comm b h,mul_comm b 1031]
    omega
  have hw := Nat.mul_le_mul_left T.rate he
  rw [mul_add,←mul_assoc] at hw
  unfold award at ht
  have h₀ : T.floor-T.rate*(x.upper-132102*b) ≤
      T.K*(∑ i,squareAt T.M (μ i))+T.rate*b*(1031-h) := by
    unfold squareAt
    omega
  have h₁ := hc.trans (Nat.mul_le_mul_left x.wage h₀)
  rw [mul_add,←mul_assoc x.wage (T.rate*b)] at h₁
  have h₂ := Nat.mul_le_mul_right (1031-h) hz
  dsimp only [fund,grantVault,Vault.total]
  rw [hm]
  apply Nat.le_of_mul_le_mul_left _ hk
  by_cases hh₀ : x.rebate ≤ (1031-h)*x.decay
  · rw [Nat.sub_eq_zero_of_le hh₀,mul_zero,mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [mul_comm (1031-h) x.decay]
  have h₃ : 262144*T.K*x.rebate ≤
      x.wage*(T.K*∑ i,squareAt T.M (μ i))+262144*T.K*x.decay*(1031-h) := by omega
  apply Nat.sub_le_iff_le_add.mpr
  convert h₃ using 1 <;> ring

def Window.air (x : Window) (T : Pay) (b u g a w z p R r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
  x.rated T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  edge (x.bound 0) c x.lower 0 && edge x.charge c (max x.lower (132102*b)) 1031 &&
  edge (x.bound 0) c x.upper 0 && edge x.charge c x.upper 1031 &&
  Tilt.Four.lifts b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.air_sound {x : Window}
    (hx : x.air T b u g a w z p R r l d c=true)
    (hh : h≤1031) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.rated T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Glide (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [air,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [rated,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132102*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.lifts_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.Four.changing_from (N:=0) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Pine71.Bevel
end
end UnitCliffWindow

section UnitSwingLine
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {σ : ℕ}
theorem glide_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132102*b≤ i) (hj : max i (132102*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-N)*R+(max i ((131071+N)*b))*σ) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+max i (132102*b)*σ) c (max i (132102*b)) 1031)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-N)*R+j*σ) c j N) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+j*σ) c j 1031)
    (hh : h≤1031) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1031-h)*R+L*σ) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1031-N)*R) (δ+(1031-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1031).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs (hh₀.trans hr) hh
  have hy := heightDown hs le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq
    (hx₀.add ((tilt_line_from hn hh hq hi).right σ))
    (heightDown hs hleft (hn.trans hh)) hx
    (heightDown hs hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq (hx₀.add (OnLine.fixed p q (j*σ)))
    (heightDown hs le_rfl (hn.trans hh)) hy
    (heightDown hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) ((OnLine.fixed r s (δ+(1031-h)*R)).add (hr'.right σ)) hx (heightDown hs hr hh) hy hA hB
end Pine71.Bevel.Tilt
namespace Pine71.Bevel.Tilt.Four
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {J₀ J₁ : ℕ}
variable {σ : ℕ}
theorem glide_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132102*b≤ i) (hj : max i (132102*b)≤j)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1031-N)*R+(max i ((131071+N)*b))*σ) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+max i (132102*b)*σ) c (max i (132102*b)) 1031)
    (h₂ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1031-N)*R+j*σ) c j N) (h₃ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+j*σ) c j 1031)
    (hh : h≤1031) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1031-h)*R+L*σ) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1031-N)*R) (δ+(1031-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1031).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs (hh₀.trans hr) hh
  have hy := heightDown hs le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq
    (hx₀.add ((tilt_line_from hn hh hq hi).right σ))
    (heightDown hs hleft (hn.trans hh)) hx
    (heightDown hs hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq (hx₀.add (OnLine.fixed p q (j*σ)))
    (heightDown hs le_rfl (hn.trans hh)) hy
    (heightDown hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) ((OnLine.fixed r s (δ+(1031-h)*R)).add (hr'.right σ)) hx (heightDown hs hr hh) hy hA hB
end Pine71.Bevel.Tilt.Four

end
end UnitSwingLine

section UnitSwingFunds
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b d h L σ : ℕ} {T : Pay}

def Window.pledge (x : Window) (σ L h : ℕ) :=
  grantVault x.order x.wage (x.rebate+(x.upper-L)*σ) x.decay h

def Window.stream (x : Window) (T : Pay) (b a d σ : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    0<T.K ∧ x.order=T.M ∧
    262144*T.K*x.rebate+x.wage*(T.rate*(j-132102*b)) ≤ x.wage*T.floor ∧
    x.wage*(T.rate*b) ≤ 262144*T.K*x.decay ∧ 262144*T.K*σ≤x.wage*T.rate)

theorem Window.grantedStream {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.stream T b a d σ=true) (hl : L≤x.upper) (hh : h≤1031) (hd : (131071+h)*b≤L)
    (ht : award T b L (131071+h) μ) :
    (x.pledge σ L h).total μ := by
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨_,_,hj,_,hk,hm,hc,hz,hs⟩ := hx
  have he : L-(131071+h)*b+(x.upper-L) ≤ x.upper-132102*b+b*(1031-h) := by
    have hu := Nat.mul_le_mul_right b hh
    rw [add_mul] at hd
    rw [Nat.mul_sub,add_mul,mul_comm b h,mul_comm b 1031]
    omega
  have hw := Nat.mul_le_mul_left T.rate he
  rw [mul_add,mul_add,←mul_assoc] at hw
  unfold award at ht
  have h₀ : T.floor+T.rate*(x.upper-L) ≤
      T.K*(∑ i,squareAt T.M (μ i))+T.rate*(x.upper-132102*b)+T.rate*b*(1031-h) := by
    unfold squareAt
    omega
  have h₁ := Nat.mul_le_mul_left x.wage h₀
  rw [mul_add,mul_add,mul_add,←mul_assoc x.wage (T.rate*b),←mul_assoc x.wage T.rate (x.upper-L)] at h₁
  have h₂ := Nat.mul_le_mul_right (1031-h) hz
  have h₄ := Nat.mul_le_mul_right (x.upper-L) hs
  dsimp only [pledge,grantVault,Vault.total]
  rw [hm]
  apply Nat.le_of_mul_le_mul_left _ hk
  by_cases hh₀ : x.rebate+(x.upper-L)*σ ≤ (1031-h)*x.decay
  · rw [Nat.sub_eq_zero_of_le hh₀,mul_zero,mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [mul_comm (1031-h) x.decay]
  have h₃ : 262144*T.K*x.rebate + 262144*T.K*σ*(x.upper-L) ≤
      x.wage*(T.K*∑ i,squareAt T.M (μ i))+262144*T.K*x.decay*(1031-h) := by omega
  apply Nat.sub_le_iff_le_add.mpr
  convert h₃ using 1 <;> ring

end Pine71.Bevel
end
end UnitSwingFunds

section UnitSwingRoute
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

theorem swings_lifts {J σ : ℕ} (h₀ : lifts b u a w z p R r G y m e (δ+J*σ) M B C=true) (Z₀ L h : ℕ) :
    Flight (grantVault M B (C+(J-L)*σ) Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1031-h)*Z₀+L*σ) L h := by
  rw [lifts,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [liftTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  rw [Nat.sub_mul J L σ]
  omega
end Pine71.Bevel.Tilt.Four
end

noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ} {T : Pay}

variable {σ : ℕ}

def Window.swing (x : Window) (T : Pay) (b u g a w z p R r l d c σ : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
  x.stream T b a d σ &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  edge (x.bound 0+x.lower*σ) c x.lower 0 && edge (x.charge+max x.lower (132102*b)*σ) c (max x.lower (132102*b)) 1031 &&
  edge (x.bound 0+x.upper*σ) c x.upper 0 && edge (x.charge+x.upper*σ) c x.upper 1031 &&
  Tilt.Four.lifts b u a w z p R r g x.trim x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.swing_sound {x : Window}
    (hx : x.swing T b u g a w z p R r l d c σ=true)
    (hh : h≤1031) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.stream T b a d σ=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Glide (x.pledge σ L h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h+L*σ) c := by
  simp only [swing,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132102*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.swings_lifts (J:=x.upper) (σ:=σ) (δ:=x.charge) hm x.decay L h,hL,hL₀,hL₁,hw,
    Tilt.Four.glide_from (N:=0) (σ:=σ) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Pine71.Bevel
end
end UnitSwingRoute
end PackP16CliffWindow
