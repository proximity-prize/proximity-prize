import ProximityPrize.SubmissionLower.Slateord7_11
import ProximityPrize.SubmissionLower.BevelCouple
import ProximityPrize.SubmissionLower.Slateord5_16
set_option linter.all false
set_option Elab.async false

section AgMerge_Slateord7_14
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
end AgMerge_Slateord7_14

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
theorem allowed_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤969) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem lower_line (hh : h≤969) (hline : OnLine p q 0 h 969) (hi : i=131071*b ∨ 132040*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132040*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132040))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132040 by omega)).trans hi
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
    (hi : i=131071*b ∨ 132040*b≤ i) (hj : max i (132040*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969)
    (hh : h≤969) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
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
  decide (d≤e ∧ (i=131071*b ∨ 132040*b≤ i) ∧ max i (132040*b)≤j ∧
    e*(j+178353-131071)+j+131071*(a-b)≤m*178353) &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969 &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969 &&
    slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j


def FundsB (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤969) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Y₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,Spot.allowed_down ha hr hh,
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
  ∀ h L g,h≤969 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c g L h

private theorem spot_add (m n : ℕ) : Nat.add m n = m + n := rfl
private theorem spot_sub (m n : ℕ) : Nat.sub m n = m - n := rfl
private theorem spot_mul (m n : ℕ) : Nat.mul m n = m * n := rfl

private def spotChecksFit (a w z p Y₀ m : ℕ) : Bool :=
  Nat.ble (Nat.mul 2 w) a &&
  Nat.ble (Nat.mul 2 Y₀) w &&
  Nat.ble Y₀ (Nat.mul 2 z) &&
  Nat.ble Y₀ p &&
  Nat.ble (Nat.add m Y₀) a &&
  Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
  Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))

private theorem spotChecksFit_eq (a w z p Y₀ m : ℕ) :
    spotChecksFit a w z p Y₀ m = checksFit a w z p Y₀ m := by
  unfold spotChecksFit checksFit
  cases hq :
    Nat.ble (Nat.mul 2 w) a &&
    Nat.ble (Nat.mul 2 Y₀) w &&
    Nat.ble Y₀ (Nat.mul 2 z) &&
    Nat.ble Y₀ p &&
    Nat.ble (Nat.add m Y₀) a &&
    Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
    Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))
  · symm; rw [decide_eq_false_iff_not]
    intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have ht :
        (Nat.ble (Nat.mul 2 w) a &&
         Nat.ble (Nat.mul 2 Y₀) w &&
         Nat.ble Y₀ (Nat.mul 2 z) &&
         Nat.ble Y₀ p &&
         Nat.ble (Nat.add m Y₀) a &&
         Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
         Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, spot_add, spot_mul]
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    rw [hq] at ht; exact Bool.false_ne_true ht
  · symm; rw [decide_eq_true_eq]
    simp only [Bool.and_eq_true, Nat.ble_eq, spot_add, spot_mul] at hq
    exact ⟨hq.1.1.1.1.1.1, hq.1.1.1.1.1.2, hq.1.1.1.1.2, hq.1.1.1.2, hq.1.1.2, hq.1.2, hq.2⟩

private structure SpotTrimCache where
  trim : ℕ
  L₀ : ℕ
  yA : ℕ
  yB : ℕ
  vcA : ℕ
  vdA : ℕ
  vhA : ℕ
  vpA : ℕ
  vcB : ℕ
  vdB : ℕ
  vhB : ℕ
  vpB : ℕ
  fullFlag : Bool
  ok : Bool

private def makeSpotTrimCache (pb : PackBase) (a w z q₀ g₀ g₁ trim : ℕ) : SpotTrimCache :=
  let aw := Nat.add a w
  let L₀ := Nat.sub aw trim
  let L₁ := pb.L₁
  let L' := Nat.sub L₀ L₁
  let aw' := Nat.add pb.a' pb.w'
  let yA := Nat.sub aw L₀
  let yB := Nat.sub aw' L'
  let fullFlag := Nat.ble aw L₀
  let okFit :=
    Nat.ble a L₀ && Nat.ble pb.a' L' && Nat.ble L₁ L₀ &&
    (Nat.beq g₀ g₁ || Nat.ble aw' L') &&
    spotChecksFit a w z q₀ yA 0 && spotChecksFit pb.a' pb.w' pb.z' pb.q' yB 0 &&
    (match fullFlag with
     | true => Nat.ble aw' L'
     | false => Nat.ble L' aw' && Nat.ble yB yA)
  match fastRows4 a w yA, fastRows4 pb.a' pb.w' yB with
  | (rAc, rAd, rAh, rAp), (rBc, rBd, rBh, rBp) =>
    ⟨trim, L₀, yA, yB,
     Nat.sub pb.bcA rAc, Nat.sub pb.bdA rAd, Nat.sub pb.bhA rAh, Nat.sub pb.bpA rAp,
     Nat.sub pb.bcB rBc, Nat.sub pb.bdB rBd, Nat.sub pb.bhB rBh, Nat.sub pb.bpB rBp,
     fullFlag, okFit⟩

private theorem makeSpotTrimCache_trim (pb : PackBase) (a w z q₀ g₀ g₁ t : ℕ) :
    (makeSpotTrimCache pb a w z q₀ g₀ g₁ t).trim = t := by
  unfold makeSpotTrimCache; dsimp only

private def spotCornerFast (tc : SpotTrimCache) (l m e δ c L h : ℕ) : Bool :=
  let n := limitAt (Nat.add 131071 h) L m e
  let l1 := Nat.add l 1
  Nat.ble
    (Nat.add (Nat.add (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n tc.vcB) (Nat.mul 131071 tc.vdA)) (Nat.mul h tc.vhA)) (Nat.mul 262144 δ)) c)) (Nat.mul h tc.vpA)) 1)
    (Nat.add (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.mul n tc.vcA) (Nat.mul L tc.vcB)) (Nat.mul 131071 tc.vdB)) (Nat.mul h tc.vhB))) (Nat.mul h tc.vpB))

private theorem spotCornerFast_eq (b u a w z q₀ t₀ r₀ l g₀ g₁ trim m e δ c L h : ℕ) :
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    let tc := makeSpotTrimCache pb a w z q₀ g₀ g₁ trim
    spotCornerFast tc l m e δ c L h = Spot.cornerB b u a w z q₀ (a + w - trim) t₀ r₀ (b + g₁) l m e δ c L h := by
  dsimp only [makePackBase, makeSpotTrimCache, spotCornerFast, Spot.cornerB]
  simp only [spot_add, spot_sub, spot_mul]
  rw [fastRows4_eq, fastRows4_eq]
  dsimp only
  simp only [valueCount, valueDegree, valueDepth, valuePoles]
  cases hq : Nat.ble
      ((l + 1) * (limitAt (131071 + h) L m e * (baseCount (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 1 0 0 0) + 131071 * (baseDegree a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 1 0 0) + h * (baseDepth a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 0 1 0) + 262144 * δ + c) + h * (basePoles a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 0 0 1) + 1)
      ((l + 1) * (limitAt (131071 + h) L m e * (baseCount a w z q₀ - fastRows a w (a + w - (a + w - trim)) 1 0 0 0) + L * (baseCount (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 1 0 0 0) + 131071 * (baseDegree (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 1 0 0) + h * (baseDepth (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 0 1 0)) + h * (basePoles (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 0 0 1))
  · symm; rw [decide_eq_false_iff_not]; intro hlt
    have := Nat.ble_eq.mpr hlt; rw [hq] at this; exact Bool.false_ne_true this
  · symm; rw [decide_eq_true_eq]; exact Nat.ble_eq.mp hq

private def checkSpotTicketFast (pb : PackBase) (tc : SpotTrimCache) (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) : Bool :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  let M := x.slope
  let B := x.weight
  let C := x.refund
  let δC := Nat.add δ C
  let i' := max i (Nat.mul 132040 b)
  tc.ok &&
  Nat.ble d e && (Nat.beq i (Nat.mul 131071 b) || Nat.ble (Nat.mul 132040 b) i) && Nat.ble i' j &&
  Nat.ble (Nat.add (Nat.add (Nat.mul e (Nat.sub (Nat.add j 178353) 131071)) j) (Nat.mul 131071 pb.a')) (Nat.mul m 178353) &&
  spotCornerFast tc l m e δ c i 0 && spotCornerFast tc l m e δ c i' 969 &&
  spotCornerFast tc l m e δ c j 0 && spotCornerFast tc l m e δ c j 969 &&
  Nat.ble (Nat.mul 262144 C) (Nat.mul B (Nat.sub (quota b (threshold b u a w tc.L₀ pb.L₁) M) j)) &&
  pb.hotP.eval pb.a' pb.w' m &&
  (match tc.fullFlag with
   | true =>
     allJ (fun k =>
       let pen := Nat.mul B (Nat.sub M k)
       Nat.ble pen δC && pb.bulkP.eval b u a w z q₀ t₀ r₀ (Nat.sub m (Nat.mul e k)) k (Nat.sub δC pen)) (Nat.add (Nat.add b u) 1)
   | false =>
     spotChecksFit a w z q₀ tc.yA m && spotChecksFit pb.a' pb.w' pb.z' pb.q' tc.yB m &&
     allJ (fun k =>
       let pen := Nat.mul B (Nat.sub M k)
       Nat.ble pen δC && rebateFast pb.bulkP b u a w z q₀ t₀ r₀ tc.yA tc.yB (Nat.sub m (Nat.mul e k)) k (Nat.sub δC pen)) (Nat.add (Nat.add b u) 1))

private theorem checkSpotTicketFast_sound {b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ} {x : Ticket}
    (hpb : (makePackBase b u a w z q₀ t₀ r₀ l g₁).ok = true)
    (hx : checkSpotTicketFast (makePackBase b u a w z q₀ t₀ r₀ l g₁)
            (makeSpotTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim)
            b u a w z q₀ t₀ r₀ l d c g₀ g₁ i x = true) :
    x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i = true := by
  unfold makePackBase at hpb
  dsimp only at hpb
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hal, hba⟩, huw⟩, htz⟩, hrq⟩, hmtA⟩, hmtB⟩, hhotS⟩, hbulkS⟩ := hpb
  unfold checkSpotTicketFast at hx
  dsimp only at hx
  rw [spotCornerFast_eq, spotCornerFast_eq, spotCornerFast_eq, spotCornerFast_eq] at hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, spot_add, spot_sub, spot_mul] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htc, hde⟩, hi⟩, hij⟩, hlim⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hqta⟩, hhotE⟩, hmet⟩ := hx
  unfold makeSpotTrimCache makePackBase at htc hqta
  dsimp only at htc hqta
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, spot_add, spot_sub, spot_mul] at htc hqta
  rw [spotChecksFit_eq, spotChecksFit_eq] at htc
  obtain ⟨⟨⟨⟨⟨⟨haL0, ha'L'⟩, hL1L0⟩, hg⟩, hfitA0⟩, hfitB0⟩, hflagOK⟩ := htc
  unfold Ticket.check ready Spot.slideTest
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hal, haL0, ha'L', hg⟩, ⟨hmtA, hfitA0⟩⟩, ⟨hmtB, hfitB0⟩⟩,
    ⟨hde, hi, hij, hlim⟩⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, ?_⟩
  refine ⟨⟨⟨hqta, ⟨hba, huw, htz, hrq, hL1L0⟩⟩, HotPre.sound hhotS hhotE⟩, ?_⟩
  by_cases hfull : a + w ≤ a + w - x.trim
  · have hff : (makeSpotTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag = true := by
      unfold makeSpotTrimCache; exact Nat.ble_eq.mpr hfull
    rw [if_pos hfull, Bool.and_eq_true, decide_eq_true_eq]
    rw [Nat.ble_eq.mpr hfull] at hflagOK
    rw [hff] at hmet
    dsimp only [makePackBase] at hmet
    refine ⟨Nat.ble_eq.mp hflagOK, allJ_to_tests (fun k _ hk => ?_) hmet⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, spot_add, spot_sub, spot_mul] at hk ⊢
    exact ⟨hk.1, BulkPre.sound hbulkS hk.2⟩
  · have hnb : Nat.ble (a + w) (a + w - x.trim) = false := by
      cases hq : Nat.ble (a + w) (a + w - x.trim)
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) hfull
    have hff : (makeSpotTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag = false := by
      unfold makeSpotTrimCache; exact hnb
    rw [if_neg hfull]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hnb] at hflagOK
    simp only [Bool.and_eq_true, Nat.ble_eq] at hflagOK
    rw [hff] at hmet
    dsimp only [makeSpotTrimCache, makePackBase] at hmet
    simp only [Bool.and_eq_true, spot_add, spot_sub, spot_mul] at hmet
    rw [spotChecksFit_eq, spotChecksFit_eq] at hmet
    refine ⟨⟨⟨hflagOK, hmet.1.1⟩, hmet.1.2⟩, allJ_to_tests (fun k _ hk => ?_) hmet.2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, spot_add, spot_sub, spot_mul] at hk ⊢
    exact ⟨hk.1, rebateFast_sound hbulkS hk.2⟩

private def spotPackLoop (pb : PackBase) (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) :
    SpotTrimCache → ℕ → List Ticket → Bool
  | _, i, [] => Nat.ble j i
  | tc, i, x :: xs =>
    let tc' := match Nat.beq x.trim tc.trim with
      | true => tc
      | false => makeSpotTrimCache pb a w z q₀ g₀ g₁ x.trim
    checkSpotTicketFast pb tc' b u a w z q₀ t₀ r₀ l d c g₀ g₁ i x &&
      spotPackLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j tc' (Nat.add x.top 1) xs

def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i : ℕ) (xs : List Ticket) : Bool :=
  match xs with
  | [] => Nat.ble j i
  | x :: _ =>
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    pb.ok && spotPackLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (makeSpotTrimCache pb a w z q₀ g₀ g₁ x.trim) i xs

theorem agree {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  cases xs with
  | nil =>
    unfold pack at hx
    have hji := Nat.ble_eq.mp hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x0 xs0 =>
    unfold pack at hx
    dsimp only at hx
    rw [Bool.and_eq_true] at hx
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    have hpb : pb.ok = true := hx.1
    have ht0 : (makeSpotTrimCache pb a w z q₀ g₀ g₁ x0.trim).trim = x0.trim :=
      makeSpotTrimCache_trim pb a w z q₀ g₀ g₁ x0.trim
    suffices ∀ (xs : List Ticket) (tc : SpotTrimCache) (i : ℕ),
        tc = makeSpotTrimCache pb a w z q₀ g₀ g₁ tc.trim →
        spotPackLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j tc i xs = true →
        Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ from
      this (x0 :: xs0) _ i (by rw [ht0]) hx.2
    intro xs
    induction xs with
    | nil =>
      intro tc i _ hlp
      unfold spotPackLoop at hlp
      have hji := Nat.ble_eq.mp hlp
      intro h L g hh hd hl hr hg hk
      omega
    | cons x xs ih =>
      intro tc i htc hlp
      unfold spotPackLoop at hlp
      dsimp only at hlp
      rw [Bool.and_eq_true] at hlp
      have htc' : (match Nat.beq x.trim tc.trim with
          | true => tc
          | false => makeSpotTrimCache pb a w z q₀ g₀ g₁ x.trim) =
          makeSpotTrimCache pb a w z q₀ g₀ g₁ x.trim := by
        cases hq : Nat.beq x.trim tc.trim
        · rfl
        · rw [Nat.beq_eq] at hq
          rw [hq]
          exact htc
      have hchk : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i = true :=
        checkSpotTicketFast_sound hpb (htc' ▸ hlp.1)
      have hnext : Coverage b u a w z q₀ t₀ r₀ l d c (x.top + 1) j g₀ g₁ := by
        refine ih _ (x.top + 1) ?_ hlp.2
        rw [htc']
        have ht : (makeSpotTrimCache pb a w z q₀ g₀ g₁ x.trim).trim = x.trim :=
          makeSpotTrimCache_trim pb a w z q₀ g₀ g₁ x.trim
        rw [ht]
      intro h L g hh hd hl hr hg hk
      by_cases he : L ≤ x.top
      · exact x.sound hg hk hchk hh hl he hd
      exact hnext h L g hh hd (by omega) hr hg hk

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
  Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178353+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c)
    (hh : h≤969) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178353) (H : Form k)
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
