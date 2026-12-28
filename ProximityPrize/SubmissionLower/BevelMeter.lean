import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.BevelCouple
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelMeter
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
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

def meterTestB (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  (if a+w≤L₀ then
     decide (a-b+(w-u)≤L₀-L₁) &&
     Tests.check (fun j => bulkTest b u a w z p t₀ r₀ (m-e*j) j δ) (b+u+1)
   else
     let y := a+w-L₀
     let v := a-b+(w-u)-(L₀-L₁)
     decide (L₀-L₁≤a-b+(w-u) ∧ v≤y) &&
     checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
     Tests.check (fun j => rebateTest b u a w z p t₀ r₀ y v (m-e*j) j δ) (b+u+1))

theorem meter_soundB (h : meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold meterTestB at h
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj => ?_⟩
  refine ⟨L₀,le_rfl,?_⟩
  rw [Nat.add_mul,one_mul,Nat.sub_add_eq]
  split at h
  next h₀ =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [bill_full h₀,bill_full h.1]
    have hv := Tests.checked h.2 (Nat.lt_succ_of_le hj)
    exact bulkTest_sound hv
  next h₀ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩ := h
    have he := Tests.checked h (Nat.lt_succ_of_le hj)
    have hh := rebate_sound (δ:=δ) (j:=j) hy ((fit_sound h₁).lower (Nat.sub_le m (e*j)))
      ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
      he
    rwa [Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh

/-- Use a separate slope for every contact order when no individual
coordinate or pair cutoff is active. -/
def ticketMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  if L₀ < a+w ∧ z=w ∧ p=w ∧ t₀=u ∧ r₀=u then
    Flat.meter b u a w (a+w-L₀) L₁ m e δ
  else meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ

theorem ticketMeter_sound (h : ticketMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold ticketMeter at h
  split at h
  next h₀ =>
    obtain ⟨hl,hz,hp,ht,hr⟩ := h₀
    subst z p t₀ r₀
    simp only [Flat.meter,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb,hu,hL⟩,ht⟩,hs⟩ := h
    rw [Nat.sub_sub_self hl.le] at hL
    refine ⟨hb,hu,hu,hu,hL,Flat.hotTest_sound ht,fun j hj => ?_⟩
    have hh := Flat.checked hs (Nat.lt_succ_of_le hj)
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨hz,hx,hy⟩,hc⟩ := hh
    let localY := Flat.localTrim b u a w (a+w-L₀) (m-e*j)
    have hY : localY ≤ a+w-L₀ := min_le_left ..
    have hZ : b+u≤L₁+localY := hz
    refine ⟨a+w-localY,by omega,?_⟩
    have hq := Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
    rw [Nat.succ_mul,←Nat.sub_sub,show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
    exact hq
  next => exact meter_soundB h

end Aster71.Bevel
end
end
end BevelMeter

section BevelCorner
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

variable {K₀ : Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form K₀} {x y : Shape} {α β : K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

open Banner
variable {k i' h' k' : ℕ}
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

end Aster71.Bevel
end
end
end BevelCorner

section BevelFund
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
variable {L₀ L₁ t₀ δ localY₀₀ localY₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ : ℕ}

def ready (a w z p L : ℕ) :=
  modelTest a w z p && checksFit a w z p (a+w-L) 0

theorem ready_sound (hh : ready a w z p L=true) :
    Model a w z p ∧ Fit a w z p (a+w-L) := by
  rw [ready,Bool.and_eq_true] at hh
  exact ⟨modelTest_sound hh.1,(fit_sound hh.2).toFit⟩

structure Ticket where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ
  trim : ℕ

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
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132078*b)) 1007 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1007 &&
    ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


def FundsB (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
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
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_page ha hr hh,
    ticketMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end
end BevelFund

section BevelCoverage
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
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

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
end BevelCoverage
