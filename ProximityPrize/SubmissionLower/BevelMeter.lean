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
  decide (d≤e ∧ (i=131071*b ∨ 132040*b≤ i) ∧ max i (132040*b)≤j ∧
    e*(j+178353-131071)+j+131071*(a-b)≤m*178353) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969 &&
    ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


def FundsB (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤969) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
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
  ∀ h L g,h≤969 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c g L h

inductive BulkPre where
  | plain (ok : Bool)
  | trim (ok : Bool) (pA pB : Trim.TrimPre)
  | hinge (ok : Bool) (hp : Hinge.HingePre)

def makeBulkPre (b u a w z p t₀ r₀ : ℕ) : BulkPre :=
  match Nat.ble w z with
  | true =>
    .plain (Nat.ble w a && Nat.ble (w - u) (a - b) && Nat.ble w (2 * p + 1) &&
            Nat.ble (w - u) (2 * (p - r₀) + 1) && Nat.ble (w - u) (z - t₀))
  | false =>
    match Nat.ble w (2 * p + 1) with
    | true =>
      let a' := a - b; let w' := w - u; let z' := z - 2
      let ok := Nat.beq t₀ 2 && Nat.ble w' (2 * (p - r₀) + 1) &&
                Nat.ble (2 * w) a && Nat.ble (3 * (z + 1)) w &&
                Nat.ble (2 * w') a' && Nat.ble (3 * (z' + 1)) w' &&
                Nat.ble (w' - 3 * (z' + 1)) (w - 3 * (z + 1))
      .trim ok (Trim.makeTrimPre a w z) (Trim.makeTrimPre a' w' z')
    | false =>
      let hp := Hinge.makeHingePre a w z p b r₀
      let ok := Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (3 * z) w &&
                Nat.ble (3 * (z - 2)) (w - 6) && hp.staticOK
      .hinge ok hp

def BulkPre.staticOK : BulkPre → Bool
  | .plain ok => ok
  | .trim ok _ _ => ok
  | .hinge ok _ => ok

def BulkPre.eval (bp : BulkPre) (b u a w z _p _t₀ _r₀ m j δ : ℕ) : Bool :=
  match bp with
  | .plain _ =>
    Nat.ble (costFast a w m) (δ + costFast (a - b) (w - u) (m - j))
  | .trim _ pA pB =>
    Trim.testStepPre pA pB z m 0 δ j
  | .hinge _ hp =>
    Hinge.approvedPre hp m δ j

theorem BulkPre.sound {b u a w z p t₀ r₀ m j δ : ℕ}
    (hs : (makeBulkPre b u a w z p t₀ r₀).staticOK = true)
    (he : (makeBulkPre b u a w z p t₀ r₀).eval b u a w z p t₀ r₀ m j δ = true) :
    bulkTest b u a w z p t₀ r₀ m j δ = true := by
  unfold makeBulkPre at hs he
  by_cases h1 : w ≤ z
  · rw [Nat.ble_eq.mpr h1] at hs he
    simp only [BulkPre.staticOK, BulkPre.eval, Bool.and_eq_true, Nat.ble_eq] at hs he
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hf⟩ := hs
    unfold bulkTest
    rw [if_pos h1, decide_eq_true_eq]
    exact ⟨ha, hb, hc, hd, hf, he⟩
  · have hb1 : Nat.ble w z = false := by
      cases hq : Nat.ble w z
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) h1
    rw [hb1] at hs he
    by_cases h2 : w ≤ 2 * p + 1
    · rw [Nat.ble_eq.mpr h2] at hs he
      simp only [BulkPre.staticOK, BulkPre.eval, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hs he
      obtain ⟨⟨⟨⟨⟨⟨ht, hp'⟩, ha1⟩, hw1⟩, ha2⟩, hw2⟩, hr⟩ := hs
      unfold bulkTest
      rw [if_neg h1, if_pos h2, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨ht, hp'⟩, ?_⟩
      exact Trim.testStepPre_imp ha1 hw1 ha2 hw2 hr he
    · have hb2 : Nat.ble w (2 * p + 1) = false := by
        cases hq : Nat.ble w (2 * p + 1)
        · rfl
        · exact absurd (Nat.ble_eq.mp hq) h2
      rw [hb2] at hs he
      simp only [BulkPre.staticOK, BulkPre.eval, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hs he
      obtain ⟨⟨⟨⟨ht, hu⟩, hz1⟩, hz2⟩, hst⟩ := hs
      unfold bulkTest
      rw [if_neg h1, if_neg h2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨ht, hu, hz1, hz2⟩, Hinge.approvedPre_sound hst he⟩

private theorem bm_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem bm_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem bm_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem bm_div (a b : ℕ) : Nat.div a b = a / b := rfl

@[inline] def hotPlainFast (a' w' m massU degU : ℕ) : Bool :=
  let a2 := Nat.add a' (Nat.mul 2 w')
  let n := match Nat.ble m a2 with | true => a2 | false => m
  Nat.ble (costFast a' w' n) (Nat.sub (Nat.mul n massU) degU)

private theorem hotPlainFast_eq (a' w' m : ℕ) :
    let m0 := momentN 0 w'
    let m1 := momentN 1 w'
    let m2 := momentN 2 w'
    let massU := Nat.sub (Nat.mul (Nat.add a' 1) m0) m1
    let degU := Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul a' (Nat.add a' 1)) m0) m1) m2) 2
    hotPlainFast a' w' m massU degU = hot a' w' m := by
  dsimp only [hotPlainFast, hot, massFast, degFast]
  simp only [bm_add, bm_sub, bm_mul, bm_div]
  have hmax : (match Nat.ble m (a' + 2 * w') with | true => a' + 2 * w' | false => m) =
      max m (a' + 2 * w') := by
    cases hq : Nat.ble m (a' + 2 * w')
    · dsimp only; rw [Nat.max_eq_left]
      exact Nat.le_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at hq; exact Bool.false_ne_true hq.symm
    · dsimp only; rw [Nat.max_eq_right (Nat.ble_eq.mp hq)]
  rw [hmax]
  cases hq : Nat.ble (costFast a' w' (max m (a' + 2 * w')))
      (max m (a' + 2 * w') * ((a' + 1) * momentN 0 w' - momentN 1 w') -
        (a' * (a' + 1) * momentN 0 w' + momentN 1 w' - momentN 2 w') / 2)
  · symm; rw [decide_eq_false_iff_not]; intro hle
    have := Nat.ble_eq.mpr hle; rw [hq] at this; exact Bool.false_ne_true this
  · symm; rw [decide_eq_true_eq]; exact Nat.ble_eq.mp hq

inductive HotPre where
  | plain (ok : Bool) (massU degU : ℕ)
  | cropped (ok : Bool)

def makeHotPre (a' w' z' p' : ℕ) : HotPre :=
  match Nat.ble w' z' with
  | true =>
    let m0 := momentN 0 w'
    let m1 := momentN 1 w'
    let m2 := momentN 2 w'
    let massU := Nat.sub (Nat.mul (Nat.add a' 1) m0) m1
    let degU := Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul a' (Nat.add a' 1)) m0) m1) m2) 2
    .plain (Nat.ble w' a' && Nat.ble w' (Nat.add (Nat.mul 2 p') 1)) massU degU
  | false =>
    .cropped ((Nat.ble w' (Nat.add (Nat.mul 2 p') 1) ||
      (Nat.ble (Nat.mul 2 p') w' && (Nat.ble (Nat.mul 3 z') w' && Nat.ble (Nat.add z' 2) p' && Nat.ble (Nat.mul 2 w') (Nat.add (Nat.mul 5 p') 4)) && Nat.ble w' (Nat.add (Nat.mul 2 p') z'))) &&
      hotC a' w' z')

def HotPre.staticOK : HotPre → Bool
  | .plain ok _ _ => ok
  | .cropped ok => ok

def HotPre.eval (hp : HotPre) (a' w' m : ℕ) : Bool :=
  match hp with
  | .plain _ massU degU => hotPlainFast a' w' m massU degU
  | .cropped _ => Nat.ble m (Nat.add a' (Nat.mul 2 w'))

theorem HotPre.sound {a' w' z' p' m : ℕ}
    (hs : (makeHotPre a' w' z' p').staticOK = true)
    (he : (makeHotPre a' w' z' p').eval a' w' m = true) :
    hotTest a' w' z' p' m = true := by
  unfold makeHotPre at hs he
  by_cases h1 : w' ≤ z'
  · rw [Nat.ble_eq.mpr h1] at hs he
    dsimp only [HotPre.staticOK, HotPre.eval] at hs he
    rw [hotPlainFast_eq] at he
    simp only [Bool.and_eq_true, Nat.ble_eq, bm_add, bm_mul] at hs
    unfold hotTest
    rw [if_pos h1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hs, he⟩
  · have hb1 : Nat.ble w' z' = false := by
      cases hq : Nat.ble w' z'
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) h1
    rw [hb1] at hs he
    simp only [HotPre.staticOK, HotPre.eval, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, bm_add, bm_mul] at hs he
    unfold hotTest
    rw [if_neg h1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨he, hs.1.imp_right (fun ⟨⟨x, ⟨⟨y1, y2⟩, y3⟩⟩, z⟩ => ⟨x, ⟨y1, y2, y3⟩, z⟩)⟩, hs.2⟩

structure PackBase where
  a' : ℕ
  w' : ℕ
  z' : ℕ
  q' : ℕ
  L₁ : ℕ
  bcA : ℕ
  bdA : ℕ
  bhA : ℕ
  bpA : ℕ
  bcB : ℕ
  bdB : ℕ
  bhB : ℕ
  bpB : ℕ
  hotP : HotPre
  bulkP : BulkPre
  ok : Bool
  bu : ℕ
  twA : ℕ
  twB : ℕ
  massU : ℕ
  degU : ℕ
  flatOK : Bool

def makePackBase (b u a w z q₀ t₀ r₀ l g₁ : ℕ) : PackBase :=
  let a' := a - b; let w' := w - u; let z' := z - t₀; let q' := q₀ - r₀
  let L₁ := b + g₁
  let hotP := makeHotPre a' w' z' q'
  let bulkP := makeBulkPre b u a w z q₀ t₀ r₀
  let ok := Nat.ble a l && Nat.ble b a && Nat.ble u w && Nat.ble t₀ z && Nat.ble r₀ q₀ &&
            modelTest a w z q₀ && modelTest a' w' z' q' &&
            hotP.staticOK && bulkP.staticOK
  let (massU, degU) := match hotP with
    | .plain _ mU dU => (mU, dU)
    | .cropped _ =>
      let m0 := momentN 0 w'; let m1 := momentN 1 w'; let m2 := momentN 2 w'
      (Nat.sub (Nat.mul (Nat.add a' 1) m0) m1,
       Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul a' (Nat.add a' 1)) m0) m1) m2) 2)
  ⟨a', w', z', q', L₁,
   baseCount a w z q₀, baseDegree a w z q₀, baseDepth a w z q₀, basePoles a w z q₀,
   baseCount a' w' z' q', baseDegree a' w' z' q', baseDepth a' w' z' q', basePoles a' w' z' q',
   hotP, bulkP, ok,
   Nat.add b u, Nat.add (Nat.mul 3 a) w, Nat.add (Nat.mul 3 a') w', massU, degU,
   Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 w') a'⟩

structure TrimCache where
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
  flatFitOK : Bool

def makeTrimCache (pb : PackBase) (a w z q₀ g₀ g₁ trim : ℕ) : TrimCache :=
  let L₀ := a + w - trim
  let L₁ := pb.L₁
  let L' := L₀ - L₁
  let yA := a + w - L₀
  let yB := pb.a' + pb.w' - L'
  let fullFlag := Nat.ble (a + w) L₀
  let fA := checksFitFast a w z q₀ yA 0
  let fB := checksFitFast pb.a' pb.w' pb.z' pb.q' yB 0
  let okBase := Nat.ble a L₀ && Nat.ble pb.a' L' && (Nat.beq g₀ g₁ || Nat.ble (pb.a' + pb.w') L')
  let okFit :=
    Nat.ble a L₀ && Nat.ble pb.a' L' && Nat.ble L₁ L₀ &&
    (Nat.beq g₀ g₁ || Nat.ble (pb.a' + pb.w') L') &&
    fA && fB &&
    (match fullFlag with
     | true => Nat.ble (pb.a' + pb.w') L'
     | false => Nat.ble L' (pb.a' + pb.w') && Nat.ble yB yA)
  let flatFitOK := okBase && fA && fB
  match fastRows4 a w yA, fastRows4 pb.a' pb.w' yB with
  | (rAc, rAd, rAh, rAp), (rBc, rBd, rBh, rBp) =>
    ⟨trim, L₀, yA, yB,
     Nat.sub pb.bcA rAc, Nat.sub pb.bdA rAd, Nat.sub pb.bhA rAh, Nat.sub pb.bpA rAp,
     Nat.sub pb.bcB rBc, Nat.sub pb.bdB rBd, Nat.sub pb.bhB rBh, Nat.sub pb.bpB rBp,
     fullFlag, okFit, flatFitOK⟩

theorem makeTrimCache_trim (pb : PackBase) (a w z q₀ g₀ g₁ t : ℕ) :
    (makeTrimCache pb a w z q₀ g₀ g₁ t).trim = t := by
  unfold makeTrimCache; dsimp only

theorem makeTrimCache_L₀ (pb : PackBase) (a w z q₀ g₀ g₁ t : ℕ) :
    (makeTrimCache pb a w z q₀ g₀ g₁ t).L₀ = a + w - t := by
  unfold makeTrimCache; dsimp only

theorem makeTrimCache_yA (pb : PackBase) (a w z q₀ g₀ g₁ t : ℕ) :
    (makeTrimCache pb a w z q₀ g₀ g₁ t).yA = a + w - (a + w - t) := by
  unfold makeTrimCache; dsimp only

theorem makeTrimCache_yB (pb : PackBase) (a w z q₀ g₀ g₁ t : ℕ) :
    (makeTrimCache pb a w z q₀ g₀ g₁ t).yB = pb.a' + pb.w' - (a + w - t - pb.L₁) := by
  unfold makeTrimCache; dsimp only

theorem makeTrimCache_fullFlag (pb : PackBase) (a w z q₀ g₀ g₁ t : ℕ) :
    (makeTrimCache pb a w z q₀ g₀ g₁ t).fullFlag = Nat.ble (a + w) (a + w - t) := by
  unfold makeTrimCache; dsimp only

def cornerBFast (tc : TrimCache) (l m e δ c L h : ℕ) : Bool :=
  let n := limitAt (Nat.add 131071 h) L m e
  let l1 := Nat.add l 1
  Nat.ble
    (Nat.add (Nat.add (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n tc.vcB) (Nat.mul 131071 tc.vdA)) (Nat.mul h tc.vhA)) (Nat.mul 262144 δ)) c)) (Nat.mul h tc.vpA)) 1)
    (Nat.add (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.mul n tc.vcA) (Nat.mul L tc.vcB)) (Nat.mul 131071 tc.vdB)) (Nat.mul h tc.vhB))) (Nat.mul h tc.vpB))

theorem cornerBFast_eq (b u a w z q₀ t₀ r₀ l g₀ g₁ trim m e δ c L h : ℕ) :
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    let tc := makeTrimCache pb a w z q₀ g₀ g₁ trim
    cornerBFast tc l m e δ c L h = cornerB b u a w z q₀ (a + w - trim) t₀ r₀ (b + g₁) l m e δ c L h := by
  dsimp only [makePackBase, makeTrimCache, cornerBFast, cornerB]
  simp only [bm_add, bm_sub, bm_mul, bm_div]
  rw [fastRows4_eq, fastRows4_eq]
  dsimp only
  simp only [valueCount, valueDegree, valueDepth, valuePoles]
  cases hq : Nat.ble
      ((l + 1) * (limitAt (131071 + h) L m e * (baseCount (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 1 0 0 0) + 131071 * (baseDegree a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 1 0 0) + h * (baseDepth a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 0 1 0) + 262144 * δ + c) + h * (basePoles a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 0 0 1) + 1)
      ((l + 1) * (limitAt (131071 + h) L m e * (baseCount a w z q₀ - fastRows a w (a + w - (a + w - trim)) 1 0 0 0) + L * (baseCount (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 1 0 0 0) + 131071 * (baseDegree (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 1 0 0) + h * (baseDepth (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 0 1 0)) + h * (basePoles (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 0 0 1))
  · symm; rw [decide_eq_false_iff_not]; intro hlt
    have := Nat.ble_eq.mpr hlt; rw [hq] at this; exact Bool.false_ne_true this
  · symm; rw [decide_eq_true_eq]; exact Nat.ble_eq.mp hq

def rebateFast (bp : BulkPre) (b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ) : Bool :=
  let out := fastLine (a - b) (w - u) Y₁ (m - j) + shock a w z Y₀ m (a - b) (w - u) (z - t₀) Y₁ (m - j)
  let income := fastLine a w Y₀ m + δ
  Nat.ble out income && bp.eval b u a w z p t₀ r₀ m j (income - out)

theorem rebateFast_sound {b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ}
    (hs : (makeBulkPre b u a w z p t₀ r₀).staticOK = true)
    (he : rebateFast (makeBulkPre b u a w z p t₀ r₀) b u a w z p t₀ r₀ Y₀ Y₁ m j δ = true) :
    rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ = true := by
  unfold rebateFast at he
  dsimp only at he
  rw [Bool.and_eq_true, Nat.ble_eq] at he
  unfold rebateTest
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨he.1, BulkPre.sound hs he.2⟩

def allJ (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allJ f k

theorem allJ_to_tests {f g : ℕ → Bool} {n : ℕ}
    (himp : ∀ j < n, f j = true → g j = true) (h : allJ f n = true) :
    Tests.check g n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allJ, Bool.and_eq_true] at h
    rw [Tests.check, Bool.and_eq_true]
    exact ⟨himp n (Nat.lt_succ_self n) h.1, ih (fun j hj => himp j (Nat.lt_succ_of_lt hj)) h.2⟩

private theorem flatMeterHoisted_sound {b u a w y l m e δ : ℕ}
    (hba : b ≤ a) (huw : u ≤ w) (hl : l ≤ a + w - y)
    (h2w : 2 * w ≤ a) (h2w' : 2 * (w - u) ≤ a - b)
    (hhot : hot (a - b) (w - u) m = true)
    (hloop : Flat.flatOrderLoop a w (Nat.sub a b) (Nat.sub w u) y l (Nat.add b u)
      (Nat.add (Nat.mul 3 a) w) (Nat.add (Nat.mul 3 (Nat.sub a b)) (Nat.sub w u)) m e δ (Nat.add (Nat.add b u) 1) = true) :
    Flat.meter b u a w y l m e δ = true := by
  unfold Flat.meter Flat.hotTest
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have hhot' : costFast (a - b) (w - u) (max m (a - b + 2 * (w - u))) ≤
      max m (a - b + 2 * (w - u)) * massFast (a - b) (w - u) - degFast (a - b) (w - u) := by
    unfold hot at hhot; exact of_decide_eq_true hhot
  refine ⟨⟨⟨hba, huw, hl⟩, by omega, hhot'⟩, ?_⟩
  have hchk : ∀ n, (∀ j < n, Flat.testOrder b u a w y l (m - e * j) j δ = true) →
      Flat.check (fun j => Flat.testOrder b u a w y l (m - e * j) j δ) n = true := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hall
      rw [Flat.check, Bool.and_eq_true]
      exact ⟨hall n (Nat.lt_succ_self n), ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))⟩
  exact hchk (b + u + 1) (fun j hj => Flat.flatOrderLoop_sound h2w h2w' hloop hj)

def checkTicketFlatFast (pb : PackBase) (tc : TrimCache) (b u a w _z _q₀ l d c _g₀ _g₁ i : ℕ) (x : Ticket) : Bool :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  let b132 := Nat.mul 132040 b
  let i' := match Nat.ble i b132 with | true => b132 | false => i
  tc.flatFitOK && pb.flatOK && Nat.ble pb.L₁ tc.L₀ &&
  Nat.ble d e && (Nat.beq i (Nat.mul 131071 b) || Nat.ble b132 i) && Nat.ble i' j &&
  Nat.ble (Nat.add (Nat.add (Nat.mul e (Nat.sub (Nat.add j 178353) 131071)) j) (Nat.mul 131071 pb.a')) (Nat.mul m 178353) &&
  cornerBFast tc l m e δ c i 0 && cornerBFast tc l m e δ c i' 969 &&
  cornerBFast tc l m e δ c j 0 && cornerBFast tc l m e δ c j 969 &&
  hotPlainFast pb.a' pb.w' m pb.massU pb.degU &&
  Flat.flatOrderLoop a w pb.a' pb.w' tc.yA pb.L₁ pb.bu pb.twA pb.twB m e δ (Nat.add pb.bu 1)

def checkTicketFast (pb : PackBase) (tc : TrimCache) (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) : Bool :=
  if !tc.fullFlag && Nat.beq z w && Nat.beq q₀ w && Nat.beq t₀ u && Nat.beq r₀ u then
    checkTicketFlatFast pb tc b u a w z q₀ l d c g₀ g₁ i x
  else
    let m := x.depth
    let e := x.scale
    let j := x.top
    let δ := x.charge
    let b132 := Nat.mul 132040 b
    let i' := match Nat.ble i b132 with | true => b132 | false => i
    tc.ok &&
    Nat.ble d e && (Nat.beq i (Nat.mul 131071 b) || Nat.ble b132 i) && Nat.ble i' j &&
    Nat.ble (Nat.add (Nat.add (Nat.mul e (Nat.sub (Nat.add j 178353) 131071)) j) (Nat.mul 131071 pb.a')) (Nat.mul m 178353) &&
    cornerBFast tc l m e δ c i 0 && cornerBFast tc l m e δ c i' 969 &&
    cornerBFast tc l m e δ c j 0 && cornerBFast tc l m e δ c j 969 &&
    pb.hotP.eval pb.a' pb.w' m &&
    (match tc.fullFlag with
     | true =>
       allJ (fun k => pb.bulkP.eval b u a w z q₀ t₀ r₀ (Nat.sub m (Nat.mul e k)) k δ) (Nat.add pb.bu 1)
     | false =>
       checksFitFast a w z q₀ tc.yA m && checksFitFast pb.a' pb.w' pb.z' pb.q' tc.yB m &&
       allJ (fun k => rebateFast pb.bulkP b u a w z q₀ t₀ r₀ tc.yA tc.yB (Nat.sub m (Nat.mul e k)) k δ) (Nat.add pb.bu 1))

theorem checkTicketFast_sound {b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ} {x : Ticket}
    (hpb : (makePackBase b u a w z q₀ t₀ r₀ l g₁).ok = true)
    (hx : checkTicketFast (makePackBase b u a w z q₀ t₀ r₀ l g₁)
            (makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim)
            b u a w z q₀ t₀ r₀ l d c g₀ g₁ i x = true) :
    x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i = true := by
  have hmaxI : (match Nat.ble i (Nat.mul 132040 b) with | true => Nat.mul 132040 b | false => i) =
      max i (132040 * b) := by
    cases hq : Nat.ble i (Nat.mul 132040 b)
    · dsimp only; rw [bm_mul] at hq; rw [Nat.max_eq_left]
      exact Nat.le_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at hq; exact Bool.false_ne_true hq.symm
    · dsimp only; rw [bm_mul] at hq ⊢; rw [Nat.max_eq_right (Nat.ble_eq.mp hq)]
  unfold makePackBase at hpb
  dsimp only at hpb
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hal, hba⟩, huw⟩, htz⟩, hrq⟩, hmtA⟩, hmtB⟩, hhotS⟩, hbulkS⟩ := hpb
  by_cases hflat : a + w - x.trim < a + w ∧ z = w ∧ q₀ = w ∧ t₀ = u ∧ r₀ = u
  · have hnb : Nat.ble (a + w) (a + w - x.trim) = false := by
      cases hq : Nat.ble (a + w) (a + w - x.trim)
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) (Nat.not_le_of_lt hflat.1)
    have hcond : (!((makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag) &&
        Nat.beq z w && Nat.beq q₀ w && Nat.beq t₀ u && Nat.beq r₀ u) = true := by
      rw [makeTrimCache_fullFlag, hnb, Nat.beq_eq.mpr hflat.2.1, Nat.beq_eq.mpr hflat.2.2.1,
          Nat.beq_eq.mpr hflat.2.2.2.1, Nat.beq_eq.mpr hflat.2.2.2.2]
      rfl
    unfold checkTicketFast at hx
    rw [if_pos hcond] at hx
    unfold checkTicketFlatFast at hx
    dsimp only at hx
    rw [hmaxI, cornerBFast_eq, cornerBFast_eq, cornerBFast_eq, cornerBFast_eq,
        makeTrimCache_L₀, makeTrimCache_yA] at hx
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hffit, hflok⟩, hL1L0⟩, hde⟩, hi⟩, hij⟩, hlim⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hhotF⟩, hloop⟩ := hx
    unfold makeTrimCache makePackBase at hffit
    dsimp only at hffit
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, checksFitFast_eq] at hffit
    obtain ⟨⟨⟨⟨haL0, ha'L'⟩, hg⟩, hfitA0⟩, hfitB0⟩ := hffit
    dsimp only [makePackBase] at hflok hL1L0 hde hi hij hlim hhotF hloop
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, bm_add, bm_sub, bm_mul] at hflok hL1L0 hde hi hij hlim
    have hhot_eq : hot (a - b) (w - u) x.depth = true := by
      unfold makeHotPre at hhotF
      cases hq : Nat.ble (w - u) (z - t₀)
      · rw [hq] at hhotF; dsimp only at hhotF; rwa [hotPlainFast_eq] at hhotF
      · rw [hq] at hhotF; dsimp only at hhotF; rwa [hotPlainFast_eq] at hhotF
    have hflatM : Flat.meter b u a w (a + w - (a + w - x.trim)) (b + g₁) x.depth x.scale x.charge = true :=
      flatMeterHoisted_sound hba huw (by omega) hflok.1 hflok.2 hhot_eq hloop
    unfold Ticket.check ready ticketMeter
    dsimp only
    rw [if_pos hflat]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hal, haL0, ha'L', hg⟩, ⟨hmtA, hfitA0⟩⟩, ⟨hmtB, hfitB0⟩⟩,
      ⟨hde, hi, hij, hlim⟩⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hflatM⟩
  · have hcond : (!((makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag) &&
        Nat.beq z w && Nat.beq q₀ w && Nat.beq t₀ u && Nat.beq r₀ u) = false := by
      cases hc : !((makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag) &&
          Nat.beq z w && Nat.beq q₀ w && Nat.beq t₀ u && Nat.beq r₀ u
      · rfl
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hc
        obtain ⟨⟨⟨⟨hf1, hzw⟩, hqw⟩, htu⟩, hru⟩ := hc
        have hf2 : ¬ a + w ≤ a + w - x.trim := by
          intro hle
          rw [makeTrimCache_fullFlag, Nat.ble_eq.mpr hle] at hf1
          exact Bool.false_ne_true hf1.symm
        exact absurd ⟨Nat.lt_of_not_ge hf2, hzw, hqw, htu, hru⟩ hflat
    unfold checkTicketFast at hx
    rw [hcond, if_neg Bool.false_ne_true] at hx
    dsimp only at hx
    rw [hmaxI, cornerBFast_eq, cornerBFast_eq, cornerBFast_eq, cornerBFast_eq] at hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, bm_add, bm_sub, bm_mul] at hx
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htc, hde⟩, hi⟩, hij⟩, hlim⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hhotE⟩, hmet⟩ := hx
    unfold makeTrimCache makePackBase at htc
    dsimp only at htc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, checksFitFast_eq] at htc
    obtain ⟨⟨⟨⟨⟨⟨haL0, ha'L'⟩, hL1L0⟩, hg⟩, hfitA0⟩, hfitB0⟩, hflagOK⟩ := htc
    unfold Ticket.check ready ticketMeter
    dsimp only
    rw [if_neg hflat]
    unfold meterTestB
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hal, haL0, ha'L', hg⟩, ⟨hmtA, hfitA0⟩⟩, ⟨hmtB, hfitB0⟩⟩,
      ⟨hde, hi, hij, hlim⟩⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, ?_⟩
    refine ⟨⟨⟨hba, huw, htz, hrq, hL1L0⟩, HotPre.sound hhotS hhotE⟩, ?_⟩
    by_cases hfull : a + w ≤ a + w - x.trim
    · have hff : (makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag = true := by
        unfold makeTrimCache; exact Nat.ble_eq.mpr hfull
      rw [if_pos hfull, Bool.and_eq_true, decide_eq_true_eq]
      rw [Nat.ble_eq.mpr hfull] at hflagOK
      rw [hff] at hmet
      dsimp only [makePackBase] at hmet
      exact ⟨Nat.ble_eq.mp hflagOK, allJ_to_tests (fun k _ hk => BulkPre.sound hbulkS hk) hmet⟩
    · have hnb : Nat.ble (a + w) (a + w - x.trim) = false := by
        cases hq : Nat.ble (a + w) (a + w - x.trim)
        · rfl
        · exact absurd (Nat.ble_eq.mp hq) hfull
      have hff : (makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim).fullFlag = false := by
        unfold makeTrimCache; exact hnb
      rw [if_neg hfull]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hnb] at hflagOK
      simp only [Bool.and_eq_true, Nat.ble_eq] at hflagOK
      rw [hff] at hmet
      dsimp only [makeTrimCache, makePackBase] at hmet
      simp only [Bool.and_eq_true, checksFitFast_eq] at hmet
      exact ⟨⟨⟨hflagOK, hmet.1.1⟩, hmet.1.2⟩,
        allJ_to_tests (fun k _ hk => rebateFast_sound hbulkS hk) hmet.2⟩

def packLoop (pb : PackBase) (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) :
    TrimCache → ℕ → List Ticket → Bool
  | _, i, [] => Nat.ble j i
  | tc, i, x :: xs =>
    let tc' := match Nat.beq x.trim tc.trim with
      | true => tc
      | false => makeTrimCache pb a w z q₀ g₀ g₁ x.trim
    checkTicketFast pb tc' b u a w z q₀ t₀ r₀ l d c g₀ g₁ i x &&
      packLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j tc' (x.top + 1) xs

def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i : ℕ) (xs : List Ticket) : Bool :=
  match xs with
  | [] => Nat.ble j i
  | x :: _ =>
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    pb.ok && packLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (makeTrimCache pb a w z q₀ g₀ g₁ x.trim) i xs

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
    have ht0 : (makeTrimCache pb a w z q₀ g₀ g₁ x0.trim).trim = x0.trim :=
      makeTrimCache_trim pb a w z q₀ g₀ g₁ x0.trim
    suffices ∀ (xs : List Ticket) (tc : TrimCache) (i : ℕ),
        tc = makeTrimCache pb a w z q₀ g₀ g₁ tc.trim →
        packLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j tc i xs = true →
        Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ from
      this (x0 :: xs0) _ i (by rw [ht0]) hx.2
    intro xs
    induction xs with
    | nil =>
      intro tc i _ hlp
      unfold packLoop at hlp
      have hji := Nat.ble_eq.mp hlp
      intro h L g hh hd hl hr hg hk
      omega
    | cons x xs ih =>
      intro tc i htc hlp
      unfold packLoop at hlp
      dsimp only at hlp
      rw [Bool.and_eq_true] at hlp
      have htc' : (match Nat.beq x.trim tc.trim with
          | true => tc
          | false => makeTrimCache pb a w z q₀ g₀ g₁ x.trim) =
          makeTrimCache pb a w z q₀ g₀ g₁ x.trim := by
        cases hq : Nat.beq x.trim tc.trim
        · rfl
        · rw [Nat.beq_eq] at hq
          rw [hq]
          exact htc
      have hchk : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i = true :=
        checkTicketFast_sound hpb (htc' ▸ hlp.1)
      have hnext : Coverage b u a w z q₀ t₀ r₀ l d c (x.top + 1) j g₀ g₁ := by
        refine ih _ (x.top + 1) ?_ hlp.2
        rw [htc']
        have ht : (makeTrimCache pb a w z q₀ g₀ g₁ x.trim).trim = x.trim :=
          makeTrimCache_trim pb a w z q₀ g₀ g₁ x.trim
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
