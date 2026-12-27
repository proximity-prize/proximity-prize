import ProximityPrize.SubmissionLower.BevelMeter
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

namespace Aster71.Bevel
open Swell Biv Contact
variable {a b c d e g h i j l m n p u w z q₀ r₀ L L₀ L₁ t₀ δ g₀ g₁ : ℕ}

/-- After restricting the last coordinate, the total degree at which the
line calculation is valid also depends on contact order. -/
def cutOrder (b u a w z p L₀ t₀ r₀ L₁ v j δ : ℕ) :=
  let y := min (a+w-L₀) (a-b-v)
  let x := y+L₁-(b+u)
  decide (b+u ≤ y+L₁ ∧ x≤y) &&
    checksFit a w z p y v && checksFit (a-b) (w-u) (z-t₀) (p-r₀) x (v-j) &&
    rebateTest b u a w z p t₀ r₀ y x v j δ

def cutMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  if a+w ≤ L₀ then meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ
  else
    decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
    hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
    Tests.check (fun j => cutOrder b u a w z p L₀ t₀ r₀ L₁ (m-e*j) j δ) (b+u+1)

theorem cutMeter_sound (h : cutMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold cutMeter at h
  split at h
  next => exact meter_soundB h
  next h₀ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,hs⟩ := h
    refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj => ?_⟩
    have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
    simp only [cutOrder,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨hx,hx'⟩,h₁⟩,h₂⟩,he⟩ := hh
    let y := min (a+w-L₀) (a-b-(m-e*j))
    have h₃ : y ≤ a+w-L₀ := min_le_left ..
    have h₄ : b+u≤y+L₁ := hx
    refine ⟨a+w-y,by omega,?_⟩
    have hq := rebate_sound hx' (fit_sound h₁) (fit_sound h₂) he
    rw [Nat.succ_mul,←Nat.sub_sub,show a+w-y-L₁=a-b+(w-u)-(y+L₁-(b+u)) by omega]
    exact hq

def Ticket.checkCut (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132050*b≤ i) ∧ max i (132050*b)≤j ∧
    e*(j+178363-131071)+j+131071*(a-b)≤m*178363) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132050*b)) 979 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 979 &&
    cutMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.soundCut (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.checkCut b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤979) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [checkCut,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178363-(131071+h)≤j+178363-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    cutMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def cutPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.checkCut b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      cutPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem cutAgree {xs : List Ticket}
    (hx : cutPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [cutPack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [cutPack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.soundCut hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk

end Aster71.Bevel
