import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.TicketRows
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Swell
set_option autoImplicit false
open Bevel
def FlexiblePlanB(b u:ℕ):= ∀h L g,h≤952→(131071+h)*b≤L →
  L≤(b+u)*178295→ g≤u →
  ∃a w l d c,Card b u a w l d c ∧
   FundsB b u a w w w u u l d c g L h
theorem flexible_of_planB{b u:ℕ}(hp:PlanB b u):FlexiblePlanB b u:=by
 obtain⟨a,w,l,d,c,p,hfund⟩:=hp
 intro h L g hh hd hL hg
 exact⟨a,w,l,d,c,p,hfund h L g hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩
def FlexibleCoverage(b u i j g₀ g₁:ℕ):=
  ∀h L g,h≤952→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
   ∃a w l d c,Card b u a w l d c∧FundsB b u a w w w u u l d c g L h
theorem FlexibleCoverage.of_card{b u a w l d c i j g₀ g₁:ℕ}
  (p:Card b u a w l d c)(h:Bevel.Coverage b u a w w w u u l d c i j g₀ g₁):
  FlexibleCoverage b u i j g₀ g₁:=
 fun h₀ L g hh hd hi hj hg hk=>⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩
theorem FlexibleCoverage.join{b u i j k g₀ g₁:ℕ}
  (h₀:FlexibleCoverage b u i j g₀ g₁)(h₁:FlexibleCoverage b u j k g₀ g₁):
  FlexibleCoverage b u i k g₀ g₁:=by
 intro h L g hh hd hi hk hg ht
 by_cases hj:L<j
 · exact h₀ h L g hh hd hi hj hg ht
 exact h₁ h L g hh hd (by omega) hk hg ht
theorem FlexibleCoverage.stack{b u i j g₀ g₁ g₂:ℕ}
  (h₀:FlexibleCoverage b u i j g₀ g₁)(h₁:FlexibleCoverage b u i j (g₁+1) g₂):
  FlexibleCoverage b u i j g₀ g₂:=by
 intro h L g hh hd hi hj hg ht
 by_cases hk:g≤g₁
 · exact h₀ h L g hh hd hi hj hg hk
 exact h₁ h L g hh hd hi hj (by omega) ht
theorem FlexibleCoverage.complete{b u:ℕ}
  (p:FlexibleCoverage b u (131071*b) ((b+u)*178295+1) 0 u):
  FlexiblePlanB b u:=by
 intro h L g hh hd hL hg
 exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg
end Aster71.Swell
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Swell Biv Contact Banner
variable {a b c d e g h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ g₀ g₁ g₂ i' M:ℕ}
/-- Interpolate from the two extreme heights of a shorter band. -/
theorem limited_line (hh:h≤M) (hline:OnLine p q 0 h M) (hi:i=131071*b∨(131071+M)*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i ((131071+M)*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by omega:131071≤(131071+M)))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤(131071+M) by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
theorem GoodB.limited (hm:M≤952) (hs:allowed 131071 j m e)
  (hi:i=131071*b∨(131071+M)*b≤ i) (hj:max i ((131071+M)*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M)
  (hh:h≤M) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_page hs (hh₀.trans hr) (hh.trans hm)
 have hy:=allowed_page hs le_rfl (hh.trans hm)
 have hA:=GoodB.linear hp (limited_line hh hq hi) hq
  (allowed_page hs (hl.trans hr) (by decide)) hx
  (allowed_page hs hj hm) h₀ h₁
 have hB:=GoodB.linear hp (OnLine.fixed p q j) hq
  (allowed_page hs le_rfl (by decide)) hy
  (allowed_page hs le_rfl hm) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr (hh.trans hm)) hy hA hB
def Ticket.limited (M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
theorem Ticket.limited_sound (x:Ticket) (hM₀:M≤952) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.limited M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤M) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only[limited,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
  unfold limitAt
  omega
 exact⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,allowed_page ha hr (hh.trans hM₀),
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  GoodB.limited hM₀ ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩
def ShortCoverage (M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,M≤952→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h
def shortPack (M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.limited M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   shortPack M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem shortAgree {xs:List Ticket}
  (hx:shortPack M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[shortPack,decide_eq_true_eq] at hx
  intro h L g hM hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[shortPack,Bool.and_eq_true] at hx
  intro h L g hM hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.limited_sound hM hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hM hh hd (by omega) hr hg hk
theorem ShortCoverage.join (h₀:ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:ShortCoverage M b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  ShortCoverage M b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hM hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hM hh hd hl he hg hk
 exact h₁ h L g hM hh hd he hr hg hk
theorem ShortCoverage.stack (h₀:ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hM hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hM hh hd hl hr hg he
 exact h₁ h L g hM hh hd hl hr he hk
/-- The interpolation card is uniform in the height. The tickets need only
cover the interval ending at M. -/
def ShortPlan (M b u:ℕ):=
 ∃a w l d c,Card b u a w l d c ∧
  ShortCoverage M b u a w w w u u l d c (131071*b) ((b+u)*178295+1) 0 u
def AtHeight (b u h:ℕ):= ∀L g,(131071+h)*b≤L→ L≤(b+u)*178295→ g≤u →
  ∃a w l d c,Card b u a w l d c∧FundsB b u a w w w u u l d c g L h
theorem ShortPlan.apply (p:ShortPlan M b u) (hm:M≤952) (hh:h≤M):AtHeight b u h:=by
 obtain⟨a,w,l,d,c,hc,hp⟩:=p
 intro L g hd hl hg
 exact⟨a,w,l,d,c,hc,hp h L g hm hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩
end Aster71.Bevel
end
end
