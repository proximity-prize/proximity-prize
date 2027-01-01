import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.TiltRim7113
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.QuickOrdinary
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Swell
open Bevel
def FlexiblePlanB(b u:ℕ):= ∀h L g,h≤923→(131071+h)*b≤L →
  L≤(b+u)*178286→ g≤u →
  ∃a w l d c,Card b u a w l d c ∧
   FundsB b u a w w w u u l d c g L h
theorem flexible_of_planB{b u:ℕ}(hp:PlanB b u):FlexiblePlanB b u:=by
 obtain⟨a,w,l,d,c,p,hfund⟩:=hp
 intro h L g hh hd hL hg
 exact⟨a,w,l,d,c,p,hfund h L g hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩
def FlexibleCoverage(b u i j g₀ g₁:ℕ):=
  ∀h L g,h≤923→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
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
  (p:FlexibleCoverage b u (131071*b) ((b+u)*178286+1) 0 u):
  FlexiblePlanB b u:=by
 intro h L g hh hd hL hg
 exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg
end Aster71.Swell
end
section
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
theorem GoodB.limited (hm:M≤923) (hs:allowed 131071 j m e)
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
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
theorem Ticket.limited_sound (x:Ticket) (hM₀:M≤923) (hg:g₀≤g) (hg':g≤g₁)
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
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by clear * - hM₀ hh hr; omega)
  unfold limitAt
  clear * - hk hr hv; omega
 exact⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,allowed_page ha hr (hh.trans hM₀),
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  GoodB.limited hM₀ ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩
def ShortCoverage (M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,M≤923→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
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
  ShortCoverage M b u a w w w u u l d c (131071*b) ((b+u)*178286+1) 0 u
def AtHeight (b u h:ℕ):= ∀L g,(131071+h)*b≤L→ L≤(b+u)*178286→ g≤u →
  ∃a w l d c,Card b u a w l d c∧FundsB b u a w w w u u l d c g L h
theorem ShortPlan.apply (p:ShortPlan M b u) (hm:M≤923) (hh:h≤M):AtHeight b u h:=by
 obtain⟨a,w,l,d,c,hc,hp⟩:=p
 intro L g hd hl hg
 exact⟨a,w,l,d,c,hc,hp h L g hm hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩
end Aster71.Bevel
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a w z p R m i b c d B C D l k q t δ v r A F:ℕ}
/-- Charge each lost unit against one of the last three exponents of an
omitted monomial. The first b positions carry the zero levels, and the
remaining c+d positions carry the positive levels. -/
def roomFor(a w z p R:ℕ):=
 (forgotten a w z p R).sigma fun x=>range (x 1+x 2+x 3)
def place(w z:ℕ)(u:Token):Token:=
 let x:=u.1
 let k:=u.2+1
 if levelQ w (x 0) (x 1) (x 2) (x 3) k=0 then
  ⟨vec (x 0-k) (x 1+k) (x 2) (x 3),u.2⟩
 else
  let y:=walk w z (x 0) (x 1) (x 2) (x 3) k
  let C:=y.1.2.1
  let D:=y.1.2.2
  let b:=w-(2*C+3*D)-y.1.1
  ⟨vec y.2.2 b C D,b+(y.2.1-1)⟩
def takeBack(w z:ℕ)(u:Token):Token:=
 let x:=u.1
 if u.2<x 1 then
  ⟨vec (x 0+(u.2+1)) (x 1-(u.2+1)) (x 2) (x 3),u.2⟩
 else retrace w z (w-(2*x 2+3*x 3)-x 1) (x 2) (x 3) (u.2-x 1+1) (x 0)
theorem placed_vec(hx:(⟨vec i b c d,k⟩:Token)∈vanished a w z p R m):
  let u:=(⟨vec i b c d,k⟩:Token)
  place w z u∈roomFor a w z p R∧takeBack w z (place w z u)=u:=by
 dsimp only
 by_cases h0:levelQ w i b c d (k+1)=0
 · obtain⟨ha,hw,hz,hp,_,_,_,_,_,hy⟩:=vanish_mem.mp hx
   unfold place
   change (if levelQ w i b c d (k+1)=0 then _ else _)∈_∧_
   simp only[show levelQ w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1)=0 from h0,h0,if_true]
   change (⟨vec (i-(k+1)) (b+(k+1)) c d,k⟩:Token)∈roomFor a w z p R∧_
   rw[roomFor,mem_sigma,forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq,mem_range]
   change (((i-(k+1)+(b+(k+1))+c+d≤a∧b+(k+1)+2*c+3*d≤w∧d≤z∧c+d≤p) ∧
    R<c+2*d)∧k<b+(k+1)+c+d)∧_
   change R<c+2*d+levelQ w i b c d (k+1)-depthT z c d (levelQ w i b c d (k+1)) at hy
   rw[h0] at hy
   unfold depthT at hy
   unfold levelQ at h0
   refine⟨by omega,?_⟩
   change (if k<b+(k+1) then (⟨vec (i-(k+1)+(k+1)) (b+(k+1)-(k+1)) c d,k⟩:Token) else _)=_
   rw[if_pos (by omega),Nat.sub_add_cancel (by clear * - h0 hw hz hp hy; omega),Nat.add_sub_cancel]
 have hq:0<levelQ w i b c d (k+1):=Nat.pos_of_ne_zero h0
 obtain⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩:=vanish_mem.mp hx
 let q:=levelQ w i b c d (k+1)
 let t:=depthT z c d q
 let δ:=min (z-d) (q/2)-t
 let B:=w-(2*c+3*d)+t-(k+1)
 let C:=c+q-t-2*δ
 let D:=d+δ
 let v:=q-δ
 let r:=b+i-(k+1-q)
 have ht:t=min c (min (z-d) (q/2)):=rfl
 have hj:δ=min (z-d) (q/2)-t:=rfl
 obtain⟨jv,tv,qv,cc,dd,vv,pos⟩:=turn_forward (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
 obtain⟨ww,pp,kk⟩:=face_forward (B:=B) hw (by omega:1≤k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
 change R<c+2*d+q-t at hy
 have y:R<C+2*D:=by unfold D;clear * - ht jv tv qv cc hy; omega
 have hd:D=d+δ:=rfl
 have qk:q≤k+1:=by change 3*q≤2*(k+1) at h₁;clear * - ht jv tv qv kk h₁; omega
 obtain⟨sr,br,ir⟩:=corner_width (r:=r) hw hm (show q=_ from rfl) qk hq rfl rfl rfl
 let b':=w-(2*C+3*D)-B
 have pv:=pos hq
 have rev:w-(2*C+3*D)-b'=B:=by unfold b';clear * - jv ww; omega
 have degree:r+b'+C+D≤a:=by
  have hh:k+1-q≤ i:=by unfold q levelQ;clear * - hw ht jv tv qv cc kk br ir rev; omega
  unfold b' r
  clear * - hq ha hz hm ht jv tv qv cc pos ww kk hy qk sr br ir pv rev; omega
 have e:place w z ⟨vec i b c d,k⟩=⟨vec r b' C D,b'+(v-1)⟩:=by
  unfold place
  dsimp only
  rw[if_neg (show ¬levelQ w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1)=0 from h0)]
  rfl
 rw[e]
 constructor
 · rw[roomFor,mem_sigma,forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq,mem_range]
   change ((r+b'+C+D≤a∧b'+2*C+3*D≤w∧D≤z∧C+D≤p) ∧
    R<C+2*D)∧b'+(v-1)<b'+C+D
   exact⟨⟨⟨degree,by unfold b';omega,dd,pp⟩,y⟩,by clear * - jv vv pv; omega⟩
 change (if b'+(v-1)<b' then _ else retrace w z (w-(2*C+3*D)-b') C D (b'+(v-1)-b'+1) r)=_
 rw[if_neg (by omega),rev,show b'+(v-1)-b'+1=v by clear * - pv; omega]
 have ci:C+2*δ+t-q=c:=by clear * - ht jv tv qv cc; omega
 have di:D-δ=d:=by clear * -; omega
 have ki:w-(2*c+3*d)+t-B=k+1:=by clear * - ht tv kk rev; omega
 unfold retrace
 dsimp only
 rw[←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]
theorem placed{u:Token}(hx:u∈vanished a w z p R m):
  place w z u∈roomFor a w z p R∧takeBack w z (place w z u)=u:=by
 rcases u with ⟨x,k⟩
 have hh:=placed_vec (a:=a) (w:=w) (z:=z) (p:=p) (R:=R) (m:=m)
  (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k) (by rw[vec_id];exact hx)
 rwa[vec_id] at hh
theorem lost_le(a w z p R m:ℕ):
    #(vanished a w z p R m) ≤ ∑ x ∈ forgotten a w z p R,(x 1+x 2+x 3) := by
 have aux: #(vanished a w z p R m)≤ #(roomFor a w z p R):=by
  refine card_le_card_of_injOn (place w z) (fun x hx=>(placed hx).1) ?_
  intro x hx y hy e
  exact(placed hx).2.symm.trans ((congrArg (takeBack w z) e).trans (placed hy).2)
 simpa only[roomFor,card_sigma,card_range] using aux
def capacity(a w z p R n:ℕ):=
 ∑x∈physical a w z p R,(n-x.degree)
theorem ceiling{n:ℕ}(h:DoubleCut.BalancedC a w z p n)(R:ℕ):
  flat a w z p R n≤capacity a w z p R n:=by
 have split:DoubleCut.amount a w z p n + #(vanished a w z p R n) =
   flat a w z p R n + ∑x∈forgotten a w z p R,(n-x 0):=by
  rw[DoubleCut.amount,vanished,card_sigma,←sum_add_distrib,flat,physical,forgotten,
   sum_filter,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun x _=>per_point x
 have h₁:Hinge.space a w z p 1 n=capacity a w z p R n +
   ∑x∈forgotten a w z p R,(n-x.degree):=by
  rw[Hinge.space,capacity,physical,forgotten,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _=> ?_
  rw[one_mul];split_ifs <;>omega
 have h₂:(∑x∈forgotten a w z p R,(n-x 0)) =
   (∑x∈forgotten a w z p R,(n-x.degree)) +
   ∑x∈forgotten a w z p R,(x 1+x 2+x 3):=by
  rw[←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have hd:=(Hinge.inside.mp (mem_filter.mp hx).1).1
  have hh:=h.1
  rw[deg_eq] at hd ⊢
  clear * - hd hh; omega
 have hm:=lost_le a w z p R n
 have hn:=h.2
 omega
open MvPolynomial Module Koala73.Pivot7101
open Layers Raw Census
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{n L q₀:ℕ}
 {F G:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
def tag4(i:Coord):=i.val-1
theorem tag4_eq(x:Shape):Finsupp.weight tag4 x=x 2+2*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,tag4,Fin.sum_univ_succ]
 omega
def cell(k:Type)[Field k](a w z q₀ R:ℕ):Submodule k (Form k):=
 (restrictSupport (Polynomial k) (↑(physical a w z q₀ R):Set Shape)).restrictScalars k
theorem member:F∈cell k a w z q₀ R↔ ∀x∈F.support,x∈physical a w z q₀ R:=
 mem_restrictSupport_iff (Polynomial k)
theorem caps:F∈cell k a w z q₀ R↔F∈DoubleCut.cell k a w z q₀∧WeightCap tag4 R F:=by
 rw[member,DoubleCut.member]
 constructor
 · intro hf
   exact⟨fun x hx=>(mem_filter.mp (hf x hx)).1,fun x hx=>by
    rw[tag4_eq];exact(mem_filter.mp (hf x hx)).2⟩
 · rintro ⟨hf,hg⟩
   exact fun x hx=>mem_filter.mpr ⟨hf x hx,by rw[←tag4_eq];exact hg x hx⟩
theorem stable_cap{g:Form k →ₐ[Polynomial k] Form k}
  (hg:Contact.Stable g)(hF:F∈cell k a w z q₀ R):g F∈cell k a w z q₀ R:=by
 rw[caps] at hF ⊢
 refine⟨DoubleCut.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[tag4_eq,tag4]
   rw[ord_eq] at hw
   rw[deg_eq] at hd
   omega
theorem normal_cap(α β:k)(s₀:Scales k)(hF:F∈cell k a w z q₀ R):
  normalized α β s₀ F∈cell k a w z q₀ R:=
 stable_cap (g:=dilation α 0) (dilation_stable α 0)
  (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)
theorem series_cap{g:Shape→ℕ}(hf:F∈seriesSpace k (physical a w z q₀ R) g):
  F∈cell k a w z q₀ R:=
 member.mpr fun x hx=>(series_mem.mp hf x hx).1
theorem relax{g:Shape→ℕ}(hf:F∈seriesSpace k (physical a w z q₀ R) g):
  F∈seriesSpace k (Contact.entries a w w) g:=
 DoubleCut.relax (series_mem.mpr fun x hx=>
  ⟨DoubleCut.member.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩)
def area(α β:k)(a w z q₀ R L m:ℕ):Submodule k (Image α m):=
 ((Bevel.frame k a w z q₀ L)⊓cell k a w z q₀ R).map (channel α β m)
theorem area_le(α β:k)(a w z q₀ R L m:ℕ):
  area α β a w z q₀ R L m≤targets α a w z q₀ R L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 refine Submodule.sum_mem _ fun x hx=>mono_tile α β m ?_ _
 obtain⟨ha,hw,hz,hp,hl⟩:=Bevel.tile.mp (Bevel.member.mp hF.1 x hx)
 exact tile.mpr ⟨ha,hw,hz,hp,(mem_filter.mp (member.mp hF.2 x hx)).2,hl⟩
instance area_finite:Module.Finite k (area α β a w z q₀ R L m):=
 Module.Finite.of_injective (Submodule.inclusion (area_le ..))
  (Submodule.inclusion_injective _)
theorem area_eq[CharP k 2130706433](α β:k)(a w z q₀ R L m:ℕ):
  area α β a w z q₀ R L m=targets α a w z q₀ R L m:=by
 apply le_antisymm (area_le ..)
 obtain⟨s₀⟩:=scales_exist k
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,_⟩:=mem_sigma.mp j.property
 obtain⟨ha,hw,hz,hp,hr,hl⟩:=tile.mp hx
 refine⟨liftJet β s₀ (monomial j.val.1 (localX α^j.val.2)),⟨?_,?_⟩,
  congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
 · apply Bevel.stable_cap (lift_stable β s₀)
   exact Bevel.member.mpr fun y hy=>(mem_singleton.mp (support_monomial_subset hy)).symm ▸
    Bevel.tile.mpr ⟨ha,hw,hz,hp,hl⟩
 · apply stable_cap (lift_stable β s₀)
   exact member.mpr fun y hy=>(mem_singleton.mp (support_monomial_subset hy)).symm ▸
    mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hz,hp⟩,hr⟩
theorem wide(hf:F∈cell k a w z q₀ R):F∈Bevel.frame k a w z q₀ (2*a):=by
 apply Bevel.member.mpr
 intro x hx
 obtain⟨ha,hw,hz,hp⟩:=Hinge.inside.mp (mem_filter.mp (member.mp hf x hx)).1
 refine Bevel.tile.mpr ⟨ha,hw,hz,hp,?_⟩
 rw[deg_eq] at ha ⊢
 clear * - ha; omega
abbrev PairedC(k:Type) [Field k] (a w z q₀ R m:ℕ):=
 seriesSpace k (physical a w z q₀ R) ord×seriesSpace k (physical a w z q₀ R) (rest m)
def registerC(α β:k)(s₀:Scales k)(a w z q₀ R m:ℕ):
  PairedC k a w z q₀ R m →ₗ[k] Form k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem register_applyC(α β:k)(s₀:Scales k)(v:PairedC k a w z q₀ R m):
  registerC α β s₀ a w z q₀ R m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem paired_dimC(k:Type)[Field k](z q₀ R:ℕ)(hm:a+2*w≤ m):
  finrank k (PairedC k a w z q₀ R m)=capacity a w z q₀ R m:=by
 letI:Module.Free k (seriesSpace k (physical a w z q₀ R) ord):=Module.Free.of_divisionRing k (seriesSpace k (physical a w z q₀ R) ord)
 letI:Module.Free k (seriesSpace k (physical a w z q₀ R) (rest m)):=Module.Free.of_divisionRing k (seriesSpace k (physical a w z q₀ R) (rest m))
 unfold PairedC
 rw[Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,capacity]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=Hinge.inside.mp (mem_filter.mp hx).1
 unfold Contact.rest
 clear * - hm hd hi; omega
theorem high_lowerC[CharP k 2130706433](α β:k)(z q₀ R:ℕ)(hm:a+2*w≤ m):
  capacity a w z q₀ R m≤finrank k (area α β a w z q₀ R (2*a) m):=by
 obtain⟨s₀⟩:=scales_exist k
 let f:=(channel α β m).comp (registerC α β s₀ a w z q₀ R m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:registerC α β s₀ a w z q₀ R m v∈LinearMap.ker (channel α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤area α β a w z q₀ R (2*a) m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨registerC α β s₀ a w z q₀ R m v,⟨wide (Submodule.add_mem _ (series_cap v.1.property)
   (normal_cap _ _ _ (series_cap v.2.property))),Submodule.add_mem _ (series_cap v.1.property)
   (normal_cap _ _ _ (series_cap v.2.property))⟩,rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ R hm] at h
 exact h
theorem full_charge(hx:x.degree≤a):
  charge w z q₀ R (2*a) m x=released w z q₀ R m x:=by
 unfold charge released
 rw[show offset (2*a) x.degree=0 by unfold offset;clear * - hx; omega]
 rfl
theorem full_tile:tiles a w z q₀ R (2*a)=physical a w z q₀ R:=by
 ext x
 rw[tile,physical,mem_filter,Hinge.inside,deg_eq]
 omega
theorem full_price:bill a w z q₀ R (2*a) m=flat a w z q₀ R m:=by
 rw[bill,full_tile,flat]
 exact sum_congr rfl fun x hx=>full_charge (Hinge.inside.mp (mem_filter.mp hx).1).1
def columnListC(α:k)(a w z q₀ R m:ℕ)(j: ↥(keys a w z q₀ R (2*a) m)):=
 col α m j.val.1 j.val.2
variable[CharP k 2130706433]
theorem free(h:DoubleCut.BalancedC a w z q₀ n)(R:ℕ)(α:k):
  LinearIndependent k (columnListC α a w z q₀ R n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(keys a w z q₀ R (2*a) n)≤finrank k (targets α a w z q₀ R (2*a) n)
 rw[Fintype.card_coe,keys_card,full_price,←area_eq α α]
 exact(ceiling h R).trans (high_lowerC α α z q₀ R h.1)
def liftColumnC(a w z q₀ R:ℕ)(hm:m≤n)(j: ↥(keys a w z q₀ R (2*a) m)):
  ↥(keys a w z q₀ R (2*a) n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<charge w z q₀ R (2*a) n j.val.1
  change j.val.2<charge w z q₀ R (2*a) m j.val.1 at hh
  have hd:=(tile.mp hx).1
  rw[full_charge hd] at hh ⊢
  unfold released Tickets.Fourth.fee at hh ⊢
  clear * - hm hh; omega⟩
theorem column_injC(a w z q₀ R:ℕ)(hm:m≤n):
  Function.Injective (liftColumnC a w z q₀ R hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
theorem carry_eqC(α:k)(hm:m≤n)(j: ↥(keys a w z q₀ R (2*a) m)):
  columnListC α a w z q₀ R n (liftColumnC a w z q₀ R hm j) =
   project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2):=by
 rw[←colForm_add]
 rfl
theorem lift_relationC(hm:m≤n)(c: ↥(keys a w z q₀ R (2*a) m)→k)
  (hc: ∑j,c j•columnListC α a w z q₀ R m j=0):
  ∑j,c j•columnListC α a w z q₀ R n (liftColumnC a w z q₀ R hm j)=0:=by
 let u (j: ↥(keys a w z q₀ R (2*a) m)):=colForm α j.val.1 j.val.2
 have h₀:=(project_rows α m c u).mp hc
 simp_rw [carry_eqC]
 apply(project_rows α n c (fun j=>lineX α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
theorem no_slope(h:DoubleCut.BalancedC a w z q₀ n)(R:ℕ)(hm:m≤n)(α:k):
  LinearIndependent k (columnListC α a w z q₀ R m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((free h R α).comp _ (column_injC a w z q₀ R hm)) c (lift_relationC hm c hc)
abbrev Idx(a w z q₀ R L m:ℕ):= ↥(keys a w z q₀ R L m)
def layer(a w z q₀ R L m q:ℕ):=Finset.univ.filter fun j:Idx a w z q₀ R L m=>
 q=j.val.1.degree
theorem degree_at(j: ↥(layer a w z q₀ R L m q)):q=j.val.val.1.degree:=
 (mem_filter.mp j.property).2
theorem enough(j: ↥(layer a w z q₀ R L m q)):offset L q≤j.val.val.1 0:=by
 rw[congrArg (offset L) (degree_at j)]
 obtain⟨_,_,_,_,_,he⟩:=tile.mp (mem_sigma.mp j.val.property).1
 rw[deg_eq] at he ⊢
 unfold offset
 clear * - he; omega
def smaller(j: ↥(layer a w z q₀ R L m q)):
  ↥(keys a w z q₀ R (2*a) (m-offset L q)):=
 ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.val.property
  obtain⟨ha,hw,hd,hc,hr,_⟩:=tile.mp hx
  have he:(drop (offset L q) j.val.val.1).degree≤a:=by
   rw[deg_eq] at ha ⊢
   exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
  refine mem_sigma.mpr ⟨?_,?_⟩
  · rw[full_tile]
    refine mem_filter.mpr ⟨Hinge.inside.mpr ⟨he,?_,hd,hc⟩,hr⟩
    rw[ord_eq] at hw ⊢
    exact hw
  rw[mem_range,full_charge he]
  rw[congrArg (offset L) (degree_at j)]
  exact mem_range.mp hi⟩
theorem smaller_inj:Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (R:=R) (L:=L) (m:=m) (q:=q)):=by
 intro i j he
 have hx:=drop_inj (enough i) (enough j) (congrArg (fun u=>u.val.1) he)
 have ht:i.val.val.2=j.val.val.2:=congrArg (fun u=>u.val.2) he
 exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))
theorem independent(h:DoubleCut.BalancedC a w z q₀ n)(hm:m≤n)(R:ℕ)(α:k)(L:ℕ):
  LinearIndependent k (fun j:Idx a w z q₀ R L m=>col α m j.val.1 j.val.2):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc j
 let f (i:Idx a w z q₀ R L m):=colForm α i.val.1 i.val.2
 let d (i:Idx a w z q₀ R L m):=i.val.1.degree
 have hf (i):IsHomogeneous (f i) (d i):=by
  rw[show d i=_ from deg_eq i.val.1]
  exact raw_hom ..
 let q:=d j
 let I:=layer a w z q₀ R L m q
 let v (i: ↥I):=colForm α (smaller i).val.1 (smaller i).val.2
 let b (i: ↥I):=c i.val
 have hs:lineX α^m∣ ∑i: ↥I,b i•f i.val:=
  cut_rows f d c hf ((project_rows α m c f).mp hc) q
 have hh (i: ↥I):f i.val=lead α^offset L q*v i:=drop_form α _ (enough i)
 simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
 have h₀:lineX α^(m-offset L q)∣ ∑i,b i•v i:=lead_cancel hs
 have hl:LinearIndependent k (fun i: ↥I=>
   columnListC α a w z q₀ R (m-offset L q) (smaller i)):=
  (no_slope h R ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
 exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
  ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
theorem rank(h:DoubleCut.BalancedC a w z q₀ n)(hm:m≤n)(R:ℕ)(α β:k)(L:ℕ):
  finrank k (area α β a w z q₀ R L m)=bill a w z q₀ R L m:=by
 rw[area_eq]
 have he:=finrank_span_eq_card (independent h hm R α L)
 rw[Fintype.card_coe,keys_card] at he
 exact he
end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel.Tilt.Ribbon
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ A R:ℕ}
 {x y:Shape}{α β:k}
/-- Keep the homogeneous layers of degree strictly above A and at most n. -/
def band(A n w l q₀:ℕ):=(Hinge.pool n w l q₀).filter fun x=>A<x.degree
theorem in_band:x∈band A n w l q₀↔
  A<x.degree∧x.degree≤n∧ord x≤w∧x 3≤l∧x 2+x 3≤q₀:=by
 rw[band,mem_filter,Hinge.inside]
 tauto
def labels(A a w l q₀ m:ℕ):=
 (band A a w l q₀).sigma (fun x=>range (Hinge.charge w l q₀ m x))
def price(A a w l q₀ m:ℕ):=
 ∑x∈band A a w l q₀,Hinge.charge w l q₀ m x
theorem mark_count(A a w l q₀ m:ℕ):(labels A a w l q₀ m).card=price A a w l q₀ m:=by
 simp[labels,card_sigma,price]
def spanCols(α:k)(A a w l q₀ m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(labels A a w l q₀ m)=>col α m j.val.1 j.val.2)
instance target_finite:Module.Finite k (spanCols α A a w l q₀ m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem target_bound(α:k)(A a w l q₀ m:ℕ):
  finrank k (spanCols α A a w l q₀ m)≤price A a w l q₀ m:=by
 rw[spanCols,←mark_count,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem mark_mem(hx:x∈band A a w l q₀)(hi:i<Hinge.charge w l q₀ m x)(α:k):
  col α m x i∈spanCols α A a w l q₀ m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_in(α:k)(h m:ℕ)(ha:A<a+b+c+d∧a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀):project α m ((unitJet α).raw h a b c d)∈spanCols α A n w l q₀ m:=by
 let q:=a+b+c+d
 let U:=(spanCols α A n w l q₀ m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 have hz:∀v,(unitJet α).t^m∣v→v∈V:=by
  intro v hv
  change project α m (homogeneousComponent q v)∈spanCols α A n w l q₀ m
  have hh:project α m (homogeneousComponent q v)=0:=by
   rw[project_zero]
   change lineX α^m∣v at hv
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
   intro i
   rw[coeff_homogeneousComponent]
   split
   · exact hv i
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤q₀→h<Tickets.Joint.fee w l q₀ m a b c d →
   (unitJet α).raw h a b c d∈V:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈spanCols α A n w l q₀ m
  rw[homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    exact mark_mem (x:=vec a b c d) (in_band.mpr
     ⟨by rw[deg_eq];exact he ▸ ha.1,by rw[deg_eq];exact he ▸ ha.2,by rw[ord_eq];exact hw,hd,hc⟩) hh α
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.Joint.reduce (h:=h) (a:=a) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈spanCols α A n w l q₀ m at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
def due(w z p R m:ℕ)(x:Shape):ℤ:=
 (Hinge.charge w z p m x:ℤ)-if x 2+2*x 3≤R then (released w z p R m x:ℤ) else 0
def refund(A n w z p R m:ℕ):ℤ:= ∑x∈band A n w z p,due w z p R m x
def clipped(A n w z p R m:ℕ):=
 ((band A n w z p).filter fun x=>x 2+2*x 3≤R).sigma fun x=>range (released w z p R m x)
def attach(hn:n≤ s)(j: ↥(clipped A n w z p R m)):
  ↥(keys s w z p R (2*s) m):=⟨j.val,by
 obtain⟨hx,ht⟩:=mem_sigma.mp j.property
 obtain⟨hy,hr⟩:=mem_filter.mp hx
 obtain⟨_,hd,hw,hz,hp⟩:=in_band.mp hy
 rw[keys,full_tile,mem_sigma,full_charge (hd.trans hn)]
 exact⟨mem_filter.mpr ⟨Hinge.inside.mpr ⟨hd.trans hn,hw,hz,hp⟩,hr⟩,ht⟩⟩
theorem nonneg[CharP k 2130706433](α:k)(h:DoubleCut.BalancedC s w z p t)
  (hm:m≤t)(hn:n≤ s)(A R:ℕ):0≤refund A n w z p R m:=by
 let f (j: ↥(clipped A n w z p R m)):=col α m j.val.1 j.val.2
 have hi:LinearIndependent k f:=
  (no_slope h R hm α).comp (attach hn) (fun _ _ e=>by have h₁:=congrArg Subtype.val e;exact Subtype.ext h₁)
 have hs:Submodule.span k (Set.range f)≤ spanCols α A n w z p m:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain⟨hd,ha,hw,hz,hp⟩:=in_band.mp (mem_filter.mp (mem_sigma.mp j.property).1).1
  rw[deg_eq] at hd ha
  rw[ord_eq] at hw
  exact raw_in α _ _ ⟨hd,ha⟩ hw hz hp
 have he:=(Submodule.finrank_mono hs).trans (target_bound ..)
 rw[finrank_span_eq_card hi,Fintype.card_coe,clipped,card_sigma] at he
 simp only[card_range,sum_filter,price] at he
 rw[refund]
 simp only[due,sum_sub_distrib]
 apply sub_nonneg.mpr
 exact_mod_cast he
theorem splitting(h:3*z≤w)(A R m:ℕ):
  (Hinge.bill A w z p m:ℤ)-flat A w z p R m =
   ∑x∈Hinge.pool A w z p,due w z p R m x:=by
 rw[Hinge.bill_eq h,flat,physical,sum_filter]
 simp only[due,sum_sub_distrib,Nat.cast_sum]
 simp only[Nat.cast_ite,Nat.cast_zero]
theorem difference(h:3*z≤w)(hl:A≤n)(R m:ℕ):
  refund A n w z p R m =
   ((Hinge.bill n w z p m:ℤ)-flat n w z p R m) -
   ((Hinge.bill A w z p m:ℤ)-flat A w z p R m):=by
 rw[splitting h,splitting h,eq_sub_iff_add_eq,refund,band]
 have e:Hinge.pool A w z p=(Hinge.pool n w z p).filter fun x=> ¬ A<x.degree:=by
  ext x
  rw[mem_filter,Hinge.inside,Hinge.inside]
  clear * - hl; omega
 rw[e,sum_filter_add_sum_filter_not]
theorem light(hp:p+1≤R)(hx:x∈band A n w z p)(hd:¬2≤x 3):
  due w z p R m x≤0:=by
 have hy:=(in_band.mp hx).2.2.2.2
 rw[due,if_pos (by clear * - hp hd hy; omega),sub_nonpos,Int.ofNat_le]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _
theorem shift_due(hr:4≤R)(hi:q+w≤ i)(hd:2≤d):
  due w z p R m (vec i b c d) =
   due (w-6) (z-2) (p-2) (R-4) (m-q) (vec (i-q) b c (d-2)):=by
 simp only[due,Hinge.charge,Tickets.Joint.fee,Tickets.Joint.saved,
  released,Tickets.Fourth.fee,Tickets.Fourth.saved]
 have ws:w-6-(b+2*c+3*(d-2))=w-(b+2*c+3*d):=by clear * - hd; omega
 have zs:z-2-(d-2)=z-d:=by clear * - hd; omega
 have ps:p-2-(c+(d-2))=p-(c+d):=by clear * - hd; omega
 have rs:R-4-(c+2*(d-2))=R-(c+2*d):=by clear * - hd; omega
 have cr:c+2*(d-2)≤R-4↔c+2*d≤R:=by clear * - hr hd; omega
 have h₁:w-(b+2*c+3*d)≤ i:=by clear * - hr hi hd ps cr; omega
 have h₂:w-(b+2*c+3*d)≤ i-q:=by clear * - hr hi hd ps cr; omega
 change ((m-(i+Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))):ℕ):ℤ) -
   (if c+2*d≤R then ((m-(i+Tickets.Fourth.capGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)) (R-(c+2*d))):ℕ):ℤ) else 0) =
  ((m-q-(i-q+Tickets.pairedGain (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2)))):ℕ):ℤ) -
   (if c+2*(d-2)≤R-4 then ((m-q-(i-q+Tickets.Fourth.capGain (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2))) (R-4-(c+2*(d-2)))):ℕ):ℤ) else 0)
 rw[ws,zs,ps,rs,gain_tall h₁,gain_tall h₂,tall_gain h₁,tall_gain h₂]
 split_ifs<;>omega
def lower(q:ℕ)(x:Shape):=vec (x 0-q) (x 1) (x 2) (x 3-2)
def raiseBy(q:ℕ)(x:Shape):=vec (x 0+q) (x 1) (x 2) (x 3+2)
theorem shift(ha:q+2*w≤A)(hw:6≤w)(hz:2≤z)(hp:2≤p)
  (hr:4≤R)(hs:p+1≤R)(n m:ℕ):
  refund A n w z p R m ≤
   refund (A-q-2) (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q):=by
 by_cases h:A≤n
 · have hi:∀x∈band A n w z p,q+w≤x 0:=by
    intro x hx
    rw[in_band,ord_eq,deg_eq] at hx
    clear * - ha hx; omega
   unfold refund
   rw[←sum_filter_add_sum_filter_not (band A n w z p) (fun x=>2≤x 3)]
   refine le_trans (add_le_of_nonpos_right (sum_nonpos fun x hx=>
    light hs (mem_filter.mp hx).1 (mem_filter.mp hx).2)) (le_of_eq ?_)
   refine sum_bij' (fun x _=>lower q x) (fun y _=>raiseBy q y) ?_ ?_ ?_ ?_ ?_
   · intro x hx
     have hj:=hi x (mem_filter.mp hx).1
     rw[mem_filter,in_band,ord_eq,deg_eq] at hx
     rw[in_band,ord_eq,deg_eq]
     change A-q-2<x 0-q+x 1+x 2+(x 3-2)∧x 0-q+x 1+x 2+(x 3-2)≤n-q-2 ∧
      x 1+2*x 2+3*(x 3-2)≤w-6∧x 3-2≤z-2∧x 2+(x 3-2)≤p-2
     clear * - ha hw hz hp hx hj; omega
   · intro y hy
     rw[in_band,ord_eq,deg_eq] at hy
     rw[mem_filter,in_band,ord_eq,deg_eq]
     change (A<y 0+q+y 1+y 2+(y 3+2)∧y 0+q+y 1+y 2+(y 3+2)≤n ∧
      y 1+2*y 2+3*(y 3+2)≤w∧y 3+2≤z∧y 2+(y 3+2)≤p)∧2≤y 3+2
     clear * - ha hw hz hp h hy; omega
   · intro x hx
     obtain⟨hx,hd⟩:=mem_filter.mp hx
     have hj:=hi x hx
     ext i
     fin_cases i
     · change x 0-q+q=x 0
       omega
     · rfl
     · rfl
     · change x 3-2+2=x 3
       omega
   · intro y hy
     ext i
     fin_cases i
     · change y 0+q-q=y 0
       omega
     · rfl
     · rfl
     · change y 3+2-2=y 3
       omega
   intro x hx
   obtain⟨hx,hd⟩:=mem_filter.mp hx
   exact shift_due (b:=x 1) (c:=x 2) hr (hi x hx) hd
 have hempty {a b:ℕ} (hab:b≤a) (w z p R m:ℕ):refund a b w z p R m=0:=by
  unfold refund
  have e:band a b w z p= ∅ := eq_empty_iff_forall_notMem.mpr
   (fun x hx=>by rw[in_band] at hx;omega)
  rw[e,sum_empty]
 rw[hempty (le_of_not_ge h),hempty (by clear * - ha hw h; omega)]
theorem rim_eq(h:Rim a w z p R m):
  naV1 w z p R m=36*((Hinge.bill a w z p m:ℤ)-flat a w z p R m):=by
 have h₁:=balance h
 rw[reindex h] at h₁
 rw[packed_eq]
 have h₂:=delta h
 clear * - h₁ h₂; omega
/-- For small contact orders the uncapped bills can be compared at a
larger degree, where their fourth-cut corrections have closed formulas.
The omitted top layers contribute with the favorable sign. -/
theorem compare[CharP k 2130706433](α:k)
  (h:DoubleCut.BalancedC s (w-6) (z-2) (p-2) t)
  (hm:m-q≤t)(hn:a-q-2≤ s)
  (ha:q+2*w≤a)(hw:6≤w)(hz:2≤z)(hp:2≤p)
  (hr:4≤R)(hs:p+1≤R)(hb:q+2≤b)
  (hl:a≤n)(h₁:Rim n w z p R m)
  (h₂:Rim (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q)):
  36*((flat a w z p R m:ℤ)-flat (a-b) (w-6) (z-2) (p-2) (R-4) (m-q)) +
    naV1 w z p R m ≤
  36*((Hinge.bill a w z p m:ℤ)-Hinge.bill (a-b) (w-6) (z-2) (p-2) (m-q)) +
    naV1 (w-6) (z-2) (p-2) (R-4) (m-q):=by
 have u:=shift ha hw hz hp hr hs n m
 have v:=nonneg α h hm hn (a-b) (R-4)
 rw[difference h₁.third hl,difference h₂.third (by clear * - ha hw hl; omega)] at u
 rw[difference h₂.third (by clear * - ha hw hb; omega)] at v
 rw[rim_eq h₁,rim_eq h₂]
 clear * - u v; omega
def curve(w z p R:ℕ)(m:ℤ):=
 (m-1)*(m-2)*naV1 w z p R 0-2*m*(m-2)*naV1 w z p R 1+m*(m-1)*naV1 w z p R 2
theorem curve_eq(w z p R m:ℕ):curve w z p R m=2*naV1 w z p R m:=by
 simp only[curve,packed_eq,rebate2,loss2,plane2,mul_sum,←sum_sub_distrib,←sum_add_distrib]
 refine sum_congr rfl fun j _=>sum_congr rfl fun i _=>sum_congr rfl fun b _=> ?_
 unfold credit2
 push_cast
 ring
end Aster71.Bevel.Tilt.Ribbon
end
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
variable{k:Type} [Field k]{a b w u z l q₀ r₀ J₀ J₁ L s m:ℕ}
 {F G:Form k}{α β:k}
def frame(k:Type)[Field k](a w z q₀ J₀ L:ℕ):=
 Bevel.frame k a w z q₀ L⊓Tilt.cell k a w z q₀ J₀
theorem member:F∈frame k a w z q₀ J₀ L↔ ∀x∈F.support,x∈tiles a w z q₀ J₀ L:=by
 rw[frame,Submodule.mem_inf,Bevel.member,Tilt.member]
 simp only[Bevel.tiles,tiles,physical,mem_filter]
 grind
theorem caps:F∈frame k a w z q₀ J₀ L↔F∈Tilt.cell k a w z q₀ J₀∧WeightCap slope L F:=by
 rw[frame,Submodule.mem_inf,Bevel.caps,Tilt.caps]
 tauto
theorem product(hF:F∈frame k a w z q₀ J₀ L)(hG:G∈frame k b u l r₀ J₁ s):
  F*G∈frame k (a+b) (w+u) (z+l) (q₀+r₀) (J₀+J₁) (L+s):=by
 rw[caps,Tilt.caps] at hF hG ⊢
 exact⟨⟨DoubleCut.product hF.1.1 hG.1.1,hF.1.2.mul hG.1.2⟩,hF.2.mul hG.2⟩
theorem area_bound(α β:k)(a w l q₀ J₀ L m:ℕ):
  finrank k (area α β a w l q₀ J₀ L m)≤bill a w l q₀ J₀ L m:=
 (Submodule.finrank_mono (Tilt.area_le ..)).trans (Tilt.targets_bound ..)
end Aster71.Bevel.Tilt.Four
end
section BevelShadow
section
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def shadowC(H:Form k)(α β:k)(a w z q₀ J₀ L₀ m:ℕ):Submodule k (Image α m):=
 (frame k a w z q₀ J₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC(H:Form k)(α β:k)(a w z q₀ J₀ L₀ m:ℕ):=
 (shadowC H α β a w z q₀ J₀ L₀ m).mkQ.comp (channel α β m)
theorem shadow_leC(hb:H∈frame k b u t₀ r₀ J₁ L₁)(ha:b≤a)(hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀):
  shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m≤area α β a w z q₀ J₀ L₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hg
theorem modTest_zeroC:modTestC H α β a w z q₀ J₀ L₀ m F=0↔
  ∃G∈frame k a w z q₀ J₀ L₀,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dimC(hp:Precision α β H j)(a w z q₀ J₀ L₀ m:ℕ):
  finrank k (shadowC H α β a w z q₀ J₀ L₀ m)=finrank k (area α β a w z q₀ J₀ L₀ (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_boundC[CharP k 2130706433](hb:H∈frame k b u t₀ r₀ J₁ L₁)(ha:b≤a)
  (hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀)(hp:Precision α β H j)(hB:DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤frame k a w z q₀ J₀ L₀):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m))+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j)
   ≤ bill a w z q₀ J₀ L₀ m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m
 have hl:V≤(frame k a w z q₀ J₀ L₀).map f:=shadow_leC hb ha hw hz hr hJ hL
 have h₁:Module.Finite k ((frame k a w z q₀ J₀ L₀).map f):=area_finite
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=bill (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j) from
  (shadow_dimC hp _ _ _ _ _ _ m).trans (Tilt.rank hB hm _ α β _)] at hg
 have h₂:Module.Finite k ((frame k a w z q₀ J₀ L₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (area_bound ..)
end Aster71.Bevel.Tilt.Four
end
end
end BevelShadow
section BevelReserve
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def stock(k:Type)[Field k](a w l q₀ J₀ L₀ d n:ℕ):=
 seriesSpace k (tiles a w l q₀ J₀ L₀) (fun x=>n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ J₀ L₀ d n):=space_finite
theorem stock_dim(k:Type)[Field k](a w l q₀ J₀ L₀ d n:ℕ):
  finrank k (stock k a w l q₀ J₀ L₀ d n)=volume a w l q₀ J₀ L₀ d n:=series_dim ..
theorem stock_mem:F∈stock k a w l q₀ J₀ L₀ d n↔
  ∀x∈F.support,x∈tiles a w l q₀ J₀ L₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[stock,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by clear * -; omega)
theorem stock_le:stock k a w l q₀ J₀ L₀ d n≤frame k a w l q₀ J₀ L₀:=
 fun _ hF=>member.mpr fun x hx=>(stock_mem.mp hF x hx).1
theorem stock_iff(hn:0<n):
  F∈stock k a w z q₀ J₀ L₀ d n↔F∈frame k a w z q₀ J₀ L₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨stock_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(stock_mem.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp h₁ x hx,(Raw.ceiling d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z q₀ J₀ L₀ d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈stock k a w z q₀ J₀ L₀ d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ J₀ L₀ d n↔
  F∈stock k a w z q₀ J₀ L₀ d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z q₀ J₀ L₀ d n≤ stock k a w z q₀ J₀ L₀ d n:=
 fun _ hf=>hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n):=
 Submodule.finiteDimensional_of_le reserve_leC
end
end Aster71.Bevel.Tilt.Four
end
end
end BevelReserve
section BevelPile
section
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def count(a w z q₀ J₀ L₀:ℕ):=(tiles a w z q₀ J₀ L₀).card
def shelf(k:Type)[Field k](l a w z q₀ J₀ L₀:ℕ):=Banner.palette l (frame k a w z q₀ J₀ L₀)
def stack(k:Type)[Field k](l a w z q₀ J₀ L₀ h:ℕ):=Banner.palette l (stock k a w z q₀ J₀ L₀ 0 h)
theorem in_shelf:P∈shelf k l a w z q₀ J₀ L₀↔P.natDegree≤l∧ ∀i,P.coeff i∈frame k a w z q₀ J₀ L₀:=
 mem_palette
theorem in_stack:P∈stack k l a w z q₀ J₀ L₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈stock k a w z q₀ J₀ L₀ 0 h:=
 mem_palette
theorem stack_le:stack k l a w z q₀ J₀ L₀ h≤ shelf k l a w z q₀ J₀ L₀:=palette_mono le_rfl stock_le
theorem stock_full:stock k a w z q₀ J₀ L₀ d n≤Contact.physical k a w w d n:=by
 intro F hf
 refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx=>⟨?_,(series_mem.mp hf x hx).2⟩)
 exact(mem_filter.mp (series_mem.mp hf x hx).1).1
theorem stack_full:stack k l a w z q₀ J₀ L₀ h≤ slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀ J₀ L₀≤rack k l a w:=
 palette_mono le_rfl (fun _ hf=>(Clipped.caps.mp (DoubleCut.caps.mp (Tilt.caps.mp (caps.mp hf).1).1).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ J₀ L₀ h):=
 Submodule.finiteDimensional_of_le stack_full
theorem stack_dim(k:Type)[Field k](l a w z q₀ J₀ L₀ h:ℕ):
  finrank k (stack k l a w z q₀ J₀ L₀ h)=(l+1)*(h*count a w z q₀ J₀ L₀):=by
 rw[stack,palette_dim,stock_dim,volume]
 simp[count,smul_eq_mul,mul_comm]
theorem cell_mono(ha:a≤b)(hs:L₀≤L₁):
  frame k a w z q₀ J₀ L₀≤frame k b w z q₀ J₀ L₁:=by
 intro F hF
 refine member.mpr fun x hx=> ?_
 have h:=member.mp hF x hx
 rw[tile] at h ⊢
 clear * - ha hs h; omega
theorem shelf_product(hF:F∈frame k b u r r₀ J₁ L₁)(hP:P∈shelf k l a w z q₀ J₀ L₀):
  LC F*P∈shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (J₁+J₀) (L₁+L₀):=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem shelf_const(D:Polynomial k)(hP:P∈shelf k l a w z q₀ J₀ L₀):
  LC (cc D)*P∈shelf k l a w z q₀ J₀ L₀:=by
 have hc:cc D∈frame k 0 0 0 0 0 0:=caps.mpr ⟨Tilt.caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩,WeightCap.const _⟩
 simpa only[zero_add] using shelf_product hc hP
theorem thin(hh:0<h):
  F∈stock k a w z q₀ J₀ L₀ 0 h↔F∈frame k a w z q₀ J₀ L₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨stock_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp hF x hx,by simpa using hg x⟩
theorem paint(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈frame k a w z q₀ J₀ L₀):repaint f F∈frame k a w z q₀ J₀ L₀:=by
 refine member.mpr fun x hx=>member.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])
theorem divide_cell(hD:0<D.natDegree)(hF:F∈frame k a w z q₀ J₀ L₀):
  ∃G∈stock k a w z q₀ J₀ L₀ 0 D.natDegree,∃R∈frame k a w z q₀ J₀ L₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,paint _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem divide_shelf(hD:0<D.natDegree)(hP:P∈shelf k l a w z q₀ J₀ L₀):
  ∃Q∈stack k l a w z q₀ J₀ L₀ D.natDegree,∃S∈shelf k l a w z q₀ J₀ L₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 have hp (i:Fin (l+1)):=divide_cell hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):stock k a w z q₀ J₀ L₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):frame k a w z q₀ J₀ L₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low rows₀ hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end Aster71.Bevel.Tilt.Four
end
end
end BevelPile
section BevelTangent
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var:xx 0∈frame k 1 0 0 0 0 1:=by
 refine member.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[tile,ord_eq,deg_eq]
 simp[Finsupp.single_apply]
theorem raise_cell(hh:0<h)(hF:F∈stock k a w z q₀ J₀ L₀ 0 h):
  xx 0*F∈stock k (a+1) w z q₀ J₀ (L₀+1) 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product first_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _
theorem drop_cell(hh:0<h)(hF:xx 0*F∈stock k a w z q₀ J₀ L₀ 0 h):
  F∈stock k (a-1) w z q₀ J₀ (L₀-1) 0 h∧(a=0→F=0):=by
 have ht:=Banner.drop_column hh (stock_full hF)
 refine⟨stock_mem.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(stock_mem.mp hF _ hz).1
 rw[tile,deg_eq] at he
 have hx':=(phys_mem.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by omega,by rw[deg_eq];clear * - he; omega⟩,hx'.2⟩
theorem stock_mono(ha:a≤b)(hs:L₀≤L₁):stock k a w z q₀ J₀ L₀ 0 h≤ stock k b w z q₀ J₀ L₁ 0 h:=by
 intro F hF
 refine stock_mem.mpr fun x hx=>⟨?_,(stock_mem.mp hF x hx).2⟩
 exact member.mp (cell_mono ha hs (stock_le hF)) x hx
theorem raise_one(hh:0<h)(hP:P∈stack k l a w z q₀ J₀ L₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ J₀ (L₀+1) h:=by
 obtain⟨hd,hc⟩:=in_stack.mp hP
 refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)
theorem drop_coeff(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ J₀ L₀ h)(i:ℕ):
  P.coeff i∈stock k (a-1) w z q₀ J₀ (L₀-1) 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ J₀ L₀ h):
  P∈stack k (l-1) (a-1) w z q₀ J₀ (L₀-1) h∧(a=0→ P=0):=by
 refine⟨in_stack.mpr ⟨?_,fun i=>(drop_coeff hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_stack.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_coeff hh hP i).2 ha
theorem raise_many(hh:0<h)(hP:P∈stack k l a w z q₀ J₀ L₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ J₀ (L₀+b) h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_one hh ih
theorem drop_many(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ J₀ L₀ h):
  P∈stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h∧(a<b→ P=0):=by
 induction b generalizing l a L₀ with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  simp only[Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)
def remainderCell(k:Type)[Field k](l a w z q₀ J₀ L₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h else ⊥
theorem remainder_eq(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  stack k l a w z q₀ J₀ L₀ D.natDegree⊓atPole D b =
   (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD (stack_full hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_many hD hp
   rw[remainderCell]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderCell] at hP
 split at hP
 · rename_i ha
   have hh:=raise_many hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end Aster71.Bevel.Tilt.Four
end
end
end BevelTangent
section BevelDepth
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg(D:Polynomial k)(l a w z q₀ J₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ J₀ L₀).map (testPole D b)
def topImg(D:Polynomial k)(l a w z q₀ J₀ L₀ b:ℕ):=
 (stack k l a w z q₀ J₀ L₀ D.natDegree).map (testPole D b)
def endImg(D:Polynomial k)(l a w z q₀ J₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ J₀ L₀).map (liftPole D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  poleImg D l a w z q₀ J₀ L₀ b=topImg D l a w z q₀ J₀ L₀ b⊔endImg D l a w z q₀ J₀ L₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_shelf hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono stack_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,shelf_const D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  Disjoint (topImg D l a w z q₀ J₀ L₀ b) (endImg D l a w z q₀ J₀ L₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD (stack_full hP)
 rw[←pole_eq_zero,map_sub,he,sub_self]
instance top_finite:Module.Finite k (topImg D l a w z q₀ J₀ L₀ b):=by
 unfold topImg
 infer_instance
def deficit(l a w z q₀ J₀ L₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ J₀ (L₀-b) else 0
theorem end_finite(hn:D≠0)(ih:Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b)):
  Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem end_rank(hn:D≠0)(l a w z q₀ J₀ L₀ b:ℕ):
  finrank k (endImg D l a w z q₀ J₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ J₀ L₀ b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp
theorem base_rank(D:Polynomial k)(l a w z q₀ J₀ L₀:ℕ):poleImg D l a w z q₀ J₀ L₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top
theorem all_finite(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b):=by
 induction b with
 | zero=>rw[base_rank];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)):=
   end_finite hn ih
  rw[decompose hD]
  exact finite_sup (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1)) top_finite ht
theorem rank_step(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  finrank k (poleImg D l a w z q₀ J₀ L₀ (b+1))=
   finrank k (topImg D l a w z q₀ J₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ J₀ L₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=all_finite hD l a w z q₀ J₀ L₀ b
 have ht:Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)):=
  end_finite hn hi
 rw[decompose hD]
 have he:= @add_dim k _ _ _ _ (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1))
  top_finite ht (disjoint hD l a w z q₀ J₀ L₀ (b+1))
 rw[he]
 exact congrArg (finrank k (topImg D l a w z q₀ J₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ J₀ L₀ b)
theorem top_rank(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (topImg D l a w z q₀ J₀ L₀ b)+D.natDegree*deficit l a w z q₀ J₀ L₀ b =
   D.natDegree*((l+1)*count a w z q₀ J₀ L₀):=by
 have hr:=image_kernel (M:=Labels k) (stack k l a w z q₀ J₀ L₀ D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
 change finrank k (topImg D l a w z q₀ J₀ L₀ b)+finrank k (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[deficit,remainderCell]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,stack_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem rank_depth(hD:0<D.natDegree)(hb:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (poleImg D l a w z q₀ J₀ L₀ b)+D.natDegree*(∑j∈range b,deficit l a w z q₀ J₀ L₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀ J₀ L₀)):=by
 induction b with
 | zero=>rw[base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   top_rank hD hb hs,ih (by omega)]
  ring
end Aster71.Bevel.Tilt.Four
end
end
end BevelDepth
section BevelExact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree(a w z p J₀ L₀:ℕ):= ∑x∈tiles a w z p J₀ L₀,x.degree
def depth(a w z p J₀ L₀:ℕ):= ∑x∈tiles a w z p J₀ L₀,(x 1+x 2+x 3)
def poles(a w z p J₀ L₀:ℕ):= ∑x∈tiles a w z p J₀ L₀,(x 0+1).choose 2
def raise0(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def drop0(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem grow(v:ℕ)(x:Shape):drop0 v (raise0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):raise0 v (drop0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem add_cap(x:Shape)(v a w z p J₀ L₀:ℕ):
  raise0 v x∈tiles (a+v) w z p J₀ (L₀+v)↔x∈tiles a w z p J₀ L₀:=by
 rw[tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p∧x 2+2*x 3≤J₀ ∧
  x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v)↔_
 clear * -; omega
theorem deficit_sum(hj:j<l)(hs:a≤L₀)(w z p:ℕ):
  deficit l a w z p J₀ L₀ (j+1)= ∑x∈tiles a w z p J₀ L₀,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by clear * - hj; omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(add_cap x (j+1) _ _ _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change drop0 (j+1) x∈tiles (a-(j+1)) w z p J₀ (L₀-(j+1))
     rw[←add_cap _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
     exact h
   · exact fun x _=>grow _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(tiles a w z p J₀ L₀).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(tile.mp hx).1
    rw[deg_eq] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem penalty_sum(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem total_loss(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  (∑j∈range b,deficit l a w z p J₀ L₀ (j+1))+poles a w z p J₀ L₀+(l+1)*depth a w z p J₀ L₀ =
  (l+1)*degree a w z p J₀ L₀:=by
 have hh:(∑j∈range b,deficit l a w z p J₀ L₀ (j+1)) =
   ∑x∈tiles a w z p J₀ L₀,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=tiles a w z p J₀ L₀)]
  exact sum_congr rfl fun j hj=>deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
 rw[hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(tile.mp hx).1
 rw[deg_eq] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];clear * - ha hd; omega
 rw[←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
 ring
theorem exact_rank(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  finrank k (poleImg D l a w z p J₀ L₀ b)+D.natDegree*((l+1)*degree a w z p J₀ L₀)=
  D.natDegree*((l+1)*(b*count a w z p J₀ L₀+depth a w z p J₀ L₀)+poles a w z p J₀ L₀):=by
 rw[←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
 ring
end Aster71.Bevel.Tilt.Four
end
end
end BevelExact
section BevelStore
section
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC(hF:F∈frame k a w z q₀ J₀ L₀):LC F∈shelf k 0 a w z q₀ J₀ L₀:=by
 refine in_shelf.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem rack_xC(hP:P∈shelf k l a w z q₀ J₀ L₀):P*LV∈shelf k (l+1) a w z q₀ J₀ L₀:=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem rack_lineC(hP:P∈shelf k l a w z q₀ J₀ L₀)(A B:Polynomial k):
  P*line A B∈shelf k (l+1) a w z q₀ J₀ L₀:=by
 have h₁:=shelf_const A (rack_xC hP)
 have h₂:=shelf_const B hP
 rw[Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:shelf k l a w z q₀ J₀ L₀≤ shelf k (l+1) a w z q₀ J₀ L₀:=palette_mono (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem rack_line_powC(hP:P∈shelf k l a w z q₀ J₀ L₀)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈shelf k (l+i) a w z q₀ J₀ L₀:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact rack_lineC ih A B
theorem polar_rackC(hP:P∈shelf k l a w z q₀ J₀ L₀)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈shelf k l a w z q₀ J₀ L₀:=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 rw[polar_sum hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem stable_axis(A:Axis k)(P:Labels k)(hp:P∈shelf k l a w z q₀ J₀ L₀):
  A.swap l P∈shelf k l a w z q₀ J₀ L₀:=
 polar_rackC hp _ _ _ _
theorem linear_lowerC(a w z q₀ J₀ L₀ d n:ℕ):
  n*count a w z q₀ J₀ L₀≤volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem linear_exactC(hn:d*a≤n)(w z q₀ J₀ L₀:ℕ):
  n*count a w z q₀ J₀ L₀=volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm
theorem stretchC(hh:H∈frame k c u t₀ r₀ J₁ L₁)(hc:c≤a)(hu:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀)
  (hP:P∈shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)):LC H*P∈shelf k l a w z q₀ J₀ L₀:=by
 have hx:=shelf_product hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hx
def store(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)
  (π:Labels k →ₗ[k] Labels k)(l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:ℕ):=
 curtail (k:=k) (M:=Labels k) (atPole D a)
  (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_store:P∈store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n↔
  P∈Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n) ∧
   ∃S∈shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁),π P-LC H*S∈atPole D a:=by
 unfold store
 exact in_curtail (M:=Labels k) (atPole D a)
  (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem store_le:store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n):=
 fun _ hp=>palette_mono le_rfl reserve_leC (in_store.mp hp).1
theorem store_sub:store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n≤archive pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=in_store.mp hp
 refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
 intro F hF
 exact⟨stock_full hF.1,hF.2⟩
instance store_finite:Module.Finite k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub
theorem store_rank(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)+
    finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) a) ≤
   finrank k (poleImg D l a w z q₀ J₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D a)
  (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (all_finite hD l a w z q₀ J₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
 have h₄:=h₃ (fun P hP=>stretchC ht ha hw hz hr hJ hL hP)
 have h₅:=h₄ (fun P=>pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←palette_dim]
 exact h₅
end Aster71.Bevel.Tilt.Four
end
end
end BevelStore
section BevelCash
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC(l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h:ℕ):=
 (l+1)*(n*count a w z q₀ J₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+
  h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
def debitC(l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c:ℕ):=
 (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree a w z q₀ J₀ L₀+h*depth a w z q₀ J₀ L₀+262144*δ+c)+h*poles a w z q₀ J₀ L₀
theorem residual_columnsC{L:ℕ}(hn:L+131071*(a-b)≤n)(w z q₀ J₀ L₀ h:ℕ):
  (n+h*a)*count (a-b) w z q₀ J₀ L₀ =
   volume (a-b) w z q₀ J₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ J₀ L₀+L*count (a-b) w z q₀ J₀ L₀:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  clear * - hn this; omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]
end Aster71.Bevel.Tilt.Four
end
end
end BevelCash
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topTag{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree tag4 F
theorem tag_mul(hf:F≠0)(hg:G≠0):topTag (F*G)=topTag F+topTag G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:Form k):topTag (φ T)=topTag T:=by
  unfold topTag weightedTotalDegree φ
  rw[base_support]
 rw[←he,map_mul,topTag,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem joint_box:F∈frame k a w z q₀ J₀ L₀↔
  F.totalDegree≤a∧Raw.index F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀∧topTag F≤J₀∧topSlope F≤L₀:=by
 rw[caps,Tilt.caps,DoubleCut.caps,Clipped.clipped_box,topPair,topTag,topSlope]
 simp only[weightedTotalDegree,Finset.sup_le_iff,WeightCap]
 tauto
theorem tag_eq_four(he:Clipped.endWeight H=2)(hp:topPair H=2):topTag H=4:=by
 have hu:topTag H≤4:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight DoubleCut.tag x≤topPair H:=le_sup (f:=Finsupp.weight DoubleCut.tag) hx
  rw[tag4_eq]
  rw[DoubleCut.tag_eq] at ht
  clear * - hp ht; omega
 have hl:Clipped.endWeight H≤topTag H/2:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight tag4 x≤topTag H:=le_sup (f:=Finsupp.weight tag4) hx
  rw[Clipped.tag_eq]
  rw[tag4_eq] at ht
  clear * - ht; omega
 omega
def multipleC(H:Form k)(a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:ℕ):=
 (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=by
 unfold multipleC
 infer_instance
theorem multiple_dimC(H:Form k)(a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:ℕ):
  finrank k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) ≤
   volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-altitude d H):=by
 rw[←stock_dim k]
 exact Submodule.finrank_map_le ..
theorem factor_physicalC(ht:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hjt:topTag H=J₁)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hF:F∈stock k a w z q₀ J₀ L₀ d n)(hd:H∣F):
  F∈multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(stock_iff hn).mp hF
 rw[joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
  Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,tag_mul h₁ h₂,slope_mul h₁ h₂] at hb
 rw[altitude_mul h₁ h₂] at hh
 have⟨hv,hq⟩:=index_caps G
 have hs:=(slope_range G).2
 refine⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,by clear * - hh; omega⟩,rfl⟩
variable{V:Submodule k (Labels k)}
theorem layer_stopC(htop:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hjt:topTag H=J₁)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
  (hh:∀P∈Banner.layer V H l a w d n r,LC H∣P):
  finrank k (Banner.layer V H l a w d n r)≤(l+1)*volume (a-H.totalDegree)
   (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H):=by
 have he:Banner.layer V H l a w d n r≤Banner.palette l (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physicalC htop hp₀ hjt hsl (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dimC ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}
theorem sieveC[Module.Finite k V](hz:faithful H E ρ)(htop:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hjt:topTag H=J₁)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
   (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E ρ (Banner.layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈Banner.layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl stock_full)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due w (fun t=>(l+1)*fees t) bdr) (m:=bdr w) hz
  (fun r _=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hjt hsl hv hs)))
end
section
variable{a b c d w u z p J₀ L s m g h e n Y₀:ℕ}
variable{x:Shape}
theorem by_row{R:ℕ}(f:ℕ→ℕ→ℕ)(ha:w≤a)(hl:2*w≤L):
  (∑x∈tiles a w z p R L,f x.degree (x 1+x 2+x 3)) =
   ∑g∈range (w+1),
    ∑j∈range (last3 z (min g p) (min R (w-g))+1),
     ∑_i∈range (last2 (min g p) (min R (w-g)) j+1),
      ∑k∈range (last0 a L g+1),f (k+g) g:=by
 have e:(∑x∈tiles a w z p R L,f x.degree (x 1+x 2+x 3)) =
   ∑x∈indexBox a w z p R L,f (x.2.2.2+x.1) x.1:=by
  refine sum_bij' (fun x _=>indexOf x) (fun x _=>pointOf x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw[tile,ord_eq,deg_eq] at hx
    simp only[indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
    clear * - hx; omega
  · rintro ⟨g,j,i,k⟩ hx
    simp only[indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
    rw[tile,ord_eq,deg_eq]
    change k+(g-i-j)+i+j≤a∧(g-i-j)+2*i+3*j≤w∧j≤z∧i+j≤p ∧
     i+2*j≤R∧k+(g-i-j)+i+j+((g-i-j)+i+j)≤L
    clear * - ha hl hx; omega
  · intro x hx
    ext i
    fin_cases i
    · rfl
    · change x 1+x 2+x 3-x 2-x 3=x 1
      clear * -; omega
    · rfl
    · rfl
  · rintro ⟨g,j,i,k⟩ hx
    simp only[indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
    change (⟨g-i-j+i+j,j,i,k⟩:Indices)=_
    rw[show g-i-j+i+j=g by clear * - hx; omega]
  intro x hx
  rw[deg_eq]
  change f (x 0+x 1+x 2+x 3) (x 1+x 2+x 3)=f (x 0+(x 1+x 2+x 3)) (x 1+x 2+x 3)
  simp only[add_assoc]
 rw[e]
 simp only[indexBox,sum_sigma]
def valueAt(a w z p J₀ c d h e g:ℕ):=
 let s:=a-g
 multiplicity z (min g p) (min J₀ (w-g)) *
  ((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6))
theorem by_index(s g c d h e:ℕ):
  ∑i∈range (s+1),item c d h e (i+g) g =
   (s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6):=by
 have hs:(∑i∈range (s+1),i)=s*(s+1)/2:=by
  have h₁:=sum_range_id_mul_two (s+1)
  rw[Nat.add_sub_cancel,mul_comm (s+1)] at h₁
  clear * - h₁; omega
 have hw:(∑i∈range (s+1),(i+1).choose 2)=s*(s+1)*(s+2)/6:=by
  suffices (∑i∈range (s+1),(i+1).choose 2)*6=s*(s+1)*(s+2) by clear * - this; omega
  clear hs
  induction s with
  | zero=>simp
  | succ s ih=>
   rw[sum_range_succ,add_mul,ih]
   have he:=pole_twice (s+1)
   push_cast at he
   have hz:2*((s+1+1).choose 2)=(s+1)*(s+1+1):=by exact_mod_cast he
   rw[show(s+1+1).choose 2*6=2*((s+1+1).choose 2)*3 by ring,hz]
   ring
 simp only[item,Nat.add_sub_cancel,mul_add,sum_add_distrib,←mul_sum,hs,hw,sum_const,
  card_range,nsmul_eq_mul,Nat.cast_id]
 rw[←mul_sum,hs]
 ring
def full(a w z p J₀ c d h e:ℕ):=
 rectangle (valueAt a w z p J₀ c d h e) (w+1) 256
theorem full_eq(hw:w≤a)(z p J₀ c d h e:ℕ):
  full a w z p J₀ c d h e =
   ∑x∈physical a w z p J₀,item c d h e x.degree (x 1+x 2+x 3):=by
 rw[full,rectangle_eq,←full_tile,by_row _ hw (by clear * - hw; omega)]
 refine sum_congr rfl fun g hg=> ?_
 have hs:last0 a (2*a) g=a-g:=by
  rw[mem_range] at hg
  unfold last0
  clear * - hw hg; omega
 simp only[valueAt,hs,by_index,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
 rw[←sum_mul,coefficient]
/-- Every slope deletion already meets the fourth cap. -/
theorem removal(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀)(f:ℕ→ℕ→ℕ):
  (∑x∈physical a w z p J₀,f x.degree (x 1+x 2+x 3)) =
   (∑x∈tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3))+sumRows a w (a+w-L) f:=by
 have he:=loss_eq hf f
 rw[←Bevel.tiles_eq a w z p L] at he
 have hi:(∑x∈physical a w z p J₀,f x.degree (x 1+x 2+x 3)) +
   (∑x∈Bevel.tiles a w z p L,f x.degree (x 1+x 2+x 3)) =
   (∑x∈tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) +
   ∑x∈Hinge.pool a w z p,f x.degree (x 1+x 2+x 3):=by
  rw[physical,Bevel.tiles,tiles,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  obtain⟨ha,hw,_⟩:=Hinge.inside.mp hx
  rw[ord_eq] at hw
  simp only[slope_eq]
  split_ifs<;>omega
 omega
def value(a w z p J₀ L c d h e:ℕ):=full a w z p J₀ c d h e-fastRows a w (a+w-L) c d h e
theorem value_eq(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀)(c d h e:ℕ):
  value a w z p J₀ L c d h e =
   ∑x∈tiles a w z p J₀ L,item c d h e x.degree (x 1+x 2+x 3):=by
 have ha:=hf.tall
 rw[value,full_eq (by omega),fastRows_eq hf.tall hf.narrow,removal hf hj,Nat.add_sub_cancel]
theorem count_value(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  count a w z p J₀ L=value a w z p J₀ L 1 0 0 0:=by
 rw[value_eq hf hj]
 simp only[count,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]
theorem degree_value(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  degree a w z p J₀ L=value a w z p J₀ L 0 1 0 0:=by
 rw[value_eq hf hj]
 simp only[degree,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]
theorem depth_value(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  depth a w z p J₀ L=value a w z p J₀ L 0 0 1 0:=by
 rw[value_eq hf hj]
 simp only[depth,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]
theorem poles_value(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  poles a w z p J₀ L=value a w z p J₀ L 0 0 0 1:=by
 rw[value_eq hf hj]
 simp only[poles,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]
end
end Aster71.Bevel.Tilt.Four
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.FourthMotion
section
open Aster71.Bevel.Tilt Aster71.Bevel.Tilt.Four
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4
structure FrameBounds where
 degree:ℕ
 index:ℕ
 third:ℕ
 pair:ℕ
 slope:ℕ
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:FrameBounds}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}
def FrameBounds.allows(A:FrameBounds)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧Clipped.endWeight F≤A.third ∧
  topPair F≤A.pair∧topTag F≤A.slope
def FrameBounds.residual(A:FrameBounds)(H:MvPolynomial Coord E):FrameBounds:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
  A.pair-topPair H,A.slope-topTag H⟩
def FrameBounds.cells(A:FrameBounds):=
 physical A.degree A.index A.third A.pair A.slope
def strip(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)
def box(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(strip A ω r):Set Shape)
theorem mem_strip:x∈strip A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight Clipped.tag x≤A.third ∧
  Finsupp.weight DoubleCut.tag x≤A.pair∧Finsupp.weight tag4 x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[strip,mem_filter,FrameBounds.cells,Tilt.physical,mem_filter,Hinge.inside,Clipped.tag_eq,DoubleCut.tag_eq,tag4_eq,ord_eq]
 omega
theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈strip A ω r:=
 mem_restrictSupport_iff E
theorem box_iff(hn:F≠0):
  F∈box E A ω r↔A.allows F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(mem_strip.mp (h x hx)).2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
 exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
  (highest tag4 F _ hx).trans hs,(highest ω F _ hx).trans_lt ht⟩
theorem box_mono(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩
instance box_finite:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem box_size(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(strip A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap
instance view_finite:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance
theorem box_product(hh:H≠0)(ha:A.allows H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[box_iff (mul_ne_zero hh he),box_iff he]
 unfold FrameBounds.allows FrameBounds.residual at *
 simp only at *
 unfold idx Clipped.endWeight topPair topTag at *
 rw[totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
  weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 clear * - ha; omega
theorem box_kernel(hp:principal φ H)(hh:H≠0)(ha:A.allows H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(box_product hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩
theorem rank_sum(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(r:ℕ):
  finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (strip A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
  box_size,box_size] at hg
 exact hg
def row(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)
theorem row_split(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):
  (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card:=by
 have he:strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (box_mono E A ω hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _
def increment(A B:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 clear * - hm h₁ h₂; omega
theorem row_order(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ)(t:ℕ):=
 Banner.palette l (view φ A ω t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (roof φ l A ω):=fun _ _ ht=>palette_mono le_rfl (view_mono φ A ω ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  roof φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite {l:ℕ}:Module.Finite E (roof φ l A ω t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(l t:ℕ):
  finrank E (roof φ l A ω (t+1))=finrank E (roof φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]
variable{a w z p R q b u l i j r₀ L₀:ℕ}
theorem widen{t:ℕ}:
  roof φ l ⟨a,w,z,p,R⟩ Banner.scale t≤DoubleCut.roofC φ l a w z p 3 t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine DoubleCut.tail_memC.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 refine DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
  (DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
 change Banner.tail x<t at ht
 rw[DoubleCut.mark_eq]
 rw[Banner.tail_eq] at ht
 exact ht
theorem ordinary{t:ℕ}:
  roof φ l ⟨a,w,z,p,R⟩ Banner.scale t≤Banner.roof φ l a w t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine Banner.tail_mem.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem base_tag(H:Form k):topTag (toE H)=topTag H:=by
 unfold topTag weightedTotalDegree
 rw[base_support]
theorem into_roof{P:Labels k}(φ:MvPolynomial Coord E →ₐ[E] L)
  (hP:P∈Four.shelf k l a w z p R L₀):
  Banner.project k φ P∈roof φ l ⟨a,w,z,p,R⟩ Banner.scale (w+1):=by
 obtain⟨hd,hf⟩:=Four.in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨hv,hR,_⟩:=mem_filter.mp (Four.member.mp (hf i) _ hx)
 refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
 have hw:=(Hinge.inside.mp hv).2.1
 change Banner.tail x<w+1
 rw[Banner.tail_eq]
 rw[ord_eq] at hw
 clear * - hw; omega
def number(a w z p R q t:ℕ):=
 if q≤t∧t≤q+2*R then DoubleCut.vol3 a w (min z (2*R-(t-q))) p (t-q) else 0
theorem row_eq(ha:w≤a)(z p R q t:ℕ):
  (row ⟨a,w,z,p,R⟩ Banner.scale q t).card=number a w z p R q t:=by
 unfold number
 split
 next hc=>
  have he:row ⟨a,w,z,p,R⟩ Banner.scale q t =
    DoubleCut.rowC a w (min z (2*R-(t-q))) p 3 q t:=by
   ext x
   simp only[row,FrameBounds.cells,Tilt.physical,DoubleCut.rowC,mem_filter,Hinge.inside,
    DoubleCut.mark_eq,show(3:ℕ)≠2 by decide,ite_false]
   change (_∧Banner.tail x+q=t)↔_
   rw[Banner.tail_eq]
   clear * - hc; omega
  rw[he,DoubleCut.volume_eq ha (Or.inr rfl),DoubleCut.volume,if_pos hc.1,
   if_neg (by decide:¬ (3:ℕ)=2)]
 next hc=>
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain⟨hx',ht⟩:=mem_filter.mp hx
  have hr:x 2+2*x 3≤R:=(mem_filter.mp hx').2
  change Banner.tail x+q=t at ht
  rw[Banner.tail_eq] at ht
  clear * - hc hr ht; omega
end
section
open Finset Swell DoubleCut
variable{a b c d e h i j k l m n p q r s t u v w x y z R:ℕ}
def rate6(a w z p R q t:ℕ):ℤ:=6*(number a w z p R q t:ℤ)
def zone(a w z p R:ℕ):=w≤a∧R=2*z∧3*z≤2*p∧p≤R∧2*R≤w
def gate(z p R q i j:ℕ):=
 decide (j≤q∨q+R+p< i∨(q≤ i∧j≤q+R+p+1 ∧
  (j≤q+3*z+1∨(q+3*z≤ i∧j≤q+2*p+1)∨q+2*p≤ i)))
theorem zero_rate(hs:q+R+p<t):rate6 a w z p R q t=0:=by
 unfold rate6 number
 split
 · have he:DoubleCut.length (min z (2*R-(t-q))) p (t-q)=0:=by
    unfold DoubleCut.length DoubleCut.start
    omega
   simp[DoubleCut.vol3,he]
 simp
theorem first_len(hr:R=2*z)(hz:3*z≤2*p)(ht:t≤3*z):
  DoubleCut.length (min z (2*R-t)) p t=(t/3+2-t%2)/2:=by
 unfold DoubleCut.length DoubleCut.start
 rw[min_eq_right (by omega:t/3≤min z (2*R-t)),max_eq_left (by clear * - hz ht; omega)]
theorem second_len(hr:R=2*z)(ht:3*z≤t)(hp:t≤2*p):
  DoubleCut.length (min z (2*R-t)) p t=(2*R-t+2-t%2)/2:=by
 unfold DoubleCut.length DoubleCut.start
 rw[min_eq_right (by omega:2*R-t≤z),min_eq_left (by omega),max_eq_left (by clear * - hp; omega)]
theorem last_len(hr:R=2*z)(hz:3*z≤2*p)(ht:2*p≤t)(he:t≤R+p):
  DoubleCut.length (min z (2*R-t)) p t=R+p+1-t:=by
 unfold DoubleCut.length DoubleCut.start
 rw[min_eq_right (by omega:2*R-t≤z),min_eq_left (by omega),max_eq_right (by clear * - ht; omega)]
 clear * - hr ht he; omega
theorem phase(ha:zone a w z p R)(hc:gate z p R q i j=true):
  Series (rate6 a w z p R q) 6 i j:=by
 obtain⟨hw,hr₀,hz,hp,hR⟩:=ha
 intro r hr
 let n:=many (j-i) 6 r
 have reach (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(within (by decide:0<6) hr).mp hk
  clear * - hr this; omega
 rw[gate,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,hs⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[rate6,number,show ¬ q≤ i+r+6*k by clear * - h this; omega]
 · exact Cubic.zero fun k _=>zero_rate (by clear * - hr₀ hr h; omega)
 let f:=fun k=>i+r+6*k-q
 have A:LinearOn n (fun k=>w+1-f k):=by
  refine⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk=> ?_⟩
  have:=reach k hk
  dsimp only[f]
  clear * - hr₀ hp hR hr h₁ h₂ this; omega
 have L:LinearOn n (fun k=>DoubleCut.length (min z (2*R-f k)) p (f k)):=by
  rcases hs with h|⟨h,g⟩|h
  · refine⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),1,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    rw[first_len hr₀ hz (by omega),first_len hr₀ hz (by clear * - hr h₁ h this; omega)]
    clear * - hr h₁; omega
  · refine⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),-3,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    rw[second_len hr₀ (by omega) (by omega),second_len hr₀ (by omega) (by clear * - hr h₁ g this; omega)]
    clear * - hr₀ hp hr h₁ g this; omega
  · refine⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),-6,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    rw[last_len hr₀ hz (by omega) (by omega),last_len hr₀ hz (by omega) (by clear * - hr₀ hr h₁ h₂ this; omega)]
    clear * - hr₀ hr h₁ h₂ h this; omega
 have S:LinearOn n (fun k=>DoubleCut.start p (f k)):=by
  by_cases h:j≤q+2*p+1
  · refine⟨↑((i+r-q)%2),0,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f,DoubleCut.start]
    clear * - hr h₁ h this; omega
  refine⟨↑(i+r-q-2*p),6,fun k hk=> ?_⟩
  dsimp only[f,DoubleCut.start]
  clear * - hz hr h₁ hs h; omega
 have F:LinearOn n (fun k=>2*a+1+DoubleCut.start p (f k)+DoubleCut.length (min z (2*R-f k)) p (f k)-w):=by
  obtain⟨s,t,hs⟩:=S
  obtain⟨l,m,hl⟩:=L
  refine⟨2*a+1+s+l-w,t+m,fun k hk=> ?_⟩
  dsimp only
  rw[Nat.cast_sub (by clear * - hw; omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
  push_cast
  ring
 refine(A.triple L F).congr fun k hk=> ?_
 have ht:=reach k hk
 dsimp only[rate6,number,f]
 rw[if_pos (by clear * - hr₀ hp hr h₁ h₂ ht; omega:q≤ i+r+6*k∧i+r+6*k≤q+2*R)]
 have he:=congrArg (fun m:ℕ=>(m:ℤ)) (triple_vol hw (min z (2*R-(i+r+6*k-q))) p (i+r+6*k-q))
 simp only[Nat.cast_mul,Nat.cast_ofNat] at he
 linear_combination 3*he
def edges(z p R q:ℕ):=[q,q+3*z+1,q+2*p+1,q+R+p+1]
def plan(a w z p R b u r q:ℕ):RowPlan where
 eval:=fun t=>rate6 a w z p R 0 t-rate6 (a-b) (w-u) (z-2) (p-r) (R-4) q t
 stride:=6
 valid:=fun i j=>gate z p R 0 i j && gate (z-2) (p-r) (R-4) q i j
 breaks:=PairCalc.sorted (edges z p R 0 ++ edges (z-2) (p-r) (R-4) q)
theorem sound(ha:zone a w z p R)(hb:zone (a-b) (w-u) (z-2) (p-r) (R-4))
  (h:∀t,(row ⟨a-b,w-u,z-2,p-r,R-4⟩ Banner.scale q t).card ≤
   (row ⟨a,w,z,p,R⟩ Banner.scale 0 t).card):
  (plan a w z p R b u r q).Sound
   (increment ⟨a,w,z,p,R⟩ ⟨a-b,w-u,z-2,p-r,R-4⟩ Banner.scale q):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   rw[increment,Nat.cast_sub (h t)]
   simp only[plan,row_eq ha.1,row_eq hb.1,rate6,mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha hj.1).sub (phase hb hj.2)
end
end Aster71.FourthMotion
end
end
section
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Finset Aster71.Swell
variable{a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀:ℕ}
def reach3(z h s:ℕ):=min (last3 z h s+1) (s+1-h)
def times2(h s l r:ℤ):=
 2*(h+1)*r+r*(r-1)+2*(s+1)*(l+1-r)-2*l*(l+1)
theorem multiplicity2(z h s:ℕ):
  2*(multiplicity z h s:ℤ)=times2 h s (last3 z h s) (reach3 z h s):=by
 let l:=last3 z h s
 let r:=min (l+1) (s+1-h)
 let v (j:ℕ):=last2 h s j+1
 let m:= ∑j∈range (l+1),v j
 have hr:r≤l+1:=min_le_left ..
 have piece (j:ℕ) (hj:j∈range (l+1)):
   v j+2*j+(if j<r then s+1 else 0)=s+1+(if j<r then h+1+j else 0):=by
  rw[mem_range] at hj
  unfold v last2 r l last3 at *
  split<;>omega
 have e:=sum_congr (s₁:=range (l+1)) rfl piece
 have filt:(range (l+1)).filter (· < r)=range r:=by
  ext j
  simp only[mem_filter,mem_range]
  omega
 rw[sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _=>s+1),←sum_filter,filt,
  sum_add_distrib (f:=fun _=>h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
 simp only[nsmul_eq_mul] at e
 have p:=sum_range_id_mul_two (l+1)
 rw[Nat.add_sub_cancel] at p
 have q:=sum_range_id_mul_two r
 have bal:2*(h+1)*r+r*(r-1)+2*(s+1)*(l+1-r)=2*l*(l+1)+2*m:=by
  have y:=Nat.sub_add_cancel hr
  have w:=congrArg (fun x=>(s+1)*x) y
  unfold m
  zify at e p q w ⊢
  linear_combination -2*e+2*p-q+2*w
 rw[←coefficient]
 change 2*(m:ℤ)=times2 h s l r
 have v₀:r*(r-1)+r=r*r:=by
  cases r with
  | zero=>simp
  | succ r=>simp only[Nat.succ_sub_one];ring
 have e₀:(↑(r*(r-1)):ℤ)=(r:ℤ)*(r-1):=by
  have e₁:=congrArg (Nat.cast:ℕ→ℤ) v₀
  rw[Nat.cast_add,Nat.cast_mul r r] at e₁
  linear_combination e₁
 have h₀:=congrArg (Nat.cast:ℕ→ℤ) bal
 rw[Nat.cast_add,Nat.cast_add,e₀] at h₀
 push_cast [Nat.cast_sub hr] at h₀
 unfold times2
 linear_combination -h₀
theorem divisors(n:ℕ):
  2*(n*(n+1)/2)=n*(n+1)∧6*(n*(n+1)*(n+2)/6)=n*(n+1)*(n+2):=by
 suffices h:∃x y,n*(n+1)=2*x∧n*(n+1)*(n+2)=6*y by
  obtain⟨x,y,hx,hy⟩:=h
  omega
 induction n with
 | zero=>exact⟨0,0,rfl,rfl⟩
 | succ n ih=>
  obtain⟨x,y,hx,hy⟩:=ih
  refine⟨x+n+1,y+x+n+1,?_,?_⟩
  · linear_combination hx
  · linear_combination hy+3*hx
def times6(s g c d h e:ℤ):=
 6*(s+1)*(c+d*g+h*g)+3*d*(s*(s+1))+e*(s*(s+1)*(s+2))
theorem prices6(s g c d h e:ℕ):
  6*(↑((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6)):ℤ) =
   times6 s g c d h e:=by
 obtain⟨f,g'⟩:=divisors s
 zify at f g'
 push_cast
 unfold times6
 linear_combination 3*(d:ℤ)*f+(e:ℤ)*g'
namespace Four
def token(a w z p R c d h e g:ℕ):=12*(valueAt a w z p R c d h e g:ℤ)
theorem token_eq(a w z p R c d h e g:ℕ):
  let x:=min g p
  let y:=min R (w-g)
  token a w z p R c d h e g =
   times2 x y (last3 z x y) (reach3 z x y)*times6 (a-g:ℕ) g c d h e:=by
 dsimp only[token,valueAt]
 rw[←multiplicity2,←prices6,Nat.cast_mul]
 ring
theorem token_fits{f:ℕ→ℕ}
  (hg:LinearOn n f)(hs:LinearOn n (fun k=>a-f k))
  (hx:LinearOn n (fun k=>min (f k) p))
  (hy:LinearOn n (fun k=>min R (w-f k)))
  (hl:LinearOn n (fun k=>last3 z (min (f k) p) (min R (w-f k))))
  (hr:LinearOn n (fun k=>reach3 z (min (f k) p) (min R (w-f k))))
  (c d h e:ℕ):SeriesFit n 5 (fun k=>token a w z p R c d h e (f k)):=by
 have fx:=hx.fits
 have fy:=hy.fits
 have L:=hl.fits
 have V:=hr.fits
 have S:=hs.fits
 have F:=hg.fits
 have A:=((((fixed 2).mul (fx.add (fixed 1))).mul V).add (V.mul (V.sub (fixed 1)))).add
  (((fixed 2).mul (fy.add (fixed 1))).mul ((L.add (fixed 1)).sub V))
 have A':=A.sub (((fixed 2).mul L).mul (L.add (fixed 1)))
 have T:=S.add (fixed 1)
 have B:=(((fixed 6).mul T).mul (((fixed c).add ((fixed d).mul F)).add ((fixed h).mul F))).add
  (((fixed 3).mul (fixed d)).mul (S.mul T))
 have B':=B.add ((fixed e).mul ((S.mul T).mul (S.add (fixed 2))))
 refine(A'.mul B').congr fun k _=> ?_
 exact token_eq ..
def Regular(a w z p R:ℕ):=w≤a∧R=2*z∧z≤p∧p≤R∧2*R≤w
def strips(w z p R i j:ℕ):=
 j≤z∨(z≤ i∧j≤p)∨(p≤ i∧j≤w-R) ∨
  (w-R≤ i∧j≤w+1-p)∨w+1-p≤ i
theorem strip(h₀:Regular a w z p R)(h₁:strips w z p R i j)(h₂:j≤w+1)
  (c d h e:ℕ):
  fifthPanel (token a w z p R c d h e) i j =
   720*∑t∈Ico i j,token a w z p R c d h e t:=by
 apply fifthPanel_eq
 intro r hr
 have reach (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(within (by decide:0<2) hr).mp hk
  omega
 rcases h₀ with ⟨ha,hR,hp,hp',hw⟩
 refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
 · exact⟨↑(i+r),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(a-(i+r)),-2,fun k hk=> ?_⟩
   have:=reach k hk
   dsimp only
   omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=x:=by
       rw [show min x p=x by omega,show min R (w-x)=R by omega]
       unfold last3
       omega
     dsimp only
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=z:=by
       rw [show min x p=x by omega,show min R (w-x)=R by omega]
       unfold last3
       omega
     dsimp only
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=z:=by
       rw [show min x p=p by omega,show min R (w-x)=R by omega]
       unfold last3
       omega
     dsimp only
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=(w-x)/2:=by
       rw [show min x p=p by omega,show min R (w-x)=w-x by omega]
       unfold last3
       omega
     dsimp only
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=(w-x)/2:=by
       rw [show min x p=p by omega,show min R (w-x)=w-x by omega]
       unfold last3
       omega
     dsimp only
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=x:=by
       rw [show min x p=x by omega,show min R (w-x)=R by omega]
       unfold last3
       omega
     dsimp only [reach3]
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     rw [show min (i+r+2*k) p=(i+r+2*k) by omega,show min R (w-(i+r+2*k))=R by omega]
     rw [show min (i+r) p=(i+r) by omega,show min R (w-(i+r))=R by omega]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=z:=by
       rw [show min x p=x by omega,show min R (w-x)=R by omega]
       unfold last3
       omega
     dsimp only [reach3]
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     rw [show min (i+r+2*k) p=(i+r+2*k) by omega,show min R (w-(i+r+2*k))=R by omega]
     rw [show min (i+r) p=(i+r) by omega,show min R (w-(i+r))=R by omega]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=z:=by
       rw [show min x p=p by omega,show min R (w-x)=R by omega]
       unfold last3
       omega
     dsimp only [reach3]
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     rw [show min (i+r+2*k) p=p by omega,show min R (w-(i+r+2*k))=R by omega]
     rw [show min (i+r) p=p by omega,show min R (w-(i+r))=R by omega]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=(w-x)/2:=by
       rw [show min x p=p by omega,show min R (w-x)=w-x by omega]
       unfold last3
       omega
     dsimp only [reach3]
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     rw [show min (i+r+2*k) p=p by omega,show min R (w-(i+r+2*k))=w-(i+r+2*k) by omega]
     rw [show min (i+r) p=p by omega,show min R (w-(i+r))=w-(i+r) by omega]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have bound:=reach k hk
     have level (x:ℕ) (hx:i≤x) (hj:x<j) :
         last3 z (min x p) (min R (w-x))=(w-x)/2:=by
       rw [show min x p=p by omega,show min R (w-x)=w-x by omega]
       unfold last3
       omega
     dsimp only [reach3]
     rw [level (i+r+2*k) (by omega) bound,level (i+r) (by omega) (by omega)]
     rw [show min (i+r+2*k) p=p by omega,show min R (w-(i+r+2*k))=w-(i+r+2*k) by omega]
     rw [show min (i+r) p=p by omega,show min R (w-(i+r))=w-(i+r) by omega]
     omega
def rapidFull(a w z p R c d h e:ℕ):=
 let f:=token a w z p R c d h e
 (fifthPanel f 0 z+fifthPanel f z p+fifthPanel f p (w-R) +
  fifthPanel f (w-R) (w+1-p)+fifthPanel f (w+1-p) (w+1)).toNat/8640
theorem rapidFull_eq(h₀:Regular a w z p R)(c d h e:ℕ):
  rapidFull a w z p R c d h e=full a w z p R c d h e:=by
 obtain⟨ha,hR,hp,hp',hw⟩:=h₀
 have hs:=fun {i j} (hx:strips w z p R i j) (hy:j≤w+1)=>
  strip (show Regular a w z p R from ⟨ha,hR,hp,hp',hw⟩) hx hy c d h e
 dsimp only[rapidFull]
 rw[hs (i:=0) (j:=z) (Or.inl le_rfl) (by omega),
  hs (i:=z) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by clear * - hR hp' hw; omega),
  hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by clear * - hR hp' hw; omega),
  hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by clear * - hR hp' hw; omega),
  hs (i:=w+1-p) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) le_rfl]
 repeat rw[←mul_add,sum_Ico_consecutive _ (by omega) (by omega)]
 rw[←range_eq_Ico,full,rectangle_eq]
 simp only[token,←mul_sum,←Nat.cast_sum]
 clear * -; omega
end Four
def slabAt(m G B Z₀ j:ℕ):=
 slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem slabFits{f:ℕ→ℕ}(hd:LinearOn n (fun k=>G+f k))
  (hx:LinearOn n (fun k=>B-f k))
  (hn:LinearOn n (fun k=>min ((B-f k)/2) (Z₀-f k)+1))(m:ℕ):
  SeriesFit n 5 (fun k=>slabAt m G B Z₀ (f k)):=by
 have D:=hd.fits
 have fx:=hx.fits
 have N:=hn.fits
 have M:=fixed (n:=n) m
 have A:=((((fixed 3).mul M).mul (M.add (fixed 1))).add
  ((fixed 6).mul (D.sq.sub (M.mul D)))).add ((((fixed 3).mul (D.sub M)).mul fx))
 have A':=A.add (fx.mul (((fixed 2).mul fx).add (fixed 1)))
 have W:=N.sub (fixed 1)
 have J:=fx.add (fixed 1)
 have U:=((fixed 6).mul J).mul A'
 have V:=((fixed 3).mul (((fixed 2).mul A').add
  (J.mul (((fixed 5).mul fx).add (fixed 2))))).mul W
 have H:=((((fixed 18).mul fx).add (fixed 12)).mul W).mul (((fixed 2).mul N).sub (fixed 1))
 have P:=((fixed 24).mul N).mul W.sq
 obtain⟨q,hq,eq⟩:=N.mul (((U.sub V).add H).sub P)
 exact⟨q,hq.trans (by decide),eq⟩
theorem slab_panel(hh:j≤ min B Z₀+1)
  (hc:j≤2*Z₀+2-B∨2*Z₀+2-B≤ i)(m G:ℕ):
  fifthPanel (slabAt m G B Z₀) i j =
   720*∑t∈Ico i j,slabAt m G B Z₀ t:=by
 apply fifthPanel_eq
 intro r hr
 have reach (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(within (by decide:0<2) hr).mp hk
  clear * - hr this; omega
 refine slabFits ?_ ?_ ?_ _
 · exact⟨↑(G+(i+r)),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(B-(i+r)),-2,fun k hk=> ?_⟩
   have:=reach k hk
   dsimp only
   clear * - hh hc hr this; omega
 · rcases hc with hc|hc
   · refine⟨↑((B-(i+r))/2+1),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only
     clear * - hh hr hc this; omega
   · refine⟨↑(Z₀-(i+r)+1),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only
     clear * - hh hr hc this; omega
def nbt7(w z p R m:ℕ):=
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=slabAt m (R+1-z) B Z₀
 (fifthPanel f 0 l+fifthPanel f l n)/720
theorem totalSum(m G B Z₀ n:ℕ):
  na02 m G B Z₀ n= ∑j∈range n,slabAt m G B Z₀ j:=by
 induction n with
 | zero=>simp[na02]
 | succ n ih=>rw[na02,ih,sum_range_succ];rfl
theorem nb5g(w z p R m:ℕ):nbt7 w z p R m=naV1 w z p R m:=by
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=slabAt m (R+1-z) B Z₀
 change (fifthPanel f 0 l+fifthPanel f l n)/720=na02 m (R+1-z) B Z₀ n
 have h:l≤n:=min_le_left ..
 rw[slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
  slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;clear * -; omega),←mul_add,
  sum_Ico_consecutive _ (by clear * -; omega) h,←range_eq_Ico,totalSum]
 omega
end Aster71.Bevel.Tilt
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
def Affine.MixedPair(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (Affine.Offer (Affine.lane χ) b u a w l e k y∨Affine.OfferF (Affine.lane χ) b u a w l e k y)
theorem selectPairExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:DoubleCut.spanIndex 2 H=4)(hu:n<k+1)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by clear * - hu; omega
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  clear * - h2; omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem selectPairFExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:DoubleCut.spanIndex 2 H=4)(hu:n<k+1)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by clear * - hu; omega
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  clear * - h2; omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold sharpened
 gcongr
theorem rejectPairExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:DoubleCut.spanIndex 2 H=4)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.MixedPair χ b u₁ z₀ 0 l e n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectPairExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectPairFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane
theorem rejectWide{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (page:Basics σ b u₁ a w l e)(hRule:r₂=2∨r₂=3)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
theorem rejectSeven(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (page:Basics σ b u₁ a w l e)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSeven hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSevenF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell.Affine
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim.FiveOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable{a b w z p q t y i j n g:ℕ}
def mark(c d:ℕ):=2*c+3*d
theorem levelSum(m v n:ℕ)(hv:v≤m+1):
  6*(↑(∑i∈range n,∑s∈range (m+1),(v-i-s)):ℤ) =
   PairOrder.drop3 v-PairOrder.drop3 (↑(v-n:ℕ):ℤ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,PairOrder.sum_drop _ _ (by omega),Nat.sub_sub]
  ring
theorem removed(hz:w≤z)(hp:w≤p)(hy:2*y≤w)
  (hq:q≤t)(ht:t-q≤w):
  6*(↑(∑x∈sourceCells w z p mark q t,cellLoss y x):ℤ) =
   PairOrder.drop3 (↑(y-(t-q+1)/2:ℕ):ℤ)-
   PairOrder.drop3 (↑(y-1-2*(t-q)/3:ℕ):ℤ):=by
 let r:=t-q
 have hs:(∑x∈sourceCells w z p mark q t,cellLoss y x) =
   ∑i∈range (num r),∑s∈range (w-r+1),(y-(r+1)/2-i-s):=by
  symm
  rw[←sum_product']
  refine sum_bij' (fun x _=>(w-r-x.2,second r x.1,Swell.third r x.1,x.2))
   (fun x _=>(x.2.2.1/2,x.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,s⟩ hx
    simp only[mem_product,mem_range] at hx
    have he:=parameters hx.1
    rw[sourceCells_mem]
    simp only[mark]
    unfold r at *
    clear * - hz hp hq ht hx he; omega
  · rintro ⟨j,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold mark at hx
    simp only[mem_product,mem_range,num,r]
    refine⟨(Nat.le_div_iff_mul_le (by decide:0<6)).mpr ?_,by clear * - hq ht hx; omega⟩
    have hd:(t-q)%2=d%2:=by clear * - hq hx; omega
    clear * - hq hx hd; omega
  · rintro ⟨i,s⟩ _
    simp only[Swell.third,Prod.mk.injEq,and_true]
    clear * -; omega
  · rintro ⟨j,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold mark at hx
    simp only[second,Swell.third,r,Prod.mk.injEq,true_and,and_true]
    clear * - hq hx; omega
  · rintro ⟨i,s⟩ hx
    simp only[mem_product,mem_range] at hx
    have he:=parameters hx.1
    dsimp only[cellLoss]
    unfold Swell.third at he ⊢
    clear * - he; omega
 have hn:y-(r+1)/2-num r=y-1-2*r/3:=by
  have hr:r%2=0∨r%2=1:=by clear * -; omega
  unfold num
  rcases hr with he|he<;>omega
 rw[hs,levelSum _ _ _ (by unfold r;clear * - hy ht; omega),hn]
def lost(w y q t:ℕ):ℤ:=
 if q≤t∧t-q≤w then
  PairOrder.drop3 (↑(y-(t-q+1)/2:ℕ):ℤ)-PairOrder.drop3 (↑(y-1-2*(t-q)/3:ℕ):ℤ)
 else 0
def value(a w y q t:ℕ):=plainEval a w q t-lost w y q t
theorem value_eq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  value a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ Banner.scale q t).card:ℤ):=by
 have hm (i j c d:ℕ):Finsupp.weight Banner.scale (vec i j c d)=mark c d:=by
  change Banner.tail (vec i j c d)=_
  rw[Banner.tail_eq]
  rfl
 have hb:bareRow a w z p Banner.scale q t=Banner.row a w q t:=by
  apply Finset.ext
  intro x
  rw[bareRow,Banner.row,mem_filter,mem_filter,Hinge.inside,entry,ord_eq,Banner.tail]
  constructor<;>rintro ⟨h,k⟩<;>exact⟨by omega,k⟩
 have hl: ∑x∈sourceCells w z p mark q t,cellLoss y x ≤
   (bareRow a w z p Banner.scale q t).card:=by
  rw[←removedRow_eq ha hy hm]
  exact card_le_card (filter_subset ..)
 rw[value,plainEval_eq ha,←hb,row_slope_sub ha hy hm,Nat.cast_sub hl,mul_sub]
 unfold lost
 split
 next h=>rw[removed hz hp hY h.1 h.2]
 next h=>
  have he:sourceCells w z p mark q t=∅ := by
   apply eq_empty_of_forall_notMem
   rintro ⟨j,c,d,s⟩ hx
   rw[sourceCells_mem] at hx
   unfold mark at hx
   clear * - h hx; omega
  simp[he]
def valid(w y q i j:ℕ):=
 ordinarySlice w q i j && decide ((j≤q+2*y∨q+2*y≤ i) ∧
  (j≤q+(3*y-2)/2∨q+(3*y-2)/2≤ i))
theorem series(ha:w≤a)(hc:valid w y q i j=true):Series (value a w y q) 6 i j:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hc
 refine(ordinary_eval_series ha hc.1).sub ?_
 intro r hr
 let n:=many (j-i) 6 r
 have reach (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(within (by decide:0<6) hr).mp hk
  clear * - hr this; omega
 obtain⟨hc,hx,hy⟩:=hc
 rw[ordinarySlice,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[lost,show ¬q≤ i+r+6*k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[lost,show ¬i+r+6*k-q≤w by clear * - hr h; omega]
 let f:=fun k=>i+r+6*k-q
 have h₁:LinearOn n (fun k=>y-(f k+1)/2):=by
  rcases hx with hx|hx
  · refine⟨↑(y-(i+r-q+1)/2),-3,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    clear * - hr hi hx this; omega
  exact⟨0,0,fun k _=>by dsimp only[f];clear * - hr hx; omega⟩
 have h₂:LinearOn n (fun k=>y-1-2*f k/3):=by
  rcases hy with hy|hy
  · refine⟨↑(y-1-2*(i+r-q)/3),-4,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    clear * - hr hi hy this; omega
  exact⟨0,0,fun k _=>by dsimp only[f];clear * - hr hi hy; omega⟩
 refine((PairOrder.polyDrop h₁).sub (PairOrder.polyDrop h₂)).congr fun k hk=> ?_
 have:=reach k hk
 simp only[lost,f,if_pos (by clear * - hr hi hj this; omega:q≤ i+r+6*k∧i+r+6*k-q≤w)]
def edges(w y q:ℕ):=[q,q+w+1,q+2*y,q+(3*y-2)/2]
def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>value a w y 0 t-value (a-b) (w-5) (y+g-5) 5 t
 stride:=6
 valid:=fun i j=>valid w y 0 i j && valid (w-5) (y+g-5) 5 i j
 breaks:=PairOrder.sorted (edges w y 0 ++ edges (w-5) (y+g-5) 5)
theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-5≤a-b)(hy':y+g-5≤a-b-(w-5))(hY':2*(y+g-5)≤w-5)
  (hz':w-5≤z')(hp':w-5≤p')
  (h:∀t,(row ⟨a-b,w-5,z',p',a-b+(w-5)-(y+g-5)⟩ Banner.scale 5 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ Banner.scale 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-5,z',p',a-b+(w-5)-(y+g-5)⟩ Banner.scale 5):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),value_eq ha hy hY hz hp,
    value_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series ha' hj.2)
end Aster71.SlopeTrim.FiveOrder
end
noncomputable section
namespace Aster71.FourthTrim
section
open Aster71.Bevel.Tilt Aster71.Bevel.Tilt.Four
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4
structure FrameBounds where
 degree:ℕ
 index:ℕ
 third:ℕ
 pair:ℕ
 fourth:ℕ
 slope:ℕ
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:FrameBounds}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}
def FrameBounds.allows(A:FrameBounds)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧Clipped.endWeight F≤A.third ∧
  topPair F≤A.pair∧topTag F≤A.fourth∧topSlope F≤A.slope
def FrameBounds.residual(A:FrameBounds)(H:MvPolynomial Coord E):FrameBounds:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
  A.pair-topPair H,A.fourth-topTag H,A.slope-topSlope H⟩
def FrameBounds.cells(A:FrameBounds):=
 Bevel.Tilt.tiles A.degree A.index A.third A.pair A.fourth A.slope
def strip(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)
def box(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(strip A ω r):Set Shape)
theorem mem_strip:x∈strip A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight Clipped.tag x≤A.third ∧
  Finsupp.weight DoubleCut.tag x≤A.pair∧Finsupp.weight tag4 x≤A.fourth ∧
  Finsupp.weight Bevel.slope x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[strip,mem_filter,FrameBounds.cells,Bevel.Tilt.tiles,mem_filter,Hinge.inside,Clipped.tag_eq,DoubleCut.tag_eq,tag4_eq,ord_eq]
 omega
theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈strip A ω r:=
 mem_restrictSupport_iff E
theorem box_iff(hn:F≠0):
  F∈box E A ω r↔A.allows F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(mem_strip.mp (h x hx)).2.2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs,hL⟩,ht⟩ x hx
 exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
  (highest tag4 F _ hx).trans hs,(highest Bevel.slope F _ hx).trans hL,(highest ω F _ hx).trans_lt ht⟩
theorem box_mono(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩
instance box_finite:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem box_size(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(strip A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap
instance view_finite:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance
theorem box_product(hh:H≠0)(ha:A.allows H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[box_iff (mul_ne_zero hh he),box_iff he]
 unfold FrameBounds.allows FrameBounds.residual at *
 simp only at *
 unfold idx Clipped.endWeight topPair topTag topSlope at *
 rw[totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
  weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 clear * - ha; omega
theorem box_kernel(hp:principal φ H)(hh:H≠0)(ha:A.allows H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(box_product hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩
theorem rank_sum(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(r:ℕ):
  finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (strip A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
  box_size,box_size] at hg
 exact hg
def row(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)
theorem row_split(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):
  (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card:=by
 have he:strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (box_mono E A ω hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _
def increment(A B:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 clear * - hm h₁ h₂; omega
theorem row_order(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ)(t:ℕ):=
 Banner.palette l (view φ A ω t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (roof φ l A ω):=fun _ _ ht=>palette_mono le_rfl (view_mono φ A ω ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  roof φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite {l:ℕ}:Module.Finite E (roof φ l A ω t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(l t:ℕ):
  finrank E (roof φ l A ω (t+1))=finrank E (roof φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]
variable{a w z p R q b u l i j r₀ L₀ Lmax:ℕ}
theorem relax{t:ℕ}:
  roof φ l ⟨a,w,z,p,R,Lmax⟩ Banner.scale t ≤
   FourthMotion.roof φ l ⟨a,w,z,p,R⟩ Banner.scale t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine FourthMotion.mem_box.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,hR,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact FourthMotion.mem_strip.mpr ⟨ha,hw,hz,hp,hR,ht⟩
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem into_roof{P:Labels k}(φ:MvPolynomial Coord E →ₐ[E] L)
  (hP:P∈Four.shelf k l a w z p R L₀)(hL:L₀≤Lmax):
  Banner.project k φ P∈roof φ l ⟨a,w,z,p,R,Lmax⟩ Banner.scale (w+1):=by
 obtain⟨hd,hf⟩:=Four.in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨hv,hR,hS⟩:=mem_filter.mp (Four.member.mp (hf i) _ hx)
 refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR,hS.trans hL⟩,?_⟩
 have hw:=(Hinge.inside.mp hv).2.1
 change Banner.tail x<w+1
 rw[Banner.tail_eq]
 rw[ord_eq] at hw
 clear * - hw; omega
end
section
open Contact Finset MvPolynomial Swell
open scoped Classical
variable{a b w z p R q t y g u r i j:ℕ}
def room(a w z p R y:ℕ):=
 y≤a-w∧2*y≤w∧y≤2*z∧y≤p∧y≤R
instance:Decidable (room a w z p R y):=by unfold room;infer_instance
/-- A removed point satisfies x₂+2x₃ < y, so none of the three extra caps
can exclude it. The ordinary row and the fourth-order row lose the same points. -/
theorem card_balance(hr:room a w z p R y)(q t:ℕ):
  (row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale q t).card+(Banner.row a w q t).card =
   (FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t).card +
   (SlopeTrim.row ⟨a,w,w,w,a+w-y⟩ Banner.scale q t).card:=by
 let keep:=fun x:Shape=>Finsupp.weight Bevel.slope x≤a+w-y
 have h₁:(FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t).filter keep =
   row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale q t:=by
  apply Finset.ext
  intro x
  simp only[FourthMotion.row,FourthMotion.FrameBounds.cells,Bevel.Tilt.physical,row,
   FrameBounds.cells,Bevel.Tilt.tiles,mem_filter,keep]
  tauto
 have h₂:(Banner.row a w q t).filter keep =
   SlopeTrim.row ⟨a,w,w,w,a+w-y⟩ Banner.scale q t:=by
  apply Finset.ext
  intro x
  simp only[Banner.row,SlopeTrim.row,SlopeTrim.FrameBounds.cells,Bevel.tiles,
   mem_filter]
  constructor
  · rintro ⟨⟨hx,ht⟩,hk⟩
    obtain⟨ha,hw,hz⟩:=Contact.entry.mp hx
    refine⟨⟨Hinge.inside.mpr ⟨ha,hw,hz,?_⟩,hk⟩,ht⟩
    rw[ord_eq] at hw
    clear * - hw; omega
  · rintro ⟨⟨hx,hk⟩,ht⟩
    obtain⟨ha,hw,hz,_⟩:=Hinge.inside.mp hx
    exact⟨⟨Contact.entry.mpr ⟨ha,hw,hz⟩,ht⟩,hk⟩
 have h₃:(FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t).filter (fun x=> ¬keep x) =
   (Banner.row a w q t).filter (fun x=> ¬keep x):=by
  apply Finset.ext
  intro x
  simp only[FourthMotion.row,FourthMotion.FrameBounds.cells,Bevel.Tilt.physical,
   Banner.row,mem_filter]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,ht⟩,hk⟩
    obtain⟨ha,hw,_,_⟩:=Hinge.inside.mp hx
    refine⟨⟨Contact.entry.mpr ⟨ha,hw,?_⟩,ht⟩,hk⟩
    rw[ord_eq] at hw
    clear * - hw; omega
  · rintro ⟨⟨hx,ht⟩,hk⟩
    obtain⟨ha,hw,_⟩:=Contact.entry.mp hx
    have hk':¬Finsupp.weight Bevel.slope x≤a+w-y:=hk
    rw[Bevel.slope_eq] at hk'
    have hw':=hw
    rw[ord_eq] at hw'
    have hbound:x 2+2*x 3<y:=by clear * - ha hk' hw'; omega
    unfold room at hr
    refine⟨⟨⟨Hinge.inside.mpr ⟨ha,hw,?_,?_⟩,?_⟩,ht⟩,hk⟩<;>omega
 have h₄:=Finset.card_filter_add_card_filter_not
  (s:=FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t) keep
 have h₅:=Finset.card_filter_add_card_filter_not (s:=Banner.row a w q t) keep
 rw[h₁,h₃] at h₄
 rw[h₂] at h₅
 omega
def rate(a w z p R y q t:ℕ):ℤ:=
 FourthMotion.rate6 a w z p R q t-(plainEval a w q t-SlopeTrim.FiveOrder.value a w y q t)
theorem rate_eq(ha:w≤a)(hr:room a w z p R y)(q t:ℕ):
  rate a w z p R y q t =
   6*((row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale q t).card:ℤ):=by
 have hh:=card_balance hr q t
 rw[rate,FourthMotion.rate6,←FourthMotion.row_eq ha,plainEval_eq ha,
  SlopeTrim.FiveOrder.value_eq ha hr.1 hr.2.1 le_rfl le_rfl]
 clear * - hh; omega
def valid(w z p R y q i j:ℕ):=
 FourthMotion.gate z p R q i j && SlopeTrim.FiveOrder.valid w y q i j
theorem series(ha:FourthMotion.zone a w z p R)(hc:valid w z p R y q i j=true):
  Series (rate a w z p R y q) 6 i j:=by
 rw[valid,Bool.and_eq_true] at hc
 have h₀:=hc.2
 rw[SlopeTrim.FiveOrder.valid,Bool.and_eq_true] at h₀
 exact(FourthMotion.phase ha hc.1).sub ((ordinary_eval_series ha.1 h₀.1).sub
  (SlopeTrim.FiveOrder.series ha.1 hc.2))
def edges(w z p R y q:ℕ):=
 FourthMotion.edges z p R q ++ SlopeTrim.FiveOrder.edges w y q
def plan(a w z p R b u r q y g:ℕ):RowPlan where
 eval:=fun t=>rate a w z p R y 0 t-rate (a-b) (w-u) (z-2) (p-r) (R-4) (y+g-u) q t
 stride:=6
 valid:=fun i j=>valid w z p R y 0 i j && valid (w-u) (z-2) (p-r) (R-4) (y+g-u) q i j
 breaks:=SlopeTrim.PairOrder.sorted (edges w z p R y 0 ++ edges (w-u) (z-2) (p-r) (R-4) (y+g-u) q)
theorem sound(ha:FourthMotion.zone a w z p R)
  (hb:FourthMotion.zone (a-b) (w-u) (z-2) (p-r) (R-4))
  (hr:room a w z p R y)(hr':room (a-b) (w-u) (z-2) (p-r) (R-4) (y+g-u))
  (h:∀t,(row ⟨a-b,w-u,z-2,p-r,R-4,a-b+(w-u)-(y+g-u)⟩ Banner.scale q t).card ≤
   (row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale 0 t).card):
  (plan a w z p R b u r q y g).Sound
   (increment ⟨a,w,z,p,R,a+w-y⟩ ⟨a-b,w-u,z-2,p-r,R-4,a-b+(w-u)-(y+g-u)⟩ Banner.scale q):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),rate_eq ha.1 hr,rate_eq hb.1 hr',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series hb hj.2)
end
end Aster71.FourthTrim
end
noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
variable{a b w z p r u i j t l y g d c q v χ:ℕ}
structure Nodes where
 origin:ℕ
 rest:List Node
def Nodes.cost(n:Nodes)(v q t:ℕ):=bdr v q 0 n.origin n.rest t
def Nodes.test(n:Nodes)(P:RowPlan)(w v q c:ℕ):=
 match P.quickList (fun t=>(P.eval t).toNat) w v q 0 0 n.origin n.rest with
 | some x=>decide (x≤c)
 | none=>false
theorem Nodes.bound{n:Nodes}{P:RowPlan}{f:ℕ→ℕ}
  (h:P.Sound f)(hq:0<q)(hc:n.test P w v q c=true):
  ∑t∈range (w+1),f t*n.cost v q t≤c:=by
 unfold test at hc
 split at hc
 · rename_i x hx
   rw[decide_eq_true_eq] at hc
   rw[range_eq_Ico]
   have he (t:ℕ):P.eval t=((P.eval t).toNat:ℤ):=by
    exact(Int.toNat_of_nonneg (by rw[h.clear];positivity)).symm
   exact(RowPlan.quickList_sound h he (Nat.zero_le _) hq hx).trans hc
 contradiction
theorem Nodes.double_bound{n:Nodes}{P:RowPlan}{f:ℕ→ℕ}
  (h:P.Sound (fun t=>2*f t))(hq:0<q)(hc:n.test P w v q (2*c)=true):
  ∑t∈range (w+1),f t*n.cost v q t≤c:=by
 have hh:=bound h hq hc
 simp_rw [mul_assoc,←mul_sum] at hh
 clear * - hh; omega
structure Info where
 b:ℕ
 u:ℕ
 r:ℕ
 family:ℕ
 gap:ℕ
 parity:ℕ
def Info.lane(k:Info):=if k.gap=2 then 30 else 31
def Info.quick(k:Info):=decide (k.u=6∧8≤k.b∧k.b≤17)
def Info.prefix(k:Info)(g:ℕ)(rapid m:Bool):Affine.Scheme:=
 ((if k.gap=2 then (if g=3 then 24 else 20) else 10,k.r,if rapid=true∧k.r=2 then m else false),rapid)
structure Sheet where
 a:ℕ
 w:ℕ
 z:ℕ
 p:ℕ
 R:ℕ
 l:ℕ
 d:ℕ
 c:ℕ
 alt:ℕ
 cut:ℕ
 fast:Nodes
 slow:Nodes
variable{k:Info}{s:Sheet}{n:Nodes}{σ:Affine.Scheme}
def Sheet.quadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 Affine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest
def Sheet.quadPrice(s:Sheet)(k:Info)(n:Nodes)(v q:ℕ):=
 n.test (FourthMotion.plan s.a s.w s.z s.p s.R k.b k.u k.r q) s.w v q s.c
instance {a w z p R:ℕ}:Decidable (FourthMotion.zone a w z p R):=by unfold FourthMotion.zone;infer_instance
def Sheet.quadVisit(s:Sheet)(k:Info)(g:ℕ)(n:Nodes)(v q:ℕ):=
 if s.cut=0 then s.quadPrice k n v q else
  decide (FourthTrim.room s.a s.w s.z s.p s.R s.cut ∧
   FourthTrim.room (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4) (s.cut+g-k.u) ∧
   k.u≤ s.cut+g) &&
  n.test (FourthTrim.plan s.a s.w s.z s.p s.R k.b k.u k.r q s.cut g) s.w v q s.c
def Sheet.quadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.quadPage k (k.prefix g true false) s.fast && s.quadPage k (k.prefix g true true) s.fast &&
  s.quadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.quadPage k (Affine.lane k.lane) s.fast)
def Info.seven(k:Info)(rapid:Bool):Affine.Scheme:=
 ((if k.gap=2 then 20 else 10,4,true),rapid)
def Sheet.quadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.quadPage k (Affine.lane k.lane) s.fast &&
 s.quadPage k (k.seven true) s.slow &&
 s.quadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7
def Sheet.quad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.quadSeven k else s.quadBase k g
def Sheet.linearPage(s:Sheet)(k:Info):=
 Affine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest
def Sheet.paired(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let b:=k.b
 let y:=s.cut
 decide (k.r=2∧s.z=w∧s.p=w∧y≤a-w∧2*y≤w ∧
  y+g-6≤a-b-(w-6)∧2*(y+g-6)≤w-6∧6≤y+g) &&
 s.fast.test (SlopeTrim.PairOrder.plan a w b y g) w 6 6 s.c
def Sheet.bare(s:Sheet)(k:Info):=
 decide (SlopeTrim.Bare.zone s.a s.w s.z s.p ∧
  SlopeTrim.Bare.zone (s.a-k.b) (s.w-6) (s.z-1) (s.p-k.r)) &&
 s.fast.test (SlopeTrim.Bare.plan s.a s.w s.z s.p k.b k.r) s.w 5 9 (2*s.c)
def Sheet.line(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.linearPage k &&
  if s.cut=0 then s.bare k else s.paired k g
def simpleGross(b u a w:ℕ):=
 let v:=u-2
 let h:=if u=5 then 88715 else rate b u
 h^2*v*((6*u*a+6*w*b)*v+12*u*w*(b-1)-11*u*w*v)
def simplePermit(b u a w z:ℕ):=
 simpleGross b u a w≤gross b u z 0∧simpleGross b u (b-1) (u-2)≤gross b u (b-1) (u-2)
instance:Decidable (simplePermit b u a w z):=by unfold simplePermit;infer_instance
def simpleIndex(χ b u:ℕ):=if χ=30∧b≤15 then 5 else u
def Sheet.simple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 5 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)
def Sheet.test(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.quad k g else if k.family=1 then s.line k g else s.simple k g
end Aster71.Step14
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
section
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure Sliding(χ:Vault) (ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 fourth:J₁≤J₀
 sloped:L₁≤L₀
 localFee:∀j≤b+u, ∃A U θ,a≤A∧L₀≤U∧payAt m e ξ j≤θ∧θ≤ m ∧
  (∃n,m≤n∧DoubleCut.BalancedC (A-b) (w-u) (z-t₀) (q₀-r₀) n) ∧
  bill A w z q₀ J₀ U θ+χ.wage*Vault.work χ.order j≤δ+χ.refund +
   bill (A-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (U-L₁) (θ-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem reserve_sliding[CharP k 2130706433](h:Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L Ht)
  (bal:χ.paid μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ J₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n):=by
 have fee:=h.localFee
 choose A U θ ha hu hθ ht₀ hhigh hfee using fun i=>fee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
 let T (i:ι):=Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
  (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ J₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((stock k a w z q₀ J₀ L₀ d n).map (f i)) +
   χ.wage*Vault.work χ.order (μ i)≤δ+χ.refund:=by
  obtain⟨u,hcap,hb⟩:=hhigh i
  have hv:=payAt_le h.limit m (μ i)
  have hcut:stock k a w z q₀ J₀ L₀ d n≤frame k (A i) w z q₀ J₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁.trans (ha i),h₂,h₃,h₄,h₅,h₆.trans (hu i)⟩
  have hh':=modTest_boundC (H:=H) hh
   (h.size.trans (ha i)) h.width h.cap h.joint h.fourth (h.sloped.trans (hu i)) (hp i) hb (show θ i-μ i≤u by have:=ht₀ i;clear * - hcap this; omega)
   (stock k a w z q₀ J₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  clear * - hh' hl; omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold Vault.paid at bal
 have bound:=bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end
section
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
section
variable[Fintype ι][CharP k 2130706433]
theorem archive_sliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.paid μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ J₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h
 have h₃:=exact_rank (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank (J₀:=J₀-J₁) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.fourth hM.sloped ht hp pin msg (fun i=>payAt m e ξ (μ i))
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(χ:Vault) (ξ b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c:ℕ):Prop where
 meter:Sliding χ ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀
theorem interpolateSliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hjt:topTag H=J₁)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) Banner.scale
    (weightedTotalDegree Banner.scale (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈FourthMotion.roof φ l AB Banner.scale (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topTag H≤J₁∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FourthMotion.FrameBounds.allows AB (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
 have hr (t:ℕ):=FourthMotion.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=Banner.scale)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
  (FourthMotion.roof_start φ l AB Banner.scale) (FourthMotion.roof_mono φ l AB Banner.scale)
  (fun _=>FourthMotion.roof_finite) (fun t _=>hr t)
  (fun P hP=>FourthMotion.into_roof φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end
end
end Aster71.Bevel.Tilt.Four
end
end
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
def grantVault(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(923-h)*Z₀⟩
theorem grantVault_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(923-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantVault M B C Z₀ h).paid μ:=by
 dsimp only[Vault.paid,grantVault]
 have hv:Vault.level M L≤Vault.level M J:=by
  unfold Vault.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-Vault.level M J≤(∑i,Vault.work M (μ i))+α*(923-h) by clear * - hq hv; omega)
 have hh:=Nat.mul_le_mul_right (923-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 clear * - hc he hh; omega
def localTrim(a w z p R y m b:ℕ):=
 let t:=min y (min (a-m-b) ((a+4*p-m-w)/3))
 if R=0 then t else min t (min ((a+3*R-m-w)/2) ((2*a+6*R-2*m-2*w-2*z)/3))
def trimAt(b u a w z p R t r s g y m j:ℕ):=
 if z=w∧p=w then y else
 min (localTrim a w z p R y m b)
  (localTrim (a-b) (w-u) (z-t) (p-r) (R-s) (y+g-u) (m-j) 0+u-g)
def vaultCheck(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b+g≤a+w-y) &&
 hotTest (a-b) (w-u) (z-t) (p-r) m &&
 Tests.check (fun j=>
  let θ:=payAt m e 0 j
  let U:=a+w-trimAt b u a w z p 0 t r 0 g y θ j
  decide (a+w-y≤U∧B*Vault.work M j≤δ+C) &&
  feeAt b u a w z p t r U (b+g) θ j (δ+C-B*Vault.work M j)) (b+u+1)
theorem vaultCheck_sound(h₀:vaultCheck b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  VaultSlide (grantVault M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(923-h)*Z₀) L h:=by
 simp only[vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantVault]
 clear * - hB hc; omega
end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
structure Quadratic where
 left:ℤ
 mid:ℤ
 right:ℤ
def Quadratic.cost(Q:Quadratic)(m:ℤ):=
 (m-1)*(m-2)*Q.left-2*m*(m-2)*Q.mid+m*(m-1)*Q.right
structure Rates(w z p R:ℕ) (Q:Quadratic):Prop where
 left:naV1 w z p R 0=Q.left
 mid:naV1 w z p R 1=Q.mid
 right:naV1 w z p R 2=Q.right
variable{X₀ Y₀:Quadratic}
theorem Rates.price(h:Rates w z p R X₀)(m:ℕ):
  X₀.cost m=2*naV1 w z p R m:=by
 rw[←Ribbon.curve_eq,Ribbon.curve,h.left,h.mid,h.right]
 rfl
def rimCheck(a w z p R m:ℕ):=decide (
 m+w≤a+R∧2*w≤ m+R∧2*z≤R∧p≤R∧3*z≤w∧R+1≤p+z∧2*R+2≤w+z)
theorem rim_sound(h:rimCheck a w z p R m=true):Rim a w z p R m:=by
 rw[rimCheck,decide_eq_true_eq] at h
 exact⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
def samples(w z p R:ℕ):Quadratic:=
 ⟨nbt7 w z p R 0,nbt7 w z p R 1,nbt7 w z p R 2⟩
theorem sampled(w z p R:ℕ):Rates w z p R (samples w z p R):=
 ⟨(nb5g ..).symm,(nb5g ..).symm,(nb5g ..).symm⟩
theorem difference(h:Rim a w z p R m)(hf:Bevel.Fits a w z p y m)
  (hy:y≤R)(hs:Rates w z p R X₀):
  72*(bill a w z p R (a+w-y) m:ℤ)+X₀.cost m =
   72*(Bevel.bill a w z p (a+w-y) m:ℤ):=by
 have hg:Guards a w z p R y m:=by
  have:=h.room
  have:=h.first
  exact⟨hf,hy,by omega,by omega,by omega⟩
 have h₁:=balance h
 rw[reindex h] at h₁
 rw[hs.price,packed_eq]
 have h₂:=delta h
 rw[Hinge.bill_eq h.third,Bevel.charge_sum hf,flat,Tilt.charge_sum hg] at h₂
 clear * - h₁ h₂; omega
def fourthTest(X₀ Y₀:Quadratic)(b u A w z p R r G y θ j δ:ℕ):=
 let U:=A+w-y
 let v:=A-b+(w-u)-(U-(b+G))
 let allow:=72*(δ:ℤ)+X₀.cost θ-Y₀.cost (θ-j:ℕ)
 decide (y≤A+w∧b+G≤U∧U-(b+G)≤A-b+(w-u)∧v≤y∧y≤R∧v≤R-4∧0≤allow) &&
  rimCheck A w z p R θ && rimCheck (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
  checksFit A w z p y θ && checksFit (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
  rebateTest b u A w z p 2 r y v θ j (allow.toNat/72)
theorem fourthTest_sound(hx:Rates w z p R X₀)(hy:Rates (w-u) (z-2) (p-r) (R-4) Y₀)
  (h₀:fourthTest X₀ Y₀ b u a w z p R r G y m j δ=true):
  bill a w z p R (a+w-y) m≤δ +
   bill (a-b) (w-u) (z-2) (p-r) (R-4) (a+w-y-(b+G)) (m-j):=by
 simp only[fourthTest,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨⟨⟨⟨_,_,hv,hvy,hR,hR',hA⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩:=h₀
 have ho:=difference (rim_sound h₁) (fit_sound h₃) hR hx
 have hi:=difference (rim_sound h₂) (fit_sound h₄) hR' hy
 have hb:=rebate_sound hvy (fit_sound h₃) (fit_sound h₄) h₅
 rw[Nat.sub_sub_self hv] at hb hi
 clear * - hA ho hi hb; omega
def anchor(w u R t j:ℕ):=
 max (max t ((3*w+1)/2+j+4)) (max (2*w-R) (2*(w-u)-(R-4)+j))
def raisedDegree(a w b u R t j:ℕ):=
 max a (max (t+w-R) (t-j+(w-u)-(R-4)+b))
def tightened(b u a w z p R r g y θ j:ℕ):=
 let A:=raisedDegree a w b u R θ j
 let k:=trimAt b u a w z p R 2 r 4 g y θ j
 adjust b u A w z p 2 r (b+g) k θ j
def barTest(X₀ Y₀:Quadratic)(b u a w z p R r g y m e δ M B C j:ℕ):=
 let t:=payAt m e 0 j
 let θ:=anchor w u R t j
 let A:=raisedDegree a w b u R θ j
 let f:=tightened b u a w z p R r g y θ j
 decide (a≤A∧a+w-y≤A+w-f∧t≤θ∧θ≤m∧B*Vault.work M j≤δ+C) &&
  hotTest (A-b) (w-u) (z-2) (p-r) m &&
  fourthTest X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*Vault.work M j)
def bars(b u a w z p R r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧2≤z∧r≤p∧4≤R∧b+g≤a+w-y) &&
 Tests.check (barTest (samples w z p R) (samples (w-u) (z-2) (p-r) (R-4))
  b u a w z p R r g y m e δ M B C) (b+u+1)
theorem bars_sound(h₀:bars b u a w z p R r G y m e δ M B C=true)(Z₀ L h:ℕ):
  Sliding (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(923-h)*Z₀) L h:=by
 rw[bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=fourthTest_sound (sampled ..) (sampled ..) hf
 refine⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
 dsimp only[grantVault]
 clear * - hB hc; omega
end Aster71.Bevel.Tilt.Four
end
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤923):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-(131071+K) by clear * - hn hl hh; omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem moveWithHeight(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤923)(hline:OnLine p q N h 923)
  (hi:i≤(131071+N)*b∨131994*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (131994*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤131994 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131994 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨131994*b≤ i)(hj:max i (131994*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(923-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131994*b)) 923)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(923-N)*R) c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 923)
  (hh:h≤923)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(923-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(923-N)*R) (δ+(923-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 923).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=heightDown hs hn (hh₀.trans hr) hh
 have hy:=heightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
  (heightDown hs le_rfl hleft (hn.trans hh)) hx
  (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB
end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
variable{J₀ J₁:ℕ}
def GoodB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c<creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h
theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤923):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem moveWithHeight(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Four.degree a w z q₀ J₀ L₀))).add (hh.right (Four.depth a w z q₀ J₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Four.poles a w z q₀ J₀ L₀))
 have hs:=(((((ht.right (Four.count a w z q₀ J₀ L₀)).add (hj.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Four.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (hh.right (Four.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).scale (l+1)).add (hh.right (Four.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤923)(hline:OnLine p q N h 923)
  (hi:i≤(131071+N)*b∨131994*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (131994*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤131994 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131994 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨131994*b≤ i)(hj:max i (131994*b)≤j)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(923-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (131994*b)) 923)
  (h₂:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(923-N)*R) c j N)(h₃:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 923)
  (hh:h≤923)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(923-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(923-N)*R) (δ+(923-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 923).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=heightDown hs hn (hh₀.trans hr) hh
 have hy:=heightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
  (heightDown hs le_rfl hleft (hn.trans hh)) hx
  (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB
def economic(a w z p R₀ L c d h e:ℕ):=
 rapidFull a w z p R₀ c d h e-fastRows a w (a+w-L) c d h e
def localOK(a w z p R₀ L:ℕ):=
 checksFit a w z p (a+w-L) 0 &&
  decide (a+w-L≤R₀∧w≤a∧R₀=2*z∧z≤p∧p≤R₀∧2*R₀≤w)
theorem localOK_sound(hh:localOK a w z p J₀ L=true):
  Fit a w z p (a+w-L)∧a+w-L≤J₀∧Regular a w z p J₀:=by
 rw[localOK,Bool.and_eq_true,decide_eq_true_eq] at hh
 exact⟨(fit_sound hh.1).toFit,hh.2⟩
def cornerB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic a w z q₀ J₀ L₀ 0 1 0 0+h*economic a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
  +h*economic a w z q₀ J₀ L₀ 0 0 0 1 <
  (l+1)*(n*economic a w z q₀ J₀ L₀ 1 0 0 0+L*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
   h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)
theorem corner_soundB(ha:localOK a w z q₀ J₀ L₀=true)
  (ht:localOK (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)=true)
  (hc:cornerB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:=by
 obtain⟨hf,hj,hr⟩:=localOK_sound ha
 obtain⟨hf',hj',hr'⟩:=localOK_sound ht
 dsimp only[GoodB,debitC,creditC]
 rw[count_value hf hj,count_value hf' hj',degree_value hf hj,degree_value hf' hj',
  depth_value hf hj,depth_value hf' hj',poles_value hf hj,poles_value hf' hj']
 simp only[cornerB,economic,rapidFull_eq hr,rapidFull_eq hr',decide_eq_true_eq] at hc
 exact hc
end Aster71.Bevel.Tilt.Four
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}
variable{δ M B C Z₀ R:ℕ}
structure Stipend where
 floorAt:ℕ→ℕ
 depthAt:ℕ→ℕ
def Stipend.met{ι:Type} [Fintype ι](T:Stipend)(L h:ℕ)(μ:ι→ℕ):=
 ∀M,T.floorAt M≤(∑i,Vault.work M (μ i))+Vault.level M L+T.depthAt M*(923-h)
variable{T:Stipend}
structure Window where
 lower:ℕ
 upper:ℕ
 trim:ℕ
 level:ℕ
 stride:ℕ
 charge:ℕ
 order:ℕ
 wage:ℕ
 rebate:ℕ
 decay:ℕ
def Window.guard(x:Window)(T:Stipend)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-(131071+591))+j+131071*(a-b)≤m*178286 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.fund(x:Window)(h:ℕ):=
 grantVault x.order x.wage x.rebate x.decay h
def Window.bound(x:Window)(h:ℕ):=x.charge+(923-h)*x.decay
theorem Window.licensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.guard T b a d=true)(hl:L≤x.upper)(ht:T.met L h μ):
  (x.fund h).paid μ:=by
 simp only[guard,decide_eq_true_eq] at hx
 exact grantVault_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2
def Window.basic(x:Window)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.guard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.bound 591) c (max x.lower ((131071+591)*b)) 591 && edge x.charge c (max x.lower (131994*b)) 923 &&
 edge (x.bound 591) c x.upper 591 && edge x.charge c x.upper 923 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate
theorem Window.basic_sound{x:Window}
  (hx:x.basic T b u g a w z p t r l d c=true)
  (hn:591≤h)(hh:h≤923)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.guard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  VaultPlan (x.fund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.bound h) c:=by
 simp only[basic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[guard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+591) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178286-(131071+h)≤x.upper+178286-(131071+591) by clear * - hn hh hr; omega)
  unfold limitAt
  clear * - hr hk hv; omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+591)*b∨131994*b≤x.lower:=by clear * - hi; omega
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.heightDown ha hn hr hh,vaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.changing_from (N:=591) (R:=x.decay) hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩
def Window.quad(x:Window)(T:Stipend)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
 x.guard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.bound 591) c (max x.lower ((131071+591)*b)) 591 && edge x.charge c (max x.lower (131994*b)) 923 &&
 edge (x.bound 591) c x.upper 591 && edge x.charge c x.upper 923 &&
 Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate
theorem Window.quad_sound{x:Window}
  (hx:x.quad T b u g a w z p R r l d c=true)
  (hn:591≤h)(hh:h≤923)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.guard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  Tilt.Four.Flexible (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
   x.level x.stride (x.bound h) c:=by
 simp only[quad,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[guard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+591) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178286-(131071+h)≤x.upper+178286-(131071+591) by omega)
  unfold limitAt
  omega
 have hi':x.lower≤(131071+591)*b∨131994*b≤x.lower:=by omega
 have hleft:=Tilt.Four.corner_soundB hA hB h₀
 exact⟨he,Tilt.heightDown ha hn hr hh,Tilt.Four.bars_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.Four.changing_from (N:=591) (R:=x.decay) hn ha hi' hj hleft
   (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩
end Aster71.Bevel
end
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Info.common(k:Info)(M:ℕ):=
 if 23≤M then (if k.gap=1 then 2*Vault.pairOrder M*178286-131994 else 0)
 else if k.gap=1 then M*178286 else 0
def Info.double(k:Info)(g M:ℕ):=
 if k.u=6∧k.gap=2∧k.b=12∧k.r=2∧g≤3∧M=9 then 1605233 else
 if k.u=6∧k.gap=2∧k.b=13∧k.r=2∧g≤3∧M=10 then 1758194 else
 if k.u=6∧k.gap=2∧k.b=16∧k.r=3∧g=4∧M=12 then 2156114 else
 if k.u=6∧k.b≤7∧M=7 then 1322470 else
 if k.u=6∧k.b≤7∧M=8 then 1500756 else
 if k.u=7∧k.b≤13∧M=10 then 1754690 else
 if k.u=6∧k.b=11∧k.r=2∧g≤3∧M=8 then 1493400 else
 if k.u=6∧k.b≤9∧M=7 then 1286416 else
 if k.u=6∧k.b≤11∧k.r=3∧M=8 then 1492000 else
 if k.u=6∧k.b≤10∧M=8 then 1447102 else 0
def Info.linear(k:Info)(M:ℕ):=
 if k.b≤16 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit(k:Info)(g M:ℕ):=
 if k.parity=1 then (if k.b=7∧g=3∧M=5 then 1052116 else if M=8 then 1576552 else if M=10 then 1842384 else 0) else
 if k.parity=2 then (if M=7 then 1441781 else if M=9 then 1703923 else if M=10 then 1756682 else 0) else 0
def Info.slope(k:Info)(g M:ℕ):=
 if 7≤k.b∧k.b≤14∧4≤g∧k.b-3=M then 262144+(k.b-1)*131662 else 0
def Info.depth(k:Info)(g M:ℕ):=
 if k.family=1∧k.parity=2∧M=10 then 6 else if k.family=1∧k.parity=1∧M=10 then 8 else if k.family=1∧k.parity=1∧M=8 then 4 else if M=22 then 22 else if M=21 then 12 else if M=19 then 22 else if M=17 then 22 else if M=16 then 22 else if M=15 then 22 else if M=18 then 22 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=12∧k.r=2∧g≤3∧M=9 then 12 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=13∧k.r=2∧g≤3∧M=10 then 13 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=16∧k.r=3∧g=4∧M=12 then 15 else 0
def Info.crest(k:Info)(g M:ℕ):=
 if k.family=0∧3≤k.parity∧2*k.parity<k.b+g+M then 262144+k.parity*131071 else 0
def Info.fund(k:Info)(g:ℕ):Stipend:=
 ⟨fun M=>if 23≤M then k.common M else
   if M=22 then (if k.family=1∧k.parity=2∧(k.b+g≤16∨k.b≤12) then 1830779 else 0) else
   if M=21 then (if k.family=1∧k.parity=1 then 3418936 else 0) else
   if M=20 then (if k.family=1∧k.parity=2 then 3014633 else 0) else
   if M=19 then (if k.family=2∧k.u=6∧k.r=3∧k.b≤13 then 2915242 else 0) else
   if M=17 then (if k.family=1∧k.parity=1∧k.b≤13 then 1885800 else 0) else
   if M=16 then (if k.family=1∧k.parity=2∧k.b≤13∧k.r=3 then 1804536 else 0) else
   if M=15 then (if k.family=1∧k.parity=2∧k.b≤13∧(k.b+g≤16∨k.b≤12) then 1803641 else 0) else
   if M=18 then (if k.family=2∧k.u=6∧k.b=11∧k.r=2∧k.gap=2∧g≤3 then 1585300 else 0) else max (k.common M) (if k.family=2 then max (k.double g M) (if k.u=6 then k.slope g M else 0) else if k.family=1 then
   max (k.linear M) (max (k.summit g M) (k.slope g M)) else k.crest g M),k.depth g⟩
def Sheet.tip(s:Sheet)(k:Info):=if s.z=s.w then k.u else 1
def Sheet.edge(s:Sheet)(k:Info):=if s.z=s.w then k.u else k.r
def Sheet.check(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.test k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
   else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)
def Covered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.check k g x=true
def scan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.check k g x && scan k g (x.upper+1) j rest
theorem scanned{xs:List (Sheet×Window)}(hx:scan k g i j xs=true):
  Covered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[scan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)
theorem Covered.join(ha:Covered k g i j)(hb:Covered k g j l):Covered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr
theorem Sheet.terms(hc:s.check k g x=true):
  s.test k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
   else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.goodEight(s:Sheet)(k:Info):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 s.fast.test (ordinaryPlan s.a s.w k.b k.u 7) s.w (simpleIndex k.lane k.b k.u) 7 s.c
def Sheet.winEight(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c
def Sheet.checkEight(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.goodEight k && s.winEight k g x
def CoveredEight(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.checkEight k g x=true
def scanEight(s:Sheet)(k:Info)(g i j:ℕ):List Window→Bool
 | []=>decide (j≤ i)
 | x::rest=>
  decide (x.lower≤ i) && s.winEight k g x && scanEight s k g (x.upper+1) j rest
theorem scannedEight{xs:List Window}(hs:s.goodEight k=true)(hx:scanEight s k g i j xs=true):
  CoveredEight k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[scanEight,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  rw[scanEight,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,by rw[Sheet.checkEight,Bool.and_eq_true];exact⟨hs,hx.1.2⟩⟩
  exact ih hx.2 (by omega)
theorem CoveredEight.join(ha:CoveredEight k g i j)(hb:CoveredEight k g j l):CoveredEight k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr
end Aster71.Step14
end
