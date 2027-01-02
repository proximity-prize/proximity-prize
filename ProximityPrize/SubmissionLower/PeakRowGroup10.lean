import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.QuickOrdinary
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 38000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
namespace aaa.aap
open adH
def n0R(b u:ℕ):= ∀h L g,h≤890→(131071+h)*b≤L →
  L≤(b+u)*178276→ g≤u →
  ∃a w l d c,Card b u a w l d c ∧
   bka b u a w w w u u l d c g L h
theorem n0T{b u:ℕ}(hp:bhT b u):n0R b u:=by
 obtain⟨a,w,l,d,c,p,hfund⟩:=hp
 intro h L g hh hd hL hg
 exact⟨a,w,l,d,c,p,hfund h L g hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩
def osi(b u i j g₀ g₁:ℕ):=
  ∀h L g,h≤890→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
   ∃a w l d c,Card b u a w l d c∧bka b u a w w w u u l d c g L h
theorem osi.of_card{b u a w l d c i j g₀ g₁:ℕ}
  (p:Card b u a w l d c)(h:adH.Coverage b u a w w w u u l d c i j g₀ g₁):
  osi b u i j g₀ g₁:=
 fun h₀ L g hh hd hi hj hg hk=>⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩
theorem osi.join{b u i j k g₀ g₁:ℕ}
  (h₀:osi b u i j g₀ g₁)(h₁:osi b u j k g₀ g₁):
  osi b u i k g₀ g₁:=by
 intro h L g hh hd hi hk hg ht
 by_cases hj:L<j
 · exact h₀ h L g hh hd hi hj hg ht
 exact h₁ h L g hh hd (by omega) hk hg ht
theorem osi.stack{b u i j g₀ g₁ g₂:ℕ}
  (h₀:osi b u i j g₀ g₁)(h₁:osi b u i j (g₁+1) g₂):
  osi b u i j g₀ g₂:=by
 intro h L g hh hd hi hj hg ht
 by_cases hk:g≤g₁
 · exact h₀ h L g hh hd hi hj hg hk
 exact h₁ h L g hh hd hi hj (by omega) ht
theorem osi.complete{b u:ℕ}
  (p:osi b u (131071*b) ((b+u)*178276+1) 0 u):
  n0R b u:=by
 intro h L g hh hd hL hg
 exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg
end aaa.aap
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aap Biv adI aab
variable {a b c d e g h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ g₀ g₁ g₂ i' M:ℕ}
/-- Interpolate from the two extreme heights of a shorter band. -/
theorem n4L (hh:h≤M) (hline:aTy p q 0 h M) (hi:i=131071*b∨(131071+M)*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i ((131071+M)*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by omega:131071≤(131071+M)))]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤(131071+M) by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
theorem bkb.n4K (hm:M≤890) (hs:allowed 131071 j m e)
  (hi:i=131071*b∨(131071+M)*b≤ i) (hj:max i ((131071+M)*b)≤j)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M)
  (h₂:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M)
  (hh:h≤M) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=a5o hs (hh₀.trans hr) (hh.trans hm)
 have hy:=a5o hs le_rfl (hh.trans hm)
 have hA:=bkb.linear hp (n4L hh hq hi) hq
  (a5o hs (hl.trans hr) (by decide)) hx
  (a5o hs hj hm) h₀ h₁
 have hB:=bkb.linear hp (aTy.fixed p q j) hq
  (a5o hs le_rfl (by decide)) hy
  (a5o hs le_rfl hm) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact bkb.linear hp hr' (aTy.fixed r s h) hx (a5o hs hr (hh.trans hm)) hy hA hB
def atH.n4K (M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:atH):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
  bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
  bkl b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
theorem atH.n4M (x:atH) (hM₀:M≤890) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.n4K M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤M) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  bka b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only[n4K,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=bkj hA
 obtain⟨hN,hG⟩:=bkj hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,a5o ha hr (hh.trans hM₀),
  bkm hm,hL,hL₀,hL₁,hw,
  bkb.n4K hM₀ ha hi hj (bke hM hN hF hG h₀)
   (bke hM hN hF hG h₁) (bke hM hN hF hG h₂)
   (bke hM hN hF hG h₃) hh hl hr hd⟩
def hQb (M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,M≤890→h≤M→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  bka b u a w z q₀ t₀ r₀ l d c g L h
def n4N (M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List atH→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.n4K M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   n4N M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem hWM {xs:List atH}
  (hx:n4N M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  hQb M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[n4N,decide_eq_true_eq] at hx
  intro h L g hM hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[n4N,Bool.and_eq_true] at hx
  intro h L g hM hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.n4M hM hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hM hh hd (by omega) hr hg hk
theorem hQb.join (h₀:hQb M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:hQb M b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  hQb M b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hM hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hM hh hd hl he hg hk
 exact h₁ h L g hM hh hd he hr hg hk
theorem hQb.stack (h₀:hQb M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:hQb M b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  hQb M b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hM hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hM hh hd hl hr hg he
 exact h₁ h L g hM hh hd hl hr he hk
/-- The interpolation card is uniform in the height. The tickets need only
cover the interval ending at M. -/
def n4J (M b u:ℕ):=
 ∃a w l d c,Card b u a w l d c ∧
  hQb M b u a w w w u u l d c (131071*b) ((b+u)*178276+1) 0 u
def n4I (b u h:ℕ):= ∀L g,(131071+h)*b≤L→ L≤(b+u)*178276→ g≤u →
  ∃a w l d c,Card b u a w l d c∧bka b u a w w w u u l d c g L h
theorem n4J.apply (p:n4J M b u) (hm:M≤890) (hh:h≤M):n4I b u h:=by
 obtain⟨a,w,l,d,c,hc,hp⟩:=p
 intro L g hd hl hg
 exact⟨a,w,l,d,c,hc,hp h L g hm hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩
end aaa.adH
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI abk.Geometry.anM Finset abk.Geometry abk.agR
open scoped Classical
variable{a w z p R m i b c d B C D l k q t δ v r A F:ℕ}
/-- Charge each lost unit against one of the last three exponents of an
omitted monomial. The first b positions carry the zero levels, and the
remaining c+d positions carry the positive levels. -/
def veg(a w z p R:ℕ):=
 (vd4 a w z p R).sigma fun x=>range (x 1+x 2+x 3)
def place(w z:ℕ)(u:Token):Token:=
 let x:=u.1
 let k:=u.2+1
 if vd8 w (x 0) (x 1) (x 2) (x 3) k=0 then
  ⟨vec (x 0-k) (x 1+k) (x 2) (x 3),u.2⟩
 else
  let y:=bfx w z (x 0) (x 1) (x 2) (x 3) k
  let C:=y.1.2.1
  let D:=y.1.2.2
  let b:=w-(2*C+3*D)-y.1.1
  ⟨vec y.2.2 b C D,b+(y.2.1-1)⟩
def vek(w z:ℕ)(u:Token):Token:=
 let x:=u.1
 if u.2<x 1 then
  ⟨vec (x 0+(u.2+1)) (x 1-(u.2+1)) (x 2) (x 3),u.2⟩
 else vef w z (w-(2*x 2+3*x 3)-x 1) (x 2) (x 3) (u.2-x 1+1) (x 0)
theorem veb(hx:(⟨vec i b c d,k⟩:Token)∈veo a w z p R m):
  let u:=(⟨vec i b c d,k⟩:Token)
  place w z u∈veg a w z p R∧vek w z (place w z u)=u:=by
 dsimp only
 by_cases h0:vd8 w i b c d (k+1)=0
 · obtain⟨ha,hw,hz,hp,_,_,_,_,_,hy⟩:=ven.mp hx
   unfold place
   change (if vd8 w i b c d (k+1)=0 then _ else _)∈_∧_
   simp only[show vd8 w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1)=0 from h0,h0,if_true]
   change (⟨vec (i-(k+1)) (b+(k+1)) c d,k⟩:Token)∈veg a w z p R∧_
   rw[veg,mem_sigma,vd4,mem_filter,bgQ.inside,adW,ad8,mem_range]
   change (((i-(k+1)+(b+(k+1))+c+d≤a∧b+(k+1)+2*c+3*d≤w∧d≤z∧c+d≤p) ∧
    R<c+2*d)∧k<b+(k+1)+c+d)∧_
   change R<c+2*d+vd8 w i b c d (k+1)-vd2 z c d (vd8 w i b c d (k+1)) at hy
   rw[h0] at hy
   unfold vd2 at hy
   unfold vd8 at h0
   refine⟨by omega,?_⟩
   change (if k<b+(k+1) then (⟨vec (i-(k+1)+(k+1)) (b+(k+1)-(k+1)) c d,k⟩:Token) else _)=_
   rw[if_pos (by omega),Nat.sub_add_cancel (by omega),Nat.add_sub_cancel]
 have hq:0<vd8 w i b c d (k+1):=Nat.pos_of_ne_zero h0
 obtain⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩:=ven.mp hx
 let q:=vd8 w i b c d (k+1)
 let t:=vd2 z c d q
 let δ:=min (z-d) (q/2)-t
 let B:=w-(2*c+3*d)+t-(k+1)
 let C:=c+q-t-2*δ
 let D:=d+δ
 let v:=q-δ
 let r:=b+i-(k+1-q)
 have ht:t=min c (min (z-d) (q/2)):=rfl
 have hj:δ=min (z-d) (q/2)-t:=rfl
 obtain⟨jv,tv,qv,cc,dd,vv,pos⟩:=vem (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
 obtain⟨ww,pp,kk⟩:=vd3 (B:=B) hw (by omega:1≤k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
 change R<c+2*d+q-t at hy
 have y:R<C+2*D:=by unfold D;omega
 have hd:D=d+δ:=rfl
 have qk:q≤k+1:=by change 3*q≤2*(k+1) at h₁;omega
 obtain⟨sr,br,ir⟩:=vdZ (r:=r) hw hm (show q=_ from rfl) qk hq rfl rfl rfl
 let b':=w-(2*C+3*D)-B
 have pv:=pos hq
 have rev:w-(2*C+3*D)-b'=B:=by unfold b';omega
 have degree:r+b'+C+D≤a:=by
  have hh:k+1-q≤ i:=by unfold q vd8;omega
  unfold b' r
  omega
 have e:place w z ⟨vec i b c d,k⟩=⟨vec r b' C D,b'+(v-1)⟩:=by
  unfold place
  dsimp only
  rw[if_neg (show ¬vd8 w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1)=0 from h0)]
  rfl
 rw[e]
 constructor
 · rw[veg,mem_sigma,vd4,mem_filter,bgQ.inside,adW,ad8,mem_range]
   change ((r+b'+C+D≤a∧b'+2*C+3*D≤w∧D≤z∧C+D≤p) ∧
    R<C+2*D)∧b'+(v-1)<b'+C+D
   exact⟨⟨⟨degree,by unfold b';omega,dd,pp⟩,y⟩,by omega⟩
 change (if b'+(v-1)<b' then _ else vef w z (w-(2*C+3*D)-b') C D (b'+(v-1)-b'+1) r)=_
 rw[if_neg (by omega),rev,show b'+(v-1)-b'+1=v by omega]
 have ci:C+2*δ+t-q=c:=by omega
 have di:D-δ=d:=by omega
 have ki:w-(2*c+3*d)+t-B=k+1:=by omega
 unfold vef
 dsimp only
 rw[←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]
theorem nlX{u:Token}(hx:u∈veo a w z p R m):
  place w z u∈veg a w z p R∧vek w z (place w z u)=u:=by
 rcases u with ⟨x,k⟩
 have hh:=veb (a:=a) (w:=w) (z:=z) (p:=p) (R:=R) (m:=m)
  (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k) (by rw[vep];exact hx)
 rwa[vep] at hh
theorem vd9(a w z p R m:ℕ):
    #(veo a w z p R m) ≤ ∑ x ∈ vd4 a w z p R,(x 1+x 2+x 3) := by
 have aux: #(veo a w z p R m)≤ #(veg a w z p R):=by
  refine card_le_card_of_injOn (place w z) (fun x hx=>(nlX hx).1) ?_
  intro x hx y hy e
  exact(nlX hx).2.symm.trans ((congrArg (vek w z) e).trans (nlX hy).2)
 simpa only[veg,card_sigma,card_range] using aux
def capacity(a w z p R n:ℕ):=
 ∑x∈awu a w z p R,(n-x.degree)
theorem af6{n:ℕ}(h:aag.biy a w z p n)(R:ℕ):
  flat a w z p R n≤capacity a w z p R n:=by
 have split:aag.aas a w z p n + #(veo a w z p R n) =
   flat a w z p R n + ∑x∈vd4 a w z p R,(n-x 0):=by
  rw[aag.aas,veo,card_sigma,←sum_add_distrib,flat,awu,vd4,
   sum_filter,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun x _=>vea x
 have h₁:bgQ.space a w z p 1 n=capacity a w z p R n +
   ∑x∈vd4 a w z p R,(n-x.degree):=by
  rw[bgQ.space,capacity,awu,vd4,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _=> ?_
  rw[one_mul];split_ifs <;>omega
 have h₂:(∑x∈vd4 a w z p R,(n-x 0)) =
   (∑x∈vd4 a w z p R,(n-x.degree)) +
   ∑x∈vd4 a w z p R,(x 1+x 2+x 3):=by
  rw[←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have hd:=(bgQ.inside.mp (mem_filter.mp hx).1).1
  have hh:=h.1
  rw[adW] at hd ⊢
  omega
 have hm:=vd9 a w z p R n
 have hn:=h.2
 omega
open MvPolynomial Module abk.asb
open aeP Raw aae
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{n L q₀:ℕ}
 {F G:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
def hNn(i:Coord):=i.val-1
theorem hNo(x:Shape):Finsupp.weight hNn x=x 2+2*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,hNn,Fin.sum_univ_succ]
 omega
def cell(k:Type)[Field k](a w z q₀ R:ℕ):Submodule k (ahI k):=
 (restrictSupport (Polynomial k) (↑(awu a w z q₀ R):Set Shape)).restrictScalars k
theorem bk3:F∈cell k a w z q₀ R↔ ∀x∈F.support,x∈awu a w z q₀ R:=
 mem_restrictSupport_iff (Polynomial k)
theorem bio:F∈cell k a w z q₀ R↔F∈aag.cell k a w z q₀∧abo hNn R F:=by
 rw[bk3,aag.bk3]
 constructor
 · intro hf
   exact⟨fun x hx=>(mem_filter.mp (hf x hx)).1,fun x hx=>by
    rw[hNo];exact(mem_filter.mp (hf x hx)).2⟩
 · rintro ⟨hf,hg⟩
   exact fun x hx=>mem_filter.mpr ⟨hf x hx,by rw[←hNo];exact hg x hx⟩
theorem bl6{g:ahI k →ₐ[Polynomial k] ahI k}
  (hg:adI.Stable g)(hF:F∈cell k a w z q₀ R):g F∈cell k a w z q₀ R:=by
 rw[bio] at hF ⊢
 refine⟨aag.bl6 hg hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ abo.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[hNo,hNn]
   rw[ad8] at hw
   rw[adW] at hd
   omega
theorem fxM(α β:k)(s₀:aHB k)(hF:F∈cell k a w z q₀ R):
  normalized α β s₀ F∈cell k a w z q₀ R:=
 bl6 (g:=aH2 α 0) (aH5 α 0)
  (bl6 (g:=recover β s₀.A s₀.B) (aIS β s₀.A s₀.B) hF)
theorem fxQ{g:Shape→ℕ}(hf:F∈aG5 k (awu a w z q₀ R) g):
  F∈cell k a w z q₀ R:=
 bk3.mpr fun x hx=>(aG7.mp hf x hx).1
theorem bld{g:Shape→ℕ}(hf:F∈aG5 k (awu a w z q₀ R) g):
  F∈aG5 k (adI.entries a w w) g:=
 aag.bld (aG7.mpr fun x hx=>
  ⟨aag.bk3.mp (bio.mp (fxQ hf)).1 _ hx,(aG7.mp hf _ hx).2⟩)
def area(α β:k)(a w z q₀ R L m:ℕ):Submodule k (Image α m):=
 ((adH.frame k a w z q₀ L)⊓cell k a w z q₀ R).map (aFD α β m)
theorem blV(α β:k)(a w z q₀ R L m:ℕ):
  area α β a w z q₀ R L m≤targets α a w z q₀ R L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 refine Submodule.sum_mem _ fun x hx=>bfW α β m ?_ _
 obtain⟨ha,hw,hz,hp,hl⟩:=adH.afH.mp (adH.bk3.mp hF.1 x hx)
 exact afH.mpr ⟨ha,hw,hz,hp,(mem_filter.mp (bk3.mp hF.2 x hx)).2,hl⟩
instance bmF:Module.Finite k (area α β a w z q₀ R L m):=
 Module.Finite.of_injective (Submodule.inclusion (blV ..))
  (Submodule.inclusion_injective _)
theorem blU[CharP k 2130706433](α β:k)(a w z q₀ R L m:ℕ):
  area α β a w z q₀ R L m=targets α a w z q₀ R L m:=by
 apply le_antisymm (blV ..)
 obtain⟨s₀⟩:=aI0 k
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,_⟩:=mem_sigma.mp j.property
 obtain⟨ha,hw,hz,hp,hr,hl⟩:=afH.mp hx
 refine⟨bl2 β s₀ (monomial j.val.1 (aGn α^j.val.2)),⟨?_,?_⟩,
  congrArg (project α m) (bl3 α β s₀ j.val.1 j.val.2)⟩
 · apply adH.bl6 (bl4 β s₀)
   exact adH.bk3.mpr fun y hy=>(mem_singleton.mp (support_monomial_subset hy)).symm ▸
    adH.afH.mpr ⟨ha,hw,hz,hp,hl⟩
 · apply bl6 (bl4 β s₀)
   exact bk3.mpr fun y hy=>(mem_singleton.mp (support_monomial_subset hy)).symm ▸
    mem_filter.mpr ⟨bgQ.inside.mpr ⟨ha,hw,hz,hp⟩,hr⟩
theorem wide(hf:F∈cell k a w z q₀ R):F∈adH.frame k a w z q₀ (2*a):=by
 apply adH.bk3.mpr
 intro x hx
 obtain⟨ha,hw,hz,hp⟩:=bgQ.inside.mp (mem_filter.mp (bk3.mp hf x hx)).1
 refine adH.afH.mpr ⟨ha,hw,hz,hp,?_⟩
 rw[adW] at ha ⊢
 omega
abbrev fxF(k:Type) [Field k] (a w z q₀ R m:ℕ):=
 aG5 k (awu a w z q₀ R) ord×aG5 k (awu a w z q₀ R) (adu m)
def fxO(α β:k)(s₀:aHB k)(a w z q₀ R m:ℕ):
  fxF k a w z q₀ R m →ₗ[k] ahI k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,aGd,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem fxP(α β:k)(s₀:aHB k)(v:fxF k a w z q₀ R m):
  fxO α β s₀ a w z q₀ R m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem fxN(k:Type)[Field k](z q₀ R:ℕ)(hm:a+2*w≤ m):
  finrank k (fxF k a w z q₀ R m)=capacity a w z q₀ R m:=by
 letI:Module.Free k (aG5 k (awu a w z q₀ R) ord):=Module.Free.of_divisionRing k (aG5 k (awu a w z q₀ R) ord)
 letI:Module.Free k (aG5 k (awu a w z q₀ R) (adu m)):=Module.Free.of_divisionRing k (aG5 k (awu a w z q₀ R) (adu m))
 unfold fxF
 rw[Module.finrank_prod,aG6,aG6,←sum_add_distrib,capacity]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=bgQ.inside.mp (mem_filter.mp hx).1
 unfold adI.adu
 omega
theorem fxI[CharP k 2130706433](α β:k)(z q₀ R:ℕ)(hm:a+2*w≤ m):
  capacity a w z q₀ R m≤finrank k (area α β a w z q₀ R (2*a) m):=by
 obtain⟨s₀⟩:=aI0 k
 let f:=(aFD α β m).comp (fxO α β s₀ a w z q₀ R m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:fxO α β s₀ a w z q₀ R m v∈LinearMap.ker (aFD α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=aIy s₀ hm (bld v.1.property) (bld v.2.property) (aFE.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤area α β a w z q₀ R (2*a) m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨fxO α β s₀ a w z q₀ R m v,⟨wide (Submodule.add_mem _ (fxQ v.1.property)
   (fxM _ _ _ (fxQ v.2.property))),Submodule.add_mem _ (fxQ v.1.property)
   (fxM _ _ _ (fxQ v.2.property))⟩,rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,fxN k z q₀ R hm] at h
 exact h
theorem vd5(hx:x.degree≤a):
  charge w z q₀ R (2*a) m x=vdN w z q₀ R m x:=by
 unfold charge vdN
 rw[show offset (2*a) x.degree=0 by unfold offset;omega]
 rfl
theorem vd7:tiles a w z q₀ R (2*a)=awu a w z q₀ R:=by
 ext x
 rw[afH,awu,mem_filter,bgQ.inside,adW]
 omega
theorem uj2:aav a w z q₀ R (2*a) m=flat a w z q₀ R m:=by
 rw[aav,vd7,flat]
 exact sum_congr rfl fun x hx=>vd5 (bgQ.inside.mp (mem_filter.mp hx).1).1
def blW(α:k)(a w z q₀ R m:ℕ)(j: ↥(keys a w z q₀ R (2*a) m)):=
 col α m j.val.1 j.val.2
variable[CharP k 2130706433]
theorem free(h:aag.biy a w z q₀ n)(R:ℕ)(α:k):
  LinearIndependent k (blW α a w z q₀ R n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(keys a w z q₀ R (2*a) n)≤finrank k (targets α a w z q₀ R (2*a) n)
 rw[Fintype.card_coe,bfU,uj2,←blU α α]
 exact(af6 h R).trans (fxI α α z q₀ R h.1)
def fxJ(a w z q₀ R:ℕ)(hm:m≤n)(j: ↥(keys a w z q₀ R (2*a) m)):
  ↥(keys a w z q₀ R (2*a) n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<charge w z q₀ R (2*a) n j.val.1
  change j.val.2<charge w z q₀ R (2*a) m j.val.1 at hh
  have hd:=(afH.mp hx).1
  rw[vd5 hd] at hh ⊢
  unfold vdN asd.aQA.fee at hh ⊢
  omega⟩
theorem fxH(a w z q₀ R:ℕ)(hm:m≤n):
  Function.Injective (fxJ a w z q₀ R hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
theorem fxG(α:k)(hm:m≤n)(j: ↥(keys a w z q₀ R (2*a) m)):
  blW α a w z q₀ R n (fxJ a w z q₀ R hm j) =
   project α n (aGg α^(n-m)*aHO α j.val.1 j.val.2):=by
 rw[←aHP]
 rfl
theorem fxK(hm:m≤n)(c: ↥(keys a w z q₀ R (2*a) m)→k)
  (hc: ∑j,c j•blW α a w z q₀ R m j=0):
  ∑j,c j•blW α a w z q₀ R n (fxJ a w z q₀ R hm j)=0:=by
 let u (j: ↥(keys a w z q₀ R (2*a) m)):=aHO α j.val.1 j.val.2
 have h₀:=(aIH α m c u).mp hc
 simp_rw [fxG]
 apply(aIH α n c (fun j=>aGg α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=aGg α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
theorem svC(h:aag.biy a w z q₀ n)(R:ℕ)(hm:m≤n)(α:k):
  LinearIndependent k (blW α a w z q₀ R m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((free h R α).comp _ (fxH a w z q₀ R hm)) c (fxK hm c hc)
abbrev Idx(a w z q₀ R L m:ℕ):= ↥(keys a w z q₀ R L m)
def axa(a w z q₀ R L m q:ℕ):=Finset.univ.filter fun j:Idx a w z q₀ R L m=>
 q=j.val.1.degree
theorem blY(j: ↥(axa a w z q₀ R L m q)):q=j.val.val.1.degree:=
 (mem_filter.mp j.property).2
theorem amB(j: ↥(axa a w z q₀ R L m q)):offset L q≤j.val.val.1 0:=by
 rw[congrArg (offset L) (blY j)]
 obtain⟨_,_,_,_,_,he⟩:=afH.mp (mem_sigma.mp j.val.property).1
 rw[adW] at he ⊢
 unfold offset
 omega
def smaller(j: ↥(axa a w z q₀ R L m q)):
  ↥(keys a w z q₀ R (2*a) (m-offset L q)):=
 ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.val.property
  obtain⟨ha,hw,hd,hc,hr,_⟩:=afH.mp hx
  have he:(drop (offset L q) j.val.val.1).degree≤a:=by
   rw[adW] at ha ⊢
   exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
  refine mem_sigma.mpr ⟨?_,?_⟩
  · rw[vd7]
    refine mem_filter.mpr ⟨bgQ.inside.mpr ⟨he,?_,hd,hc⟩,hr⟩
    rw[ad8] at hw ⊢
    exact hw
  rw[mem_range,vd5 he]
  rw[congrArg (offset L) (blY j)]
  exact mem_range.mp hi⟩
theorem bl5:Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (R:=R) (L:=L) (m:=m) (q:=q)):=by
 intro i j he
 have hx:=bl0 (amB i) (amB j) (congrArg (fun u=>u.val.1) he)
 have ht:i.val.val.2=j.val.val.2:=congrArg (fun u=>u.val.2) he
 exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))
theorem independent(h:aag.biy a w z q₀ n)(hm:m≤n)(R:ℕ)(α:k)(L:ℕ):
  LinearIndependent k (fun j:Idx a w z q₀ R L m=>col α m j.val.1 j.val.2):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc j
 let f (i:Idx a w z q₀ R L m):=aHO α i.val.1 i.val.2
 let d (i:Idx a w z q₀ R L m):=i.val.1.degree
 have hf (i):IsHomogeneous (f i) (d i):=by
  rw[show d i=_ from adW i.val.1]
  exact aGX ..
 let q:=d j
 let I:=axa a w z q₀ R L m q
 let v (i: ↥I):=aHO α (smaller i).val.1 (smaller i).val.2
 let b (i: ↥I):=c i.val
 have hs:aGg α^m∣ ∑i: ↥I,b i•f i.val:=
  blX f d c hf ((aIH α m c f).mp hc) q
 have hh (i: ↥I):f i.val=aGe α^offset L q*v i:=blZ α _ (amB i)
 simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
 have h₀:aGg α^(m-offset L q)∣ ∑i,b i•v i:=biV hs
 have hl:LinearIndependent k (fun i: ↥I=>
   blW α a w z q₀ R (m-offset L q) (smaller i)):=
  (svC h R ((Nat.sub_le m _).trans hm) α).comp _ bl5
 exact Fintype.linearIndependent_iff.mp hl b ((aIH α _ b v).mpr h₀)
  ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
theorem rank(h:aag.biy a w z q₀ n)(hm:m≤n)(R:ℕ)(α β:k)(L:ℕ):
  finrank k (area α β a w z q₀ R L m)=aav a w z q₀ R L m:=by
 rw[blU]
 have he:=finrank_span_eq_card (independent h hm R α L)
 rw[Fintype.card_coe,bfU] at he
 exact he
end aaa.adH.Tilt
end
noncomputable section
namespace aaa.adH.Tilt.aOL
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ A R:ℕ}
 {x y:Shape}{α β:k}
/-- Keep the homogeneous layers of degree strictly above A and at most n. -/
def band(A n w l q₀:ℕ):=(bgQ.ayn n w l q₀).filter fun x=>A<x.degree
theorem naX:x∈band A n w l q₀↔
  A<x.degree∧x.degree≤n∧ord x≤w∧x 3≤l∧x 2+x 3≤q₀:=by
 rw[band,mem_filter,bgQ.inside]
 tauto
def aaR(A a w l q₀ m:ℕ):=
 (band A a w l q₀).sigma (fun x=>range (bgQ.charge w l q₀ m x))
def agx(A a w l q₀ m:ℕ):=
 ∑x∈band A a w l q₀,bgQ.charge w l q₀ m x
theorem fR7(A a w l q₀ m:ℕ):(aaR A a w l q₀ m).card=agx A a w l q₀ m:=by
 simp[aaR,card_sigma,agx]
def vei(α:k)(A a w l q₀ m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(aaR A a w l q₀ m)=>col α m j.val.1 j.val.2)
instance fSb:Module.Finite k (vei α A a w l q₀ m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem fSa(α:k)(A a w l q₀ m:ℕ):
  finrank k (vei α A a w l q₀ m)≤agx A a w l q₀ m:=by
 rw[vei,←fR7,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem fR8(hx:x∈band A a w l q₀)(hi:i<bgQ.charge w l q₀ m x)(α:k):
  col α m x i∈vei α A a w l q₀ m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem fR9(α:k)(h m:ℕ)(ha:A<a+b+c+d∧a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀):project α m ((aHr α).raw h a b c d)∈vei α A n w l q₀ m:=by
 let q:=a+b+c+d
 let U:=(vei α A n w l q₀ m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 have hz:∀v,(aHr α).t^m∣v→v∈V:=by
  intro v hv
  change project α m (homogeneousComponent q v)∈vei α A n w l q₀ m
  have hh:project α m (homogeneousComponent q v)=0:=by
   rw[aGV]
   change aGg α^m∣v at hv
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
   intro i
   rw[coeff_homogeneousComponent]
   split
   · exact hv i
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤q₀→h<asd.bg6.fee w l q₀ m a b c d →
   (aHr α).raw h a b c d∈V:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q ((aHr α).raw h a b c d))∈vei α A n w l q₀ m
  rw[homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    exact fR8 (x:=vec a b c d) (naX.mpr
     ⟨by rw[adW];exact he ▸ ha.1,by rw[adW];exact he ▸ ha.2,by rw[ad8];exact hw,hd,hc⟩) hh α
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.bg6.reduce (h:=h) (a:=a) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q ((aHr α).raw h a b c d))∈vei α A n w l q₀ m at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
def due(w z p R m:ℕ)(x:Shape):ℤ:=
 (bgQ.charge w z p m x:ℤ)-if x 2+2*x 3≤R then (vdN w z p R m x:ℤ) else 0
def gXi(A n w z p R m:ℕ):ℤ:= ∑x∈band A n w z p,due w z p R m x
def clipped(A n w z p R m:ℕ):=
 ((band A n w z p).filter fun x=>x 2+2*x 3≤R).sigma fun x=>range (vdN w z p R m x)
def attach(hn:n≤ s)(j: ↥(clipped A n w z p R m)):
  ↥(keys s w z p R (2*s) m):=⟨j.val,by
 obtain⟨hx,ht⟩:=mem_sigma.mp j.property
 obtain⟨hy,hr⟩:=mem_filter.mp hx
 obtain⟨_,hd,hw,hz,hp⟩:=naX.mp hy
 rw[keys,vd7,mem_sigma,vd5 (hd.trans hn)]
 exact⟨mem_filter.mpr ⟨bgQ.inside.mpr ⟨hd.trans hn,hw,hz,hp⟩,hr⟩,ht⟩⟩
theorem nonneg[CharP k 2130706433](α:k)(h:aag.biy s w z p t)
  (hm:m≤t)(hn:n≤ s)(A R:ℕ):0≤gXi A n w z p R m:=by
 let f (j: ↥(clipped A n w z p R m)):=col α m j.val.1 j.val.2
 have hi:LinearIndependent k f:=
  (svC h R hm α).comp (attach hn) (fun _ _ e=>by have h₁:=congrArg Subtype.val e;exact Subtype.ext h₁)
 have hs:Submodule.span k (Set.range f)≤vei α A n w z p m:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain⟨hd,ha,hw,hz,hp⟩:=naX.mp (mem_filter.mp (mem_sigma.mp j.property).1).1
  rw[adW] at hd ha
  rw[ad8] at hw
  exact fR9 α _ _ ⟨hd,ha⟩ hw hz hp
 have he:=(Submodule.finrank_mono hs).trans (fSa ..)
 rw[finrank_span_eq_card hi,Fintype.card_coe,clipped,card_sigma] at he
 simp only[card_range,sum_filter,agx] at he
 rw[gXi]
 simp only[due,sum_sub_distrib]
 apply sub_nonneg.mpr
 exact_mod_cast he
theorem splitting(h:3*z≤w)(A R m:ℕ):
  (bgQ.aav A w z p m:ℤ)-flat A w z p R m =
   ∑x∈bgQ.ayn A w z p,due w z p R m x:=by
 rw[bgQ.biB h,flat,awu,sum_filter]
 simp only[due,sum_sub_distrib,Nat.cast_sum]
 simp only[Nat.cast_ite,Nat.cast_zero]
theorem difference(h:3*z≤w)(hl:A≤n)(R m:ℕ):
  gXi A n w z p R m =
   ((bgQ.aav n w z p m:ℤ)-flat n w z p R m) -
   ((bgQ.aav A w z p m:ℤ)-flat A w z p R m):=by
 rw[splitting h,splitting h,eq_sub_iff_add_eq,gXi,band]
 have e:bgQ.ayn A w z p=(bgQ.ayn n w z p).filter fun x=> ¬ A<x.degree:=by
  ext x
  rw[mem_filter,bgQ.inside,bgQ.inside]
  omega
 rw[e,sum_filter_add_sum_filter_not]
theorem asH(hp:p+1≤R)(hx:x∈band A n w z p)(hd:¬2≤x 3):
  due w z p R m x≤0:=by
 have hy:=(naX.mp hx).2.2.2.2
 rw[due,if_pos (by omega),sub_nonpos,Int.ofNat_le]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _
theorem veh(hr:4≤R)(hi:q+w≤ i)(hd:2≤d):
  due w z p R m (vec i b c d) =
   due (w-6) (z-2) (p-2) (R-4) (m-q) (vec (i-q) b c (d-2)):=by
 simp only[due,bgQ.charge,asd.bg6.fee,asd.bg6.auT,
  vdN,asd.aQA.fee,asd.aQA.auT]
 have ws:w-6-(b+2*c+3*(d-2))=w-(b+2*c+3*d):=by omega
 have zs:z-2-(d-2)=z-d:=by omega
 have ps:p-2-(c+(d-2))=p-(c+d):=by omega
 have rs:R-4-(c+2*(d-2))=R-(c+2*d):=by omega
 have cr:c+2*(d-2)≤R-4↔c+2*d≤R:=by omega
 have h₁:w-(b+2*c+3*d)≤ i:=by omega
 have h₂:w-(b+2*c+3*d)≤ i-q:=by omega
 change ((m-(i+asd.bhn i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))):ℕ):ℤ) -
   (if c+2*d≤R then ((m-(i+asd.aQA.m0h i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)) (R-(c+2*d))):ℕ):ℤ) else 0) =
  ((m-q-(i-q+asd.bhn (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2)))):ℕ):ℤ) -
   (if c+2*(d-2)≤R-4 then ((m-q-(i-q+asd.aQA.m0h (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2))) (R-4-(c+2*(d-2)))):ℕ):ℤ) else 0)
 rw[ws,zs,ps,rs,bhl h₁,bhl h₂,vdR h₁,vdR h₂]
 split_ifs<;>omega
def lower(q:ℕ)(x:Shape):=vec (x 0-q) (x 1) (x 2) (x 3-2)
def vee(q:ℕ)(x:Shape):=vec (x 0+q) (x 1) (x 2) (x 3+2)
theorem shift(ha:q+2*w≤A)(hw:6≤w)(hz:2≤z)(hp:2≤p)
  (hr:4≤R)(hs:p+1≤R)(n m:ℕ):
  gXi A n w z p R m ≤
   gXi (A-q-2) (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q):=by
 by_cases h:A≤n
 · have hi:∀x∈band A n w z p,q+w≤x 0:=by
    intro x hx
    rw[naX,ad8,adW] at hx
    omega
   unfold gXi
   rw[←sum_filter_add_sum_filter_not (band A n w z p) (fun x=>2≤x 3)]
   refine le_trans (add_le_of_nonpos_right (sum_nonpos fun x hx=>
    asH hs (mem_filter.mp hx).1 (mem_filter.mp hx).2)) (le_of_eq ?_)
   refine sum_bij' (fun x _=>lower q x) (fun y _=>vee q y) ?_ ?_ ?_ ?_ ?_
   · intro x hx
     have hj:=hi x (mem_filter.mp hx).1
     rw[mem_filter,naX,ad8,adW] at hx
     rw[naX,ad8,adW]
     change A-q-2<x 0-q+x 1+x 2+(x 3-2)∧x 0-q+x 1+x 2+(x 3-2)≤n-q-2 ∧
      x 1+2*x 2+3*(x 3-2)≤w-6∧x 3-2≤z-2∧x 2+(x 3-2)≤p-2
     omega
   · intro y hy
     rw[naX,ad8,adW] at hy
     rw[mem_filter,naX,ad8,adW]
     change (A<y 0+q+y 1+y 2+(y 3+2)∧y 0+q+y 1+y 2+(y 3+2)≤n ∧
      y 1+2*y 2+3*(y 3+2)≤w∧y 3+2≤z∧y 2+(y 3+2)≤p)∧2≤y 3+2
     omega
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
   exact veh (b:=x 1) (c:=x 2) hr (hi x hx) hd
 have hempty {a b:ℕ} (hab:b≤a) (w z p R m:ℕ):gXi a b w z p R m=0:=by
  unfold gXi
  have e:band a b w z p= ∅ := eq_empty_iff_forall_notMem.mpr
   (fun x hx=>by rw[naX] at hx;omega)
  rw[e,sum_empty]
 rw[hempty (le_of_not_ge h),hempty (by omega)]
theorem nP8(h:Rim a w z p R m):
  gcx w z p R m=36*((bgQ.aav a w z p m:ℤ)-flat a w z p R m):=by
 have h₁:=balance h
 rw[reindex h] at h₁
 rw[bky]
 have h₂:=delta h
 omega
/-- For small contact orders the uncapped bills can be compared at a
larger degree, where their fourth-cut corrections have closed formulas.
The omitted top layers contribute with the favorable sign. -/
theorem compare[CharP k 2130706433](α:k)
  (h:aag.biy s (w-6) (z-2) (p-2) t)
  (hm:m-q≤t)(hn:a-q-2≤ s)
  (ha:q+2*w≤a)(hw:6≤w)(hz:2≤z)(hp:2≤p)
  (hr:4≤R)(hs:p+1≤R)(hb:q+2≤b)
  (hl:a≤n)(h₁:Rim n w z p R m)
  (h₂:Rim (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q)):
  36*((flat a w z p R m:ℤ)-flat (a-b) (w-6) (z-2) (p-2) (R-4) (m-q)) +
    gcx w z p R m ≤
  36*((bgQ.aav a w z p m:ℤ)-bgQ.aav (a-b) (w-6) (z-2) (p-2) (m-q)) +
    gcx (w-6) (z-2) (p-2) (R-4) (m-q):=by
 have u:=shift ha hw hz hp hr hs n m
 have v:=nonneg α h hm hn (a-b) (R-4)
 rw[difference h₁.arP hl,difference h₂.arP (by omega)] at u
 rw[difference h₂.arP (by omega)] at v
 rw[nP8 h₁,nP8 h₂]
 omega
def curve(w z p R:ℕ)(m:ℤ):=
 (m-1)*(m-2)*gcx w z p R 0-2*m*(m-2)*gcx w z p R 1+m*(m-1)*gcx w z p R 2
theorem lMQ(w z p R m:ℕ):curve w z p R m=2*gcx w z p R m:=by
 simp only[curve,bky,vdM,vdI,vdK,mul_sum,←sum_sub_distrib,←sum_add_distrib]
 refine sum_congr rfl fun j _=>sum_congr rfl fun i _=>sum_congr rfl fun b _=> ?_
 unfold vdx
 push_cast
 ring
end aaa.adH.Tilt.aOL
end
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
variable{k:Type} [Field k]{a b w u z l q₀ r₀ J₀ J₁ L s m:ℕ}
 {F G:ahI k}{α β:k}
def frame(k:Type)[Field k](a w z q₀ J₀ L:ℕ):=
 adH.frame k a w z q₀ L⊓Tilt.cell k a w z q₀ J₀
theorem bk3:F∈frame k a w z q₀ J₀ L↔ ∀x∈F.support,x∈tiles a w z q₀ J₀ L:=by
 rw[frame,Submodule.mem_inf,adH.bk3,Tilt.bk3]
 simp only[adH.tiles,tiles,awu,mem_filter]
 grind
theorem bio:F∈frame k a w z q₀ J₀ L↔F∈Tilt.cell k a w z q₀ J₀∧abo slope L F:=by
 rw[frame,Submodule.mem_inf,adH.bio,Tilt.bio]
 tauto
theorem product(hF:F∈frame k a w z q₀ J₀ L)(hG:G∈frame k b u l r₀ J₁ s):
  F*G∈frame k (a+b) (w+u) (z+l) (q₀+r₀) (J₀+J₁) (L+s):=by
 rw[bio,Tilt.bio] at hF hG ⊢
 exact⟨⟨aag.product hF.1.1 hG.1.1,hF.1.2.mul hG.1.2⟩,hF.2.mul hG.2⟩
theorem bmE(α β:k)(a w l q₀ J₀ L m:ℕ):
  finrank k (area α β a w l q₀ J₀ L m)≤aav a w l q₀ J₀ L m:=
 (Submodule.finrank_mono (Tilt.blV ..)).trans (Tilt.bgc ..)
end aaa.adH.Tilt.Four
end
section BevelShadow
section
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def bmO(H:ahI k)(α β:k)(a w z q₀ J₀ L₀ m:ℕ):Submodule k (Image α m):=
 (frame k a w z q₀ J₀ L₀).map ((aFD α β m).comp (LinearMap.mulLeft k H))
def bmI(H:ahI k)(α β:k)(a w z q₀ J₀ L₀ m:ℕ):=
 (bmO H α β a w z q₀ J₀ L₀ m).mkQ.comp (aFD α β m)
theorem bmQ(hb:H∈frame k b u t₀ r₀ J₁ L₁)(ha:b≤a)(hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀):
  bmO H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m≤area α β a w z q₀ J₀ L₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hg
theorem bmK:bmI H α β a w z q₀ J₀ L₀ m F=0↔
  ∃G∈frame k a w z q₀ J₀ L₀,aGg α^m∣aHn α β (F-H*G):=by
 rw[bmI,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←aHM,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←aHM,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem bmP(hp:ajj α β H j)(a w z q₀ J₀ L₀ m:ℕ):
  finrank k (bmO H α β a w z q₀ J₀ L₀ m)=finrank k (area α β a w z q₀ J₀ L₀ (m-j)):=by
 apply aIX
 intro F
 change aFD α β m (H*F)=0↔aFD α β (m-j) F=0
 rw[aHM,aHM,hp.cancel]
theorem bmJ[CharP k 2130706433](hb:H∈frame k b u t₀ r₀ J₁ L₁)(ha:b≤a)
  (hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀)(hp:ajj α β H j)(hB:aag.biy (a-b) (w-u) (z-t₀) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (ahI k))(hP:P≤frame k a w z q₀ J₀ L₀):
  finrank k (P.map (bmI H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m))+aav (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j)
   ≤ aav a w z q₀ J₀ L₀ m:=by
 let f:=aFD α β m
 let V:=bmO H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m
 have hl:V≤(frame k a w z q₀ J₀ L₀).map f:=bmQ hb ha hw hz hr hJ hL
 have h₁:Module.Finite k ((frame k a w z q₀ J₀ L₀).map f):=bmF
 have hg:=aHY _ f _ hl
 rw[show finrank k V=aav (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j) from
  (bmP hp _ _ _ _ _ _ m).trans (Tilt.rank hB hm _ α β _)] at hg
 have h₂:Module.Finite k ((frame k a w z q₀ J₀ L₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (bmE ..)
end aaa.adH.Tilt.Four
end
end
end BevelShadow
section BevelReserve
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def atj(k:Type)[Field k](a w l q₀ J₀ L₀ d n:ℕ):=
 aG5 k (tiles a w l q₀ J₀ L₀) (fun x=>n-d*x.degree)
instance bmR:Module.Finite k (atj k a w l q₀ J₀ L₀ d n):=aHg
theorem bln(k:Type)[Field k](a w l q₀ J₀ L₀ d n:ℕ):
  finrank k (atj k a w l q₀ J₀ L₀ d n)=volume a w l q₀ J₀ L₀ d n:=aG6 ..
theorem blq:F∈atj k a w l q₀ J₀ L₀ d n↔
  ∀x∈F.support,x∈tiles a w l q₀ J₀ L₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[atj,aG7]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem bgv:atj k a w l q₀ J₀ L₀ d n≤frame k a w l q₀ J₀ L₀:=
 fun _ hF=>bk3.mpr fun x hx=>(blq.mp hF x hx).1
theorem bmS(hn:0<n):
  F∈atj k a w z q₀ J₀ L₀ d n↔F∈frame k a w z q₀ J₀ L₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨bgv h,?_⟩
   have he:altitude d F≤n-1:=by
    refine aFw.mpr fun x hx=> ?_
    have:=(blq.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact blq.mpr fun x hx=>⟨bk3.mp h₁ x hx,(Raw.af6 d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
section
def bmL(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(a w z q₀ J₀ L₀ d n:ℕ):Submodule k (ahI k) where
 carrier:={F | F∈atj k a w z q₀ J₀ L₀ d n∧aKr pin msg μ H F}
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
theorem bmH:F∈bmL pin msg μ H a w z q₀ J₀ L₀ d n↔
  F∈atj k a w z q₀ J₀ L₀ d n∧aKr pin msg μ H F:=Iff.rfl
theorem bmN:bmL pin msg μ H a w z q₀ J₀ L₀ d n≤atj k a w z q₀ J₀ L₀ d n:=
 fun _ hf=>hf.1
instance bmG:Module.Finite k (bmL pin msg μ H a w z q₀ J₀ L₀ d n):=
 Submodule.finiteDimensional_of_le bmN
end
end aaa.adH.Tilt.Four
end
end
end BevelReserve
section BevelPile
section
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def count(a w z q₀ J₀ L₀:ℕ):=(tiles a w z q₀ J₀ L₀).card
def bgs(k:Type)[Field k](l a w z q₀ J₀ L₀:ℕ):=aab.ahN l (frame k a w z q₀ J₀ L₀)
def stack(k:Type)[Field k](l a w z q₀ J₀ L₀ h:ℕ):=aab.ahN l (atj k a w z q₀ J₀ L₀ 0 h)
theorem bk1:P∈bgs k l a w z q₀ J₀ L₀↔P.natDegree≤l∧ ∀i,P.coeff i∈frame k a w z q₀ J₀ L₀:=
 ag5
theorem bk2:P∈stack k l a w z q₀ J₀ L₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈atj k a w z q₀ J₀ L₀ 0 h:=
 ag5
theorem blm:stack k l a w z q₀ J₀ L₀ h≤bgs k l a w z q₀ J₀ L₀:=afg le_rfl bgv
theorem blp:atj k a w z q₀ J₀ L₀ d n≤adI.awu k a w w d n:=by
 intro F hf
 refine aag.bld (q₀:=q₀) (z:=z) (aG7.mpr fun x hx=>⟨?_,(aG7.mp hf x hx).2⟩)
 exact(mem_filter.mp (aG7.mp hf x hx).1).1
theorem bll:stack k l a w z q₀ J₀ L₀ h≤aBV k l a w h:=afg le_rfl blp
theorem bgt:bgs k l a w z q₀ J₀ L₀≤ahS k l a w:=
 afg le_rfl (fun _ hf=>(bgm.bio.mp (aag.bio.mp (Tilt.bio.mp (bio.mp hf).1).1).1).1)
instance bkZ:Module.Finite k (stack k l a w z q₀ J₀ L₀ h):=
 Submodule.finiteDimensional_of_le bll
theorem blj(k:Type)[Field k](l a w z q₀ J₀ L₀ h:ℕ):
  finrank k (stack k l a w z q₀ J₀ L₀ h)=(l+1)*(h*count a w z q₀ J₀ L₀):=by
 rw[stack,ahO,bln,volume]
 simp[count,smul_eq_mul,mul_comm]
theorem bkO(ha:a≤b)(hs:L₀≤L₁):
  frame k a w z q₀ J₀ L₀≤frame k b w z q₀ J₀ L₁:=by
 intro F hF
 refine bk3.mpr fun x hx=> ?_
 have h:=bk3.mp hF x hx
 rw[afH] at h ⊢
 omega
theorem bli(hF:F∈frame k b u r r₀ J₁ L₁)(hP:P∈bgs k l a w z q₀ J₀ L₀):
  LC F*P∈bgs k l (b+a) (u+w) (r+z) (r₀+q₀) (J₁+J₀) (L₁+L₀):=by
 obtain⟨hd,h⟩:=bk1.mp hP
 refine bk1.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem blh(D:Polynomial k)(hP:P∈bgs k l a w z q₀ J₀ L₀):
  LC (cc D)*P∈bgs k l a w z q₀ J₀ L₀:=by
 have hc:cc D∈frame k 0 0 0 0 0 0:=bio.mpr ⟨Tilt.bio.mpr ⟨aag.bio.mpr ⟨aFK D,abo.const _⟩,abo.const _⟩,abo.const _⟩
 simpa only[zero_add] using bli hc hP
theorem thin(hh:0<h):
  F∈atj k a w z q₀ J₀ L₀ 0 h↔F∈frame k a w z q₀ J₀ L₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨bgv hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (blq.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact blq.mpr fun x hx=>⟨bk3.mp hF x hx,by simpa using hg x⟩
theorem bk4(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈frame k a w z q₀ J₀ L₀):aIU f F∈frame k a w z q₀ J₀ L₀:=by
 refine bk3.mpr fun x hx=>bk3.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[aIW f hf,notMem_support_iff.mp he,hf])
theorem bkQ(hD:0<D.natDegree)(hF:F∈frame k a w z q₀ J₀ L₀):
  ∃G∈atj k a w z q₀ J₀ L₀ 0 D.natDegree,∃R∈frame k a w z q₀ J₀ L₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨aIU (· % D) F,(thin hD).mpr ⟨bk4 _ hd hF,fun x=> ?_⟩,
  aIU (· / D) F,bk4 _ hq hF,?_⟩
 · rw[aIW _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,aIW _ hd,aIW _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem bkR(hD:0<D.natDegree)(hP:P∈bgs k l a w z q₀ J₀ L₀):
  ∃Q∈stack k l a w z q₀ J₀ L₀ D.natDegree,∃S∈bgs k l a w z q₀ J₀ L₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=bk1.mp hP
 have hp (i:Fin (l+1)):=bkQ hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):atj k a w z q₀ J₀ L₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):frame k a w z q₀ J₀ L₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[aHR v hi,aHR rows₀ hi]
   exact he ⟨i,hi⟩
 rw[aHQ v hi,aHQ rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end aaa.adH.Tilt.Four
end
end
end BevelPile
section BevelTangent
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bk0:xx 0∈frame k 1 0 0 0 0 1:=by
 refine bk3.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[afH,ad8,adW]
 simp[Finsupp.single_apply]
theorem bk7(hh:0<h)(hF:F∈atj k a w z q₀ J₀ L₀ 0 h):
  xx 0*F∈atj k (a+1) w z q₀ J₀ (L₀+1) 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product bk0 hb
 rw[mul_comm]
 exact Light.aJz hh hf _
theorem bkT(hh:0<h)(hF:xx 0*F∈atj k a w z q₀ J₀ L₀ 0 h):
  F∈atj k (a-1) w z q₀ J₀ (L₀-1) 0 h∧(a=0→F=0):=by
 have ht:=aab.aJm hh (blp hF)
 refine⟨blq.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(blq.mp hF _ hz).1
 rw[afH,adW] at he
 have hx':=(aGx.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨afH.mpr ⟨hy.1,hy.2.1,by omega,by omega,by omega,by rw[adW];omega⟩,hx'.2⟩
theorem blr(ha:a≤b)(hs:L₀≤L₁):atj k a w z q₀ J₀ L₀ 0 h≤atj k b w z q₀ J₀ L₁ 0 h:=by
 intro F hF
 refine blq.mpr fun x hx=>⟨?_,(blq.mp hF x hx).2⟩
 exact bk3.mp (bkO ha hs (bgv hF)) x hx
theorem bk9(hh:0<h)(hP:P∈stack k l a w z q₀ J₀ L₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ J₀ (L₀+1) h:=by
 obtain⟨hd,hc⟩:=bk2.mp hP
 refine bk2.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[aKh]
   omega
 rw[aKg]
 refine Submodule.sub_mem _ ?_ (bk7 hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact blr (Nat.le_succ _) (Nat.le_succ _) (hc i)
theorem bkU(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ J₀ L₀ h)(i:ℕ):
  P.coeff i∈atj k (a-1) w z q₀ J₀ (L₀-1) 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply bkT hh
  have he:=(bk2.mp hP).2 0
  rw[aKg,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply bkT hh
  have he:=(bk2.mp hP).2 (i+1)
  rw[aKg,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (blr (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ J₀ L₀ h):
  P∈stack k (l-1) (a-1) w z q₀ J₀ (L₀-1) h∧(a=0→ P=0):=by
 refine⟨bk2.mpr ⟨?_,fun i=>(bkU hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(bk2.mp hP).1
   rw[Polynomial.natDegree_mul (aKi _) he,aKh] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(bkU hh hP i).2 ha
theorem bk8(hh:0<h)(hP:P∈stack k l a w z q₀ J₀ L₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ J₀ (L₀+b) h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact bk9 hh ih
theorem bkV(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ J₀ L₀ h):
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
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (aKi k))
  exact hz (by omega)
def blf(k:Type)[Field k](l a w z q₀ J₀ L₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h else ⊥
theorem blg(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  stack k l a w z q₀ J₀ L₀ D.natDegree⊓aHD D b =
   (blf k l a w z q₀ J₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(aJ4 hD (bll hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=bkV hD hp
   rw[blf]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,aJb D b P⟩
 rw[blf] at hP
 split at hP
 · rename_i ha
   have hh:=bk8 hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end aaa.adH.Tilt.Four
end
end
end BevelTangent
section BevelDepth
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bjw(D:Polynomial k)(l a w z q₀ J₀ L₀ b:ℕ):=
 (bgs k l a w z q₀ J₀ L₀).map (aKk D b)
def bls(D:Polynomial k)(l a w z q₀ J₀ L₀ b:ℕ):=
 (stack k l a w z q₀ J₀ L₀ D.natDegree).map (aKk D b)
def bkW(D:Polynomial k)(l a w z q₀ J₀ L₀ b:ℕ):=
 (bgs k l a w z q₀ J₀ L₀).map (aJu D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  bjw D l a w z q₀ J₀ L₀ b=bls D l a w z q₀ J₀ L₀ b⊔bkW D l a w z q₀ J₀ L₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=bkR hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono blm) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,blh D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  Disjoint (bls D l a w z q₀ J₀ L₀ b) (bkW D l a w z q₀ J₀ L₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[aJR]
 apply aJV (Q:=Q) hD (bll hP)
 rw[←aJR,map_sub,he,sub_self]
instance blu:Module.Finite k (bls D l a w z q₀ J₀ L₀ b):=by
 unfold bls
 infer_instance
def aBj(l a w z q₀ J₀ L₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ J₀ (L₀-b) else 0
theorem bkX(hn:D≠0)(ih:Module.Finite k (bjw D l a w z q₀ J₀ L₀ b)):
  Module.Finite k (bkW D l a w z q₀ J₀ L₀ (b+1)):=by
 have hs:= @aJ7 k _ (ahJ k) _ _ (bgs k l a w z q₀ J₀ L₀) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem bkY(hn:D≠0)(l a w z q₀ J₀ L₀ b:ℕ):
  finrank k (bkW D l a w z q₀ J₀ L₀ (b+1))=finrank k (bjw D l a w z q₀ J₀ L₀ b):=by
 have hs:= @aJ8 k _ (ahJ k) _ _ (bgs k l a w z q₀ J₀ L₀) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 exact hp
theorem bkN(D:Polynomial k)(l a w z q₀ J₀ L₀:ℕ):bjw D l a w z q₀ J₀ L₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,aJR,aIF]
 exact Submodule.mem_top
theorem bkM(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  Module.Finite k (bjw D l a w z q₀ J₀ L₀ b):=by
 induction b with
 | zero=>rw[bkN];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (bkW D l a w z q₀ J₀ L₀ (b+1)):=
   bkX hn ih
  rw[decompose hD]
  exact finite_sup (bls D l a w z q₀ J₀ L₀ (b+1)) (bkW D l a w z q₀ J₀ L₀ (b+1)) blu ht
theorem blc(hD:0<D.natDegree)(l a w z q₀ J₀ L₀ b:ℕ):
  finrank k (bjw D l a w z q₀ J₀ L₀ (b+1))=
   finrank k (bls D l a w z q₀ J₀ L₀ (b+1))+finrank k (bjw D l a w z q₀ J₀ L₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=bkM hD l a w z q₀ J₀ L₀ b
 have ht:Module.Finite k (bkW D l a w z q₀ J₀ L₀ (b+1)):=
  bkX hn hi
 rw[decompose hD]
 have he:= @aJe k _ _ _ _ (bls D l a w z q₀ J₀ L₀ (b+1)) (bkW D l a w z q₀ J₀ L₀ (b+1))
  blu ht (disjoint hD l a w z q₀ J₀ L₀ (b+1))
 rw[he]
 exact congrArg (finrank k (bls D l a w z q₀ J₀ L₀ (b+1)) + ·) (bkY hn l a w z q₀ J₀ L₀ b)
theorem blv(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (bls D l a w z q₀ J₀ L₀ b)+D.natDegree*aBj l a w z q₀ J₀ L₀ b =
   D.natDegree*((l+1)*count a w z q₀ J₀ L₀):=by
 have hr:=aJt (M:=ahJ k) (stack k l a w z q₀ J₀ L₀ D.natDegree) (aHD D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (aKi k)) h
 rw[blg hD hl hs,ahM (k:=k) (M:=ahJ k) (N:=ahJ k) (blf k l a w z q₀ J₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,blj] at hr
 change finrank k (bls D l a w z q₀ J₀ L₀ b)+finrank k (blf k l a w z q₀ J₀ L₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[aBj,blf]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,blj];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem blb(hD:0<D.natDegree)(hb:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (bjw D l a w z q₀ J₀ L₀ b)+D.natDegree*(∑j∈range b,aBj l a w z q₀ J₀ L₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀ J₀ L₀)):=by
 induction b with
 | zero=>rw[bkN,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[blc hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   blv hD hb hs,ih (by omega)]
  ring
end aaa.adH.Tilt.Four
end
end
end BevelDepth
section BevelExact
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def degree(a w z p J₀ L₀:ℕ):= ∑x∈tiles a w z p J₀ L₀,x.degree
def depth(a w z p J₀ L₀:ℕ):= ∑x∈tiles a w z p J₀ L₀,(x 1+x 2+x 3)
def bjx(a w z p J₀ L₀:ℕ):= ∑x∈tiles a w z p J₀ L₀,(x 0+1).choose 2
def bk6(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def bkS(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem asC(v:ℕ)(x:Shape):bkS v (bk6 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):bk6 v (bkS v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem bkL(x:Shape)(v a w z p J₀ L₀:ℕ):
  bk6 v x∈tiles (a+v) w z p J₀ (L₀+v)↔x∈tiles a w z p J₀ L₀:=by
 rw[afH,afH,ad8,adW,ad8 x,adW x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p∧x 2+2*x 3≤J₀ ∧
  x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v)↔_
 omega
theorem bkP(hj:j<l)(hs:a≤L₀)(w z p:ℕ):
  aBj l a w z p J₀ L₀ (j+1)= ∑x∈tiles a w z p J₀ L₀,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,aBj]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (bk6 (j+1)) (bkS (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(bkL x (j+1) _ _ _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change bkS (j+1) x∈tiles (a-(j+1)) w z p J₀ (L₀-(j+1))
     rw[←bkL _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
     exact h
   · exact fun x _=>asC _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(tiles a w z p J₀ L₀).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(afH.mp hx).1
    rw[adW] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem bk5(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem blw(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  (∑j∈range b,aBj l a w z p J₀ L₀ (j+1))+bjx a w z p J₀ L₀+(l+1)*depth a w z p J₀ L₀ =
  (l+1)*degree a w z p J₀ L₀:=by
 have hh:(∑j∈range b,aBj l a w z p J₀ L₀ (j+1)) =
   ∑x∈tiles a w z p J₀ L₀,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=tiles a w z p J₀ L₀)]
  exact sum_congr rfl fun j hj=>bkP ((mem_range.mp hj).trans_le hb) hs w z p
 rw[hh,bjx,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(afH.mp hx).1
 rw[adW] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,bk5 (by omega),adW,←Nat.mul_add]
 ring
theorem bjf(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  finrank k (bjw D l a w z p J₀ L₀ b)+D.natDegree*((l+1)*degree a w z p J₀ L₀)=
  D.natDegree*((l+1)*(b*count a w z p J₀ L₀+depth a w z p J₀ L₀)+bjx a w z p J₀ L₀):=by
 rw[←blw ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,blb hD hb hs]
 ring
end aaa.adH.Tilt.Four
end
end
end BevelExact
section BevelStore
section
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bno(hF:F∈frame k a w z q₀ J₀ L₀):LC F∈bgs k 0 a w z q₀ J₀ L₀:=by
 refine bk1.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem bnr(hP:P∈bgs k l a w z q₀ J₀ L₀):P*LV∈bgs k (l+1) a w z q₀ J₀ L₀:=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 refine bk1.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem bnp(hP:P∈bgs k l a w z q₀ J₀ L₀)(A B:Polynomial k):
  P*line A B∈bgs k (l+1) a w z q₀ J₀ L₀:=by
 have h₁:=blh A (bnr hP)
 have h₂:=blh B hP
 rw[aab.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:bgs k l a w z q₀ J₀ L₀≤bgs k (l+1) a w z q₀ J₀ L₀:=afg (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem bnq(hP:P∈bgs k l a w z q₀ J₀ L₀)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈bgs k (l+i) a w z q₀ J₀ L₀:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact bnp ih A B
theorem bnn(hP:P∈bgs k l a w z q₀ J₀ L₀)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈bgs k l a w z q₀ J₀ L₀:=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 rw[aGN hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=bnq (bnq (bno (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem bic(A:ajz k)(P:ahJ k)(hp:P∈bgs k l a w z q₀ J₀ L₀):
  A.swap l P∈bgs k l a w z q₀ J₀ L₀:=
 bnn hp _ _ _ _
theorem bnm(a w z q₀ J₀ L₀ d n:ℕ):
  n*count a w z q₀ J₀ L₀≤volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem bnl(hn:d*a≤n)(w z q₀ J₀ L₀:ℕ):
  n*count a w z q₀ J₀ L₀=volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (afH.mp hx).1).trans hn)).symm
theorem bnw(hh:H∈frame k c u t₀ r₀ J₁ L₁)(hc:c≤a)(hu:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀)
  (hP:P∈bgs k l (a-c) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)):LC H*P∈bgs k l a w z q₀ J₀ L₀:=by
 have hx:=bli hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hx
def bnt(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(D:Polynomial k)
  (π:ahJ k →ₗ[k] ahJ k)(l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:ℕ):=
 aKs (k:=k) (M:=ahJ k) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (aab.ahN l (bmL pin msg μ H a w z q₀ J₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem bnk:P∈bnt pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n↔
  P∈aab.ahN l (bmL pin msg μ H a w z q₀ J₀ L₀ d n) ∧
   ∃S∈bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁),π P-LC H*S∈aHD D a:=by
 unfold bnt
 exact aKE (M:=ahJ k) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (aab.ahN l (bmL pin msg μ H a w z q₀ J₀ L₀ d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem bgw:bnt pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n≤aab.ahN l (atj k a w z q₀ J₀ L₀ d n):=
 fun _ hp=>afg le_rfl bmN (bnk.mp hp).1
theorem bgx:bnt pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n≤aKo pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=bnk.mp hp
 refine aKC.mpr ⟨afg le_rfl ?_ hP,S,bgt hS,he⟩
 intro F hF
 exact⟨blp hF.1,hF.2⟩
instance bnu:Module.Finite k (bnt pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k) bgx
theorem bnv(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hJ:J₁≤J₀)(hL:L₁≤L₀)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
  (hp:∀P∈bgs k l a w z q₀ J₀ L₀,π P∈bgs k l a w z q₀ J₀ L₀)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (bmL pin msg μ H a w z q₀ J₀ L₀ d n)+
    finrank k (bjw D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) a) ≤
   finrank k (bjw D l a w z q₀ J₀ L₀ a)+finrank k (bnt pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=by
 have hs:= @aKt k _ (ahJ k) _ _ (bgs k l a w z q₀ J₀ L₀) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (aab.ahN l (bmL pin msg μ H a w z q₀ J₀ L₀ d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (bkM hD l a w z q₀ J₀ L₀ a) (ahP (l:=l) (V:=bmL pin msg μ H a w z q₀ J₀ L₀ d n))
 have h₃:=h₂ (fun P hP=>hp P (afg le_rfl (bmN.trans bgv) hP))
 have h₄:=h₃ (fun P hP=>bnw ht ha hw hz hr hJ hL hP)
 have h₅:=h₄ (fun P=>aJQ (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←ahO]
 exact h₅
end aaa.adH.Tilt.Four
end
end
end BevelStore
section BevelCash
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bip(l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h:ℕ):=
 (l+1)*(n*count a w z q₀ J₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+
  h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))+h*bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
def biq(l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c:ℕ):=
 (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree a w z q₀ J₀ L₀+h*depth a w z q₀ J₀ L₀+262144*δ+c)+h*bjx a w z q₀ J₀ L₀
theorem bns{L:ℕ}(hn:L+131071*(a-b)≤n)(w z q₀ J₀ L₀ h:ℕ):
  (n+h*a)*count (a-b) w z q₀ J₀ L₀ =
   volume (a-b) w z q₀ J₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ J₀ L₀+L*count (a-b) w z q₀ J₀ L₀:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←bnl he,←add_mul,Nat.sub_add_cancel (by omega)]
end aaa.adH.Tilt.Four
end
end
end BevelCash
noncomputable section
namespace aaa.adH.Tilt.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def hNp{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree hNn F
theorem bGM(hf:F≠0)(hg:G≠0):hNp (F*G)=hNp F+hNp G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:ahI k):hNp (φ T)=hNp T:=by
  unfold hNp weightedTotalDegree φ
  rw[ahK]
 rw[←he,map_mul,hNp,aia _ (ajp hf) (ajp hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem bgr:F∈frame k a w z q₀ J₀ L₀↔
  F.totalDegree≤a∧Raw.index F≤w∧bgm.bgp F≤z∧aeA F≤q₀∧hNp F≤J₀∧aTw F≤L₀:=by
 rw[bio,Tilt.bio,aag.bio,bgm.bmT,aeA,hNp,aTw]
 simp only[weightedTotalDegree,Finset.sup_le_iff,abo]
 tauto
theorem vej(he:bgm.bgp H=2)(hp:aeA H=2):hNp H=4:=by
 have hu:hNp H≤4:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight aag.tag x≤aeA H:=le_sup (f:=Finsupp.weight aag.tag) hx
  rw[hNo]
  rw[aag.aem] at ht
  omega
 have hl:bgm.bgp H≤hNp H/2:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight hNn x≤hNp H:=le_sup (f:=Finsupp.weight hNn) hx
  rw[bgm.aem]
  rw[hNo] at ht
  omega
 omega
def bmX(H:ahI k)(a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:ℕ):=
 (atj k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance bmZ:Module.Finite k (bmX H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=by
 unfold bmX
 infer_instance
theorem bmY(H:ahI k)(a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:ℕ):
  finrank k (bmX H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) ≤
   volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-altitude d H):=by
 rw[←bln k]
 exact Submodule.finrank_map_le ..
theorem bmV(ht:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hp:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hjt:hNp H=J₁)(hsl:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hF:F∈atj k a w z q₀ J₀ L₀ d n)(hd:H∣F):
  F∈bmX H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (blq.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(bmS hn).mp hF
 rw[bgr,totalDegree_mul_of_isDomain h₁ h₂,aGc h₁ h₂,
  bgm.bmU,degreeOf_mul_eq h₁ h₂,←bgm.bmU H,←bgm.bmU G,pair_mul h₁ h₂,bGM h₁ h₂,bm0 h₁ h₂] at hb
 rw[aFy h₁ h₂] at hh
 have⟨hv,hq⟩:=bh5 G
 have hs:=(aTr G).2
 refine⟨G,(bmS (by omega)).mpr ⟨bgr.mpr ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (ahJ k)}
theorem bmW(htop:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hp₀:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hjt:hNp H=J₁)(hsl:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤aab.ahN l (atj k a w z q₀ J₀ L₀ d n))
  (hh:∀P∈aab.axa V H l a w d n r,LC H∣P):
  finrank k (aab.axa V H l a w d n r)≤(l+1)*volume (a-H.totalDegree)
   (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H):=by
 have he:aab.axa V H l a w d n r≤aab.ahN l (bmX H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=ag5.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact ag5.mpr ⟨hd,fun i=>bmV htop hp₀ hjt hsl (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=ahJ k) he).trans ?_
 rw[ahO]
 exact Nat.mul_le_mul_left _ (bmY ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{ajC bdr:ℕ→ℕ}
theorem bgu[Module.Finite k V](hz:faithful H E ρ)(htop:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hp₀:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hjt:hNp H=J₁)(hsl:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤aab.ahN l (atj k a w z q₀ J₀ L₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*ajC t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),ajC t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
   (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈aKz E ρ (aab.axa V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (aKz E ρ (aab.axa V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈aab.axa V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>aLq hz (hx w le_rfl _ (aKv hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*ajC t) bdr r≤(l+1)*c:=by
  apply(aKu ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤aGB k l a w d n:=hv.trans (afg le_rfl blp)
 have hb:=aKJ (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (aav:=due w (fun t=>(l+1)*ajC t) bdr) (m:=bdr w) hz
  (fun r _=>aKB h₀ hc hf hm hV hr r)
 rw[aKN hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (bmW htop hp₀ hjt hsl hv hs)))
end
section
variable{a b c d w u z p J₀ L s m g h e n Y₀:ℕ}
variable{x:Shape}
theorem vdY{R:ℕ}(f:ℕ→ℕ→ℕ)(ha:w≤a)(hl:2*w≤L):
  (∑x∈tiles a w z p R L,f x.degree (x 1+x 2+x 3)) =
   ∑g∈range (w+1),
    ∑j∈range (bhE z (min g p) (min R (w-g))+1),
     ∑_i∈range (gcv (min g p) (min R (w-g)) j+1),
      ∑k∈range (nx4 a L g+1),f (k+g) g:=by
 have e:(∑x∈tiles a w z p R L,f x.degree (x 1+x 2+x 3)) =
   ∑x∈nx3 a w z p R L,f (x.2.2.2+x.1) x.1:=by
  refine sum_bij' (fun x _=>indexOf x) (fun x _=>nx7 x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw[afH,ad8,adW] at hx
    simp only[indexOf,nx3,mem_sigma,mem_range,bhE,gcv,nx4]
    omega
  · rintro ⟨g,j,i,k⟩ hx
    simp only[nx3,mem_sigma,mem_range,bhE,gcv,nx4] at hx
    rw[afH,ad8,adW]
    change k+(g-i-j)+i+j≤a∧(g-i-j)+2*i+3*j≤w∧j≤z∧i+j≤p ∧
     i+2*j≤R∧k+(g-i-j)+i+j+((g-i-j)+i+j)≤L
    omega
  · intro x hx
    ext i
    fin_cases i
    · rfl
    · change x 1+x 2+x 3-x 2-x 3=x 1
      omega
    · rfl
    · rfl
  · rintro ⟨g,j,i,k⟩ hx
    simp only[nx3,mem_sigma,mem_range,bhE,gcv,nx4] at hx
    change (⟨g-i-j+i+j,j,i,k⟩:Indices)=_
    rw[show g-i-j+i+j=g by omega]
  intro x hx
  rw[adW]
  change f (x 0+x 1+x 2+x 3) (x 1+x 2+x 3)=f (x 0+(x 1+x 2+x 3)) (x 1+x 2+x 3)
  simp only[add_assoc]
 rw[e]
 simp only[nx3,sum_sigma]
def gcP(a w z p J₀ c d h e g:ℕ):=
 let s:=a-g
 multiplicity z (min g p) (min J₀ (w-g)) *
  ((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6))
theorem vdX(s g c d h e:ℕ):
  ∑i∈range (s+1),item c d h e (i+g) g =
   (s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6):=by
 have hs:(∑i∈range (s+1),i)=s*(s+1)/2:=by
  have h₁:=sum_range_id_mul_two (s+1)
  rw[Nat.add_sub_cancel,mul_comm (s+1)] at h₁
  omega
 have hw:(∑i∈range (s+1),(i+1).choose 2)=s*(s+1)*(s+2)/6:=by
  suffices (∑i∈range (s+1),(i+1).choose 2)*6=s*(s+1)*(s+2) by omega
  clear hs
  induction s with
  | zero=>simp
  | succ s ih=>
   rw[sum_range_succ,add_mul,ih]
   have he:=bkz (s+1)
   push_cast at he
   have hz:2*((s+1+1).choose 2)=(s+1)*(s+1+1):=by exact_mod_cast he
   rw[show(s+1+1).choose 2*6=2*((s+1+1).choose 2)*3 by ring,hz]
   ring
 simp only[item,Nat.add_sub_cancel,mul_add,sum_add_distrib,←mul_sum,hs,hw,sum_const,
  card_range,nsmul_eq_mul,Nat.cast_id]
 rw[←mul_sum,hs]
 ring
def full(a w z p J₀ c d h e:ℕ):=
 rectangle (gcP a w z p J₀ c d h e) (w+1) 256
theorem vd6(hw:w≤a)(z p J₀ c d h e:ℕ):
  full a w z p J₀ c d h e =
   ∑x∈awu a w z p J₀,item c d h e x.degree (x 1+x 2+x 3):=by
 rw[full,gcE,←vd7,vdY _ hw (by omega)]
 refine sum_congr rfl fun g hg=> ?_
 have hs:nx4 a (2*a) g=a-g:=by
  rw[mem_range] at hg
  unfold nx4
  omega
 simp only[gcP,hs,vdX,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
 rw[←sum_mul,ahu]
/-- Every slope deletion already meets the fourth cap. -/
theorem nHg(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀)(f:ℕ→ℕ→ℕ):
  (∑x∈awu a w z p J₀,f x.degree (x 1+x 2+x 3)) =
   (∑x∈tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3))+bjA a w (a+w-L) f:=by
 have he:=bjt hf f
 rw[←adH.bjB a w z p L] at he
 have hi:(∑x∈awu a w z p J₀,f x.degree (x 1+x 2+x 3)) +
   (∑x∈adH.tiles a w z p L,f x.degree (x 1+x 2+x 3)) =
   (∑x∈tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) +
   ∑x∈bgQ.ayn a w z p,f x.degree (x 1+x 2+x 3):=by
  rw[awu,adH.tiles,tiles,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  obtain⟨ha,hw,_⟩:=bgQ.inside.mp hx
  rw[ad8] at hw
  simp only[aei]
  split_ifs<;>omega
 omega
def value(a w z p J₀ L c d h e:ℕ):=full a w z p J₀ c d h e-bjp a w (a+w-L) c d h e
theorem hGB(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀)(c d h e:ℕ):
  value a w z p J₀ L c d h e =
   ∑x∈tiles a w z p J₀ L,item c d h e x.degree (x 1+x 2+x 3):=by
 have ha:=hf.aTs
 rw[value,vd6 (by omega),bjq hf.aTs hf.narrow,nHg hf hj,Nat.add_sub_cancel]
theorem vd0(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  count a w z p J₀ L=value a w z p J₀ L 1 0 0 0:=by
 rw[hGB hf hj]
 simp only[count,item,zero_mul,zero_add,one_mul,add_zero,adH.bjr,sum_const,smul_eq_mul,mul_one]
theorem vd1(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  degree a w z p J₀ L=value a w z p J₀ L 0 1 0 0:=by
 rw[hGB hf hj]
 simp only[degree,item,zero_mul,zero_add,one_mul,add_zero,adH.bjr,sum_const,smul_eq_mul,mul_one]
theorem ggv(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  depth a w z p J₀ L=value a w z p J₀ L 0 0 1 0:=by
 rw[hGB hf hj]
 simp only[depth,item,zero_mul,zero_add,one_mul,add_zero,adH.bjr,sum_const,smul_eq_mul,mul_one]
theorem ved(hf:Fit a w z p (a+w-L))(hj:a+w-L≤J₀):
  bjx a w z p J₀ L=value a w z p J₀ L 0 0 0 1:=by
 rw[hGB hf hj]
 simp only[bjx,item,zero_mul,zero_add,one_mul,add_zero,adH.bjr,sum_const,smul_eq_mul,mul_one]
end
end aaa.adH.Tilt.Four
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hM7
section
open aaa.adH.Tilt aaa.adH.Tilt.Four
open aaa.adI aaa.adH aaa.aab MvPolynomial Finset Module
open abk.Geometry abk.agR
open aeP Raw aae
open scoped Classical
local notation "Coord" => Fin 4
structure hM8 where
 degree:ℕ
 index:ℕ
 arP:ℕ
 pair:ℕ
 slope:ℕ
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:hM8}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}
def hM8.hNa(A:hM8)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧bgm.bgp F≤A.arP ∧
  aeA F≤A.pair∧hNp F≤A.slope
def hM8.residual(A:hM8)(H:MvPolynomial Coord E):hM8:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.arP-bgm.bgp H,
  A.pair-aeA H,A.slope-hNp H⟩
def hM8.cells(A:hM8):=
 awu A.degree A.index A.arP A.pair A.slope
def aha(A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)
def box(E:Type)[Field E](A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(aha A ω r):Set Shape)
theorem a8c:x∈aha A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight bgm.tag x≤A.arP ∧
  Finsupp.weight aag.tag x≤A.pair∧Finsupp.weight hNn x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[aha,mem_filter,hM8.cells,Tilt.awu,mem_filter,bgQ.inside,bgm.aem,aag.aem,hNo,ad8]
 omega
theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈aha A ω r:=
 mem_restrictSupport_iff E
theorem bfC(hn:F≠0):
  F∈box E A ω r↔A.hNa F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(a8c.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(a8c.mp (h x hx)).2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
 exact a8c.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ bgm.tag F _ hx).trans hz,(agZ aag.tag F _ hx).trans hp,
  (agZ hNn F _ hx).trans hs,(agZ ω F _ hx).trans_lt ht⟩
theorem aFB(E:Type)[Field E](A:hM8)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩
instance ftn:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem hNf(E:Type)[Field E](A:hM8)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(aha A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap
instance ah6:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance
theorem hNe(hh:H≠0)(ha:A.hNa H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[bfC (mul_ne_zero hh he),bfC he]
 unfold hM8.hNa hM8.residual at *
 simp only at *
 unfold idx bgm.bgp aeA hNp at *
 rw[totalDegree_mul_of_isDomain hh he,aia _ hh he,aia _ hh he,
  aia _ hh he,aia _ hh he,aia _ hh he]
 omega
theorem hNc(hp:principal φ H)(hh:H≠0)(ha:A.hNa H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(hNe hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(hNe hh ha).mpr hG,dvd_mul_right _ G⟩
theorem hNj(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(r:ℕ):
  finrank E (view φ A ω r)+(aha (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (aha A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hNc hp hh ha,ahM _ hx,
  hNf,hNf] at hg
 exact hg
def row(A:hM8)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)
theorem ahY(A:hM8)(ω:Coord→ℕ)(q t:ℕ):
  (aha A ω (t+1-q)).card=(aha A ω (t-q)).card+(row A ω q t).card:=by
 have he:aha A ω (t+1-q)=aha A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,aha,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem ah8(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (aFB E A ω hrs)
theorem ah9(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((bfC he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _
def increment(A B:hM8)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card
theorem ah7(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (ah8 φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=hNj (ω:=ω) hp hh ha t
 have h₂:=hNj (ω:=ω) hp hh ha (t+1)
 have he:=ahY A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 unfold increment
 omega
theorem hNl(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (ah8 φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=hNj (ω:=ω) hp hh ha t
 have h₂:=hNj (ω:=ω) hp hh ha (t+1)
 have he:=ahY A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 omega
def afq(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ)(t:ℕ):=
 aab.ahN l (view φ A ω t)
theorem ahW(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ):
  Monotone (afq φ l A ω):=fun _ _ ht=>afg le_rfl (ah8 φ A ω ht)
theorem ahX(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ):
  afq φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afq,ah9] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance ahU {l:ℕ}:Module.Finite E (afq φ l A ω t):=ahP
theorem ahV(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(l t:ℕ):
  finrank E (afq φ l A ω (t+1))=finrank E (afq φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[afq,afq,ahO,ahO,ah7 hp hh ha t,mul_add]
variable{a w z p R q b u l i j r₀ L₀:ℕ}
theorem abi{t:ℕ}:
  afq φ l ⟨a,w,z,p,R⟩ aab.scale t≤aag.afr φ l a w z p 3 t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine aag.afD.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 refine aag.afB.mpr ⟨ha,hw,(bgm.aem x).symm.le.trans hz,
  (aag.aem x).symm.le.trans hp,?_⟩
 change aab.tail x<t at ht
 rw[aag.fR0]
 rw[aab.aen] at ht
 exact ht
theorem agv{t:ℕ}:
  afq φ l ⟨a,w,z,p,R⟩ aab.scale t≤aab.afq φ l a w t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine aab.afC.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 exact aab.afA.mpr ⟨ha,hw,ht⟩
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem hNb(H:ahI k):hNp (toE H)=hNp H:=by
 unfold hNp weightedTotalDegree
 rw[ahK]
theorem hNh{P:ahJ k}(φ:MvPolynomial Coord E →ₐ[E] L)
  (hP:P∈Four.bgs k l a w z p R L₀):
  aab.project k φ P∈afq φ l ⟨a,w,z,p,R⟩ aab.scale (w+1):=by
 obtain⟨hd,hf⟩:=Four.bk1.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨hv,hR,_⟩:=mem_filter.mp (Four.bk3.mp (hf i) _ hx)
 refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
 have hw:=(bgQ.inside.mp hv).2.1
 change aab.tail x<w+1
 rw[aab.aen]
 rw[ad8] at hw
 omega
def number(a w z p R q t:ℕ):=
 if q≤t∧t≤q+2*R then aag.bhS a w (min z (2*R-(t-q))) p (t-q) else 0
theorem aA1(ha:w≤a)(z p R q t:ℕ):
  (row ⟨a,w,z,p,R⟩ aab.scale q t).card=number a w z p R q t:=by
 unfold number
 split
 next hc=>
  have he:row ⟨a,w,z,p,R⟩ aab.scale q t =
    aag.fwc a w (min z (2*R-(t-q))) p 3 q t:=by
   ext x
   simp only[row,hM8.cells,Tilt.awu,aag.fwc,mem_filter,bgQ.inside,
    aag.fR0,show(3:ℕ)≠2 by decide,ite_false]
   change (_∧aab.tail x+q=t)↔_
   rw[aab.aen]
   omega
  rw[he,aag.volume_eq ha (Or.inr rfl),aag.volume,if_pos hc.1,
   if_neg (by decide:¬ (3:ℕ)=2)]
 next hc=>
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain⟨hx',ht⟩:=mem_filter.mp hx
  have hr:x 2+2*x 3≤R:=(mem_filter.mp hx').2
  change aab.tail x+q=t at ht
  rw[aab.aen] at ht
  omega
end
section
open Finset aap aag
variable{a b c d e h i j k l m n p q r s t u v w x y z R:ℕ}
def hNk(a w z p R q t:ℕ):ℤ:=6*(number a w z p R q t:ℤ)
def hKM(a w z p R:ℕ):=w≤a∧R=2*z∧3*z≤2*p∧p≤R∧2*R≤w
def gate(z p R q i j:ℕ):=
 decide (j≤q∨q+R+p< i∨(q≤ i∧j≤q+R+p+1 ∧
  (j≤q+3*z+1∨(q+3*z≤ i∧j≤q+2*p+1)∨q+2*p≤ i)))
theorem hNq(hs:q+R+p<t):hNk a w z p R q t=0:=by
 unfold hNk number
 split
 · have he:aag.length (min z (2*R-(t-q))) p (t-q)=0:=by
    unfold aag.length aag.start
    omega
   simp[aag.bhS,he]
 simp
theorem hNg(hr:R=2*z)(hz:3*z≤2*p)(ht:t≤3*z):
  aag.length (min z (2*R-t)) p t=(t/3+2-t%2)/2:=by
 unfold aag.length aag.start
 rw[min_eq_right (by omega:t/3≤min z (2*R-t)),max_eq_left (by omega)]
theorem hNm(hr:R=2*z)(ht:3*z≤t)(hp:t≤2*p):
  aag.length (min z (2*R-t)) p t=(2*R-t+2-t%2)/2:=by
 unfold aag.length aag.start
 rw[min_eq_right (by omega:2*R-t≤z),min_eq_left (by omega),max_eq_left (by omega)]
theorem hNi(hr:R=2*z)(hz:3*z≤2*p)(ht:2*p≤t)(he:t≤R+p):
  aag.length (min z (2*R-t)) p t=R+p+1-t:=by
 unfold aag.length aag.start
 rw[min_eq_right (by omega:2*R-t≤z),min_eq_left (by omega),max_eq_right (by omega)]
 omega
theorem phase(ha:hKM a w z p R)(hc:gate z p R q i j=true):
  Series (hNk a w z p R q) 6 i j:=by
 obtain⟨hw,hr₀,hz,hp,hR⟩:=ha
 intro r hr
 let n:=many (j-i) 6 r
 have aL8 (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(adG (by decide:0<6) hr).mp hk
  omega
 rw[gate,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,hs⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=aL8 k hk
   simp[hNk,number,show ¬ q≤ i+r+6*k by omega]
 · exact Cubic.zero fun k _=>hNq (by omega)
 let f:=fun k=>i+r+6*k-q
 have A:bhA n (fun k=>w+1-f k):=by
  refine⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk=> ?_⟩
  have:=aL8 k hk
  dsimp only[f]
  omega
 have L:bhA n (fun k=>aag.length (min z (2*R-f k)) p (f k)):=by
  rcases hs with h|⟨h,g⟩|h
  · refine⟨↑(aag.length (min z (2*R-(i+r-q))) p (i+r-q)),1,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    rw[hNg hr₀ hz (by omega),hNg hr₀ hz (by omega)]
    omega
  · refine⟨↑(aag.length (min z (2*R-(i+r-q))) p (i+r-q)),-3,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    rw[hNm hr₀ (by omega) (by omega),hNm hr₀ (by omega) (by omega)]
    omega
  · refine⟨↑(aag.length (min z (2*R-(i+r-q))) p (i+r-q)),-6,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    rw[hNi hr₀ hz (by omega) (by omega),hNi hr₀ hz (by omega) (by omega)]
    omega
 have S:bhA n (fun k=>aag.start p (f k)):=by
  by_cases h:j≤q+2*p+1
  · refine⟨↑((i+r-q)%2),0,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f,aag.start]
    omega
  refine⟨↑(i+r-q-2*p),6,fun k hk=> ?_⟩
  dsimp only[f,aag.start]
  omega
 have F:bhA n (fun k=>2*a+1+aag.start p (f k)+aag.length (min z (2*R-f k)) p (f k)-w):=by
  obtain⟨s,t,hs⟩:=S
  obtain⟨l,m,hl⟩:=L
  refine⟨2*a+1+s+l-w,t+m,fun k hk=> ?_⟩
  dsimp only
  rw[Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
  push_cast
  ring
 refine(A.triple L F).congr fun k hk=> ?_
 have ht:=aL8 k hk
 dsimp only[hNk,number,f]
 rw[if_pos (by omega:q≤ i+r+6*k∧i+r+6*k≤q+2*R)]
 have he:=congrArg (fun m:ℕ=>(m:ℤ)) (bhL hw (min z (2*R-(i+r+6*k-q))) p (i+r+6*k-q))
 simp only[Nat.cast_mul,Nat.cast_ofNat] at he
 linear_combination 3*he
def edges(z p R q:ℕ):=[q,q+3*z+1,q+2*p+1,q+R+p+1]
def aXv(a w z p R b u r q:ℕ):bl7 where
 eval:=fun t=>hNk a w z p R 0 t-hNk (a-b) (w-u) (z-2) (p-r) (R-4) q t
 abb:=6
 valid:=fun i j=>gate z p R 0 i j && gate (z-2) (p-r) (R-4) q i j
 breaks:=hM9.sorted (edges z p R 0 ++ edges (z-2) (p-r) (R-4) q)
theorem sound(ha:hKM a w z p R)(hb:hKM (a-b) (w-u) (z-2) (p-r) (R-4))
  (h:∀t,(row ⟨a-b,w-u,z-2,p-r,R-4⟩ aab.scale q t).card ≤
   (row ⟨a,w,z,p,R⟩ aab.scale 0 t).card):
  (aXv a w z p R b u r q).Sound
   (increment ⟨a,w,z,p,R⟩ ⟨a-b,w-u,z-2,p-r,R-4⟩ aab.scale q):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   rw[increment,Nat.cast_sub (h t)]
   simp only[aXv,aA1 ha.1,aA1 hb.1,hNk,mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha hj.1).sub (phase hb hj.2)
end
end aaa.hM7
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt
open Finset aaa.aap
variable{a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀:ℕ}
def gcD(z h s:ℕ):=min (bhE z h s+1) (s+1-h)
def gcJ(h s l r:ℤ):=
 2*(h+1)*r+r*(r-1)+2*(s+1)*(l+1-r)-2*l*(l+1)
theorem gcw(z h s:ℕ):
  2*(multiplicity z h s:ℤ)=gcJ h s (bhE z h s) (gcD z h s):=by
 let l:=bhE z h s
 let r:=min (l+1) (s+1-h)
 let v (j:ℕ):=gcv h s j+1
 let m:= ∑j∈range (l+1),v j
 have hr:r≤l+1:=min_le_left ..
 have d4m (j:ℕ) (hj:j∈range (l+1)):
   v j+2*j+(if j<r then s+1 else 0)=s+1+(if j<r then h+1+j else 0):=by
  rw[mem_range] at hj
  unfold v gcv r l bhE at *
  split<;>omega
 have e:=sum_congr (s₁:=range (l+1)) rfl d4m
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
 rw[←ahu]
 change 2*(m:ℤ)=gcJ h s l r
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
 unfold gcJ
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
def gcK(s g c d h e:ℤ):=
 6*(s+1)*(c+d*g+h*g)+3*d*(s*(s+1))+e*(s*(s+1)*(s+2))
theorem gcy(s g c d h e:ℕ):
  6*(↑((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6)):ℤ) =
   gcK s g c d h e:=by
 obtain⟨f,g'⟩:=divisors s
 zify at f g'
 push_cast
 unfold gcK
 linear_combination 3*(d:ℤ)*f+(e:ℤ)*g'
namespace Four
def token(a w z p R c d h e g:ℕ):=12*(gcP a w z p R c d h e g:ℤ)
theorem gcL(a w z p R c d h e g:ℕ):
  let x:=min g p
  let y:=min R (w-g)
  token a w z p R c d h e g =
   gcJ x y (bhE z x y) (gcD z x y)*gcK (a-g:ℕ) g c d h e:=by
 dsimp only[token,gcP]
 rw[←gcw,←gcy,Nat.cast_mul]
 ring
theorem gcM{f:ℕ→ℕ}
  (hg:bhA n f)(hs:bhA n (fun k=>a-f k))
  (hx:bhA n (fun k=>min (f k) p))
  (hy:bhA n (fun k=>min R (w-f k)))
  (hl:bhA n (fun k=>bhE z (min (f k) p) (min R (w-f k))))
  (hr:bhA n (fun k=>gcD z (min (f k) p) (min R (w-f k))))
  (c d h e:ℕ):gcs n 5 (fun k=>token a w z p R c d h e (f k)):=by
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
 exact gcL ..
def Regular(a w z p R:ℕ):=w≤a∧R=2*z∧z≤p∧p≤R∧2*R≤w
def fRz(w z p R i j:ℕ):=
 j≤z∨(z≤ i∧j≤p)∨(p≤ i∧j≤w-R) ∨
  (w-R≤ i∧j≤w+1-p)∨w+1-p≤ i
theorem aha(h₀:Regular a w z p R)(h₁:fRz w z p R i j)(h₂:j≤w+1)
  (c d h e:ℕ):
  gct (token a w z p R c d h e) i j =
   720*∑t∈Ico i j,token a w z p R c d h e t:=by
 apply gcu
 intro r hr
 have aL8 (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(adG (by decide:0<2) hr).mp hk
  omega
 rcases h₀ with ⟨ha,hR,hp,hp',hw⟩
 refine gcM ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
 · exact⟨↑(i+r),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(a-(i+r)),-2,fun k hk=> ?_⟩
   have:=aL8 k hk
   dsimp only
   omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(bhE z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(bhE z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(bhE z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(bhE z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(bhE z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(gcD z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(gcD z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(gcD z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(gcD z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
   · refine⟨↑(gcD z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only[gcD,bhE]
     omega
def gcB(a w z p R c d h e:ℕ):=
 let f:=token a w z p R c d h e
 (gct f 0 z+gct f z p+gct f p (w-R) +
  gct f (w-R) (w+1-p)+gct f (w+1-p) (w+1)).toNat/8640
theorem gcC(h₀:Regular a w z p R)(c d h e:ℕ):
  gcB a w z p R c d h e=full a w z p R c d h e:=by
 obtain⟨ha,hR,hp,hp',hw⟩:=h₀
 have hs:=fun {i j} (hx:fRz w z p R i j) (hy:j≤w+1)=>
  aha (show Regular a w z p R from ⟨ha,hR,hp,hp',hw⟩) hx hy c d h e
 dsimp only[gcB]
 rw[hs (i:=0) (j:=z) (Or.inl le_rfl) (by omega),
  hs (i:=z) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by omega),
  hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by omega),
  hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by omega),
  hs (i:=w+1-p) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) le_rfl]
 repeat rw[←mul_add,sum_Ico_consecutive _ (by omega) (by omega)]
 rw[←range_eq_Ico,full,gcE]
 simp only[token,←mul_sum,←Nat.cast_sum]
 omega
end Four
def gcG(m G B Z₀ j:ℕ):=
 gcF m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem gcH{f:ℕ→ℕ}(hd:bhA n (fun k=>G+f k))
  (hx:bhA n (fun k=>B-f k))
  (hn:bhA n (fun k=>min ((B-f k)/2) (Z₀-f k)+1))(m:ℕ):
  gcs n 5 (fun k=>gcG m G B Z₀ (f k)):=by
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
theorem gcI(hh:j≤ min B Z₀+1)
  (hc:j≤2*Z₀+2-B∨2*Z₀+2-B≤ i)(m G:ℕ):
  gct (gcG m G B Z₀) i j =
   720*∑t∈Ico i j,gcG m G B Z₀ t:=by
 apply gcu
 intro r hr
 have aL8 (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(adG (by decide:0<2) hr).mp hk
  omega
 refine gcH ?_ ?_ ?_ _
 · exact⟨↑(G+(i+r)),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(B-(i+r)),-2,fun k hk=> ?_⟩
   have:=aL8 k hk
   dsimp only
   omega
 · rcases hc with hc|hc
   · refine⟨↑((B-(i+r))/2+1),-1,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only
     omega
   · refine⟨↑(Z₀-(i+r)+1),-2,fun k hk=> ?_⟩
     have:=aL8 k hk
     dsimp only
     omega
def gcz(w z p R m:ℕ):=
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=gcG m (R+1-z) B Z₀
 (gct f 0 l+gct f l n)/720
theorem gcO(m G B Z₀ n:ℕ):
  gcN m G B Z₀ n= ∑j∈range n,gcG m G B Z₀ j:=by
 induction n with
 | zero=>simp[gcN]
 | succ n ih=>rw[gcN,ih,sum_range_succ];rfl
theorem gcA(w z p R m:ℕ):gcz w z p R m=gcx w z p R m:=by
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=gcG m (R+1-z) B Z₀
 change (gct f 0 l+gct f l n)/720=gcN m (R+1-z) B Z₀ n
 have h:l≤n:=min_le_left ..
 rw[gcI (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
  gcI (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;omega),←mul_add,
  sum_Ico_consecutive _ (by omega) h,←range_eq_Ico,gcO]
 omega
end aaa.adH.Tilt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.Four
variable{χ:bdX}{ξ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
section
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure hPh(χ:bdX) (ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 aum:J₁≤J₀
 aOt:L₁≤L₀
 aKP:∀j≤b+u, ∃A U θ,a≤A∧L₀≤U∧f0m m e ξ j≤θ∧θ≤ m ∧
  (∃n,m≤n∧aag.biy (A-b) (w-u) (z-t₀) (q₀-r₀) n) ∧
  aav A w z q₀ J₀ U θ+χ.abh*bdX.hPt χ.order j≤δ+χ.gXi +
   aav (A-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (U-L₁) (θ-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem hPr[CharP k 2130706433](h:hPh χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L Ht)
  (bal:χ.aKV μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ J₀ L₀ d n≤262144*δ+finrank k (bmL pin msg (fun i=>f0m m e ξ (μ i)) H a w z q₀ J₀ L₀ d n):=by
 have fee:=h.aKP
 choose A U θ ha hu hθ ht₀ hhigh hfee using fun i=>fee (μ i) (aHV hH (hp i).divides)
 let f (i:ι):=bmI H (pin i) (msg i) (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
 let T (i:ι):=Image (pin i) (θ i) ⧸ bmO H (pin i) (msg i)
  (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=atj k a w z q₀ J₀ L₀ d n)
  (W:=bmL pin msg (fun i=>f0m m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
 rw[bln] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((atj k a w z q₀ J₀ L₀ d n).map (f i)) +
   χ.abh*bdX.hPt χ.order (μ i)≤δ+χ.gXi:=by
  obtain⟨u,hcap,hb⟩:=hhigh i
  have hv:=hPq h.limit m (μ i)
  have hcut:atj k a w z q₀ J₀ L₀ d n≤frame k (A i) w z q₀ J₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=bgr.mp (bgv hF)
   exact bgr.mpr ⟨h₁.trans (ha i),h₂,h₃,h₄,h₅,h₆.trans (hu i)⟩
  have hh':=bmJ (H:=H) hh
   (h.size.trans (ha i)) h.width h.cap h.joint h.aum (h.aOt.trans (hu i)) (hp i) hb (show θ i-μ i≤u by have:=ht₀ i;omega)
   (atj k a w z q₀ J₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold bdX.aKV at bal
 have bound:=bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end
section
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
section
variable[Fintype ι][CharP k 2130706433]
theorem hPl(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
  (hp:∀P∈bgs k l a w z q₀ J₀ L₀,π P∈bgs k l a w z q₀ J₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:hPh χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.aKV μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z q₀ J₀ L₀ (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h
 have h₃:=bjf (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=bjf (J₀:=J₀-J₁) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=hPr hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap hM.joint hM.aum hM.aOt ht hp pin msg (fun i=>f0m m e ξ (μ i))
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (bjx a w z q₀ J₀ L₀) (bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(χ:bdX) (ξ b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c:ℕ):Prop where
 ajs:hPh χ ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h
 aaR:a≤l
 root:a≤L₀
 adu:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (ajr (131071+h) L m e) h δ c <
  bip l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
local notation "AB" => hM7.hM8.mk a w z q₀ J₀
theorem hPo(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H=r₀)(hjt:hNp H=J₁)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ J₀ L₀,π P∈bgs k l a w z q₀ J₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.aKV μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   hM7.increment AB (hM7.hM8.residual AB (toE H)) aab.scale
    (weightedTotalDegree aab.scale (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈hM7.afq φ l AB aab.scale (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧hNp H≤J₁∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hf₀:hM7.hM8.hNa AB (toE H):=by
  unfold hM7.hM8.hNa
  dsimp only
  rw[ajn,ajo,aag.bhY,hNr.bhX,hM7.hNb,hZ,hQ,hjt]
  exact⟨hM.ajs.size,hM.ajs.width,hM.ajs.cap,hM.ajs.joint,hM.ajs.aum⟩
 have hr (t:ℕ):=hM7.ahV hφ (ajp hh.prime.ne_zero) hf₀ l t (ω:=aab.scale)
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs bgw
  (hM7.ahX φ l AB aab.scale) (hM7.ahW φ l AB aab.scale)
  (fun _=>hM7.ahU) (fun t _=>hr t)
  (fun P hP=>hM7.hNh φ (afg le_rfl bgv (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end
end
end aaa.adH.Tilt.Four
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
def vuU(M B C Z₀ h:ℕ):bdX:=⟨M,B,C-(890-h)*Z₀⟩
theorem vuV{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,bdX.hPt M (μ i))+bdX.level M L+α*(890-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-bdX.level M J))(hz:B*α≤262144*Z₀):
  (vuU M B C Z₀ h).aKV μ:=by
 dsimp only[bdX.aKV,vuU]
 have hv:bdX.level M L≤bdX.level M J:=by
  unfold bdX.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-bdX.level M J≤(∑i,bdX.hPt M (μ i))+α*(890-h) by omega)
 have hh:=Nat.mul_le_mul_right (890-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega
def bkf(a w z p R y m b:ℕ):=
 let t:=min y (min (a-m-b) ((a+4*p-m-w)/3))
 if R=0 then t else min t (min ((a+3*R-m-w)/2) ((2*a+6*R-2*m-2*w-2*z)/3))
def vuX(b u a w z p R t r s g y m j:ℕ):=
 if z=w∧p=w then y else
 min (bkf a w z p R y m b)
  (bkf (a-b) (w-u) (z-t) (p-r) (R-s) (y+g-u) (m-j) 0+u-g)
def nQh(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b+g≤a+w-y) &&
 biL (a-b) (w-u) (z-t) (p-r) m &&
 aaq.check (fun j=>
  let θ:=f0m m e 0 j
  let U:=a+w-vuX b u a w z p 0 t r 0 g y θ j
  decide (a+w-y≤U∧B*bdX.hPt M j≤δ+C) &&
  j9c b u a w z p t r U (b+g) θ j (δ+C-B*bdX.hPt M j)) (b+u+1)
theorem vuY(h₀:nQh b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  vuO (vuU M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(890-h)*Z₀) L h:=by
 simp only[nQh,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,biM hot,fun j hj=> ?_⟩
 have hh:=aaq.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=uFq ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[vuU]
 omega
end aaa.adH
end
noncomputable section
namespace aaa.adH.Tilt.Four
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
structure Quadratic where
 left:ℤ
 mid:ℤ
 right:ℤ
def Quadratic.cost(Q:Quadratic)(m:ℤ):=
 (m-1)*(m-2)*Q.left-2*m*(m-2)*Q.mid+m*(m-1)*Q.right
structure hJJ(w z p R:ℕ) (Q:Quadratic):Prop where
 left:gcx w z p R 0=Q.left
 mid:gcx w z p R 1=Q.mid
 right:gcx w z p R 2=Q.right
variable{X₀ Y₀:Quadratic}
theorem hJJ.agx(h:hJJ w z p R X₀)(m:ℕ):
  X₀.cost m=2*gcx w z p R m:=by
 rw[←aOL.lMQ,aOL.curve,h.left,h.mid,h.right]
 rfl
def nP7(a w z p R m:ℕ):=decide (
 m+w≤a+R∧2*w≤ m+R∧2*z≤R∧p≤R∧3*z≤w∧R+1≤p+z∧2*R+2≤w+z)
theorem rNS(h:nP7 a w z p R m=true):Rim a w z p R m:=by
 rw[nP7,decide_eq_true_eq] at h
 exact⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
def afs(w z p R:ℕ):Quadratic:=
 ⟨gcz w z p R 0,gcz w z p R 1,gcz w z p R 2⟩
theorem pva(w z p R:ℕ):hJJ w z p R (afs w z p R):=
 ⟨(gcA ..).symm,(gcA ..).symm,(gcA ..).symm⟩
theorem difference(h:Rim a w z p R m)(hf:adH.ajh a w z p y m)
  (hy:y≤R)(hs:hJJ w z p R X₀):
  72*(aav a w z p R (a+w-y) m:ℤ)+X₀.cost m =
   72*(adH.aav a w z p (a+w-y) m:ℤ):=by
 have hg:nwM a w z p R y m:=by
  have:=h.agE
  have:=h.first
  exact⟨hf,hy,by omega,by omega,by omega⟩
 have h₁:=balance h
 rw[reindex h] at h₁
 rw[hs.agx,bky]
 have h₂:=delta h
 rw[bgQ.biB h.arP,adH.bgU hf,flat,Tilt.bgU hg] at h₂
 omega
def vuS(X₀ Y₀:Quadratic)(b u A w z p R r G y θ j δ:ℕ):=
 let U:=A+w-y
 let v:=A-b+(w-u)-(U-(b+G))
 let allow:=72*(δ:ℤ)+X₀.cost θ-Y₀.cost (θ-j:ℕ)
 decide (y≤A+w∧b+G≤U∧U-(b+G)≤A-b+(w-u)∧v≤y∧y≤R∧v≤R-4∧0≤allow) &&
  nP7 A w z p R θ && nP7 (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
  bhd A w z p y θ && bhd (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
  bhq b u A w z p 2 r y v θ j (allow.toNat/72)
theorem vuT(hx:hJJ w z p R X₀)(hy:hJJ (w-u) (z-2) (p-r) (R-4) Y₀)
  (h₀:vuS X₀ Y₀ b u a w z p R r G y m j δ=true):
  aav a w z p R (a+w-y) m≤δ +
   aav (a-b) (w-u) (z-2) (p-r) (R-4) (a+w-y-(b+G)) (m-j):=by
 simp only[vuS,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨⟨⟨⟨_,_,hv,hvy,hR,hR',hA⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩:=h₀
 have ho:=difference (rNS h₁) (bhk h₃) hR hx
 have hi:=difference (rNS h₂) (bhk h₄) hR' hy
 have hb:=bhr hvy (bhk h₃) (bhk h₄) h₅
 rw[Nat.sub_sub_self hv] at hb hi
 omega
def anchor(w u R t j:ℕ):=
 max (max t ((3*w+1)/2+j+4)) (max (2*w-R) (2*(w-u)-(R-4)+j))
def vuW(a w b u R t j:ℕ):=
 max a (max (t+w-R) (t-j+(w-u)-(R-4)+b))
def sDn(b u a w z p R r g y θ j:ℕ):=
 let A:=vuW a w b u R θ j
 let k:=vuX b u a w z p R 2 r 4 g y θ j
 aQI b u A w z p 2 r (b+g) k θ j
def nPv(X₀ Y₀:Quadratic)(b u a w z p R r g y m e δ M B C j:ℕ):=
 let t:=f0m m e 0 j
 let θ:=anchor w u R t j
 let A:=vuW a w b u R θ j
 let f:=sDn b u a w z p R r g y θ j
 decide (a≤A∧a+w-y≤A+w-f∧t≤θ∧θ≤m∧B*bdX.hPt M j≤δ+C) &&
  biL (A-b) (w-u) (z-2) (p-r) m &&
  vuS X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*bdX.hPt M j)
def nPx(b u a w z p R r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧2≤z∧r≤p∧4≤R∧b+g≤a+w-y) &&
 aaq.check (nPv (afs w z p R) (afs (w-u) (z-2) (p-r) (R-4))
  b u a w z p R r g y m e δ M B C) (b+u+1)
theorem vuR(h₀:nPx b u a w z p R r G y m e δ M B C=true)(Z₀ L h:ℕ):
  hPh (vuU M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(890-h)*Z₀) L h:=by
 rw[nPx,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj=> ?_⟩
 have hh:=aaq.checked hs (Nat.lt_succ_of_le hj)
 simp only[nPv,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=vuT (pva ..) (pva ..) hf
 refine⟨_,_,_,hA,hU,hθ,hm,biM ht,?_⟩
 dsimp only[vuU]
 omega
end aaa.adH.Tilt.Four
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt
open adI aap Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
theorem vu7{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤890):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem vu9(hp:0<p+q)
  (hj:aTy p q i j k)(hh:aTy p q i' h' k')
  (hm:aTy p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (aTy.fixed p q (131071*adH.degree a w z q₀ L₀))).add (hh.right (adH.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (adH.bjx a w z q₀ L₀))
 have hs:=(((((ht.right (adH.count a w z q₀ L₀)).add (hj.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (aTy.fixed p q (131071*adH.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (adH.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (adH.bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
/-- The left endpoint moves with the minimum available height N. -/
theorem vva(hn:N≤h)(hh:h≤890)(hline:aTy p q N h 890)
  (hi:i≤(131071+N)*b∨131961*b≤ i):
  aTy p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (131961*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤131961 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131961 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
theorem vu6(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨131961*b≤ i)(hj:max i (131961*b)≤j)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(890-N)*R) c (max i ((131071+N)*b)) N)(h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890)
  (h₂:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(890-N)*R) c j N)(h₃:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890)
  (hh:h≤890)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(890-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:aTy p q (δ+(890-N)*R) (δ+(890-h)*R) δ:=by
  have hw:=((aTy.fixed p q 890).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (aTy.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=vu7 hs hn (hh₀.trans hr) hh
 have hy:=vu7 hs hn le_rfl hh
 have hA:=vu9 hp (vva hn hh hq hi) hq hx₀
  (vu7 hs le_rfl hleft (hn.trans hh)) hx
  (vu7 hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=vu9 hp (aTy.fixed p q j) hq hx₀
  (vu7 hs le_rfl le_rfl (hn.trans hh)) hy
  (vu7 hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact vu9 hp hr' (aTy.fixed r s h) (aTy.fixed ..) hx (vu7 hs hn hr hh) hy hA hB
end aaa.adH.Tilt
end
noncomputable section
namespace aaa.adH.Tilt.Four
open adI aap Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
variable{J₀ J₁:ℕ}
def bkb(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 biq l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c<bip l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h
theorem vu7{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤890):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem vu9(hp:0<p+q)
  (hj:aTy p q i j k)(hh:aTy p q i' h' k')
  (hm:aTy p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₀ c i i')(h₁:bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₁ c k k'):
  bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))).add
  (aTy.fixed p q (131071*Four.degree a w z q₀ J₀ L₀))).add (hh.right (Four.depth a w z q₀ J₀ L₀))).add
  (hm.scale 262144)).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (Four.bjx a w z q₀ J₀ L₀))
 have hs:=(((((ht.right (Four.count a w z q₀ J₀ L₀)).add (hj.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (aTy.fixed p q (131071*Four.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (hh.right (Four.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).scale (l+1)).add (hh.right (Four.bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
/-- The left endpoint moves with the minimum available height N. -/
theorem vva(hn:N≤h)(hh:h≤890)(hline:aTy p q N h 890)
  (hi:i≤(131071+N)*b∨131961*b≤ i):
  aTy p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (131961*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤131961 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131961 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
theorem vu6(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨131961*b≤ i)(hj:max i (131961*b)≤j)
  (h₀:bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(890-N)*R) c (max i ((131071+N)*b)) N)(h₁:bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (131961*b)) 890)
  (h₂:bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(890-N)*R) c j N)(h₃:bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 890)
  (hh:h≤890)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(890-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:aTy p q (δ+(890-N)*R) (δ+(890-h)*R) δ:=by
  have hw:=((aTy.fixed p q 890).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (aTy.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=vu7 hs hn (hh₀.trans hr) hh
 have hy:=vu7 hs hn le_rfl hh
 have hA:=vu9 hp (vva hn hh hq hi) hq hx₀
  (vu7 hs le_rfl hleft (hn.trans hh)) hx
  (vu7 hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=vu9 hp (aTy.fixed p q j) hq hx₀
  (vu7 hs le_rfl le_rfl (hn.trans hh)) hy
  (vu7 hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact vu9 hp hr' (aTy.fixed r s h) (aTy.fixed ..) hx (vu7 hs hn hr hh) hy hA hB
def nQT(a w z p R₀ L c d h e:ℕ):=
 gcB a w z p R₀ c d h e-bjp a w (a+w-L) c d h e
def nPO(a w z p R₀ L:ℕ):=
 bhd a w z p (a+w-L) 0 &&
  decide (a+w-L≤R₀∧w≤a∧R₀=2*z∧z≤p∧p≤R₀∧2*R₀≤w)
theorem vu8(hh:nPO a w z p J₀ L=true):
  Fit a w z p (a+w-L)∧a+w-L≤J₀∧Regular a w z p J₀:=by
 rw[nPO,Bool.and_eq_true,decide_eq_true_eq] at hh
 exact⟨(bhk hh.1).toFit,hh.2⟩
def bkd(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 decide ((l+1)*(n*nQT (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*nQT a w z q₀ J₀ L₀ 0 1 0 0+h*nQT a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
  +h*nQT a w z q₀ J₀ L₀ 0 0 0 1 <
  (l+1)*(n*nQT a w z q₀ J₀ L₀ 1 0 0 0+L*nQT (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*nQT (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
   h*nQT (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*nQT (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)
theorem bke(ha:nPO a w z q₀ J₀ L₀=true)
  (ht:nPO (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)=true)
  (hc:bkd b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h=true):
  bkb b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:=by
 obtain⟨hf,hj,hr⟩:=vu8 ha
 obtain⟨hf',hj',hr'⟩:=vu8 ht
 dsimp only[bkb,biq,bip]
 rw[vd0 hf hj,vd0 hf' hj',vd1 hf hj,vd1 hf' hj',
  ggv hf hj,ggv hf' hj',ved hf hj,ved hf' hj']
 simp only[bkd,nQT,gcC hr,gcC hr',decide_eq_true_eq] at hc
 exact hc
end aaa.adH.Tilt.Four
end
noncomputable section
namespace aaa.adH
open adI aap Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}
variable{δ M B C Z₀ R:ℕ}
structure bdW where
 fsv:ℕ→ℕ
 fsu:ℕ→ℕ
def bdW.met{ι:Type} [Fintype ι](T:bdW)(L h:ℕ)(μ:ι→ℕ):=
 ∀M,T.fsv M≤(∑i,bdX.hPt M (μ i))+bdX.level M L+T.fsu M*(890-h)
variable{T:bdW}
structure aj0 where
 lower:ℕ
 upper:ℕ
 trim:ℕ
 level:ℕ
 abb:ℕ
 charge:ℕ
 order:ℕ
 abh:ℕ
 fui:ℕ
 decay:ℕ
def aj0.guard(x:aj0)(T:bdW)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.abb
 decide (d≤e∧(i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-(131071+561))+j+131071*(a-b)≤m*178276 ∧
  262144*x.fui≤x.abh*(T.fsv x.order-bdX.level x.order j) ∧
  x.abh*T.fsu x.order≤262144*x.decay)
def aj0.bdZ(x:aj0)(h:ℕ):=
 vuU x.order x.abh x.fui x.decay h
def aj0.bound(x:aj0)(h:ℕ):=x.charge+(890-h)*x.decay
theorem aj0.f0j{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:aj0}
  (hx:x.guard T b a d=true)(hl:L≤x.upper)(ht:T.met L h μ):
  (x.bdZ h).aKV μ:=by
 simp only[guard,decide_eq_true_eq] at hx
 exact vuV (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2
def aj0.basic(x:aj0)(T:bdW)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=bkd b u a w z p L₀ t r L₁ l x.level x.abb
 x.guard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.bound 561) c (max x.lower ((131071+561)*b)) 561 && edge x.charge c (max x.lower (131961*b)) 890 &&
 edge (x.bound 561) c x.upper 561 && edge x.charge c x.upper 890 &&
 nQh b u a w z p t r g x.trim x.level x.abb x.charge x.order x.abh x.fui
theorem aj0.fZ6{x:aj0}
  (hx:x.basic T b u g a w z p t r l d c=true)
  (hn:561≤h)(hh:h≤890)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.guard T b a d=true∧d≤x.abb∧allowed (131071+h) L x.level x.abb ∧
  vuN (x.bdZ h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.abb (x.bound h) c:=by
 simp only[basic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[guard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+561) x.upper x.level x.abb:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L x.level x.abb:=by
  have hv:=Nat.mul_le_mul_left x.abb (show L+178276-(131071+h)≤x.upper+178276-(131071+561) by omega)
  unfold ajr
  omega
 obtain⟨hM,hF⟩:=bkj hA
 obtain⟨hN,hG⟩:=bkj hB
 have hi':x.lower≤(131071+561)*b∨131961*b≤x.lower:=by omega
 have hleft:=bke hM hN hF hG h₀
 exact⟨he,Tilt.vu7 ha hn hr hh,vuY hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.vu6 (N:=561) (R:=x.decay) hn ha hi' hj hleft
   (bke hM hN hF hG h₁) (bke hM hN hF hG h₂) (bke hM hN hF hG h₃) hh hl hr hd⟩
def aj0.aL6(x:aj0)(T:bdW)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.bkd b u a w z p R L₀ 2 r 4 L₁ l x.level x.abb
 x.guard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 Tilt.Four.nPO a w z p R L₀ && Tilt.Four.nPO (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.bound 561) c (max x.lower ((131071+561)*b)) 561 && edge x.charge c (max x.lower (131961*b)) 890 &&
 edge (x.bound 561) c x.upper 561 && edge x.charge c x.upper 890 &&
 Tilt.Four.nPx b u a w z p R r g x.trim x.level x.abb x.charge x.order x.abh x.fui
theorem aj0.qsJ{x:aj0}
  (hx:x.aL6 T b u g a w z p R r l d c=true)
  (hn:561≤h)(hh:h≤890)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.guard T b a d=true∧d≤x.abb∧allowed (131071+h) L x.level x.abb ∧
  Tilt.Four.Flexible (x.bdZ h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
   x.level x.abb (x.bound h) c:=by
 simp only[aL6,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[guard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+561) x.upper x.level x.abb:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L x.level x.abb:=by
  have hv:=Nat.mul_le_mul_left x.abb (show L+178276-(131071+h)≤x.upper+178276-(131071+561) by omega)
  unfold ajr
  omega
 have hi':x.lower≤(131071+561)*b∨131961*b≤x.lower:=by omega
 have hleft:=Tilt.Four.bke hA hB h₀
 exact⟨he,Tilt.vu7 ha hn hr hh,Tilt.Four.vuR hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.Four.vu6 (N:=561) (R:=x.decay) hn ha hi' hj hleft
   (Tilt.Four.bke hA hB h₁) (Tilt.Four.bke hA hB h₂) (Tilt.Four.bke hA hB h₃) hh hl hr hd⟩
end aaa.adH
end
end
section
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
theorem Trace.oC0(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hp:n4I H.totalDegree (Raw.index H) D.natDegree):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 have⟨hlo,hhi⟩:=aTr H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp (altitude d H) (aTw H-H.totalDegree)
   (aFu d hh.prime.ne_zero) hL (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(aab.ahg (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.abd _ (a5D hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact bh9 hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
end aaa.aap
end
end
section
namespace aaa.adH
open aap
private def o1H:List Node:=hWO 81 0 1 17 64 1 4310254 0x20ad28265a084e8357e058e829d6028a81d0dff3e7f5f1fba268f4566ba59a855dac574fd542a53d194a44524753fce4f91d34dc4cbc5296648e111d7e46b0d10fe4375503f44017cf6623bdc8e86038f9cd9be3535cca9a314fcbaf22cbf8aaea292c49a5224ea4894a208dc77da1bc38662a1792c540a12f3441a00e424047c00000000000000000044e791124 (hWO 81 67217 1 13 64 5207 6508578 0x1be26ee1b8e88d5b348765ad685e5a746911a0e829d9a480dd9307f058b861e183a7b057b478d5728768569259095f4718d54c6ecd49a6be53dc4df1314658d240621515a5e5d0683fa0f665624e50519cd264cb4be82cf8a9241e49203bd479435445e61410418269c2221e5c000 (hWO 81 70827 1 11 64 10415 10981433 0x56655c54ec29534c0f51abf35004f24e2bbb4c6b9d4a8b7d48a47a46ab3b448b1b426af54023f03deaab3b6a83390a5b36435033aa0530c9d72de9a52b029627c9412489092128d11da1bc19c85b1608191207d70dc0b809674904c6fb000 (hWO 81 71531 1 11 64 15623 15562097 0x1e21dc1d88bf1ce8b31c48a91b81b21ac8931a088719487b18818417c86117085316284715614e14682b13a81b12a80f11a11410c7ed0fc7df0ec7cd0da0d40c87ab0b87990a678509408a07e75f06c74b05873504203802c7090166f1000 (hWO 81 71777 1 10 45 20831 20170179 0xf2e29bc88a0f162604b092efa22bbb886ede1f83d076ec21bbad868ea21802e058e861439d848e621001e036e420c38b826e1e0700c012dfa02b78800 ([])))))
private theorem oZ6:Card 30 11 30000 13316 65345 241 57359367242137095567:=by
 have hp:aa1 30 11 30000 13316 65345 241 0 4309825 o1H=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n4z:=Coverage 30 11 30000 13316 13316 13316 11 11 65345 241 57359367242137095567
private theorem o0k:n4z 3932130 6579316 0 11:=
 agree (xs:=hWN 29970 241 56 0 0 8 0xcedf791f784e640019191cf23a99be94341840060341ec24b920711b1500016de7b2fbd678301775700259053bb8737f24ea1c8e01950d78ac6bb5a3ac3b80809cf3eaeaace81ce9087a803728c0da8eb577484ed6f81444d8f9) Kq
private theorem o0l:n4z 6579316 6704967 0 11:=
 agree (xs:=[⟨31200,241,6704966,59003604707626291,0⟩]) Kq
private theorem o0j:n4z 3932130 6704967 0 11:=
 (o0k.join o0l)
private theorem o0n:n4z 6704967 7247369 0 11:=
 agree (xs:=hWN 29970 241 56 0 0 8 0xddb8468815e0f2001ba58237349aaf6b4d2d4006dfc05dbf11dc6d63b73001b588076acb3b8a44bc40006c8a1ad970dfd9014e16001aec8cb5eefc10d042138006a86ced6087d08131526001a56dab4f541e3b334b980067d558) Kq
private theorem o0o:n4z 7247369 7309317 0 11:=
 agree (xs:=hWN 29970 241 56 0 3 2 0x26f97c26abde573000df100837957cbe2fbb2cc006f01fc) Kq
private theorem o0m:n4z 6704967 7309317 0 11:=
 (o0n.join o0o)
theorem n1f:bhT 30 11:=⟨30000,13316,65345,241,57359367242137095567,oZ6,(o0j.join o0m)⟩
private def o1K:List Node:=hWO 1 0 4 13 64 1 1388279 0x4232e099700cb7e55be26de8d6f04b760db9f6dc736df4b6d7db5aada476cddb64b5b13ad80f6bbdb542503c816576ae2b54c5a5d681b00a03b4dbda5aed0bf40c0046959f4e907d67f2b3d1d9d56ce0d66b7b334d9862cb936579b294d9362c9116436b1f2d8e52c6856211b00058002c0016000b00058002c0016000ba40dd1b2e54b5294a (hWO 1 452 5 15 64 742 1539620 0x5228c4b82bc1d3dc173d23d051d404a03389961799197924f623845237e5716d1714114a38b3eceb36c0b31aea57e52528318a9bd8451c01200874fd8593d4de5148c50366ac31a8b315ab2caca4f2324a0f1162e511d44666d860db75f8375a17614b051498573c1d717dd2aa0b2a3eb406d13f8d112a250edc453cd7522f7000006531d6289d386b1342b02676c22c2b5a33d5749d0e4650b38442197 (hWO 1 849 6 16 64 1837 2188354 0x13b3d74eca5d3b197a0ccbe82dafa0a0be747ae4e935d3a3174e865d39fd7a03abe807afa000be7f86f4e3b5d38cd74e2b5d388579f77be7d46f768e8dd9d6325412c8778a3ce148e5e9110f114364044dae5d36857000e01872dd61b674e509135de40a190c25042d85cdd615a74433c50d7311347974d0e5c002004cfc5d2649614121842e8560d275757dc24a82c853ca3be748e21d1605175736dc00000130a9748c4584f486108214e0791 (hWO 23 20198 5 15 64 3353 3499767 0x1420082a1082a1ae199ae0f9ae079adff9081410812108121080e1ade19add79adcf9a6db807f6107f4107f2107ee1ada19ad979ad899ad7d907d4107ce107ce107c81ad559a6618ad399ad29907a8107a4107a01079c1acf99ace79acd59acc390774107701076a107641ac879a5938ac5d9ac45907341072e10728107221abfd9abe19abc79abab906e410000006d4106ce1ab4f9ab2d9ab099aae79 (hWO 23 20377 5 15 43 5652 5527311 0xad759ad719071c1071e1071a1071a1ad659ad619ad5b9ad5990710107101070e1070c1ad4b9a6578ad419ad3b907021070210700106fe1ad2b9ad279ad1f9ad1b906f2106f0106f0100000ad099ad039acfd9acf5906de106de106da106da1ace19acd99acd39acc99 ([])))))
private theorem oZ9:Card 13 11 10280 3920 43947 83 387306761343232116:=by
 have hp:aa1 13 11 10280 3920 43947 83 0 1387848 o1K=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDu:=Coverage 13 11 10280 3920 3920 3920 11 11 43947 83 387306761343232116
private theorem o0D:oDu 1703923 2955396 0 11:=
 agree (xs:=hWN 10267 83 49 0 0 8 0xab2a3450a2bc00e5a310753298331e8c601eb069e69ec5a02d0d2c03d57a1e52ee0a0134bcc0829cdffa3b9cc5f674a81050fced43462e4b026a0249cbbb67b89619ffd320492c016ce34a3ad3caa40ba3d16d) Kq
private theorem o0E:oDu 2955396 3350378 0 11:=
 agree (xs:=hWN 10267 83 49 0 0 5 0x5a7152d267bdc04b31f69b28b32439bc780c634925624cb5f8184d018c31ecebf0b462f45040357f569d71e9f25765ec06af00b0) Kq
private theorem o0C:oDu 1703923 3350378 0 11:=
 (o0D.join o0E)
private theorem o0H:oDu 3350378 3776740 0 11:=
 agree (xs:=hWN 10267 83 49 0 0 8 0xbf72f57a35f20077341c77ca66ba27e3a00ee3d28ef49f08921dbe01dc1e73ddfe9164bb32003b7852bbac733e5c61f8076d8b917326d488a66600ed81992e1821f6928dc01daa4d5db9a7eb6e0b5c05348cf2) Kq
private theorem o0I:oDu 3776740 4032497 0 11:=
 agree (xs:=hWN 10267 83 49 0 0 4 0xc5c587e684ea0067b0fe1888e0df1e40900cf26a7709f97a717766019dc3826043736aea4c003ba4d23) Kq
private theorem o0G:oDu 3350378 4032497 0 11:=
 (o0H.join o0I)
private theorem o0F:oDu 4032497 4278625 0 11:=
 agree (xs:=hWN 10267 83 49 0 0 4 0xcbc5bfc3f44d0008292c1947c6c1bec37005014913227efd0534b8015fa3f7e38f6e28aa6c4033e56a3) Kq
theorem n11:bhT 13 11:=⟨10280,3920,43947,83,387306761343232116,oZ9,((o0C.join o0G).join o0F)⟩
private def o1G:List Node:=hWO 82 0 2 17 64 1 4145594 0x1116f5e1aeb48f569844cec0599e4b2c5965cccc73358a62b0c8160802bed35792cae9255d10cb57a565faac1bd57f34ab19550b0a9611514f29fa753936a65f94c0c492fe51f4ca30ed452e4851e502ee9f6ed3cf72760b4e42c9b8353598c65b44c2e69747d2ce24543549f5892c512336a41b5479e08e07119ea42e4245298891290ebdc0000400008000100002000051b78a2ad0 (hWO 83 70227 1 12 64 5322 6310067 0x54229d54cca5552228d1444d7ecff27ad3b2d30cd8266d30c9714aca50d256c7cc7ca37d18ac12c46a1c10a683440a1fccfa4b16bc59d98e82a7db781b1cd3666e3201844bbe90babb14fca0c827a4691348183c61c00cd85d05ef92207b432848686881ac000 (hWO 83 72949 1 11 64 10645 10928166 0x3f43ee3e4ac53d03c83be3b43ac3a0396a7538037636aa4935434a33c33032631830a9e72f02e42d69b12ba2aa29e28e27e27026093523e22e21c8f11f81e81d41c21ae19a18685515e1461327fd1040ec0d40bc0a408807073503801e000 (hWO 83 73464 1 11 64 15968 15626170 0x16015c15884515014e14a83314213c13a13413012e12881112011a11680110c1081040fe0fa0f40f07d90e40e00dc7c30ce0cc0c40be0ba0b20ae7950a009c09477b08808007c07406c06605e74505004804272703202a02201a01200a000 (hWO 83 73643 1 10 45 21290 20343231 0xeda1e03c074ec61c03706a0d01a031062e9e1702d058e8a1482704c09412022040e5e0f01c036e420c01602a04c0901001ce1205809010df602003000 ([])))))
private theorem oZ5:Card 35 10 30000 14970 59089 260 76348366712390392366:=by
 have hp:aa1 35 10 30000 14970 59089 260 0 4145163 o1G=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hV9:=Coverage 35 10 30000 14970 14970 14970 10 10 59089 260 76348366712390392366
private theorem o0h:hV9 4587485 7931728 0 10:=
 agree (xs:=hWN 29965 260 57 0 0 8 0x96ca7e0f503cd1800f20e9f29a7f9af9fb923001dc76124b80cacf348aec003a99dc47fe10b8d76601c00725708892adc5a1ff3a3800d7057101541684f0fbb50018b0695f269a9cbf37c7a046efc193a022a951cd0dc812547916) Kq
private theorem o0i:hV9 7931728 8022421 0 10:=
 agree (xs:=[⟨33849,260,8022420,85717856546053459,0⟩]) Kq
private theorem o0g:hV9 4587485 8022421 0 10:=
 (o0h.join o0i)
theorem n03:bhT 35 10:=⟨30000,14970,59089,260,76348366712390392366,oZ5,o0g⟩
private def o1J:List Node:=hWO 1 0 5 14 64 1 1209980 0x11d85a137aa376b400d47e3a8f8b502cc03d2547852902259d10a39254704a8f0759b04a3505467fa8de2598eaa352565f328ba3516baa3061656628a865147ea2b7564d52896251234a26696440a88f358fcea1e7143a8a87a658d68a19a1430e2865358af8a14bd4270a84fb5887ea112561cda812750000a000160002800050000a000160002800050000a5229695fa92aa521ca9 (hWO 1 481 5 15 64 727 1372866 0x1d1846be106bbf04ae0b4444ab355bb2f3b235851cd0491e96919f68adb58a9552302522fe569e90634af496cb42e8a493cb42bca6907068cf0ae99badfbbb3a5cac9fb66fb06074f473cb40daa40bca409ca6bd51654d0213e51b0a4898b682c95883b681795207651a624aa53ca315b3d6ea3d3aa604305fbf01f3a5195847ab564f975000006411b6197b38870379302588b21aaa599db56dbb0f4a5 (hWO 1 844 6 16 64 1760 2131688 0x25acec96a2b267ead967db12d19647d6552cf1647cd5658fac9628b265ead95f7b12c0164792552bcd6478556569ec9589b2633ed9549b12a9164737552a4964725565376c94b5b1bdc616f58849490b21c228d7d1035ec40439050d87112835646a355785dc5aa56cd6cd032513c9390b21882976e5c5a486c359c40d661125dd6496559254d645ec5442a0510a81566f1b599e6c84aca212628d3f9034f14164e1b59136c0000048775914495 (hWO 22 19288 5 15 64 3363 3517095 0xa06d7a0677a05d7a055708441084210840101540a03b7a0337a02b7a021708281013e00822108221a00379ff779fed79fe3708081011e00802107fe19fbf79fb379fa579f99707e2100f8007da100f20a65389f5f79f5179f41707b2100cc007aa100c40a5ef89efd79ee779ed77077a10096007701008c0a57789e8179e6979e5370736100520072a100460a4e189deb79dcd79daf706e010000006d01 (hWO 22 19480 5 15 38 5530 5427895 0xa67789f857071e100320071c1002e09f7979f737a65d89f6b7071010024007101002009f5d79f577a63d89f4d7070210014007001001209f3b79f377a61b89f2b706f010004006ec1000009f1779f1179f0b79f03706dc106d8106d81 ([])))))
private theorem oZ8:Card 20 10 10308 4064 31233 62 411683425338590092:=by
 have hp:aa1 20 10 10308 4064 31233 62 0 1209548 o1J=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oZ3:=Coverage 20 10 10308 4064 4064 4064 10 10 31233 62 411683425338590092
private theorem o0t:oZ3 2621420 3494477 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 8 0xbdf313a54aa00266aa4997901b549a44b04cd21b46ec72447cc2420999ddb25cd7b55af79c41432eff7b6aa811021fc82a6274d766b2c7c23825056bd7b8abeb05234f63c0b56a625d59826957f15c172acd72) Kq
private theorem o0u:oZ3 3494477 3738066 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 5 0x624989301404c123909d1c349ed3686be82470a0d983fcfd5d57f104ade5c1b02b242b0fc00095b6d33dfadd9c88bd6413361dc7) Kq
private theorem o0s:oZ3 2621420 3738066 0 10:=
 (o0t.join o0u)
private theorem o0A:oZ3 3738066 4105297 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 8 0xce958161afbf0217d48a19ab6a2915409042f7cd5730825f867d46089ea12d6574e9ff73e94113c94fcc9b49b365a3202377cf3d90e8c497d840046ecc9631ca137aab96a08dd3e8962ee9978579f411b9c372) Kq
private theorem o0B:oZ3 4105297 4446360 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 7 0x1afbf4e52cf8f03d0f625f5ada5b548f8607a19805eac0600283ddc0f42877fd44ca0cd7f4201e83b339a6390970450f04104aee347b22902c63c08203fffe85811c44127c103fd446) Kq
private theorem o0z:oZ3 3738066 4446360 0 10:=
 (o0A.join o0B)
private theorem o0w:oZ3 4446360 4876007 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 8 0xe3975487845781a94cdcdc4ff97cde042037271d9b8211d73606780724562fef3c07dc833340ec7850cdd57684f310201d8dcb63b871a9f1a87003b19195b6898ebdc647c07a28d59ec84b2705807c0f4479a5) Kq
private theorem o0x:oZ3 4876007 5082687 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 5 0x749c37531b1200ccd8e3ee81c53efe9cd01999dd67ce0186872a92035313ca3975e6953678406a5d563f257b433f0c1c0d4b0666) Kq
private theorem o0v:oZ3 4446360 5082687 0 10:=
 (o0w.join o0x)
private theorem o0y:oZ3 5082687 5348281 0 10:=
 agree (xs:=hWN 10288 62 49 0 0 6 0x3c099766f29a40028cddc7768807196ca00c50a91cedb05d30676b818a019edd92083311a670313db37bae0213e31cda06676663752a89531bc700cce2d82) Kq
theorem n1L:bhT 20 10:=⟨10308,4064,31233,62,411683425338590092,oZ8,(((o0s.join o0z).join o0v).join o0y)⟩
private def o1Q:List Node:=hWO 5 0 4 14 64 1 895893 0xd910cc8fafcad690d577346765501e43dd54db343be54d42434350cd5438094c61435fd4be9433e94b70431c14af442ae50a7c42d8149fb42b414979428f948f4426a5486e420b507ec42201476241f9546d541d25464641aa545b7415c9052d415bd449a4132d440641099437040dfd42db40a4d024b408e141b34063d4019400014000400014f7543d8d0d9d3 (hWO 4 3144 5 15 64 611 1067857 0x6564f088e101ee04ab4b4400a22e4522da585b147ed5308501084c16430f5d6ee63c8f6392f08121018604930b428aa21ee521e25284c621c254208a41e2a822147b3b3812b47a43346eab4058a207c520665269e6203453f90a3f52a06c6106bc15e16f5764e5d22f5c98f062e1000007a4b47343323f061dba53b96a3b34a05421053415810f5166e738b46c5733d58b370ea1a5051a1256d37465d53 (hWO 4 3426 6 15 64 1504 1782888 0x3063399e79ecf30fe9e31717687a6bc5c5721675c7b3aa3d9d39ece8cfe9371712087a3d45c3fa166f87b3773d9b91ec010ee85b170b087a0045cfa6266747afcd399969ecc98fe73317018868bf3145b5828ec31111150fc9487cca070808384059671ebd94e8732a402a4d294968710a21d4290e7161ab28ffa1306d008368059319ebbece64927b23b3c1ac820000085b8a3f6d4c9fe8c4288542905213f2a13ca8fc293 (hWO 18 15838 5 15 64 2857 2958265 0x7be107bc100d208b2f4844138b2548b1f407ae100c2007ac107aa18b0d4841d38aff4840f3079a1079a10798100ac08ae348adb48ad3483e1307841009a007801077e18ab1483c138a9f483ad3076a10766107621076218a774838538a614836f3074810744107401005a08a314833d38a1748a074071e1003a0071810714189d9482e9389b9482c7306ee106ea106e6100000896f4895d48945482533 (hWO 18 15957 5 15 35 4662 4552295 0x8ab548ab1407021001200702106fe18aa9483b738aa1483af306f8106f8106f61000808a9348a9148a8b4839b306ec10000006ea106ea18a7d4838b38a7348383306e0106e0106de106dc18a614837138a57483673 ([])))))
private theorem o0f:Card 6 9 10200 3760 37332 43 203750833241383776:=by
 have hp:aa1 6 9 10200 3760 37332 43 0 895458 o1Q=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oxJ:=Coverage 6 9 10200 3760 3760 3760 9 9 37332 43 203750833241383776
private theorem o1A:oxJ 786426 1740950 0 9:=
 agree (xs:=hWN 10194 43 48 0 0 8 0xe120411e76f70a26a42577af02532d0202899bd3fdc6b07f3de500a663a7a365f8cb825f382997eaa9d6c6383d717f0ac5badab4b766fa57d782b159848cf6c77145d1c0b651149b0da6bd3392842d902e5d) Kq
private theorem o1B:oxJ 1740950 2036794 0 9:=
 agree (xs:=hWN 10194 43 48 0 0 6 0xee0358c969da0987c50e7ac964153c3d0269e1244e9137a4d478209c756b539c971c28a0fc271caf85e53a11917f7409c7010db8c7e02ece12c271b4a66) Kq
private theorem o1z:oxJ 786426 2036794 0 9:=
 (o1A.join o1B)
private theorem o1E:oxJ 2036794 2293265 0 9:=
 agree (xs:=hWN 10194 43 48 0 0 8 0xf9324dab6e920908bf843dfaba89ee3d024228d2ef6a45289da4f092887133d4f4e9a4cb7424a1a19ef3e8d8e34f1c092849bbfc9cdc569c04c24a0a673f11001e55c890968097dbbdebf8711590259f9d18) Kq
private theorem o1F:oxJ 2293265 2491961 0 9:=
 agree (xs:=hWN 10194 43 49 0 0 7 0x101e54227ff8208e9818e2019858751bb411d2d435bff17f941244823a54a9e7eeef14fa1dc0484938e8fcb65c16df5009090e571f74194f422301211eb223e9a4c55f7c8c24236a2a) Kq
private theorem o1D:oxJ 2036794 2491961 0 9:=
 (o1E.join o1F)
private theorem o1C:oxJ 2491961 2674141 0 9:=
 agree (xs:=hWN 10194 43 49 0 0 7 0x108990e528d11000a33772107ef10753700f14211441d6f7c5fe14822a7f0328331850dffa60454f316f0562ec060fd90889d04ee078381f5b660115357ebc0b29f0b8c4cc22a65b08) Kq
theorem n3f:bhT 6 9:=⟨10200,3760,37332,43,203750833241383776,o0f,((o1z.join o1D).join o1C)⟩
private def o1L:List Node:=hWO 7 0 5 14 64 1 1475371 0x631837c4ce95586a992d23a59e84b30e964952b9ca18644affc95e612ae0a16cf4acc8957e92a1c215284a97295129294fa136f4a5fa94a25287ba11a64a260942e1279fa0fcd49ea693b5d26bca0de549ad0933a1263424be84956682bb12534a49e54919c82391242f247d848dc081b492324a45c2489d0812e12216a43a4483748000120002400048000800012dc6a59b44332a8 (hWO 8 4393 6 15 64 1024 1734941 0x48495c2ee80175c067648309d3ce3c90661c7c07305cbd7c2a680151809094c450c5e3ae31107d7098c004bd0182c20b55cf344e41a0520cf0905c4075de082e9c42ae0bf535dfacf3052e47d5f420ae1102e22414631cb5b105a1c85406827233c12a00091c0782ac38e25dd3830dcf5702c60015402414bf1b01f24fa4123e211bba082f0f00220000001967b0be95781c703d167cf0da06df0f1b0840d3321ca940d5d5f (hWO 7 5340 6 16 64 2522 2680320 0x143d58542a6550599b984e2e4c78b8dce2e20785351653fe185321653f218b761e2dbe78b68ce2d86f85210653aed851d26539f58b4ade2d09f8b6cbe6cc278507465348d850246533558b12fe2c20f87deda1f61681ce02473509359344c97d003e3040f8414df5652aa586618858ab60348744c56501be7246f60964a18584d20035004011804b9965214984b0c652b0d9030004000006213857a8a01a62246938931bc44ba75060108572760 (hWO 31 26237 6 15 64 4793 4508733 0x5400045c8214fc0e8ed0747583bf743d1d6011700853f0045c0212000de5906f158377f41bb9200bb808273002e70209980dd3106e7c8373041b91200b1008221002bc8215c81dbd106dc9836d441b61a00a4c081c10028a0206b80da3906cf58366741b29e009640814e0024e0204e40d84f06bf983790c3ae6a0084c080c5002068202ac0d60106aca83548c1a95a006fc0801f001af8200000d3370695983489c1a32e0 (hWO 31 27581 6 15 35 7820 7120829 0x395b43bcf2006fa08002001be8200080de7906f3b8379dc1bcee006f808002001be0200080de7506f3a8379d41bcea006f608001001bd820dec1de7306f398379c41bce6006f408000001bd8200000de6f06f378379bc1bcde0 ([])))))
private theorem o0a:Card 6 7 21760 8109 126208 283 2511016333756830486:=by
 have hp:aa1 6 7 21760 8109 126208 283 0 1474936 o1L=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def o1M:List Node:=hWO 48 0 9 19 57 1 2400754 0xbc94582bad6f7eb91997ab7cb977b511f73b1c7f70afe5f6cae01368ac19d64aa9c161a84115ca6bbf59a459554a2cb151a05f54c9e5a7489cba94599d1d3f982353c9596b37936b53390cbb2e8e217298bd3d25890f120863ad1b8355b1680c2f127d4d90c7a26307767ff01731f2fc6f9b0f76b900f1675d6eb62fe8e55e6f2df5955ad8545e8d24edd8cb492a6c443478bd3d394b636caeae301d4a529bac9d23494941cf6c8a172e48111894750c97269014a65c000004d000003b12660250a41800 ([])
private theorem o0b:Card 6 7 35583 14412 196482 568 22388312372263834809:=by
 have hp:aa1 6 7 35583 14412 196482 568 0 2400318 o1M=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def o1N:List Node:=hWO 48 0 9 19 57 1 2199747 0xbc95b82bad897eb98a97bb7cd577b610173b49a770b06536caef4369aca5b64ab2f761a94895da6f1d58a571555a37ff51a11dd4c9f8fd499d23d449b1e740991273c9693937947873391e952e8fbaf2a8d173258a677208812b1c84dd11681ff1117f73f0d7c0490778e2d0275404fc71804f66dff4f16a53cec65bd4e561574df5c636d857924d25281acc4c906c446bb4bd40aeab63a2f6ae335c8a52cc7c9d26104941f8ec8b1919e801333e750df086a01dea5c000004d000003b126e6250a43400 ([])
private theorem o0c:Card 6 7 34001 14420 168808 547 20942475490395818443:=by
 have hp:aa1 6 7 34001 14420 168808 547 0 2199311 o1N=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private def o1O:List Node:=hWO 58 0 9 19 57 1 2120775 0xe3b43d2e2667cfe039fcade0d9c5dc507c1da933bdd866db8d6a99b4d47d3afd021daace141a6cbc4da1c972b9cc71db97c4c4f92c26898dc007f88bda2783bb37d7eb85a778b5e3573b2f896db071d68ade1563aa6f15ca7c8357a43dd50a179b4b9dcfb449a7bd3e9710b3893233318f1892a8b51f24869831c82179157d00f0d7811906727e6fe6ca18f66670cee5f3c0e45858cdc50778d2484c0c83fe22be3715ab32e514a82569a9b1cea68d1551a800594c6f000005d00000481673c2d0c6c200 ([])
private theorem o0d:Card 6 7 36042 17433 138421 600 37191390271896002148:=by
 have hp:aa1 6 7 36042 17433 138421 600 0 2120340 o1O=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWv:=Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486
private theorem o0K:hWv 786426 1127426 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xdab15c1adf76f08844d007646c576bea2142210c85dd786528a7f0770884172e75807ef79dfd0c270ff3e8d538e71041e4e09c3efe0351a31acbf3170270f8b17d11f169f1ebc509c3ab8df37750cc70f448288dd156) Kq
private theorem o0L:hWv 1127426 1240288 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xe14347b6300ad0744bb37f81d0509b54ac01e12b5b2e01073042f07d0784a68737e9503cf3e22822127e85df23395777d9e088496f8f7a66d596b6cc422123940dd8eedc9792dd08847cfef708d47a515f9c221193fe) Kq
private theorem o0M:hWv 1240288 1307265 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 4 0xe51f1f806dd2d0744fca03909c2312114b41d13b04de32835c1dd2350744db86788e55ac2410b41d132d7c) Kq
private theorem o0J:osi 6 7 786426 1307265 0 7:=
 ((osi.of_card o0a o0K).join ((osi.of_card o0a o0L).join (osi.of_card o0a o0M)))
private abbrev oxK:=Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486
private theorem o1n:oxK 1307265 1370755 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xe8d86fbdeb8f107453aa0ba22807ada270c1d14d49ce824206c5c62307452ea939ef954bddf6441d14a0abe758a03a2938d074521acb9bcc06475c1481d146cb9e67ddc6541e9a0745138af982353e2f76181d142f9d) Kq
private theorem o1o:oxK 1370755 1413836 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xeb5599d274c86062564b2fac1b0721c27f019157c38eab7f6d25684e06455a0dfa9a4e3cae60a819155436ea22660f75a9b0645500d7a74f045350a5418952c33e98529381772707454593ba4bb1221149cc1d150068) Kq
private theorem o1p:oxK 1413836 1462101 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xee1d7cfea9157062593d53b71909343e694189636bfed672b774a170062587ac3b440469333d9c189606a1ecb11eb399da606257ba4bb168973eb98d01895d683ec033cb131e2806256ffc7aeb18d6e849041895a95e) Kq
private theorem o1q:oxK 1462101 1500608 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 5 0x3c16cb607da6681896e5bfefcb0df6235d30625afda7bced93d5cedb418969913eedc04fbe29440625a01fbb9f2dea03fdf8189667e9) Kq
private theorem o1h:osi 6 7 1307265 1500608 0 7:=
 (((osi.of_card o0a o1n).join (osi.of_card o0a o1o)).join ((osi.of_card o0a o1p).join (osi.of_card o0a o1q)))
private abbrev n4D:=Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486
private theorem o0S:n4D 1500608 1539946 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xf2b10d6fc6d2a0645dfda7c9a40c13312b419176d29f22102fd6fc270645d6ba7c764356f055c0191748a9f1991f4f4f2450645cd9a3c52505469b1781917223ef0f970319bb440645c3853c2c6958faad081916f9ea) Kq
private theorem o0T:n4D 1539946 1571450 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xf481236dae7d50505fe9e7d1226616958241417ebe0f41015fa26e010505f751bcf5e6330aa5f81517ceacf3a73291dda470625f004bcd9ac6324dd9c1897afe8f32638db643b70625e7efbcba472de1020c19178f94) Kq
private theorem o0U:n4D 1571450 1603488 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xf65eaa0722abe05461de7fd8773f5470d18151866eff5dcfde78c4fe0506158ffd6300c847f58414184164f53b154adcc9c05060b223d42a33388ae8414182005f4da08fb6f9be050604e07d2c67ac6eff24141806fd) Kq
private theorem o0V:n4D 1603488 1609895 0 7:=
 agree (xs:=[⟨19006,323,1609894,4340314509652857,0⟩]) Kq
private theorem o0R:osi 6 7 1500608 1609895 0 7:=
 (((osi.of_card o0a o0S).join (osi.of_card o0a o0T)).join ((osi.of_card o0a o0U).join (osi.of_card o0a o0V)))
private abbrev oZ4:=Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486
private theorem o0X:oZ4 1609895 1660614 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xf9acac3dd5d66054655b17e598009018cb414194679f8eafd8e258e5050649783e201e5ec998d814190986f8160b806a27405063b4b3df10f06cb61c01418d7f1f741e6bbe7cdc05062d8cbdc03be97e73301418a582) Kq
private theorem o0Y:oZ4 1660614 1696805 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 8 0xfbc02cda55586052679093edfa9591b55681499d275fb3d261299fc605267031bebeebb99c13281499af17fab21293bcde605266745be9c2b2f35aef814998b14fa2723ee0bbf105265e44fe7b7e6414fff815196711) Kq
private theorem o0Z:oZ4 1696805 1701332 0 7:=
 agree (xs:=[⟨19182,324,1701331,4433913506304727,0⟩]) Kq
private theorem o0W:osi 6 7 1609895 1701332 0 7:=
 ((osi.of_card o0a o0X).join ((osi.of_card o0a o0Y).join (osi.of_card o0a o0Z)))
private theorem o01:Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486 1701332 1726553 0 7:=
 agree (xs:=hWN 21754 283 52 0 0 7 0x3f61155f51a3f4149a5858fd4a75fe36678052692a3bf463801c66340149a3cc4fcdf3d0ea6aec05268bbe7f2b7f02cd5684149a20b0fc73b86352fa704c68499bf0ec830c83118149a041d) Kq
private theorem o02:Coverage 6 7 35583 14412 14412 14412 7 7 196482 568 22388312372263834809 1726553 1801780 0 7:=
 agree (xs:=hWN 35577 568 56 0 0 6 0x87b6d73c14cab60006df8ce1d46e493ce5354001b4f9b86f4b54545e6ea0006c915a1a69d786da7df0001afa588635b959f7b9d90006b33a6172f5496dfd1c0001a9c00) Kq
private theorem o00:osi 6 7 1701332 1801780 0 7:=
 ((osi.of_card o0a o01).join (osi.of_card o0b o02))
private theorem o04:Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486 1801780 1833302 0 7:=
 agree (xs:=hWN 21754 283 53 0 0 5 0x40ea612be2bdd0101bf95581a67a5e6a99e02037bfa302f07472a39250406f1daa0528e606c496a080dd781408e2a27ef22e4101b969b) Kq
private theorem o05:Coverage 6 7 35583 14412 14412 14412 7 7 196482 568 22388312372263834809 1833302 1839834 0 7:=
 agree (xs:=[⟨32180,568,1839833,38558102246459881,0⟩]) Kq
private theorem o06:Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486 1839834 1865961 0 7:=
 agree (xs:=hWN 21754 283 53 0 0 8 0x82c94a9ed704682038f1d1055fe95d3b92604071b09a0a6b660200688080e2fb24140c3e792e534101c52a28268386f206fb820388bc1049dd6c191bda04070e47e08d68291debec080e162ec1104766c6ff24101c1f9b) Kq
private theorem o07:Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486 1865961 1875759 0 7:=
 agree (xs:=hWN 21754 283 53 0 0 3 0x1062ab4a056c9a040727cba0beff5bfdeb8e080e49364171516fb41d50101c85aa) Kq
private theorem o08:Coverage 6 7 34001 14420 14420 14420 7 7 168808 547 20942475490395818443 1875759 1904015 0 7:=
 agree (xs:=[⟨30992,547,1904014,35721003191097361,0⟩]) Kq
private theorem o03:osi 6 7 1801780 1904015 0 7:=
 (((osi.of_card o0a o04).join (osi.of_card o0b o05)).join ((osi.of_card o0a o06).join ((osi.of_card o0a o07).join (osi.of_card o0c o08))))
private theorem o1a:Coverage 6 7 34001 14420 14420 14420 7 7 168808 547 20942475490395818443 1904015 1981827 0 7:=
 agree (xs:=hWN 33995 547 56 0 0 3 0x2054d4cb26df07c001e3d828095a2c3f59513000778151ff2deb82a2e61c001d7d99) Kq
private theorem o09:osi 6 7 1904015 1981827 0 7:=
 (osi.of_card o0c o1a)
private theorem o1c:Coverage 6 7 34001 14420 14420 14420 7 7 168808 547 20942475490395818443 1981827 2062753 0 7:=
 agree (xs:=hWN 33995 547 56 0 0 4 0x83dde254b8bc9b0007de6820d60c7c0dbf5d0001f394182b5f9fe28d65b0007bab6e07d33544f6aa80001e8c40) Kq
private theorem o1b:osi 6 7 1981827 2062753 0 7:=
 (osi.of_card o0c o1c)
private theorem o1e:Coverage 6 7 34001 14420 14420 14420 7 7 168808 547 20942475490395818443 2062753 2109981 0 7:=
 agree (xs:=hWN 33995 547 56 0 0 4 0x855b359a86910200080c87213e6ef5b68e9a0002003108498602b2838ff0007f52de109d831548d150001f9da3) Kq
private theorem o1d:osi 6 7 2062753 2109981 0 7:=
 (osi.of_card o0c o1e)
private theorem o1g:Coverage 6 7 34001 14420 14420 14420 7 7 168808 547 20942475490395818443 2109981 2130397 0 7:=
 agree (xs:=hWN 33995 547 56 0 0 2 0x8601736338787f00082077216c8fbddfe440000205c55) Kq
private theorem o1f:osi 6 7 2109981 2130397 0 7:=
 (osi.of_card o0c o1g)
private theorem o1j:Coverage 6 7 34001 14420 14420 14420 7 7 168808 547 20942475490395818443 2130397 2152015 0 7:=
 agree (xs:=hWN 33995 547 56 0 0 4 0x86aff867710de800083593a1a2118f6b9ccf40020c38a866098f3af0c9200082c31a19037a8a125c540020a05b) Kq
private theorem o1k:Coverage 6 7 21760 8109 8109 8109 7 7 126208 283 2511016333756830486 2152015 2168828 0 7:=
 agree (xs:=hWN 21754 283 53 0 0 6 0x22e5708fb013e004508bfdc5bfecd139178008a10c418b65915a7824681142010f16a81a274794e02283d7e62cf8a486785b4045075b54596538c47b6a408a0e0dc) Kq
private theorem o1i:osi 6 7 2130397 2168828 0 7:=
 ((osi.of_card o0c o1j).join (osi.of_card o0a o1k))
private theorem o1m:Coverage 6 7 36042 17433 17433 17433 7 7 138421 600 37191390271896002148 2168828 2228276 0 7:=
 agree (xs:=[⟨34165,600,2228275,63402572412137632,0⟩]) Kq
private theorem o1l:osi 6 7 2168828 2228276 0 7:=
 (osi.of_card o0d o1m)
private theorem o1s:Coverage 6 7 36042 17433 17433 17433 7 7 138421 600 37191390271896002148 2228276 2243267 0 7:=
 agree (xs:=[⟨34216,600,2243266,63635389155585062,0⟩]) Kq
private theorem o1r:osi 6 7 2228276 2243267 0 7:=
 (osi.of_card o0d o1s)
private theorem o0O:Coverage 6 7 36042 17433 17433 17433 7 7 138421 600 37191390271896002148 2243267 2290993 0 7:=
 agree (xs:=[⟨34377,600,2290992,64372467325974559,0⟩]) Kq
private theorem o0N:osi 6 7 2243267 2290993 0 7:=
 (osi.of_card o0d o0O)
private theorem o0Q:Coverage 6 7 36042 17433 17433 17433 7 7 138421 600 37191390271896002148 2290993 2317589 0 7:=
 agree (xs:=[⟨34469,600,2317588,64795075864362648,0⟩]) Kq
private theorem o0P:osi 6 7 2290993 2317589 0 7:=
 (osi.of_card o0d o0Q)
theorem n2t:n0R 6 7:=osi.complete ((((((((((((((o0J.join o1h).join o0R).join o0W).join o00).join o03).join o09).join o1b).join o1d).join o1f).join o1i).join o1l).join o1r).join o0N).join o0P)
private def o1P:List Node:=hWO 1 0 8 17 64 1 4237744 0x5368a20a8d444f6696652dc22a7e690de2c6cf87c4ab011f805f7eaadbfb8cc93d944490da2363659c8bfe43176d8986e244116548e897b567cc4435d5d338efcc85db4f1201b0008d7d55a88dd98d6208afbd0ab17eb90aedca24b3348856cc4429f9a214449109c48884a1e43008880120bd108a4a884213441f09a1803900077a68837da430066000d5c91063008600b4001724a18aec91050c08825084410d4a2079191035bc8817704409ff2204225100664880000440000220000110eb5288716242 (hWO 1 703 9 18 64 4965 6103128 0xed61a27b82389f6feb1376a2112ed3ea27b79189f67cb12768e112ed14a27b6e289f6d43137675912ece2a27b60f89f6b8113757b510eca5227b50e89f6957137633912ec59a27b3ce89f66a5137529d10ebfaa27b23b89f633b1375cbd12eb81a27b03589f5ecf137580512e92ca23ad8e89f58f713751bd12ea0f227a9fa89d7baece39fb088af6119c70c510b9ce48800298010e37ab11d45329840445775e1562dcf0857a4d4480000005d129102e44089d0e9561670c4344918cee14aaad6471448af602241718cc568b911b1165609f1a20 (hWO 138 122301 8 17 26 15447 14977406 0x1df568a0063000030803be6515df208a0054800029403bdef15db69890045000020c03bd6715de998a0032800017803bcc915dad089001d00000cc03bc1315dde88a0004800000003bb4115da0389 ([])))
private theorem o0e:Card 23 9 32000 13792 93108 312 44376043695291587442:=by
 have hp:aa1 23 9 32000 13792 93108 312 0 4237312 o1P=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDv:=Coverage 23 9 32000 13792 13792 13792 9 9 93108 312 44376043695291587442
private theorem o1u:oDv 3014633 4130122 0 9:=
 agree (xs:=hWN 31977 312 56 0 0 8 0xaddbc3c8071a4b024fc1526ada691f619b2440ebd792ea8cd386c8bb18203aef9eb2990e68bbed8c8811ba562aa39006a20df192046e2d6f283ae05b5765c6014b7154e9e0f51694e925b052d567326d8bed896040dc1cb39e49) Kq
private theorem o1v:oDv 4130122 4847383 0 9:=
 agree (xs:=hWN 31977 312 56 0 0 7 0x2ff3268039410980049f716bd29e5cb92743100121819eea3e0e2bb45d480246c9b8b7f9455e0b963a00914d8d6d60e018712f99408c3a2b2b2f32f3cfb92b702308682ec1aafa7cae509809409164) Kq
private theorem o1t:oDv 3014633 4847383 0 9:=
 (o1u.join o1v)
private theorem o1x:oDv 4847383 5494664 0 9:=
 agree (xs:=hWN 31977 312 56 0 0 8 0xd094caedbbd0570014f5e1f3be633d83811e40052e843cd5c3cbc57d82a00147e3fb2da1da49957fcc0050d56cc9766b302e06c00013ec7671cad90f7bf5880004e58dcc4e2d91225ff7400133ff7f09479e828ea908004b7b7b) Kq
private theorem o1y:oDv 5494664 5704833 0 9:=
 agree (xs:=hWN 31977 312 56 0 2 6 0xf58f1a4c369f54000570c80f56807786f2b8400056b3a2353e1142d35ba0000565ac43501a45a9793c7c0055d0c534c54f0affe5008005546c63475a7e206a377c00548f27) Kq
private theorem o1w:oDv 4847383 5704833 0 9:=
 (o1x.join o1y)
theorem n26:bhT 23 9:=⟨32000,13792,93108,312,44376043695291587442,o0e,(o1t.join o1w)⟩
private def o1I:List Node:=hWO 33 0 8 17 64 1 3784248 0x15f8002070882b02622d552c19543002a2c8c74a41622939803d5f509442642a0c6217753a1611ce0efb6508de274149d010a47ec85afa0844713008becb1c39d58885e401475a843ebc902ecbd087aa400efc4638f6e4228d6104d5e84300508418a8802f4b188b67a425873212ace9094af0849f9e424bb32024f01091b48848774424097211eb5108e560806e024233b7211833108b4308453544225b320116e9087da08437d4421868210a709082c00800000420000210000108000084e1e2426ca01f (hWO 1 747 9 18 64 5267 6006365 0x1c69141b8d0e8338d8a8371b0107c67141b904183b86568271a6d07c64b41b8ff183b860282719c507c61e41b8f9283b8c8e8370b1905c7a441f8ba98338c148370a2505c76341f8b1f8338b8283708f905c713c1f8a748338ace837155907c4f641b899f83389ec837138107c47941b889183388ca837112507c3d941b8aa383b806c8270e1107c30541b88ce83b3eb48262df90788b241a496b629805241482bcc42d8907d7f62418000000766f1468d7e188bae320ba3b8a316b9840b94ca0d6ce0410b81c217110946596d9050c2a31373aaa3 (hWO 131 116355 8 17 19 16197 15342746 0x39b9d0a03a101001300736e217946908039001000a807364e17941d08037c01000000735aa1793c50803660101b080f270a13936108034b01 ([])))
private theorem oZ7:Card 27 8 30000 14815 81339 327 46510014657925764376:=by
 have hp:aa1 27 8 30000 14815 81339 327 0 3783815 o1I=true:=by decide+kernel
 refine n4G hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev o1R:=Coverage 27 8 30000 14815 14815 14815 8 8 81339 327 46510014657925764376
private theorem o0q:o1R 3538917 5863145 0 8:=
 agree (xs:=hWN 29973 327 56 0 0 8 0xdd945682a713b200165dba362e0ec37dee2500056f7b0d3e512bb434d4400151e1e321f4852dff359c004e70f7bc4744d34c96cb0231e69c6d62be7fa1a363008c3f947afb9f8099a0af305f0160729958c767042b4017bb611b) Kq
private theorem o0r:o1R 5863145 6239661 0 8:=
 agree (xs:=hWN 29973 327 56 0 0 3 0x3a3dd1299a9d04c005f35ace493c3ec643088001740fdb8438c6f51294f8005b3d6f) Kq
private theorem o0p:o1R 3538917 6239661 0 8:=
 (o0q.join o0r)
theorem n1z:bhT 27 8:=⟨30000,14815,81339,327,46510014657925764376,oZ7,o0p⟩
end aaa.adH
end
