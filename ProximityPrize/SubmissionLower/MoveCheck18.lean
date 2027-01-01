import ProximityPrize.SubmissionLower.MoveBill18
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 33000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Biv Banner Contact
structure Rule where
 den:ℕ
 fix:ℕ
 slope:ℕ
 cash:ℕ
 base:ℕ
 rise:ℕ
def Rule.Holds(b L h n s U:ℕ)(z:Rule):Prop:=
 z.den*s+(z.fix+z.slope*(h*b))≤z.cash+z.slope*(L+1074*b) ∧
 z.base+z.rise*n≤z.den*U+z.rise*132145
structure DeckRow where
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 t:ℕ
 bill:Bill
def DeckRow.depth(L h n:ℕ)(v:DeckRow):=
 limitAt (131071+h) (L+v.t*n) v.m v.e
def DeckRow.Valid(L h n:ℕ)(v:DeckRow):=
 Biv.allowed (131071+h) (L+v.t*n) v.m v.e
def DeckRow.Corner(b u L h n c:ℕ)(z:Rule)(v:DeckRow):Prop:=
 z.den*debit v.l v.a v.w b u (v.depth L h n) h v.bill.base c +
  (v.l+1)*v.bill.slope*(z.cash+z.slope*(L+1074*b)) +
  (v.l+1)*v.bill.gain*(z.rise*132145) <
 z.den*credit v.l v.a v.w b u (v.depth L h n) L h +
  (v.l+1)*v.bill.slope*(z.fix+z.slope*(h*b)) +
  (v.l+1)*v.bill.gain*(z.base+z.rise*n)
def DeckRow.checkCorner(b u L h n c:ℕ)(z:Rule)(v:DeckRow):Bool:=
 let g:=v.depth L h n
 let a:=v.a
 let w:=v.w
 let l:=v.l
 decide (z.den*((l+1)*(g*massFast (a-b) (w-u)+131071*degFast a w+
   h*derFast a w+262144*v.bill.base+c)+h*poleFast a w) +
  (l+1)*v.bill.slope*(z.cash+z.slope*(L+1074*b)) +
  (l+1)*v.bill.gain*(z.rise*132145) <
  z.den*((l+1)*(g*massFast a w+L*massFast (a-b) (w-u)+131071*degFast (a-b) (w-u)+
   h*derFast (a-b) (w-u))+h*poleFast (a-b) (w-u)) +
  (l+1)*v.bill.slope*(z.fix+z.slope*(h*b)) +
  (l+1)*v.bill.gain*(z.base+z.rise*n))
variable{a b c d e i j k l n m p q u r t w s L h U L₀ L₁ h₀ h₁ n₀ n₁:ℕ}
 {v:DeckRow}{z:Rule}
theorem DeckRow.check_sound(ha:v.w≤v.a)(hw:v.w-u≤v.a-b)
  (hc:v.checkCorner b u L h n c z=true):v.Corner b u L h n c z:=by
 unfold Corner
 dsimp only[debit,credit]
 rw[mass_fast ha,mass_fast hw,deg_fast ha,deg_fast hw,der_fast ha,der_fast hw,
  pole_fast ha,pole_fast hw]
 exact of_decide_eq_true hc
private theorem enter{d P Q f g u w S U A B:ℕ}(hd:0<d)
  (hs:d*S+f≤g)(hu:u≤d*U+w)(h:d*P+A*g+B*w<d*Q+A*f+B*u):
  P+A*S<Q+B*U:=by
 have h₀:=Nat.mul_le_mul_left A hs
 have h₁:=Nat.mul_le_mul_left B hu
 rw[←Nat.mul_lt_mul_left hd]
 ring_nf at h₀ h₁ h ⊢
 omega
theorem DeckRow.pay(hc:v.Corner b u L h n c z)(hd:0<z.den)
  (hg:z.Holds b L h n s U):v.bill.pays b u v.a v.w v.l v.m v.e v.t L h n c s U:=by
 have h₀:=enter hd hg.1 hg.2 hc
 rw[mul_assoc _ v.bill.slope,mul_assoc _ v.bill.gain] at h₀
 exact h₀
theorem DeckRow.line(hp:0<p+q)
  (hL:OnLine p q L₀ L L₁)(hh:OnLine p q h₀ h h₁)(hn:OnLine p q n₀ n n₁)
  (hv₀:v.Valid L₀ h₀ n₀)(hv:v.Valid L h n)(hv₁:v.Valid L₁ h₁ n₁)
  (h₀':v.Corner b u L₀ h₀ n₀ c z)(h₁':v.Corner b u L₁ h₁ n₁ c z):
  v.Corner b u L h n c z:=by
 have ht:=(hL.add (hn.scale v.t)).limits ((OnLine.fixed p q 131071).add hh) hv₀ hv hv₁
 have hr:=((((((ht.right (sizeBox (v.a-b) (v.w-u))).add
  (OnLine.fixed p q (131071*degBox v.a v.w))).add (hh.right (derBox v.a v.w))).add
  (OnLine.fixed p q (262144*v.bill.base))).add (OnLine.fixed p q c)).scale (v.l+1)).add
  (hh.right (poleBox v.a v.w))
 have hs:=(((((ht.right (sizeBox v.a v.w)).add (hL.right (sizeBox (v.a-b) (v.w-u)))).add
  (OnLine.fixed p q (131071*degBox (v.a-b) (v.w-u)))).add
  (hh.right (derBox (v.a-b) (v.w-u)))).scale (v.l+1)).add (hh.right (poleBox (v.a-b) (v.w-u)))
 have ha:=((hr.scale z.den).add (((OnLine.fixed p q z.cash).add
  ((hL.add (OnLine.fixed p q (1074*b))).scale z.slope)).scale ((v.l+1)*v.bill.slope))).add
  (OnLine.fixed p q ((v.l+1)*v.bill.gain*(z.rise*132145)))
 have hb:=((hs.scale z.den).add (((OnLine.fixed p q z.fix).add
  ((hh.right b).scale z.slope)).scale ((v.l+1)*v.bill.slope))).add
  (((OnLine.fixed p q z.base).add (hn.scale z.rise)).scale ((v.l+1)*v.bill.gain))
 exact ha.below.strict hb hp h₀' h₁'
def DeckRow.check(b u L₀ L₁ n₀ n₁ r c:ℕ)(z:Rule)(v:DeckRow):Bool:=
 v.bill.test b u v.a v.w v.l v.m v.e r v.t &&
 decide (0<z.den∧(L₀=132024*b∨132145*b≤L₀)∧132145*b≤L₁ ∧
  v.e*(L₁+v.t*n₁+178295-132024)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178295) &&
 v.checkCorner b u L₀ 953 n₀ c z && v.checkCorner b u L₁ 953 n₀ c z &&
 v.checkCorner b u (max L₀ (132145*b)) 1074 n₀ c z && v.checkCorner b u L₁ 1074 n₀ c z &&
 v.checkCorner b u L₀ 953 n₁ c z && v.checkCorner b u L₁ 953 n₁ c z &&
 v.checkCorner b u (max L₀ (132145*b)) 1074 n₁ c z && v.checkCorner b u L₁ 1074 n₁ c z
private theorem low(hf:953≤h)(hh:h≤1074)(hz:OnLine p q 953 h 1074)
  (hi:L₀=132024*b∨132145*b≤L₀):
  OnLine p q L₀ (max L₀ ((131071+h)*b)) (max L₀ (132145*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:132024≤132145))]
   exact((OnLine.fixed p q 131071).add hz).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132145 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
theorem DeckRow.funded(hx:v.check b u L₀ L₁ n₀ n₁ r c z=true)
  (hf:953≤h)(hh:h≤1074)(hl:L₀≤L)(hr:L≤L₁)
  (hm:n₀≤n)(hn:n≤n₁)(hd:(131071+h)*b≤L)
  (hg:z.Holds b L h n s U):
  Funding b u v.a v.w v.l v.m v.e r v.t L h n c s U v.bill:=by
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩:=hx
 have htest:=ht
 simp only[Bill.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,_,hw,hw',_⟩,_⟩,_⟩:=htest
 have safe {i k j:ℕ} (h₁:i≤L₁) (h₂:953≤k) (h₃:k≤1074) (h₄:j≤n₁):
   v.Valid i k j∧i+131071*(v.a-b)≤v.depth i k j:=by
  have hv:=Nat.mul_le_mul_left v.t h₄
  have hy:=Nat.mul_le_mul_left v.e
   (show i+v.t*j+178295-(131071+k)≤L₁+v.t*n₁+178295-132024 by omega)
  unfold Valid Biv.allowed depth limitAt
  omega
 have hsafe:=safe hr hf hh hn
 refine⟨ht,hsafe.1,hsafe.2,pay ?_ hz hg⟩
 have hc':=(max_le hl hd).trans hr
 have he':=max_le (hl.trans hr) hj
 have part {d:ℕ} (hm':d≤n₁)
   (h₀:v.checkCorner b u L₀ 953 d c z=true)(h₁:v.checkCorner b u L₁ 953 d c z=true)
   (h₂:v.checkCorner b u (max L₀ (132145*b)) 1074 d c z=true)
   (h₃:v.checkCorner b u L₁ 1074 d c z=true):
   v.Corner b u L h d c z:=by
  obtain⟨p,q,hp,hq⟩:=weights hf hh
  have hs:953≤1074:=by decide
  have h₄:=line hp (low hf hh hq hi) hq (OnLine.fixed p q d)
   (safe (hl.trans hr) le_rfl hs hm').1 (safe hc' hf hh hm').1 (safe he' hs le_rfl hm').1
   (check_sound hw hw' h₀) (check_sound hw hw' h₂)
  have h₅:=line hp (OnLine.fixed p q L₁) hq (OnLine.fixed p q d)
   (safe le_rfl le_rfl hs hm').1 (safe le_rfl hf hh hm').1 (safe le_rfl hs le_rfl hm').1
   (check_sound hw hw' h₁) (check_sound hw hw' h₃)
  obtain⟨p,q,hp,hq⟩:=weights (max_le hl hd) hr
  exact line hp hq (OnLine.fixed p q h) (OnLine.fixed p q d)
   (safe hc' hf hh hm').1 (safe hr hf hh hm').1 (safe le_rfl hf hh hm').1 h₄ h₅
 obtain⟨p,q,hp,hq⟩:=weights hm hn
 exact line hp (OnLine.fixed p q L) (OnLine.fixed p q h) hq
  (safe hr hf hh (hm.trans hn)).1 hsafe.1 (safe hr hf hh le_rfl).1
  (part (hm.trans hn) ha hb hc he) (part le_rfl hg₀ hg₁ hg₂ hg₃)
end Aster71.Swell.MarkMove18
