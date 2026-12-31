import ProximityPrize.SubmissionLower.JetVault
import ProximityPrize.SubmissionLower.JetQuick
import ProximityPrize.SubmissionLower.JetFund1091
import ProximityPrize.SubmissionLower.Windows107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.TallJetTilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
def GoodB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c+h*Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h+h*Jet.credit l a w z q₀ L₀

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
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
 have hd₁:=hr.add (hh.right (Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e))
 have hc₁:=hs.add (hh.right (Jet.credit l a w z q₀ L₀))
 exact hd₁.below.strict hc₁ hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
  (hi:i≤(131071+N)*b∨132162*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132162*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132162 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132162 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132162*b≤ i)(hj:max i (132162*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132162*b)) 1091)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-N)*R) c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1091)
  (hh:h≤1091)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(1091-N)*R) (δ+(1091-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 1091).sub hq (hn.trans hh) hh le_rfl).right R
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

def cornerB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀+h*(Jet.quickFirst (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l+
    Jet.offset (l+1) u e (valueCount a w z q₀ L₀) (valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))) <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+h*Jet.quickFirst a w z q₀ w L₀ l)


theorem corner_soundB(ha:Model a w z q₀)(ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (h₃:Jet.WindowFits a w z q₀ w L₀ l)
  (h₄:Jet.WindowFits (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l)
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC,Jet.debit,Jet.credit]
 rw[Jet.first_quick h₃,Jet.first_quick h₄]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc


def checkFit(a w z p L l:ℕ):=
 decide (2*w≤a∧a≤l∧2*(a+w-L)≤w∧a+w-L≤2*z∧a+w-L≤p)
theorem fit_sound(h:checkFit a w z p L l=true):
  Jet.WindowFits a w z p w L l∧2*w≤L:=by
 rw[checkFit,decide_eq_true_eq] at h
 exact⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,by omega⟩,by omega⟩

end Aster71.Bevel.TallJetTilt
end
noncomputable section
namespace Aster71.Bevel
section
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
def grantTallJet(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1091-h)*Z₀⟩

theorem grantTallJet_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(1091-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantTallJet M B C Z₀ h).paid μ:=by
 dsimp only[Vault.paid,grantTallJet]
 have hv:Vault.level M L≤Vault.level M J:=by
  unfold Vault.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-Vault.level M J≤(∑i,Vault.work M (μ i))+α*(1091-h) by omega)
 have hh:=Nat.mul_le_mul_right (1091-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega

theorem tallCheck_sound(h₀:vaultCheck b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  VaultSlide (grantTallJet M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1091-h)*Z₀) L h:=by
 simp only[vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantTallJet]
 omega
end
section
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}{T:Stipend}
def Window.tallGuard(x:Window)(T:Stipend)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132162*b≤ i)∧max i (132162*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.tallFund(x:Window)(h:ℕ):=
 grantTallJet x.order x.wage x.rebate x.decay h
def Window.tallBound(x:Window)(h:ℕ):=x.charge+(1091-h)*x.decay

theorem Window.tallLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.tallGuard T b a d=true)(hl:L≤x.upper)(ht:T.tallMet L h μ):
  (x.tallFund h).paid μ:=by
 simp only[tallGuard,decide_eq_true_eq] at hx
 exact grantTallJet_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.tallBasic(x:Window)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=TallJetTilt.cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.tallGuard T b a d &&
 (TallJetTilt.checkFit a w z p L₀ l && TallJetTilt.checkFit (a-b) (w-u) (z-t) (p-r) (L₀-L₁) l &&
  decide (L₀-L₁-(a-b)≤L₀-a)) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.tallBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.tallBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.tallBasic_sound{x:Window}
  (hx:x.tallBasic T b u g a w z p t r l d c=true)
  (hn:981≤h)(hh:h≤1091)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.tallGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  JetPlan (x.tallFund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.tallBound h) c:=by
 simp only[tallBasic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,⟨⟨hL,hL₀⟩,hL₁⟩⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[tallGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+981)*b∨132162*b≤x.lower:=by omega
 obtain⟨hX,hX'⟩:=TallJetTilt.fit_sound hL
 obtain⟨hY,hY'⟩:=TallJetTilt.fit_sound hL₀
 have hleft:=TallJetTilt.corner_soundB hM hN hF hG hX hY h₀
 exact⟨he,TallJetTilt.heightDown ha hn hr hh,tallCheck_sound hm _ _ _,hX.labels,hX.tall,hX',hY.tall,hY',hL₁,hw,
  TallJetTilt.changing_from (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (TallJetTilt.corner_soundB hM hN hF hG hX hY h₁) (TallJetTilt.corner_soundB hM hN hF hG hX hY h₂) (TallJetTilt.corner_soundB hM hN hF hG hX hY h₃) hh hl hr hd⟩

end
end Aster71.Bevel
end
