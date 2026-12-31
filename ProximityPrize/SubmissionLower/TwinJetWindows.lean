import ProximityPrize.SubmissionLower.JetWindows1091
import ProximityPrize.SubmissionLower.Windows107
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Bevel.Tilt.Four.DoubleLift
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
variable{J₀ J₁:ℕ}
def GoodB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c<creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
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
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1091-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (132162*b)) 1091)
  (h₂:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1091-N)*R) c j N)(h₃:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 1091)
  (hh:h≤1091)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1091-h)*R) c L h:=by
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


variable{G g y M B C Z₀:ℕ}
theorem bars_sound(h₀:bars b u a w z p R r G y m e δ M B C=true)(Z₀ L h:ℕ):
  Sliding (grantTallJet M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1091-h)*Z₀) L h:=by
 rw[bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=fourthTest_sound (sampled ..) (sampled ..) hf
 refine⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
 dsimp only[grantTallJet]
 omega
end Aster71.Bevel.Tilt.Four.DoubleLift
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L R:ℕ}{T:Stipend}
def Window.doubleQuad(x:Window)(T:Stipend)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
 x.tallGuard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.tallBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.tallBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.doubleQuad_sound{x:Window}
  (hx:x.doubleQuad T b u g a w z p R r l d c=true)
  (hn:981≤h)(hh:h≤1091)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.tallGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  Tilt.Four.Flexible (x.tallFund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
   x.level x.stride (x.tallBound h) c:=by
 simp only[doubleQuad,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[tallGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 have hi':x.lower≤(131071+981)*b∨132162*b≤x.lower:=by omega
 have hleft:=Tilt.Four.corner_soundB hA hB h₀
 exact⟨he,Tilt.Four.DoubleLift.heightDown ha hn hr hh,Tilt.Four.DoubleLift.bars_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.Four.DoubleLift.changing_from (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Aster71.Bevel
end
