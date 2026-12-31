import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.JetFund1091
import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.MixedAffine
import ProximityPrize.SubmissionLower.SimpleGuard107
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}

def grantMixed(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1091-h)*Z₀⟩

theorem grantMixed_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(1091-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantMixed M B C Z₀ h).paid μ:=by
 dsimp only[Vault.paid,grantMixed]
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

theorem mixedVaultCheck_sound(h₀:vaultCheck b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  VaultSlide (grantMixed M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1091-h)*Z₀) L h:=by
 simp only[vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantMixed]
 omega
end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
theorem mixedHeightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

/-- The left endpoint moves with the minimum available height N. -/
theorem mixedTiltLine(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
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

theorem mixedChanging(hn:N≤h)(hs:allowed (131071+N) j m e)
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
 have hx:=mixedHeightDown hs hn (hh₀.trans hr) hh
 have hy:=mixedHeightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (mixedTiltLine hn hh hq hi) hq hx₀
  (mixedHeightDown hs le_rfl hleft (hn.trans hh)) hx
  (mixedHeightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (mixedHeightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (mixedHeightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (mixedHeightDown hs hn hr hh) hy hA hB

end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}
variable{δ M B C Z₀ R:ℕ}
variable{T:Stipend}
def Window.mixedGuard(x:Window)(T:Stipend)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132162*b≤ i)∧max i (132162*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.mixedFund(x:Window)(h:ℕ):=
 grantMixed x.order x.wage x.rebate x.decay h
def Window.mixedBound(x:Window)(h:ℕ):=x.charge+(1091-h)*x.decay

theorem Window.mixedLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.mixedGuard T b a d=true)(hl:L≤x.upper)(ht:T.tallMet L h μ):
  (x.mixedFund h).paid μ:=by
 simp only[mixedGuard,decide_eq_true_eq] at hx
 exact grantMixed_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.mixedBasic(x:Window)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.mixedGuard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.mixedBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.mixedBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.mixedBasic_sound{x:Window}
  (hx:x.mixedBasic T b u g a w z p t r l d c=true)
  (hn:981≤h)(hh:h≤1091)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.mixedGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  VaultPlan (x.mixedFund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.mixedBound h) c:=by
 simp only[mixedBasic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[mixedGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+981)*b∨132162*b≤x.lower:=by omega
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.mixedHeightDown ha hn hr hh,mixedVaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.mixedChanging (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical

def Sheet.mixedQuadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 MixedAffine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.mixedQuadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.mixedQuadPage k (k.prefix g true false) s.fast && s.mixedQuadPage k (k.prefix g true true) s.fast &&
  s.mixedQuadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.mixedQuadPage k (Affine.lane k.lane) s.fast)

def Sheet.mixedQuadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.mixedQuadPage k (Affine.lane k.lane) s.fast &&
 s.mixedQuadPage k (k.seven true) s.slow &&
 s.mixedQuadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.mixedQuad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.mixedQuadSeven k else s.mixedQuadBase k g

def Sheet.mixedLinearPage(s:Sheet)(k:Info):=
 MixedAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.mixedLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.mixedLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.mixedSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 MixedAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   5 5 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w 5 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w 5 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w 5 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w 5 6 s.c &&
   s.fast.test (ordinaryPlan s.a s.w k.b k.u 7) s.w 5 7 s.c else true)

def Sheet.mixedTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.mixedQuad k g else if k.family=1 then s.mixedLine k g else s.mixedSimple k g

end Aster71.Step14
end
end
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def mixedEmpty:Stipend:=⟨fun _=>0,fun _=>0⟩

def Sheet.mixedCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.mixedTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.mixedBasic mixedEmpty k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def MixedCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.mixedCheck k g x=true

def mixedScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.mixedCheck k g x && mixedScan k g (x.upper+1) j rest

theorem mixedScanned{xs:List (Sheet×Window)}(hx:mixedScan k g i j xs=true):
  MixedCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[mixedScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[mixedScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem MixedCovered.join(ha:MixedCovered k g i j)(hb:MixedCovered k g j l):MixedCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

theorem Sheet.mixedTerms(hc:s.mixedCheck k g x=true):
  s.mixedTest k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (x.mixedBasic mixedEmpty k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[mixedCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
