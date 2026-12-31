import ProximityPrize.SubmissionLower.FourthVault107
import ProximityPrize.SubmissionLower.PeakHeight7114
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}

def grantVault(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(980-h)*Z₀⟩

theorem grantVault_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(980-h))(hl:L≤J)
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
  (show Q-Vault.level M J≤(∑i,Vault.work M (μ i))+α*(980-h) by omega)
 have hh:=Nat.mul_le_mul_right (980-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega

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
  VaultSlide (grantVault M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(980-h)*Z₀) L h:=by
 simp only[vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantVault]
 omega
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
 left:packed36 w z p R 0=Q.left
 mid:packed36 w z p R 1=Q.mid
 right:packed36 w z p R 2=Q.right

variable{X₀ Y₀:Quadratic}
theorem Rates.price(h:Rates w z p R X₀)(m:ℕ):
  X₀.cost m=2*packed36 w z p R m:=by
 rw[←Ribbon.curve_eq,Ribbon.curve,h.left,h.mid,h.right]
 rfl

def rimCheck(a w z p R m:ℕ):=decide (
 m+w≤a+R∧2*w≤ m+R∧2*z≤R∧p≤R∧3*z≤w∧R+1≤p+z∧2*R+2≤w+z)

theorem rim_sound(h:rimCheck a w z p R m=true):Rim a w z p R m:=by
 rw[rimCheck,decide_eq_true_eq] at h
 exact⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩


def samples(w z p R:ℕ):Quadratic:=
 ⟨quick36 w z p R 0,quick36 w z p R 1,quick36 w z p R 2⟩
theorem sampled(w z p R:ℕ):Rates w z p R (samples w z p R):=
 ⟨(quick36_eq ..).symm,(quick36_eq ..).symm,(quick36_eq ..).symm⟩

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
 omega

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
 omega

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
  Sliding (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(980-h)*Z₀) L h:=by
 rw[bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=fourthTest_sound (sampled ..) (sampled ..) hf
 refine⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
 dsimp only[grantVault]
 omega
end Aster71.Bevel.Tilt.Four
end
end
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤980):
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
 exact hr.below.strict hs hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤980)(hline:OnLine p q N h 980)
  (hi:i≤(131071+N)*b∨132051*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132051*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132051 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132051 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132051*b≤ i)(hj:max i (132051*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(980-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132051*b)) 980)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(980-N)*R) c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 980)
  (hh:h≤980)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(980-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(980-N)*R) (δ+(980-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 980).sub hq (hn.trans hh) hh le_rfl).right R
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

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤980):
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
theorem tilt_line_from(hn:N≤h)(hh:h≤980)(hline:OnLine p q N h 980)
  (hi:i≤(131071+N)*b∨132051*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132051*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132051 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132051 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132051*b≤ i)(hj:max i (132051*b)≤j)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(980-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (132051*b)) 980)
  (h₂:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(980-N)*R) c j N)(h₃:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 980)
  (hh:h≤980)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(980-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(980-N)*R) (δ+(980-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 980).sub hq (hn.trans hh) hh le_rfl).right R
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
 ∀M,T.floorAt M≤(∑i,Vault.work M (μ i))+Vault.level M L+T.depthAt M*(980-h)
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
 decide (d≤e∧(i=131071*b∨132051*b≤ i)∧max i (132051*b)≤j ∧
  e*(j+178305-(131071+621))+j+131071*(a-b)≤m*178305 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.fund(x:Window)(h:ℕ):=
 grantVault x.order x.wage x.rebate x.decay h
def Window.bound(x:Window)(h:ℕ):=x.charge+(980-h)*x.decay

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
 edge (x.bound 621) c (max x.lower ((131071+621)*b)) 621 && edge x.charge c (max x.lower (132051*b)) 980 &&
 edge (x.bound 621) c x.upper 621 && edge x.charge c x.upper 980 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.basic_sound{x:Window}
  (hx:x.basic T b u g a w z p t r l d c=true)
  (hn:621≤h)(hh:h≤980)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.guard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  VaultPlan (x.fund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.bound h) c:=by
 simp only[basic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[guard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+621) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+621) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+621)*b∨132051*b≤x.lower:=by omega
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.heightDown ha hn hr hh,vaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.changing_from (N:=621) (R:=x.decay) hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def Window.quad(x:Window)(T:Stipend)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
 x.guard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.bound 621) c (max x.lower ((131071+621)*b)) 621 && edge x.charge c (max x.lower (132051*b)) 980 &&
 edge (x.bound 621) c x.upper 621 && edge x.charge c x.upper 980 &&
 Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.quad_sound{x:Window}
  (hx:x.quad T b u g a w z p R r l d c=true)
  (hn:621≤h)(hh:h≤980)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.guard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  Tilt.Four.Flexible (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
   x.level x.stride (x.bound h) c:=by
 simp only[quad,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[guard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+621) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+621) by omega)
  unfold limitAt
  omega
 have hi':x.lower≤(131071+621)*b∨132051*b≤x.lower:=by omega
 have hleft:=Tilt.Four.corner_soundB hA hB h₀
 exact⟨he,Tilt.heightDown ha hn hr hh,Tilt.Four.bars_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.Four.changing_from (N:=621) (R:=x.decay) hn ha hi' hj hleft
   (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Aster71.Bevel
end
