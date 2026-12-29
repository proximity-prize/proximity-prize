import ProximityPrize.SubmissionLower.VaultFees107
import ProximityPrize.SubmissionLower.PeakHeight7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
theorem heightDown {K : ℕ} (ha : allowed (131071+K) j m e) (hn : K≤h) (hl : L≤j) (hh : h≤1007) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-(131071+K) by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hm : OnLine p q δ₀ δ δ₁)
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i') (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k') :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
    (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Bevel.poles a w z q₀ L₀))
  have hs := (((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from (hn : N≤h) (hh : h≤1007) (hline : OnLine p q N h 1007)
    (hi : i≤(131071+N)*b ∨ 132078*b≤ i) :
    OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132078*b)) := by
  rcases hi with hi | hi
  · have hl := hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
    have hu := hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega))
    rw [max_eq_right hi,max_eq_right hl,max_eq_right hu]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega)).trans hi
    have hy := (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
    rw [max_eq_left hy,max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

theorem changing_from (hn : N≤h) (hs : allowed (131071+N) j m e)
    (hi : i≤(131071+N)*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1007-N)*R) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132078*b)) 1007)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1007-N)*R) c j N) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1007-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1007-N)*R) (δ+(1007-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1007).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs hn (hh₀.trans hr) hh
  have hy := heightDown hs hn le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
    (heightDown hs le_rfl hleft (hn.trans hh)) hx
    (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq hx₀
    (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
    (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB

end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {J₀ J₁ : ℕ}
def GoodB (b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c < creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h

theorem heightDown {K : ℕ} (ha : allowed (131071+K) j m e) (hn : K≤h) (hl : L≤j) (hh : h≤1007) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-(131071+K) by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hm : OnLine p q δ₀ δ δ₁)
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₀ c i i') (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₁ c k k') :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Four.degree a w z q₀ J₀ L₀))).add (hh.right (Four.depth a w z q₀ J₀ L₀))).add
    (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Four.poles a w z q₀ J₀ L₀))
  have hs := (((((ht.right (Four.count a w z q₀ J₀ L₀)).add (hj.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Four.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
    (hh.right (Four.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).scale (l+1)).add (hh.right (Four.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from (hn : N≤h) (hh : h≤1007) (hline : OnLine p q N h 1007)
    (hi : i≤(131071+N)*b ∨ 132078*b≤ i) :
    OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132078*b)) := by
  rcases hi with hi | hi
  · have hl := hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
    have hu := hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega))
    rw [max_eq_right hi,max_eq_right hl,max_eq_right hu]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega)).trans hi
    have hy := (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
    rw [max_eq_left hy,max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

theorem changing_from (hn : N≤h) (hs : allowed (131071+N) j m e)
    (hi : i≤(131071+N)*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1007-N)*R) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (132078*b)) 1007)
    (h₂ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1007-N)*R) c j N) (h₃ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1007-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1007-N)*R) (δ+(1007-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1007).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs hn (hh₀.trans hr) hh
  have hy := heightDown hs hn le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
    (heightDown hs le_rfl hleft (hn.trans hh)) hx
    (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq hx₀
    (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
    (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB


def economic (a w z p R₀ L c d h e : ℕ) :=
  rapidFull a w z p R₀ c d h e - fastRows a w (a+w-L) c d h e
def localOK (a w z p R₀ L : ℕ) :=
  checksFit a w z p (a+w-L) 0 &&
    decide (a+w-L≤R₀ ∧ w≤a ∧ R₀=2*z ∧ z≤p ∧ p≤R₀ ∧ 2*R₀≤w)
theorem localOK_sound (hh : localOK a w z p J₀ L=true) :
    Fit a w z p (a+w-L) ∧ a+w-L≤J₀ ∧ Regular a w z p J₀ := by
  rw [localOK,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨(fit_sound hh.1).toFit,hh.2⟩
def cornerB (b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic a w z q₀ J₀ L₀ 0 1 0 0+h*economic a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
    +h*economic a w z q₀ J₀ L₀ 0 0 0 1 <
    (l+1)*(n*economic a w z q₀ J₀ L₀ 1 0 0 0+L*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
      h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)



theorem corner_soundB (ha : localOK a w z q₀ J₀ L₀=true)
    (ht : localOK (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)=true)
    (hc : cornerB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h=true) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h := by
  obtain ⟨hf,hj,hr⟩ := localOK_sound ha
  obtain ⟨hf',hj',hr'⟩ := localOK_sound ht
  dsimp only [GoodB,debitC,creditC]
  rw [count_value hf hj,count_value hf' hj',degree_value hf hj,degree_value hf' hj',
    depth_value hf hj,depth_value hf' hj',poles_value hf hj,poles_value hf' hj']
  simp only [cornerB,economic,rapidFull_eq hr,rapidFull_eq hr',decide_eq_true_eq] at hc
  exact hc

end Aster71.Bevel.Tilt.Four
end

noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ}
structure Stipend where
  floorAt : ℕ → ℕ
  depthAt : ℕ → ℕ
def Stipend.met {ι : Type} [Fintype ι] (T : Stipend) (L h : ℕ) (μ : ι → ℕ) :=
  ∀ M, T.floorAt M ≤ (∑ i,Vault.work M (μ i)) + Vault.level M L + T.depthAt M*(1007-h)
variable {T : Stipend}

structure Window where
  lower : ℕ
  upper : ℕ
  trim : ℕ
  level : ℕ
  stride : ℕ
  charge : ℕ
  order : ℕ
  wage : ℕ
  rebate : ℕ
  decay : ℕ

def Window.guard (x : Window) (T : Stipend) (b a d : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178324-(131071+621))+j+131071*(a-b)≤m*178324 ∧
    262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
    x.wage*T.depthAt x.order≤262144*x.decay)
def Window.fund (x : Window) (h : ℕ) :=
  grantVault x.order x.wage x.rebate x.decay h
def Window.bound (x : Window) (h : ℕ) := x.charge+(1007-h)*x.decay

theorem Window.licensed {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.guard T b a d=true) (hl : L≤x.upper) (ht : T.met L h μ) :
    (x.fund h).paid μ := by
  simp only [guard,decide_eq_true_eq] at hx
  exact grantVault_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.basic (x : Window) (T : Stipend) (b u g a w z p t r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := cornerB b u a w z p L₀ t r L₁ l x.level x.stride
  x.guard T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
  edge (x.bound 621) c (max x.lower ((131071+621)*b)) 621 && edge x.charge c (max x.lower (132078*b)) 1007 &&
  edge (x.bound 621) c x.upper 621 && edge x.charge c x.upper 1007 &&
  vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.basic_sound {x : Window}
    (hx : x.basic T b u g a w z p t r l d c=true)
    (hn : 621≤h) (hh : h≤1007) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.guard T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    VaultPlan (x.fund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [guard,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed (131071+621) x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178324-(131071+h)≤x.upper+178324-(131071+621) by omega)
    unfold limitAt
    omega
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  have hi' : x.lower≤(131071+621)*b ∨ 132078*b≤x.lower := by omega
  have hleft := corner_soundB hM hN hF hG h₀
  exact ⟨he,Tilt.heightDown ha hn hr hh,vaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.changing_from (N:=621) (R:=x.decay) hn ha hi' hj hleft
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def Window.quad (x : Window) (T : Stipend) (b u g a w z p R r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
  x.guard T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  edge (x.bound 621) c (max x.lower ((131071+621)*b)) 621 && edge x.charge c (max x.lower (132078*b)) 1007 &&
  edge (x.bound 621) c x.upper 621 && edge x.charge c x.upper 1007 &&
  Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.quad_sound {x : Window}
    (hx : x.quad T b u g a w z p R r l d c=true)
    (hn : 621≤h) (hh : h≤1007) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.guard T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Flexible (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [quad,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [guard,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed (131071+621) x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178324-(131071+h)≤x.upper+178324-(131071+621) by omega)
    unfold limitAt
    omega
  have hi' : x.lower≤(131071+621)*b ∨ 132078*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  exact ⟨he,Tilt.heightDown ha hn hr hh,Tilt.Four.bars_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.Four.changing_from (N:=621) (R:=x.decay) hn ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Aster71.Bevel
end
