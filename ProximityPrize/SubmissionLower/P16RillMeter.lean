import ProximityPrize.SubmissionLower.P16Slateord7_14
import ProximityPrize.SubmissionLower.P16CliffAward
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 36000

section UnitCliffWindow
set_option maxHeartbeats 36000000
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

def liftTest (X₀ Y₀ : Quadratic) (b u a w z p R r g y m e δ M B C j : ℕ) :=
  lnZ (payAt m e 0 j) fun t =>
  lnZ (anchor w u R t j) fun θ =>
  lnZ (raisedDegree a w b u R θ j) fun A =>
  lnZ (tightened b u a w z p R r g y θ j) fun f =>
  lnZ (B*squareAt M j) fun bs =>
  decide (a≤A ∧ a+w-y≤A+w-f ∧ t≤θ ∧ θ≤m ∧ bs≤δ+C) &&
    hotTest (A-b) (w-u) (z-2) (p-r) m &&
    lnZ (δ+C-bs) fun rem =>
    fourthTest X₀ Y₀ b u A w z p R r g f θ j rem

def lifts (b u a w z p R r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ 2≤z ∧ r≤p ∧ 4≤R ∧ b+g≤a+w-y) &&
  withQuad (samples w z p R) fun X₀ =>
  withQuad (samples (w-u) (z-2) (p-r) (R-4)) fun Y₀ =>
  Tests.check (liftTest X₀ Y₀ b u a w z p R r g y m e δ M B C) (b+u+1)

theorem lifts_sound (h₀ : lifts b u a w z p R r G y m e δ M B C=true) (Z₀ L h : ℕ) :
    Flight (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1030-h)*Z₀) L h := by
  rw [lifts,Bool.and_eq_true,decide_eq_true_eq,withQuad_eq,withQuad_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [liftTest,lnZ_eq,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  omega
end Pine71.Bevel.Tilt.Four
end

noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ} {T : Pay}

def Window.rated (x : Window) (T : Pay) (b a d : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315 ∧
    0<T.K ∧ x.order=T.M ∧
    262144*T.K*x.rebate ≤ x.wage*(T.floor-T.rate*(j-132101*b)) ∧
    x.wage*(T.rate*b) ≤ 262144*T.K*x.decay)

theorem Window.granted {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.rated T b a d=true) (hl : L≤x.upper) (hh : h≤1030)
    (ht : award T b L (131071+h) μ) :
    (x.fund h).total μ := by
  simp only [rated,decide_eq_true_eq] at hx
  obtain ⟨_,_,_,_,hk,hm,hc,hz⟩ := hx
  have he : L-(131071+h)*b ≤ x.upper-132101*b+b*(1030-h) := by
    have hu := Nat.mul_le_mul_right b hh
    rw [Nat.mul_sub,add_mul,mul_comm b h,mul_comm b 1030]
    omega
  have hw := Nat.mul_le_mul_left T.rate he
  rw [mul_add,←mul_assoc] at hw
  unfold award at ht
  have h₀ : T.floor-T.rate*(x.upper-132101*b) ≤
      T.K*(∑ i,squareAt T.M (μ i))+T.rate*b*(1030-h) := by
    unfold squareAt
    omega
  have h₁ := hc.trans (Nat.mul_le_mul_left x.wage h₀)
  rw [mul_add,←mul_assoc x.wage (T.rate*b)] at h₁
  have h₂ := Nat.mul_le_mul_right (1030-h) hz
  dsimp only [fund,grantVault,Vault.total]
  rw [hm]
  apply Nat.le_of_mul_le_mul_left _ hk
  by_cases hh₀ : x.rebate ≤ (1030-h)*x.decay
  · rw [Nat.sub_eq_zero_of_le hh₀,mul_zero,mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [mul_comm (1030-h) x.decay]
  have h₃ : 262144*T.K*x.rebate ≤
      x.wage*(T.K*∑ i,squareAt T.M (μ i))+262144*T.K*x.decay*(1030-h) := by omega
  apply Nat.sub_le_iff_le_add.mpr
  convert h₃ using 1 <;> ring

def Window.air (x : Window) (T : Pay) (b u g a w z p R r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  x.rated T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  Tilt.Four.withFourCornerCtx b u a w z p R L₀ 2 r 4 L₁ l (fun ctx =>
    Tilt.Four.fCorner0F ctx x.level x.stride (x.bound 0) c x.lower &&
    Tilt.Four.fCorner1030F ctx x.level x.stride x.charge c (max x.lower (132101*b)) &&
    Tilt.Four.fCorner0F ctx x.level x.stride (x.bound 0) c x.upper &&
    Tilt.Four.fCorner1030F ctx x.level x.stride x.charge c x.upper) &&
  Tilt.Four.lifts b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.air_sound {x : Window}
    (hx : x.air T b u g a w z p R r l d c=true)
    (hh : h≤1030) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.rated T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Glide (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [air,Tilt.Four.withFourCornerCtx_eq,Tilt.Four.fCorner0F_eq,Tilt.Four.fCorner1030F_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [rated,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178315-(131071+h)≤x.upper+178315-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132101*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.lifts_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.Four.changing_from (N:=0) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Pine71.Bevel
end
end UnitCliffWindow

section UnitSwingLine
set_option maxHeartbeats 36000000
noncomputable section
namespace Pine71.Bevel.Tilt
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {σ : ℕ}
theorem glide_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132101*b≤ i) (hj : max i (132101*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1030-N)*R+(max i ((131071+N)*b))*σ) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+max i (132101*b)*σ) c (max i (132101*b)) 1030)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1030-N)*R+j*σ) c j N) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+j*σ) c j 1030)
    (hh : h≤1030) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1030-h)*R+L*σ) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1030-N)*R) (δ+(1030-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1030).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs (hh₀.trans hr) hh
  have hy := heightDown hs le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq
    (hx₀.add ((tilt_line_from hn hh hq hi).right σ))
    (heightDown hs hleft (hn.trans hh)) hx
    (heightDown hs hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq (hx₀.add (OnLine.fixed p q (j*σ)))
    (heightDown hs le_rfl (hn.trans hh)) hy
    (heightDown hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) ((OnLine.fixed r s (δ+(1030-h)*R)).add (hr'.right σ)) hx (heightDown hs hr hh) hy hA hB
end Pine71.Bevel.Tilt
namespace Pine71.Bevel.Tilt.Four
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {J₀ J₁ : ℕ}
variable {σ : ℕ}
theorem glide_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132101*b≤ i) (hj : max i (132101*b)≤j)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1030-N)*R+(max i ((131071+N)*b))*σ) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+max i (132101*b)*σ) c (max i (132101*b)) 1030)
    (h₂ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1030-N)*R+j*σ) c j N) (h₃ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+j*σ) c j 1030)
    (hh : h≤1030) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1030-h)*R+L*σ) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1030-N)*R) (δ+(1030-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1030).sub hq (hn.trans hh) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hleft := (max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
  have hh₀ := (max_le hl hd)
  have hx := heightDown hs (hh₀.trans hr) hh
  have hy := heightDown hs le_rfl hh
  have hA := moveWithHeight hp (tilt_line_from hn hh hq hi) hq
    (hx₀.add ((tilt_line_from hn hh hq hi).right σ))
    (heightDown hs hleft (hn.trans hh)) hx
    (heightDown hs hj le_rfl) h₀ h₁
  have hB := moveWithHeight hp (OnLine.fixed p q j) hq (hx₀.add (OnLine.fixed p q (j*σ)))
    (heightDown hs le_rfl (hn.trans hh)) hy
    (heightDown hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moveWithHeight hp hr' (OnLine.fixed r s h) ((OnLine.fixed r s (δ+(1030-h)*R)).add (hr'.right σ)) hx (heightDown hs hr hh) hy hA hB
end Pine71.Bevel.Tilt.Four

end
end UnitSwingLine

section UnitSwingFunds
set_option maxHeartbeats 36000000
noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b d h L σ : ℕ} {T : Pay}

def Window.pledge (x : Window) (σ L h : ℕ) :=
  grantVault x.order x.wage (x.rebate+(x.upper-L)*σ) x.decay h

def Window.stream (x : Window) (T : Pay) (b a d σ : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315 ∧
    0<T.K ∧ x.order=T.M ∧
    262144*T.K*x.rebate+x.wage*(T.rate*(j-132101*b)) ≤ x.wage*T.floor ∧
    x.wage*(T.rate*b) ≤ 262144*T.K*x.decay ∧ 262144*T.K*σ≤x.wage*T.rate)

theorem Window.grantedStream {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.stream T b a d σ=true) (hl : L≤x.upper) (hh : h≤1030) (hd : (131071+h)*b≤L)
    (ht : award T b L (131071+h) μ) :
    (x.pledge σ L h).total μ := by
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨_,_,hj,_,hk,hm,hc,hz,hs⟩ := hx
  have he : L-(131071+h)*b+(x.upper-L) ≤ x.upper-132101*b+b*(1030-h) := by
    have hu := Nat.mul_le_mul_right b hh
    rw [add_mul] at hd
    rw [Nat.mul_sub,add_mul,mul_comm b h,mul_comm b 1030]
    omega
  have hw := Nat.mul_le_mul_left T.rate he
  rw [mul_add,mul_add,←mul_assoc] at hw
  unfold award at ht
  have h₀ : T.floor+T.rate*(x.upper-L) ≤
      T.K*(∑ i,squareAt T.M (μ i))+T.rate*(x.upper-132101*b)+T.rate*b*(1030-h) := by
    unfold squareAt
    omega
  have h₁ := Nat.mul_le_mul_left x.wage h₀
  rw [mul_add,mul_add,mul_add,←mul_assoc x.wage (T.rate*b),←mul_assoc x.wage T.rate (x.upper-L)] at h₁
  have h₂ := Nat.mul_le_mul_right (1030-h) hz
  have h₄ := Nat.mul_le_mul_right (x.upper-L) hs
  dsimp only [pledge,grantVault,Vault.total]
  rw [hm]
  apply Nat.le_of_mul_le_mul_left _ hk
  by_cases hh₀ : x.rebate+(x.upper-L)*σ ≤ (1030-h)*x.decay
  · rw [Nat.sub_eq_zero_of_le hh₀,mul_zero,mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [mul_comm (1030-h) x.decay]
  have h₃ : 262144*T.K*x.rebate + 262144*T.K*σ*(x.upper-L) ≤
      x.wage*(T.K*∑ i,squareAt T.M (μ i))+262144*T.K*x.decay*(1030-h) := by omega
  apply Nat.sub_le_iff_le_add.mpr
  convert h₃ using 1 <;> ring

end Pine71.Bevel
end
end UnitSwingFunds

section UnitSwingRoute
set_option maxHeartbeats 3500000
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

theorem swings_lifts {J σ : ℕ} (h₀ : lifts b u a w z p R r G y m e (δ+J*σ) M B C=true) (Z₀ L h : ℕ) :
    Flight (grantVault M B (C+(J-L)*σ) Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1030-h)*Z₀+L*σ) L h := by
  rw [lifts,Bool.and_eq_true,decide_eq_true_eq,withQuad_eq,withQuad_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [liftTest,lnZ_eq,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  rw [Nat.sub_mul J L σ]
  omega
end Pine71.Bevel.Tilt.Four
end

noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ} {T : Pay}

variable {σ : ℕ}

def Window.swing (x : Window) (T : Pay) (b u g a w z p R r l d c σ : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  x.stream T b a d σ &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  Tilt.Four.withFourCornerCtx b u a w z p R L₀ 2 r 4 L₁ l (fun ctx =>
    Tilt.Four.fCorner0F ctx x.level x.stride (x.bound 0+x.lower*σ) c x.lower &&
    Tilt.Four.fCorner1030F ctx x.level x.stride (x.charge+max x.lower (132101*b)*σ) c (max x.lower (132101*b)) &&
    Tilt.Four.fCorner0F ctx x.level x.stride (x.bound 0+x.upper*σ) c x.upper &&
    Tilt.Four.fCorner1030F ctx x.level x.stride (x.charge+x.upper*σ) c x.upper) &&
  Tilt.Four.lifts b u a w z p R r g x.trim x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.swing_sound {x : Window}
    (hx : x.swing T b u g a w z p R r l d c σ=true)
    (hh : h≤1030) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.stream T b a d σ=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Glide (x.pledge σ L h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h+L*σ) c := by
  simp only [swing,Tilt.Four.withFourCornerCtx_eq,Tilt.Four.fCorner0F_eq,Tilt.Four.fCorner1030F_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178315-(131071+h)≤x.upper+178315-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132101*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.swings_lifts (J:=x.upper) (σ:=σ) (δ:=x.charge) hm x.decay L h,hL,hL₀,hL₁,hw,
    Tilt.Four.glide_from (N:=0) (σ:=σ) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Pine71.Bevel
end
end UnitSwingRoute
end

section
section UnitRillMeter
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

variable {g g₀ g₁ : ℕ}

def rillOrder (b u a w z p y t r L m j δ : ℕ) :=
  lnBv (min y (a-b-m)) fun v =>
  lnBv (v+L-(b+u)) fun x =>
  decide (b+u ≤ v+L ∧ x≤v) &&
  checksFit a w z p v m && checksFit (a-b) (w-u) (z-t) (p-r) x (m-j) &&
  rebateTest b u a w z p t r v x m j δ

def rillMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  if a+w ≤ L₀ then meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ else
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  Tests.check (fun j => lnBv (m-e*j) fun mj => rillOrder b u a w z p (a+w-L₀) t₀ r₀ L₁ mj j δ) (b+u+1)

theorem rillMeter_sound (h : rillMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold rillMeter at h
  split at h
  · exact meter_soundB h
  rename_i h₀
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,hs⟩ := h
  refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  refine ⟨a+w-v,by omega,?_⟩
  rw [Nat.succ_mul,←Nat.sub_sub,show a+w-v-L₁=a-b+(w-u)-(v+L₁-(b+u)) by omega]
  exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb

def Ticket.rillCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
  withBevelCornerCtx b u a w z q₀ L₀ t₀ r₀ L₁ l (fun ctx =>
    bCorner0F ctx m e δ c i && bCorner1030F ctx m e δ c (max i (132101*b)) &&
    bCorner0F ctx m e δ c j && bCorner1030F ctx m e δ c j) &&
  rillMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.rillSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1030) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [rillCheck,withBevelCornerCtx_eq,bCorner0F_eq,bCorner1030F_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    rillMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def rillPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      rillPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem rillAgree {xs : List Ticket}
    (hx : rillPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [rillPack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [rillPack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.rillSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk


end Pine71.Bevel
end
end UnitRillMeter

section UnitBrookFlex
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

variable {g g₀ g₁ : ℕ}


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
structure FlexMeter (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  localFee : ∀ j ≤ b+u, ∃ U P R z₂ t₂, z≤z₂ ∧ t₀≤t₂ ∧ t₂≤z₂ ∧ L₀≤U ∧ q₀≤P ∧ r₀≤R ∧ R≤P ∧
    (∃ n,m-e*j-j ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z₂-t₂) (P-R) n) ∧
    bill a w z₂ P U (m-e*j) ≤ δ + bill (a-b) (w-u) (z₂-t₂) (P-R) (U-L₁) (m-e*j-j)

theorem FlexMeter.fee [CharP k 2130706433] (h : FlexMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B s C, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) C s B (m-e*j))) ≤ δ := by
  obtain ⟨U,P,W,z₂,t₂,hz,ht',hT,hu,hp',hr,hs,⟨t,ht,hb⟩,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z₂ P U := by
    intro F hF
    obtain ⟨ha,hw,hz',hq,hl⟩ := joint_box.mp (stock_le hF)
    exact joint_box.mpr ⟨ha,hw,hz'.trans hz,hq.trans hp',hl.trans hu⟩
  have hw : H ∈ frame k H.totalDegree (Raw.index H) t₂ W L₁ := by
    obtain ⟨ha,hw,hz,hq,hl⟩ := joint_box.mp hh
    exact joint_box.mpr ⟨ha,hw,hz.trans ht',hq.trans hr,hl⟩
  refine ⟨U-L₁,P-W,z₂-t₂,?_⟩
  have hx := modTest_boundC (H:=H) hw h.size h.width hT hs (h.sloped.trans hu) hp hb ht
    (stock k a w z q₀ L₀ d n) he
  exact Nat.le_of_add_le_add_right (hx.trans hl)

variable [Fintype ι]
theorem reserve_boundFlex [CharP k 2130706433] (h : FlexMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  choose B W C hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (m-e*μ i)
  let t₂ (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (t₂ i) := fun i => by unfold t₂;infer_instance
  let _ : ∀ i,Module k (t₂ i) := fun i => by unfold t₂;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=t₂) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => hB i

def flexMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    lnBv (m-e*j) fun mj =>
    if 3*w≤2*mj ∧ 3*(w-u)≤2*(mj-j) then
      brookOrder b u a w z p (a+w-L₀) t₀ r₀ L₁ mj j δ
    else if 3*w≤2*mj+z ∧ 3*(w-u)≤2*(mj-j)+(z-t₀) ∧ 4*w≤3*mj ∧ 4*(w-u)≤3*(mj-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ mj j δ
    else rillOrder b u a w w w (a+w-L₀) u u L₁ mj j δ) (b+u+1)

theorem flex_le (h : L₀ ≤ a+w) (hl : v ≤ a+w-L₀) : L₀≤a+w-v := by omega
theorem flex_diff (ha : b≤a) (hw : u≤w) (hx : b+u≤v+L₁) :
    a+w-v-L₁=a-b+(w-u)-(v+L₁-(b+u)) := by omega

theorem flexMeter_sound (h : flexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    FlexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  simp only [flexMeter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hw,hz,hp,hL,hp',hr,hhi,hzw,htu⟩,ht⟩,ht'⟩,htw⟩,hs⟩ := h
  refine ⟨ha,hw,hz,hp,hL,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [lnBv_eq] at he
  split at he
  · simp only [brookOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (min (a-b-(m-e*j)) (min ((a+4*p-(m-e*j)-w)/3) ((a-b+4*(p-r₀)-(m-e*j-j)-(w-u))/3)))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht
    refine ⟨a+w-v,p,r₀,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,le_rfl,le_rfl,hp,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    exact brookRebate_sound hy (fit_sound hi) (fit_sound hj) hb
  split at he
  · simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (a-b-(m-e*j))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht'
    refine ⟨a+w-v,w,u,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb
  simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  obtain ⟨n,hn,hh⟩ := hotTest_sound htw
  refine ⟨a+w-v,w,u,w,u,hzw,htu,hw,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
  rw [flex_diff ha hw hx]
  exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb
end Pine71.Bevel
end
end UnitBrookFlex

section UnitWindVault
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Pine71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

structure WindSlide (χ : Vault) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀

  localFee : ∀ j ≤ b+u, ∃ U P R z₂ t₂, z≤z₂ ∧ t₀≤t₂ ∧ t₂≤z₂ ∧ L₀≤U ∧ q₀≤P ∧ r₀≤R ∧ R≤P ∧
    (∃ n,payAt m e ξ j-j ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z₂-t₂) (P-R) n) ∧
    bill a w z₂ P U (payAt m e ξ j) + χ.wage*squareAt χ.order j ≤ δ+χ.refund + bill (a-b) (w-u) (z₂-t₂) (P-R) (U-L₁) (payAt m e ξ j-j)

variable {δ L Ht : ℕ}
theorem WindSlide.fee [CharP k 2130706433] (h : WindSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B s C, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) C s B (payAt m e ξ j))) + χ.wage*squareAt χ.order j ≤ δ+χ.refund := by
  obtain ⟨U,P,W,z₂,t₂,hz,ht',hT,hu,hp',hr,hs,⟨t,ht,hb⟩,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z₂ P U := by
    intro F hF
    obtain ⟨ha,hw,hz',hq,hl⟩ := joint_box.mp (stock_le hF)
    exact joint_box.mpr ⟨ha,hw,hz'.trans hz,hq.trans hp',hl.trans hu⟩
  have hw : H ∈ frame k H.totalDegree (Raw.index H) t₂ W L₁ := by
    obtain ⟨ha,hw,hz,hq,hl⟩ := joint_box.mp hh
    exact joint_box.mpr ⟨ha,hw,hz.trans ht',hq.trans hr,hl⟩
  refine ⟨U-L₁,P-W,z₂-t₂,?_⟩
  have hx := modTest_boundC (H:=H) hw h.size h.width hT hs (h.sloped.trans hu) hp hb ht
    (stock k a w z q₀ L₀ d n) he
  omega

variable [Fintype ι]
theorem reserve_wind [CharP k 2130706433] (h : WindSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (bal : χ.total μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) := by
  choose B W C hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (payAt m e ξ (μ i))
  let t₂ (i : ι) := Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (payAt m e ξ (μ i))
  let _ : ∀ i,AddCommGroup (t₂ i) := fun i => by unfold t₂;infer_instance
  let _ : ∀ i,Module k (t₂ i) := fun i => by unfold t₂;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=t₂) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  have hsum := sum_le_sum (s:=univ) (fun i _ => hB i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  unfold Vault.total at bal
  have bound := bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Pine71.Bevel
end
noncomputable section
namespace Pine71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable [Fintype ι] [CharP k 2130706433]

theorem archive_wind (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : WindSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : χ.total μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => payAt m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_wind hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => payAt m e ξ (μ i))
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end Pine71.Bevel
end
noncomputable section
namespace Pine71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


structure WindPlan (χ : Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : WindSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

end Pine71.Bevel
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.SlopeTrim

open Pine71.Contact Pine71.Bevel Pine71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a w z q₀ l L₀ L₁ Lmax : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {φ : MvPolynomial Coord E →ₐ[E] L} {P : Labels k} {ω : Coord → ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax

variable {F H R : Form k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {π : Labels k →ₗ[k] Labels k}
  {χ : Vault} {ξ t₀ r₀ m e δ c : ℕ} {bdr : ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]

theorem weighted_wind (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : Clipped.endWeight H=t₀ ∨ w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀)
    (hp₀ : topPair H=r₀ ∨ w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H=L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hL : L₀≤Lmax) (hω : ∀ x : Shape,Finsupp.weight ω x≤ord x)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.total μ)
    (hφ : principal φ (toE H))
    (hM : WindPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l AB ω (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_wind hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FrameBounds.allows AB (toE H) := by
    unfold FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,base_pair,base_slope]
    exact ⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hS.trans (hM.meter.sloped.trans hL)⟩
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hz₀ hp₀ hs store_le
    (roof_start φ l AB ω) (roof_mono φ l AB ω)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.SlopeTrim
end
end UnitWindVault

section UnitWindRoute
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Spire.Third.Cliff
open Finset
variable {a b c d e h i j k l m n p q r s t u v w y z R B G Z₀ L M C δ : ℕ}

variable {L₀ L₁ t₀ r₀ g σ : ℕ} {T : Pay}

def wingCheck (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    lnBv (B*squareAt M j) fun bs =>
    decide (bs≤δ+C) &&
    lnBv (m-e*j) fun mj => lnBv (δ+C-bs) fun rem =>
    if 3*w≤2*mj ∧ 3*(w-u)≤2*(mj-j) then
      brookOrder b u a w z p (a+w-L₀) t₀ r₀ L₁ mj j rem
    else if 3*w≤2*mj+z ∧ 3*(w-u)≤2*(mj-j)+(z-t₀) ∧ 4*w≤3*mj ∧ 4*(w-u)≤3*(mj-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ mj j rem
    else rillOrder b u a w w w (a+w-L₀) u u L₁ mj j rem) (b+u+1)

theorem wingCheck_sound {J : ℕ}
    (h : wingCheck b u a w z p L₀ t₀ r₀ L₁ m e (δ+J*σ) M B C=true)
    (Z₀ L h₀ : ℕ) :
    WindSlide (grantVault M B (C+(J-L)*σ) Z₀ h₀) 0 b u a w z p L₀ t₀ r₀ L₁ m e
      (δ+(1030-h₀)*Z₀+L*σ) L h₀ := by
  simp only [wingCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hw,hz,hp,hL,hp',hr,hhi,hzw,htu⟩,ht⟩,ht'⟩,htw⟩,hs⟩ := h
  refine ⟨by simp,ha,hw,hz,hp,hL,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨hB,he⟩ := he
  simp only [payAt,Sprig.supplement,mul_zero,zero_mul,add_zero,Nat.sub_zero,grantVault,Nat.sub_mul J L σ]
  split at he
  · simp only [brookOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (min (a-b-(m-e*j)) (min ((a+4*p-(m-e*j)-w)/3) ((a-b+4*(p-r₀)-(m-e*j-j)-(w-u))/3)))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht
    refine ⟨a+w-v,p,r₀,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,le_rfl,le_rfl,hp,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    dsimp only [v]
    have hh₁ := brookRebate_sound hy (fit_sound hi) (fit_sound hj) hb
    omega
  split at he
  · simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (a-b-(m-e*j))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht'
    refine ⟨a+w-v,w,u,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    dsimp only [v]
    have hh₁ := rebate_sound hy (fit_sound hi) (fit_sound hj) hb
    omega
  simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  obtain ⟨n,hn,hh⟩ := hotTest_sound htw
  refine ⟨a+w-v,w,u,w,u,hzw,htu,hw,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
  rw [flex_diff ha hw hx]
  dsimp only [v]
  have hh₁ := rebate_sound hy (fit_sound hi) (fit_sound hj) hb
  omega

def Window.wing (x : Window) (T : Pay) (b u g a w z p t r l d c σ : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  x.stream T b a d σ &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
  withBevelCornerCtx b u a w z p L₀ t r L₁ l (fun ctx =>
    bCorner0F ctx x.level x.stride (x.bound 0+x.lower*σ) c x.lower &&
    bCorner1030F ctx x.level x.stride (x.charge+max x.lower (132101*b)*σ) c (max x.lower (132101*b)) &&
    bCorner0F ctx x.level x.stride (x.bound 0+x.upper*σ) c x.upper &&
    bCorner1030F ctx x.level x.stride (x.charge+x.upper*σ) c x.upper) &&
  wingCheck b u a w z p L₀ t r L₁ x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.wing_sound {x : Window}
    (hx : x.wing T b u g a w z p t r l d c σ=true)
    (hh : h≤1030) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.stream T b a d σ=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    WindPlan (x.pledge σ L h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
      x.level x.stride (x.bound h+L*σ) c := by
  simp only [wing,withBevelCornerCtx_eq,bCorner0F_eq,bCorner1030F_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178315-(131071+h)≤x.upper+178315-131071 by omega)
    unfold limitAt
    omega
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132101*b≤x.lower := by omega
  have hleft := corner_soundB hM hN hF hG h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,wingCheck_sound (J:=x.upper) (σ:=σ) (δ:=x.charge) hm x.decay L h,hL,hL₀,hL₁,hw,
    Tilt.glide_from (N:=0) (σ:=σ) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩


end Pine71.Bevel
end
end UnitWindRoute

section UnitGroveWalk
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Pine71.Spire.Third.Cliff
open Pine71.Bevel
variable {T : Pay} {b u g a w z p r f l d c i j k : ℕ} {wide : Bool}
structure Slip where
  win : Bevel.Window
  slope : ℕ

def Slip.test (s : Slip) (T : Pay) (b u g a w z p r f l d c : ℕ) :=
  if r=1 then s.win.wing T b u g a w z p 1 f l d c s.slope
  else s.win.swing T b u g a w z p (2*z) f l d c s.slope

def walk (T : Pay) (b u g a w z p r f l d c : ℕ) (wide : Bool) (j : ℕ) : ℕ → List Slip → Bool
  | i, [] => decide (j ≤ i)
  | i, s::ss => decide (s.win.lower=i) && (!wide || decide (s.win.trim=0)) &&
    s.test T b u g a w z p r f l d c && walk T b u g a w z p r f l d c wide j (s.win.upper+1) ss

def Row (T : Pay) (b u g a w z p r f l d c : ℕ) (wide : Bool) (i j : ℕ) : Prop :=
  ∀ L, i≤L → L<j → ∃ s : Slip, s.win.lower≤L ∧ L≤s.win.upper ∧
    (wide=true → s.win.trim=0) ∧ s.test T b u g a w z p r f l d c = true

theorem onRow {ss : List Slip} (hx : walk T b u g a w z p r f l d c wide j i ss=true) :
    Row T b u g a w z p r f l d c wide i j := by
  intro L hl hr
  induction ss generalizing i with
  | nil => simp only [walk,decide_eq_true_eq] at hx; omega
  | cons s ss ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at hx
    by_cases h : L≤s.win.upper
    · refine ⟨s,by omega,h,fun he => ?_,hx.1.2⟩
      simpa [he] using hx.1.1.2
    exact ih hx.2 (by omega)

theorem Row.join (h : Row T b u g a w z p r f l d c wide i k)
    (h' : Row T b u g a w z p r f l d c wide k j) :
    Row T b u g a w z p r f l d c wide i j := by
  intro L hl hr
  exact if e : L<k then h L hl e else h' L (by omega) hr

def Grove (T : Pay) (b u a w z p r f l d c i j : ℕ) : Prop :=
  ∀ g, g≤u → ∀ L, i≤L → L<j → ∃ (g₀ : ℕ) (s : Slip), s.win.lower≤L ∧ L≤s.win.upper ∧
    (g=g₀ ∨ g₀=u ∧ s.win.trim=0) ∧ s.test T b u g₀ a w z p r f l d c=true

theorem Row.all (h : Row T b u u a w z p r f l d c true i j) :
    Grove T b u a w z p r f l d c i j := by
  intro g _ L hl hr
  obtain ⟨s,x,y,e,t⟩ := h L hl hr
  exact ⟨u,s,x,y,Or.inr ⟨rfl,e rfl⟩,t⟩

theorem Grove.rows (h : ∀ g, g≤u → Row T b u g a w z p r f l d c false i j) :
    Grove T b u a w z p r f l d c i j := by
  intro g hg L hl hr
  obtain ⟨s,x,y,_,t⟩ := h g hg L hl hr
  exact ⟨g,s,x,y,Or.inl rfl,t⟩
end Pine71.Spire.Third.Cliff
end UnitGroveWalk

section UnitBrookReady
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

variable {i' g₂ g g₀ g₁ : ℕ}

structure FundedF (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : FlexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

def FundsBF (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ FundedF b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

def CoverF (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤1030 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h

def Ticket.brookCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
  withBevelCornerCtx b u a w z q₀ L₀ t₀ r₀ L₁ l (fun ctx =>
    bCorner0F ctx m e δ c i && bCorner1030F ctx m e δ c (max i (132101*b)) &&
    bCorner0F ctx m e δ c j && bCorner1030F ctx m e δ c j) &&
  flexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.brookSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1030) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [brookCheck,withBevelCornerCtx_eq,bCorner0F_eq,bCorner1030F_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    flexMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def brookPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      brookPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem brookAgree {xs : List Ticket}
    (hx : brookPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [brookPack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [brookPack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.brookSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk


theorem CoverF.join (h₀ : CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : CoverF b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁) :
    CoverF b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem CoverF.stack (h₀ : CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : CoverF b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

end Pine71.Bevel
end
end UnitBrookReady

section UnitBrookStore
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusFlex (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : FlexMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_boundFlex hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg


theorem interpolateFlex (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementBrook t₀ a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementBrook hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


end Pine71.Bevel
end
end UnitBrookStore

section UnitShoreMeter
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

variable {g g₀ g₁ : ℕ}


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
def shoreMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    lnBv (m-e*j) fun mj =>
    if 3*w≤2*mj+z ∧ 3*(w-u)≤2*(mj-j)+(z-t₀) ∧ 4*w≤3*mj ∧ 4*(w-u)≤3*(mj-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ mj j δ
    else rillOrder b u a w w w (a+w-L₀) u u L₁ mj j δ) (b+u+1)

theorem shoreMeter_sound (h : shoreMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    FlexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  simp only [shoreMeter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hw,hz,hp,hL,hp',hr,hhi,hzw,htu⟩,ht⟩,ht'⟩,htw⟩,hs⟩ := h
  refine ⟨ha,hw,hz,hp,hL,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [lnBv_eq] at he
  split at he
  · simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (a-b-(m-e*j))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht'
    refine ⟨a+w-v,w,u,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb
  simp only [rillOrder,lnBv_eq,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  obtain ⟨n,hn,hh⟩ := hotTest_sound htw
  refine ⟨a+w-v,w,u,w,u,hzw,htu,hw,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
  rw [flex_diff ha hw hx]
  exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb
def Ticket.shoreCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
  withBevelCornerCtx b u a w z q₀ L₀ t₀ r₀ L₁ l (fun ctx =>
    bCorner0F ctx m e δ c i && bCorner1030F ctx m e δ c (max i (132101*b)) &&
    bCorner0F ctx m e δ c j && bCorner1030F ctx m e δ c j) &&
  shoreMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.shoreSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1030) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [shoreCheck,withBevelCornerCtx_eq,bCorner0F_eq,bCorner1030F_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    shoreMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def shorePack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      shorePack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem shoreAgree {xs : List Ticket}
    (hx : shorePack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [shorePack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [shorePack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.shoreSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk



end Pine71.Bevel
end
end UnitShoreMeter

section UnitBrookStream
set_option autoImplicit false

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}

structure StreamCard (b u r v a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤min u v → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc'⟩⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)

end Pine71.Swell
end
end UnitBrookStream

section UnitVale6x2
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x2k0 : List Node := [⟨1165,8790838⟩,⟨1729,9255794⟩,⟨2483,9961130⟩,⟨4458,11926151⟩,⟨7093,14611580⟩,⟨7688,14693773⟩,⟨8482,15004516⟩,⟨9275,15455295⟩,⟨10334,16190846⟩,⟨10971,16682191⟩,⟨11822,17378273⟩,⟨12672,18107214⟩,⟨13806,19117615⟩,⟨15790,20955774⟩,⟨16924,22033847⟩,⟨18437,23493617⟩,⟨20669,25678995⟩,⟨23646,28633166⟩,⟨26622,31615331⟩,⟨30592,35622093⟩,⟨33568,38639960⟩,⟨37538,42678761⟩,⟨41507,46727080⟩,⟨46800,52137229⟩]
theorem card_Vale6x2k0 : Card 2 6 104000 46800 177840 116 1906208513387786221305 := by
  have hp : pageMix 2 6 104000 46800 177840 116 639 8545471 ns_Vale6x2k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x2k0_0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1906208513387786221305 1394240 1426593 0 6 :=
  agree (xs:=[⟨77411,116,1426592,2796397046546642278,0⟩]) (by decide +kernel)

theorem edge_Vale6x2k0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1906208513387786221305 1394240 1426593 0 6 :=
  pass_Vale6x2k0_0
end Pine71.Bevel
end UnitVale6x2

section UnitVale6x3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x3k0 : List Node := [⟨946,6957474⟩,⟨1386,7312966⟩,⟨1974,7857314⟩,⟨3515,9384055⟩,⟨5571,11476260⟩,⟨6217,11595521⟩,⟨6586,11747480⟩,⟨7080,12012354⟩,⟨7942,12586664⟩,⟨9092,13486590⟩,⟨9784,14073298⟩,⟨10708,14891137⟩,⟨11632,15737027⟩,⟨12864,16895157⟩,⟨15020,18975748⟩,⟨17895,21812560⟩,⟨20319,24236155⟩,⟨23553,27496259⟩,⟨26787,30775518⟩,⟨31099,35166296⟩,⟨34332,38467449⟩,⟨38644,42878456⟩,⟨42955,47294965⟩,⟨48705,53192664⟩]
theorem card_Vale6x3k0 : Card 3 6 104000 48705 258136 104 2057568311104241094783 := by
  have hp : pageMix 3 6 104000 48705 258136 104 536 6773725 ns_Vale6x3k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x3k0_0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2057568311104241094783 1576360 1604917 0 6 :=
  agree (xs:=[⟨77416,104,1604916,3193152865244093445,0⟩]) (by decide +kernel)

theorem edge_Vale6x3k0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2057568311104241094783 1576360 1604917 0 6 :=
  pass_Vale6x3k0_0
end Pine71.Bevel
end UnitVale6x3

section UnitVale6x4
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x4k0 : List Node := [⟨1540,7424319⟩,⟨2385,7826720⟩,⟨3229,8310329⟩,⟨4356,9027151⟩,⟨4395,9053700⟩,⟨4764,9075044⟩,⟨5310,9200108⟩,⟨5855,9407236⟩,⟨6582,9776043⟩,⟨7127,10104088⟩,⟨7854,10592824⟩,⟨8581,11126271⟩,⟨9552,11890609⟩,⟨10824,12956726⟩,⟨12522,14458053⟩,⟨14219,16018183⟩,⟨16482,18159343⟩,⟨18868,20466522⟩,⟨22050,23594347⟩,⟨25232,26760088⟩,⟨29475,31019073⟩,⟨33717,35305141⟩,⟨39375,41049881⟩,⟨44678,46453300⟩,⟨46800,48627773⟩]
theorem card_Vale6x4k0 : Card 4 6 104000 46800 748800 2017 1759492078243937399297 := by
  have hp : pageMix 4 6 104000 46800 748800 2017 907 7269591 ns_Vale6x4k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x4k0_0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1759492078243937399297 1678480 1783241 0 6 :=
  agree (xs:=[⟨96005,2017,1680116,3059165576435277776,0⟩,⟨96010,2017,1681752,3059553305212933172,0⟩,⟨96047,2017,1685026,3062423120969650836,0⟩,⟨96084,2017,1688300,3065294033019167412,0⟩,⟨96121,2017,1691574,3068166039919072820,0⟩,⟨96158,2017,1694847,3071039140224385191,0⟩,⟨96195,2017,1698121,3073913332487540493,0⟩,⟨96232,2017,1701395,3076788615258402923,0⟩,⟨96269,2017,1704669,3079664987084254497,0⟩,⟨96306,2017,1707942,3082542446509805479,0⟩,⟨96343,2017,1711216,3085420992077183933,0⟩,⟨96418,2017,1717764,3091259207933772061,0⟩,⟨96492,2017,1724311,3097023937050789663,0⟩,⟨96566,2017,1730859,3102825608040966664,0⟩,⟨96650,2018,1737406,3108677277994137198,0⟩,⟨96714,2017,1743954,3114533420359376293,0⟩,⟨96788,2017,1750501,3120394023403017805,0⟩,⟨96862,2017,1757049,3126259075346415726,0⟩,⟨96936,2017,1763596,3132128564365944184,0⟩,⟨97010,2017,1770144,3138002478592997443,0⟩,⟨97084,2017,1776692,3143880806113989903,0⟩,⟨97159,2017,1783240,3149843061391760511,0⟩]) (by decide +kernel)

theorem edge_Vale6x4k0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1759492078243937399297 1678480 1783241 0 6 :=
  pass_Vale6x4k0_0
end Pine71.Bevel
end UnitVale6x4

section UnitVale6x5
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x5k0 : List Node := [⟨1632,7867000⟩,⟨2527,8293145⟩,⟨3422,8805915⟩,⟨4616,9565294⟩,⟨4657,9593420⟩,⟨5059,9617261⟩,⟨5651,9755991⟩,⟨6242,9984647⟩,⟨7032,10391373⟩,⟨7623,10751586⟩,⟨8413,11288416⟩,⟨9202,11872707⟩,⟨10255,12708017⟩,⟨11635,13871923⟩,⟨13477,15508596⟩,⟨15318,17207633⟩,⟨17774,19538382⟩,⟨20363,22047671⟩,⟨23815,25446921⟩,⟨27267,28885931⟩,⟨31871,33512041⟩,⟨37625,39333700⟩,⟨40913,42673649⟩,⟨45298,47138499⟩,⟨50669,52657136⟩]
theorem card_Vale6x5k0 : Card 5 6 104000 50669 723191 2050 2288596313298699703886 := by
  have hp : pageMix 5 6 104000 50669 723191 2050 961 7703024 ns_Vale6x5k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x5k0_0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2288596313298699703886 1780600 1961565 0 6 :=
  agree (xs:=[⟨97499,2050,1783426,3692027582985984547,0⟩,⟨97531,2050,1786254,3694978082738862271,0⟩,⟨97596,2050,1791909,3700974113973768766,0⟩,⟨97661,2050,1797564,3706973928684964983,0⟩,⟨97726,2050,1803219,3712977517887238818,0⟩,⟨97791,2050,1808874,3718984872570827601,0⟩,⟨97856,2050,1814529,3724995983701430026,0⟩,⟨97987,2050,1825840,3737122061991848376,0⟩,⟨98117,2050,1837150,3749170548558220728,0⟩,⟨98247,2050,1848460,3761233878165058336,0⟩,⟨98377,2050,1859770,3773311977258586263,0⟩,⟨98528,2052,1871081,3785500217286458832,0⟩,⟨98832,2056,1893701,3810128074779093072,0⟩,⟨99137,2060,1916322,3834911233638590088,0⟩,⟨99287,2050,1938943,3859659175954056653,0⟩,⟨99548,2050,1961564,3884561651816458376,0⟩]) (by decide +kernel)

theorem edge_Vale6x5k0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2288596313298699703886 1780600 1961565 0 6 :=
  pass_Vale6x5k0_0
end Pine71.Bevel
end UnitVale6x5

section UnitVale6x6
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x6k0 : List Node := [⟨1620,7815170⟩,⟨2510,8238707⟩,⟨3399,8747916⟩,⟨4586,9502725⟩,⟨4626,9529560⟩,⟨4989,9549240⟩,⟨5528,9665535⟩,⟨6066,9860276⟩,⟨6785,10210656⟩,⟨8042,10993056⟩,⟨8760,11506881⟩,⟨9718,12245143⟩,⟨10974,13279659⟩,⟨12650,14741240⟩,⟨14326,16265427⟩,⟨16561,18362212⟩,⟨18917,20625440⟩,⟨22060,23699380⟩,⟨25202,26813279⟩,⟨29392,31006680⟩,⟨34629,36289680⟩,⟨37621,39321884⟩,⟨41612,43377630⟩,⟨43008,44798692⟩,⟨46500,48389559⟩]
theorem card_Vale6x6k0 : Card 6 6 104000 46500 774409 1917 1888853309780240016406 := by
  have hp : pageMix 6 6 104000 46500 774409 1917 954 7652831 ns_Vale6x6k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x6k0_0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1888853309780240016406 1782720 1950142 0 6 :=
  agree (xs:=[⟨96155,1917,1785509,3110926488569917806,0⟩,⟨96185,1917,1788299,3113293725101545921,0⟩,⟨96215,1917,1791089,3115661720490604436,0⟩,⟨96245,1917,1793880,3118052662746230942,0⟩,⟨96315,1918,1799461,3122773694786850232,0⟩,⟨96386,1919,1805042,3127592129524663415,0⟩,⟨96456,1920,1810622,3132338003343574755,0⟩,⟨96516,1920,1816203,3137115239141582332,0⟩,⟨96587,1921,1821784,3141928641248775952,0⟩,⟨96658,1922,1827365,3146752236570500219,0⟩,⟨96789,1923,1838526,3156387392408120962,0⟩,⟨96930,1925,1849688,3165961454754542788,0⟩,⟨97062,1926,1860849,3175708798010075992,0⟩,⟨97204,1928,1872011,3185387862189244657,0⟩,⟨97335,1929,1883172,3195079108984919422,0⟩,⟨97478,1931,1894334,3204863406732501927,0⟩,⟨97610,1932,1905495,3214660000676983692,0⟩,⟨97753,1934,1916657,3224468845035694698,0⟩,⟨97686,1917,1927818,3234208678151126853,0⟩,⟨97806,1917,1938980,3243960469482042108,0⟩,⟨97926,1917,1950141,3253724173512596463,0⟩]) (by decide +kernel)

private theorem pass_Vale6x6k0_1 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1888853309780240016406 1950142 2139889 0 6 :=
  agree (xs:=[⟨98046,1917,1961303,3263499744441825918,0⟩,⟨98166,1917,1972464,3273287136183646473,0⟩,⟨98286,1917,1983626,3283086302366854128,0⟩,⟨98406,1917,1994787,3292897196335124883,0⟩,⟨98526,1917,2005949,3302719771147014738,0⟩,⟨98646,1917,2017110,3312553979575959693,0⟩,⟨98766,1917,2028272,3322399774110275748,0⟩,⟨98886,1917,2039433,3332257106953158903,0⟩,⟨99006,1917,2050595,3342125930022685158,0⟩,⟨99126,1917,2061756,3352006194951810513,0⟩,⟨99246,1917,2072918,3361897853088370968,0⟩,⟨99366,1917,2084079,3371800855495082523,0⟩,⟨99486,1917,2095241,3381715152949541178,0⟩,⟨99606,1917,2106402,3391640695944222933,0⟩,⟨99727,1917,2117564,3401660287739708386,0⟩,⟨99847,1917,2128726,3411608264821168041,0⟩,⟨99967,1917,2139888,3421567336788670196,0⟩]) (by decide +kernel)

theorem edge_Vale6x6k0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1888853309780240016406 1782720 2139889 0 6 :=
  (Coverage.join pass_Vale6x6k0_0 pass_Vale6x6k0_1)
end Pine71.Bevel
end UnitVale6x6

section UnitVale6x7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x7k0 : List Node := [⟨1516,7309142⟩,⟨2348,7705221⟩,⟨3179,8181258⟩,⟨4289,8887136⟩,⟨4327,8913620⟩,⟨4954,8982404⟩,⟨5842,9295791⟩,⟨6730,9769804⟩,⟨7914,10557710⟩,⟨8627,11090154⟩,⟨9579,11848601⟩,⟨10530,12646885⟩,⟨11799,13758163⟩,⟨12750,14616804⟩,⟨14019,15788369⟩,⟨15287,16981691⟩,⟨16979,18600476⟩,⟨19475,21028069⟩,⟨22805,24315911⟩,⟨26135,27640116⟩,⟨30575,32108329⟩,⟨35015,36603243⟩,⟨40935,42622937⟩,⟨43155,44885844⟩,⟨48705,50601362⟩]
theorem card_Vale6x7k0 : Card 7 6 104000 48705 884504 1902 2200293588586576759856 := by
  have hp : pageMix 7 6 104000 48705 884504 1902 893 7156911 ns_Vale6x7k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x7k0_0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2200293588586576759856 1834840 2046315 0 6 :=
  agree (xs:=[⟨97413,1982,1838615,3466034823123362859,0⟩,⟨97455,1982,1842391,3469700819533013637,0⟩,⟨97507,1983,1846167,3473324407656310233,0⟩,⟨97549,1983,1849944,3477005652185265702,0⟩,⟨97602,1984,1853720,3480707268487203830,0⟩,⟨97644,1984,1857496,3484404982876768662,0⟩,⟨97739,1985,1865049,3491810825311977138,0⟩,⟨97845,1987,1872601,3499236448582919540,0⟩,⟨97940,1988,1880154,3506642094187553285,0⟩,⟨98035,1989,1887707,3514067270406694062,0⟩,⟨98130,1990,1895260,3521499006832413402,0⟩,⟨98225,1991,1902812,3528937178198513058,0⟩,⟨98321,1992,1910365,3536470433640662250,0⟩,⟨98416,1993,1917918,3543921504324433237,0⟩,⟨97494,1902,1925471,3550934888071349918,0⟩,⟨97677,1904,1940576,3565245422756863437,0⟩,⟨97861,1906,1955682,3579681808624355254,0⟩,⟨98057,1909,1970787,3594204024246947480,0⟩,⟨98241,1911,1985892,3608673945005652962,0⟩,⟨98611,1915,2016103,3637907117015354074,0⟩,⟨98995,1920,2046314,3667433445009202051,0⟩]) (by decide +kernel)

private theorem pass_Vale6x7k0_1 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2200293588586576759856 2046315 2318213 0 6 :=
  agree (xs:=[⟨99380,1925,2076525,3697150684801351789,0⟩,⟨99754,1929,2106735,3727041819217316974,0⟩,⟨99751,1902,2136946,3756570805734021460,0⟩,⟨100073,1902,2167157,3786281273771115459,0⟩,⟨100395,1902,2197368,3816080372600931809,0⟩,⟨100718,1902,2227579,3846060038413108281,0⟩,⟨101040,1902,2257790,3876033606031807397,0⟩,⟨101363,1902,2288001,3906186194931876482,0⟩,⟨101685,1902,2318212,3936330039520181266,0⟩]) (by decide +kernel)

theorem edge_Vale6x7k0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2200293588586576759856 1834840 2318213 0 6 :=
  (Coverage.join pass_Vale6x7k0_0 pass_Vale6x7k0_1)
end Pine71.Bevel
end UnitVale6x7

section UnitVale6x8
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x8k0 : List Node := [⟨1639,7903830⟩,⟨2538,8331619⟩,⟨3437,8846463⟩,⟨4637,9609422⟩,⟨4679,9638740⟩,⟨5092,9663251⟩,⟨5699,9808234⟩,⟨6306,10046730⟩,⟨7116,10469075⟩,⟨8533,11398507⟩,⟨9343,12003046⟩,⟨10423,12865425⟩,⟨11839,14066106⟩,⟨13729,15752520⟩,⟨15619,17502563⟩,⟨18139,19900244⟩,⟨20796,22480594⟩,⟨24339,25974800⟩,⟨27882,29508604⟩,⟨32606,34259527⟩,⟨35305,36987743⟩,⟨38904,40636904⟩,⟨42953,44753944⟩,⟨43628,45441253⟩,⟨51896,53954333⟩]
theorem card_Vale6x8k0 : Card 8 6 104000 51896 850415 1931 2766772846233070485459 := by
  have hp : pageMix 8 6 104000 51896 850415 1931 965 7739422 ns_Vale6x8k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x8k0_0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2766772846233070485459 1946960 2496537 0 6 :=
  agree (xs:=[⟨98609,1977,1951252,4068938272583454870,0⟩,⟨98656,1977,1955546,4073670141975998147,0⟩,⟨98774,1979,1964133,4083342101655579119,0⟩,⟨98881,1980,1972720,4093023551713944061,0⟩,⟨98999,1982,1981307,4102713585594129287,0⟩,⟨99224,1985,1998481,4122121656287804447,0⟩,⟨99450,1988,2015656,4141667481287294460,0⟩,⟨99665,1990,2032830,4161304061983235917,0⟩,⟨99892,1993,2050004,4181026711282536499,0⟩,⟨100348,1999,2084353,4220787669191484755,0⟩,⟨100806,2005,2118701,4260901193820588143,0⟩,⟨100280,1931,2153050,4298651587525850083,0⟩,⟨100652,1931,2187398,4337575301833665115,0⟩,⟨101024,1931,2221747,4376629679561886865,0⟩,⟨101847,1937,2290444,4455918391654816986,0⟩,⟨102512,1931,2359141,4536123377159303895,0⟩,⟨103257,1931,2427838,4617046650333771417,0⟩,⟨104001,1931,2496536,4698348875731200664,0⟩]) (by decide +kernel)

theorem edge_Vale6x8k0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2766772846233070485459 1946960 2496537 0 6 :=
  pass_Vale6x8k0_0
end Pine71.Bevel
end UnitVale6x8

section UnitVale6x9
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x9k0 : List Node := [⟨1662,8014768⟩,⟨2574,8448642⟩,⟨3486,8970844⟩,⟨4702,9743849⟩,⟨4744,9772640⟩,⟨5100,9789930⟩,⟨5631,9900188⟩,⟨6162,10086534⟩,⟨6871,10423321⟩,⟨8111,11179880⟩,⟨8819,11678451⟩,⟨9765,12397581⟩,⟨11004,13406738⟩,⟨12658,14836397⟩,⟨14311,16329177⟩,⟨16516,18386472⟩,⟨18840,20609433⟩,⟨21940,23631356⟩,⟨25039,26694888⟩,⟨29173,30824249⟩,⟨31387,33049756⟩,⟨34339,36028153⟩,⟨37291,39016422⟩,⟨41228,43013476⟩,⟨46051,47969835⟩]
theorem card_Vale6x9k0 : Card 9 6 104000 46051 842754 1856 2053488631934632390073 := by
  have hp : pageMix 9 6 104000 46051 842754 1856 979 7848115 ns_Vale6x9k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k0_0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 1979080 2166111 0 6 :=
  agree (xs:=[⟨97588,1856,1981540,3219223710863283246,0⟩,⟨97593,1856,1984000,3219626939208674529,0⟩,⟨97644,1856,1988922,3223741118169457946,0⟩,⟨97695,1856,1993844,3227857571833403946,0⟩,⟨97747,1856,1998766,3232057079664846506,0⟩,⟨97798,1856,2003688,3236178119522230481,0⟩,⟨97849,1856,2008610,3240301426330054369,0⟩,⟨97947,1856,2013532,3248230997180774706,0⟩,⟨97952,1856,2018454,3248635790958852508,0⟩,⟨98054,1856,2028297,3256898320328487761,0⟩,⟨98157,1856,2038141,3265251003534147141,0⟩,⟨98259,1856,2047985,3273531631433227434,0⟩,⟨98362,1856,2057829,3281902547771841843,0⟩,⟨98464,1856,2067672,3290201189146642076,0⟩,⟨98567,1856,2077516,3298590252286947426,0⟩,⟨98669,1856,2087360,3306906821204999749,0⟩,⟨98772,1856,2097204,3315313943928374078,0⟩,⟨98874,1856,2107047,3323648353578467891,0⟩,⟨98977,1856,2116891,3332073447778931361,0⟩,⟨99079,1856,2126735,3340425610471113314,0⟩,⟨99182,1856,2136579,3348868587155328213,0⟩,⟨99284,1856,2146422,3357256407433584151,0⟩,⟨99387,1856,2156266,3365817285571878469,0⟩,⟨99489,1856,2166110,3374303974685704079,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_1 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 2166111 2291619 0 6 :=
  agree (xs:=[⟨99592,1856,2175954,3382882857012746968,0⟩,⟨99694,1856,2185797,3391387329061885323,0⟩,⟨99797,1856,2195641,3399984121505836037,0⟩,⟨99899,1856,2205485,3408506282837474821,0⟩,⟨100002,1856,2215329,3417120890328219860,0⟩,⟨100104,1856,2225172,3425660646300961176,0⟩,⟨100207,1856,2235016,3434292972770104524,0⟩,⟨100258,1856,2239938,3438570514902941940,0⟩,⟨100309,1856,2244860,3442850227753964869,0⟩,⟨100361,1856,2249782,3447216088420805828,0⟩,⟨100412,1856,2254704,3451500176134837858,0⟩,⟨100463,1856,2259625,3455786425503895276,0⟩,⟨100514,1856,2264547,3460074833511248148,0⟩,⟨100566,1856,2269469,3464449547358469268,0⟩,⟨100612,1856,2271930,3468321351988179133,0⟩,⟨100617,1856,2274391,3468742305738899492,0⟩,⟨100643,1856,2276852,3470931598219735126,0⟩,⟨100668,1856,2279313,3473037213602087298,0⟩,⟨100694,1856,2281774,3475227600725370948,0⟩,⟨100720,1856,2284235,3477418545302901769,0⟩,⟨100745,1856,2286696,3479525748109969364,0⟩,⟨100766,1856,2287927,3481296196214176893,0⟩,⟨100771,1856,2289157,3481717784978494470,0⟩,⟨100791,1856,2290388,3483404345721824635,0⟩,⟨100796,1856,2291618,3483826037314716946,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_2 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 2291619 2294080 0 6 :=
  agree (xs:=[⟨100809,1856,2292848,3484922531655955244,0⟩,⟨100822,1856,2294079,3486019164911910900,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 1979080 2294080 0 6 :=
  (Coverage.join pass_Vale6x9k0_0 (Coverage.join pass_Vale6x9k0_1 pass_Vale6x9k0_2))
private def ns_Vale6x9k1 : List Node := [⟨1730,8339446⟩,⟨2679,8791067⟩,⟨3627,9333947⟩,⟨4893,10138800⟩,⟨4936,10168160⟩,⟨5345,10191262⟩,⟨5949,10327846⟩,⟨6553,10554942⟩,⟨7359,10960274⟩,⟨7962,11320553⟩,⟨8768,11858958⟩,⟨9573,12446455⟩,⟨10648,13288788⟩,⟨12057,14465320⟩,⟨13936,16121785⟩,⟨15815,17845230⟩,⟨18322,20212985⟩,⟨20964,22764177⟩,⟨24488,26224528⟩,⟨28011,29726713⟩,⟨32710,34440536⟩,⟨36233,37996184⟩,⟨40932,42758356⟩,⟨42498,44356310⟩,⟨51896,54034638⟩]
theorem card_Vale6x9k1 : Card 9 6 104000 51896 842754 1855 2901102604993694086815 := by
  have hp : pageMix 9 6 104000 51896 842754 1855 1019 8165758 ns_Vale6x9k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k1_0 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2901102604993694086815 2294080 2674861 0 6 :=
  agree (xs:=[⟨101304,1855,2341676,4514381992886827015,0⟩,⟨101800,1855,2389274,4568277040334521037,0⟩,⟨103018,1871,2484469,4678777039185816992,0⟩,⟨103781,1855,2579664,4789404694691379070,0⟩,⟨104772,1855,2674860,4901355193006294644,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k1 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2901102604993694086815 2294080 2674861 0 6 :=
  pass_Vale6x9k1_0
end Pine71.Bevel
end UnitVale6x9

section UnitVale6x10
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x10k0 : List Node := [⟨1746,8418423⟩,⟨2704,8874167⟩,⟨3661,9422073⟩,⟨4939,10234408⟩,⟨4983,10264980⟩,⟨5353,10282096⟩,⟨5907,10396233⟩,⟨6460,10589100⟩,⟨7199,10938308⟩,⟨8490,11722695⟩,⟨9228,12240611⟩,⟨10213,12987202⟩,⟨11504,14036172⟩,⟨13227,15522614⟩,⟨14949,17075344⟩,⟨17246,19215911⟩,⟨19667,21529496⟩,⟨22897,24675888⟩,⟨26126,27866180⟩,⟨30432,32165538⟩,⟨34737,36497689⟩,⟨37197,38983840⟩,⟨40479,42309774⟩,⟨42632,44496167⟩,⟨48015,50038604⟩]
theorem card_Vale6x10k0 : Card 10 6 104000 48015 814885 1887 2412781902172932430624 := by
  have hp : pageMix 10 6 104000 48015 814885 1887 1028 8243299 ns_Vale6x10k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k0_0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2412781902172932430624 2011200 2251668 0 6 :=
  agree (xs:=[⟨98300,1887,2017527,3537465758604968515,0⟩,⟨98367,1887,2023855,3543367760315146666,0⟩,⟨98446,1888,2030183,3549343899107069968,0⟩,⟨98525,1889,2036511,3555333500701440861,0⟩,⟨98670,1890,2049167,3567185719846264071,0⟩,⟨98828,1892,2061824,3579164921466101814,0⟩,⟨98975,1893,2074480,3591250769127445162,0⟩,⟨99133,1895,2087136,3603264164315983991,0⟩,⟨99292,1897,2099792,3615384361701945988,0⟩,⟨99305,1887,2112449,3627341784822993951,0⟩,⟨99439,1887,2125105,3639405911293900554,0⟩,⟨99573,1887,2137761,3651486848807335327,0⟩,⟨99707,1887,2150417,3663584547133471166,0⟩,⟨99841,1887,2163074,3675698955720063031,0⟩,⟨99975,1887,2175730,3687830023692447946,0⟩,⟨100109,1887,2188386,3699977699853544999,0⟩,⟨100243,1887,2201042,3712141932683855342,0⟩,⟨100377,1887,2213699,3724322670341462191,0⟩,⟨100511,1887,2226355,3736519860662030826,0⟩,⟨100645,1887,2239011,3748733451158808591,0⟩,⟨100779,1887,2251667,3760963389022624894,0⟩]) (by decide +kernel)

private theorem pass_Vale6x10k0_1 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2412781902172932430624 2251668 2416200 0 6 :=
  agree (xs:=[⟨100913,1887,2264324,3773209621121891207,0⟩,⟨101047,1887,2276980,3785472094002601066,0⟩,⟨101181,1887,2289636,3797750753888330071,0⟩,⟨101315,1887,2302292,3810045546680235886,0⟩,⟨101449,1887,2314949,3822356417957058239,0⟩,⟨101583,1887,2327605,3834683312975118922,0⟩,⟨101717,1887,2340261,3847026176668321791,0⟩,⟨101851,1887,2352917,3859384953648152766,0⟩,⟨101918,1887,2359245,3865570292223481989,0⟩,⟨101985,1887,2365574,3871759588203679831,0⟩,⟨102052,1887,2371902,3877952834574501988,0⟩,⟨102119,1887,2378230,3884150024301553034,0⟩,⟨102186,1887,2384558,3890351150330286423,0⟩,⟨102253,1887,2390886,3896556205586004487,0⟩,⟨102320,1887,2397214,3902765182973858438,0⟩,⟨102382,1887,2400378,3908514291668873213,0⟩,⟨102387,1887,2403542,3908978075378848366,0⟩,⟨102421,1887,2406706,3912132381626757311,0⟩,⟨102454,1887,2409870,3915194875665823241,0⟩,⟨102488,1887,2413034,3918351162282453154,0⟩,⟨102521,1887,2416199,3921415576679480911,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2412781902172932430624 2011200 2416200 0 6 :=
  (Coverage.join pass_Vale6x10k0_0 pass_Vale6x10k0_1)
private def ns_Vale6x10k1 : List Node := [⟨1792,8640571⟩,⟨2775,9108208⟩,⟨3758,9671027⟩,⟨5069,10504377⟩,⟨5114,10534840⟩,⟨5520,10556787⟩,⟨6122,10687963⟩,⟨6723,10907223⟩,⟨7526,11301075⟩,⟨8127,11652646⟩,⟨8930,12179382⟩,⟨9732,12755662⟩,⟨10802,13583097⟩,⟨12206,14742854⟩,⟨14078,16379137⟩,⟨15950,18084689⟩,⟨18448,20431610⟩,⟨21080,22962848⟩,⟨24591,26399719⟩,⟨28101,29880681⟩,⟨30107,31884219⟩,⟨32782,34567914⟩,⟨37462,39287791⟩,⟨40973,42843829⟩,⟨51896,54083281⟩]
theorem card_Vale6x10k1 : Card 10 6 104000 51896 812822 1839 3028818748045426948294 := by
  have hp : pageMix 10 6 104000 51896 812822 1839 1056 8460852 ns_Vale6x10k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k1_0 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3028818748045426948294 2416200 2853185 0 6 :=
  agree (xs:=[⟨102761,1863,2470822,4664497332799017832,0⟩,⟨102986,1839,2525445,4727372815927572223,0⟩,⟨104113,1839,2634691,4854583778747280892,0⟩,⟨105240,1839,2743937,4982958000515574817,0⟩,⟨106367,1839,2853184,5112529688761780403,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k1 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3028818748045426948294 2416200 2853185 0 6 :=
  pass_Vale6x10k1_0
end Pine71.Bevel
end UnitVale6x10

section UnitGrove6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 80000
namespace Pine71.Spire.Third.Cliff
open Pine71.Bevel
theorem leg6x4r1p3q6m4h0g6x0 : Row ⟨1000000,10,28000512,20417822464000⟩ 4 6 6 345000 135206 36333 63635 1 3 3508650 5518 74469475878865100321388 true 524284 1153859 := by
  apply onRow (ss := [⟨⟨524284,1031604,0,296162,5844,215080913483454437003,10,239947742162880578,5792163362079034284,102518610134959⟩,25629652533739⟩,⟨⟨1031605,1152893,0,292923,5843,209715882681165200859,10,231432793957775341,2588337507585092421,98880565252811⟩,24720141313202⟩,⟨⟨1152894,1153791,0,292959,5844,209797838055362093247,10,231236443904994714,2563961681118589005,98796673925768⟩,24699168481441⟩,⟨⟨1153792,1153856,0,292962,5844,209802691296467776779,10,231245058083934744,2562451689822907006,98800354367370⟩,24700088591842⟩,⟨⟨1153857,1153857,0,292962,5844,209802691296467776779,10,231245058083934744,2562426989734315164,98800354367370⟩,24700088591842⟩,⟨⟨1153858,1153858,0,292962,5844,209802691296467776780,10,231245058083934744,2562402289645723321,98800354367370⟩,24700088591842⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h0g6 : Row ⟨1000000,10,28000512,20417822464000⟩ 4 6 6 345000 135206 36333 63635 1 3 3508650 5518 74469475878865100321388 true 524284 1153859 := leg6x4r1p3q6m4h0g6x0
theorem grove6x4r1p3q6m4h0 : Grove ⟨1000000,10,28000512,20417822464000⟩ 4 6 345000 135206 36333 63635 1 3 3508650 5518 74469475878865100321388 524284 1153859 := Row.all leg6x4r1p3q6m4h0g6
theorem leg6x4r1p3q6m4h1g6x0 : Row ⟨1000000,14,24000512,32412418464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 74264589038107123731677 true 1153859 1678480 := by
  apply onRow (ss := [⟨⟨1153859,1547324,0,298535,5025,233080885098037078182,14,223179712357561929,6774991070846990024,81732595284946⟩,20433148821236⟩,⟨⟨1547325,1662084,0,302163,5066,240024642760814060665,14,223043068422374689,4427370551056796167,81682553713807⟩,20420638428451⟩,⟨⟨1662085,1678479,0,302706,5074,241096196515131871673,14,222601399989339910,4084470095248262372,81520806452347⟩,20380201613086⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h1g6 : Row ⟨1000000,14,24000512,32412418464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 74264589038107123731677 true 1153859 1678480 := leg6x4r1p3q6m4h1g6x0
theorem grove6x4r1p3q6m4h1 : Grove ⟨1000000,14,24000512,32412418464000⟩ 4 6 345000 134878 36680 58429 1 3 3508650 4878 74264589038107123731677 1153859 1678480 := Row.all leg6x4r1p3q6m4h1g6
end Pine71.Spire.Third.Cliff
end UnitGrove6x4r1p3q6m4
end
