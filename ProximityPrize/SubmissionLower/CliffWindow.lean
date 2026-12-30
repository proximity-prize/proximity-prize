import ProximityPrize.SubmissionLower.Slateord7_14
import ProximityPrize.SubmissionLower.CliffAward

set_option linter.all false
set_option Elab.async false

section UnitCliffWindow
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

def liftTest (X₀ Y₀ : Quadratic) (b u a w z p R r g y m e δ M B C j : ℕ) :=
  let t := payAt m e 0 j
  let θ := anchor w u R t j
  let A := raisedDegree a w b u R θ j
  let f := tightened b u a w z p R r g y θ j
  decide (a≤A ∧ a+w-y≤A+w-f ∧ t≤θ ∧ θ≤m ∧ B*squareAt M j≤δ+C) &&
    hotTest (A-b) (w-u) (z-2) (p-r) m &&
    fourthTest X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*squareAt M j)

def lifts (b u a w z p R r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ 2≤z ∧ r≤p ∧ 4≤R ∧ b+g≤a+w-y) &&
  Tests.check (liftTest (samples w z p R) (samples (w-u) (z-2) (p-r) (R-4))
    b u a w z p R r g y m e δ M B C) (b+u+1)

theorem lifts_sound (h₀ : lifts b u a w z p R r G y m e δ M B C=true) (Z₀ L h : ℕ) :
    Flight (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1049-h)*Z₀) L h := by
  rw [lifts,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [liftTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  omega
end Aster71.Bevel.Tilt.Four
end

noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ} {T : Pay}

def Window.rated (x : Window) (T : Pay) (b a d : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132120*b≤ i) ∧ max i (132120*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324 ∧
    0<T.K ∧ x.order=T.M ∧
    262144*T.K*x.rebate ≤ x.wage*(T.floor-T.rate*(j-132120*b)) ∧
    x.wage*(T.rate*b) ≤ 262144*T.K*x.decay)

theorem Window.granted {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.rated T b a d=true) (hl : L≤x.upper) (hh : h≤1049)
    (ht : award T b L (131071+h) μ) :
    (x.fund h).total μ := by
  simp only [rated,decide_eq_true_eq] at hx
  obtain ⟨_,_,_,_,hk,hm,hc,hz⟩ := hx
  have he : L-(131071+h)*b ≤ x.upper-132120*b+b*(1049-h) := by
    have hu := Nat.mul_le_mul_right b hh
    rw [Nat.mul_sub,add_mul,mul_comm b h,mul_comm b 1049]
    omega
  have hw := Nat.mul_le_mul_left T.rate he
  rw [mul_add,←mul_assoc] at hw
  unfold award at ht
  have h₀ : T.floor-T.rate*(x.upper-132120*b) ≤
      T.K*(∑ i,squareAt T.M (μ i))+T.rate*b*(1049-h) := by
    unfold squareAt
    omega
  have h₁ := hc.trans (Nat.mul_le_mul_left x.wage h₀)
  rw [mul_add,←mul_assoc x.wage (T.rate*b)] at h₁
  have h₂ := Nat.mul_le_mul_right (1049-h) hz
  dsimp only [fund,grantVault,Vault.total]
  rw [hm]
  apply Nat.le_of_mul_le_mul_left _ hk
  by_cases hh₀ : x.rebate ≤ (1049-h)*x.decay
  · rw [Nat.sub_eq_zero_of_le hh₀,mul_zero,mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [mul_comm (1049-h) x.decay]
  have h₃ : 262144*T.K*x.rebate ≤
      x.wage*(T.K*∑ i,squareAt T.M (μ i))+262144*T.K*x.decay*(1049-h) := by omega
  apply Nat.sub_le_iff_le_add.mpr
  convert h₃ using 1 <;> ring

def Window.air (x : Window) (T : Pay) (b u g a w z p R r l d c : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
  x.rated T b a d &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  edge (x.bound 0) c x.lower 0 && edge x.charge c (max x.lower (132120*b)) 1049 &&
  edge (x.bound 0) c x.upper 0 && edge x.charge c x.upper 1049 &&
  Tilt.Four.lifts b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.air_sound {x : Window}
    (hx : x.air T b u g a w z p R r l d c=true)
    (hh : h≤1049) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.rated T b a d=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Glide (x.fund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h) c := by
  simp only [air,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [rated,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178324-(131071+h)≤x.upper+178324-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132120*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.lifts_sound hm _ _ _,hL,hL₀,hL₁,hw,
    Tilt.Four.changing_from (N:=0) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end UnitCliffWindow

section UnitSwingLine
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {σ : ℕ}
theorem glide_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132120*b≤ i) (hj : max i (132120*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1049-N)*R+(max i ((131071+N)*b))*σ) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+max i (132120*b)*σ) c (max i (132120*b)) 1049)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1049-N)*R+j*σ) c j N) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+j*σ) c j 1049)
    (hh : h≤1049) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1049-h)*R+L*σ) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1049-N)*R) (δ+(1049-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1049).sub hq (hn.trans hh) hh le_rfl).right R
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
  exact moveWithHeight hp hr' (OnLine.fixed r s h) ((OnLine.fixed r s (δ+(1049-h)*R)).add (hr'.right σ)) hx (heightDown hs hr hh) hy hA hB
end Aster71.Bevel.Tilt
namespace Aster71.Bevel.Tilt.Four
open Contact Swell Biv
variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N : ℕ}
variable {J₀ J₁ : ℕ}
variable {σ : ℕ}
theorem glide_from (hn : N≤h) (hs : allowed 131071 j m e)
    (hi : i≤(131071+N)*b ∨ 132120*b≤ i) (hj : max i (132120*b)≤j)
    (h₀ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1049-N)*R+(max i ((131071+N)*b))*σ) c (max i ((131071+N)*b)) N) (h₁ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+max i (132120*b)*σ) c (max i (132120*b)) 1049)
    (h₂ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1049-N)*R+j*σ) c j N) (h₃ : GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+j*σ) c j 1049)
    (hh : h≤1049) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1049-h)*R+L*σ) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights hn hh
  have hx₀ : OnLine p q (δ+(1049-N)*R) (δ+(1049-h)*R) δ := by
    have hw := ((OnLine.fixed p q 1049).sub hq (hn.trans hh) hh le_rfl).right R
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
  exact moveWithHeight hp hr' (OnLine.fixed r s h) ((OnLine.fixed r s (δ+(1049-h)*R)).add (hr'.right σ)) hx (heightDown hs hr hh) hy hA hB
end Aster71.Bevel.Tilt.Four

end
end UnitSwingLine

section UnitSwingFunds
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b d h L σ : ℕ} {T : Pay}

def Window.pledge (x : Window) (σ L h : ℕ) :=
  grantVault x.order x.wage (x.rebate+(x.upper-L)*σ) x.decay h

def Window.stream (x : Window) (T : Pay) (b a d σ : ℕ) :=
  let j := x.upper
  let i := x.lower
  let m := x.level
  let e := x.stride
  decide (d≤e ∧ (i=131071*b ∨ 132120*b≤ i) ∧ max i (132120*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324 ∧
    0<T.K ∧ x.order=T.M ∧
    262144*T.K*x.rebate+x.wage*(T.rate*(j-132120*b)) ≤ x.wage*T.floor ∧
    x.wage*(T.rate*b) ≤ 262144*T.K*x.decay ∧ 262144*T.K*σ≤x.wage*T.rate)

theorem Window.grantedStream {ι : Type} [Fintype ι] {μ : ι → ℕ} {x : Window}
    (hx : x.stream T b a d σ=true) (hl : L≤x.upper) (hh : h≤1049) (hd : (131071+h)*b≤L)
    (ht : award T b L (131071+h) μ) :
    (x.pledge σ L h).total μ := by
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨_,_,hj,_,hk,hm,hc,hz,hs⟩ := hx
  have he : L-(131071+h)*b+(x.upper-L) ≤ x.upper-132120*b+b*(1049-h) := by
    have hu := Nat.mul_le_mul_right b hh
    rw [add_mul] at hd
    rw [Nat.mul_sub,add_mul,mul_comm b h,mul_comm b 1049]
    omega
  have hw := Nat.mul_le_mul_left T.rate he
  rw [mul_add,mul_add,←mul_assoc] at hw
  unfold award at ht
  have h₀ : T.floor+T.rate*(x.upper-L) ≤
      T.K*(∑ i,squareAt T.M (μ i))+T.rate*(x.upper-132120*b)+T.rate*b*(1049-h) := by
    unfold squareAt
    omega
  have h₁ := Nat.mul_le_mul_left x.wage h₀
  rw [mul_add,mul_add,mul_add,←mul_assoc x.wage (T.rate*b),←mul_assoc x.wage T.rate (x.upper-L)] at h₁
  have h₂ := Nat.mul_le_mul_right (1049-h) hz
  have h₄ := Nat.mul_le_mul_right (x.upper-L) hs
  dsimp only [pledge,grantVault,Vault.total]
  rw [hm]
  apply Nat.le_of_mul_le_mul_left _ hk
  by_cases hh₀ : x.rebate+(x.upper-L)*σ ≤ (1049-h)*x.decay
  · rw [Nat.sub_eq_zero_of_le hh₀,mul_zero,mul_zero]
    exact Nat.zero_le _
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [mul_comm (1049-h) x.decay]
  have h₃ : 262144*T.K*x.rebate + 262144*T.K*σ*(x.upper-L) ≤
      x.wage*(T.K*∑ i,squareAt T.M (μ i))+262144*T.K*x.decay*(1049-h) := by omega
  apply Nat.sub_le_iff_le_add.mpr
  convert h₃ using 1 <;> ring

end Aster71.Bevel
end
end UnitSwingFunds

section UnitSwingRoute
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

theorem swings_lifts {J σ : ℕ} (h₀ : lifts b u a w z p R r G y m e (δ+J*σ) M B C=true) (Z₀ L h : ℕ) :
    Flight (grantVault M B (C+(J-L)*σ) Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1049-h)*Z₀+L*σ) L h := by
  rw [lifts,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [liftTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  rw [Nat.sub_mul J L σ]
  omega
end Aster71.Bevel.Tilt.Four
end

noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {δ M B C Z₀ R : ℕ} {T : Pay}

variable {σ : ℕ}

def Window.swing (x : Window) (T : Pay) (b u g a w z p R r l d c σ : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
  x.stream T b a d σ &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
  edge (x.bound 0+x.lower*σ) c x.lower 0 && edge (x.charge+max x.lower (132120*b)*σ) c (max x.lower (132120*b)) 1049 &&
  edge (x.bound 0+x.upper*σ) c x.upper 0 && edge (x.charge+x.upper*σ) c x.upper 1049 &&
  Tilt.Four.lifts b u a w z p R r g x.trim x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.swing_sound {x : Window}
    (hx : x.swing T b u g a w z p R r l d c σ=true)
    (hh : h≤1049) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.stream T b a d σ=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    Tilt.Four.Glide (x.pledge σ L h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
      x.level x.stride (x.bound h+L*σ) c := by
  simp only [swing,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178324-(131071+h)≤x.upper+178324-131071 by omega)
    unfold limitAt
    omega
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132120*b≤x.lower := by omega
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,Tilt.Four.swings_lifts (J:=x.upper) (σ:=σ) (δ:=x.charge) hm x.decay L h,hL,hL₀,hL₁,hw,
    Tilt.Four.glide_from (N:=0) (σ:=σ) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end UnitSwingRoute
