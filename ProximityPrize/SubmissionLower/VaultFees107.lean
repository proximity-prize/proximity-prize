import ProximityPrize.SubmissionLower.FourthVault107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

def grantVault (M B C Z₀ h : ℕ) : Vault := ⟨M,B,C-(1007-h)*Z₀⟩

theorem grantVault_paid {ι : Type} [Fintype ι] {μ : ι → ℕ} {J Q α : ℕ}
    (hq : Q ≤ (∑ i,Vault.work M (μ i)) + Vault.level M L + α*(1007-h)) (hl : L≤J)
    (hc : 262144*C≤B*(Q-Vault.level M J)) (hz : B*α≤262144*Z₀) :
    (grantVault M B C Z₀ h).paid μ := by
  dsimp only [Vault.paid,grantVault]
  have hv : Vault.level M L ≤ Vault.level M J := by
    unfold Vault.level
    split
    · omega
    split
    · dsimp only
      gcongr <;> omega
    split_ifs <;> (gcongr <;> omega)
  have he := Nat.mul_le_mul_left B
    (show Q-Vault.level M J ≤ (∑ i,Vault.work M (μ i))+α*(1007-h) by omega)
  have hh := Nat.mul_le_mul_right (1007-h) hz
  rw [mul_add,←mul_assoc] at he
  rw [mul_assoc 262144,mul_comm Z₀] at hh
  rw [Nat.mul_sub]
  omega

def localTrim (a w z p R y m b : ℕ) :=
  let t := min y (min (a-m-b) ((a+4*p-m-w)/3))
  if R=0 then t else min t (min ((a+3*R-m-w)/2) ((2*a+6*R-2*m-2*w-2*z)/3))

def trimAt (b u a w z p R t r s g y m j : ℕ) :=
  if z=w ∧ p=w then y else
  min (localTrim a w z p R y m b)
    (localTrim (a-b) (w-u) (z-t) (p-r) (R-s) (y+g-u) (m-j) 0 + u-g)

def vaultCheck (b u a w z p t r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t≤z ∧ r≤p ∧ b+g≤a+w-y) &&
  hotTest (a-b) (w-u) (z-t) (p-r) m &&
  Tests.check (fun j =>
    let θ := payAt m e 0 j
    let U := a+w-trimAt b u a w z p 0 t r 0 g y θ j
    decide (a+w-y≤U ∧ B*Vault.work M j≤δ+C) &&
    feeAt b u a w z p t r U (b+g) θ j (δ+C-B*Vault.work M j)) (b+u+1)

theorem vaultCheck_sound (h₀ : vaultCheck b u a w z p t r G y m e δ M B C=true)
    (Z₀ L h : ℕ) :
    VaultSlide (grantVault M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1007-h)*Z₀) L h := by
  simp only [vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hU,hB⟩,hf⟩ := hh
  obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw hf
  refine ⟨U,hU.trans hu,?_⟩
  dsimp only [grantVault]
  omega
end Aster71.Bevel
end

noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ : ℕ}

structure Quadratic where
  left : ℤ
  mid : ℤ
  right : ℤ

def Quadratic.cost (Q : Quadratic) (m : ℤ) :=
  (m-1)*(m-2)*Q.left - 2*m*(m-2)*Q.mid + m*(m-1)*Q.right

structure Rates (w z p R : ℕ) (Q : Quadratic) : Prop where
  left : packed36 w z p R 0 = Q.left
  mid : packed36 w z p R 1 = Q.mid
  right : packed36 w z p R 2 = Q.right

variable {X₀ Y₀ : Quadratic}
theorem Rates.price (h : Rates w z p R X₀) (m : ℕ) :
    X₀.cost m = 2*packed36 w z p R m := by
  rw [←Ribbon.curve_eq,Ribbon.curve,h.left,h.mid,h.right]
  rfl

def rimCheck (a w z p R m : ℕ) := decide (
  m+w ≤ a+R ∧ 2*w ≤ m+R ∧ 2*z ≤ R ∧ p ≤ R ∧ 3*z ≤ w ∧ R+1 ≤ p+z ∧ 2*R+2 ≤ w+z)

theorem rim_sound (h : rimCheck a w z p R m = true) : Rim a w z p R m := by
  rw [rimCheck,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩


def samples (w z p R : ℕ) : Quadratic :=
  ⟨quick36 w z p R 0,quick36 w z p R 1,quick36 w z p R 2⟩
theorem sampled (w z p R : ℕ) : Rates w z p R (samples w z p R) :=
  ⟨(quick36_eq ..).symm,(quick36_eq ..).symm,(quick36_eq ..).symm⟩

theorem difference (h : Rim a w z p R m) (hf : Bevel.Fits a w z p y m)
    (hy : y≤R) (hs : Rates w z p R X₀) :
    72*(bill a w z p R (a+w-y) m:ℤ) + X₀.cost m =
      72*(Bevel.bill a w z p (a+w-y) m:ℤ) := by
  have hg : Guards a w z p R y m := by
    have := h.room
    have := h.first
    exact ⟨hf,hy,by omega,by omega,by omega⟩
  have h₁ := balance h
  rw [reindex h] at h₁
  rw [hs.price,packed_eq]
  have h₂ := delta h
  rw [Hinge.bill_eq h.third,Bevel.charge_sum hf,flat,Tilt.charge_sum hg] at h₂
  omega

def fourthTest (X₀ Y₀ : Quadratic) (b u A w z p R r G y θ j δ : ℕ) :=
  let U := A+w-y
  let v := A-b+(w-u)-(U-(b+G))
  let allow := 72*(δ:ℤ) + X₀.cost θ - Y₀.cost (θ-j:ℕ)
  decide (y≤A+w ∧ b+G≤U ∧ U-(b+G)≤A-b+(w-u) ∧ v≤y ∧ y≤R ∧ v≤R-4 ∧ 0≤allow) &&
    rimCheck A w z p R θ && rimCheck (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
    checksFit A w z p y θ && checksFit (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
    rebateTest b u A w z p 2 r y v θ j (allow.toNat / 72)

theorem fourthTest_sound (hx : Rates w z p R X₀) (hy : Rates (w-u) (z-2) (p-r) (R-4) Y₀)
    (h₀ : fourthTest X₀ Y₀ b u a w z p R r G y m j δ=true) :
    bill a w z p R (a+w-y) m ≤ δ +
      bill (a-b) (w-u) (z-2) (p-r) (R-4) (a+w-y-(b+G)) (m-j) := by
  simp only [fourthTest,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨⟨_,_,hv,hvy,hR,hR',hA⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h₀
  have ho := difference (rim_sound h₁) (fit_sound h₃) hR hx
  have hi := difference (rim_sound h₂) (fit_sound h₄) hR' hy
  have hb := rebate_sound hvy (fit_sound h₃) (fit_sound h₄) h₅
  rw [Nat.sub_sub_self hv] at hb hi
  omega

def anchor (w u R t j : ℕ) :=
  max (max t ((3*w+1)/2+j+4)) (max (2*w-R) (2*(w-u)-(R-4)+j))
def raisedDegree (a w b u R t j : ℕ) :=
  max a (max (t+w-R) (t-j+(w-u)-(R-4)+b))
def tightened (b u a w z p R r g y θ j : ℕ) :=
  let A := raisedDegree a w b u R θ j
  let k := trimAt b u a w z p R 2 r 4 g y θ j
  adjust b u A w z p 2 r (b+g) k θ j

def barTest (X₀ Y₀ : Quadratic) (b u a w z p R r g y m e δ M B C j : ℕ) :=
  let t := payAt m e 0 j
  let θ := anchor w u R t j
  let A := raisedDegree a w b u R θ j
  let f := tightened b u a w z p R r g y θ j
  decide (a≤A ∧ a+w-y≤A+w-f ∧ t≤θ ∧ θ≤m ∧ B*Vault.work M j≤δ+C) &&
    hotTest (A-b) (w-u) (z-2) (p-r) m &&
    fourthTest X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*Vault.work M j)

def bars (b u a w z p R r g y m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ 2≤z ∧ r≤p ∧ 4≤R ∧ b+g≤a+w-y) &&
  Tests.check (barTest (samples w z p R) (samples (w-u) (z-2) (p-r) (R-4))
    b u a w z p R r g y m e δ M B C) (b+u+1)

theorem bars_sound (h₀ : bars b u a w z p R r G y m e δ M B C=true) (Z₀ L h : ℕ) :
    Sliding (grantVault M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1007-h)*Z₀) L h := by
  rw [bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩ := h₀
  refine ⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj => ?_⟩
  have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩ := hh
  have hc := fourthTest_sound (sampled ..) (sampled ..) hf
  refine ⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
  dsimp only [grantVault]
  omega
end Aster71.Bevel.Tilt.Four
end
