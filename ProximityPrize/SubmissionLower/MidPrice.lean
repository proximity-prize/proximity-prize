import ProximityPrize.SubmissionLower.MidGate
import ProximityPrize.SubmissionLower.HingeShift
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}
def Midhv (b u s : ℕ) :=
  let v := MidvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Midmv (b u s a w : ℕ) :=
  let v := MidvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Midhv_eq (hs : 33*MidvRate u ≤ s) (b : ℕ) : (Midhv b u s:ℚ) = MidcostH b u s := by
  have he : 220*u*MidvRate u ≤ 120*b*MidvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*MidvRate u),Nat.zero_le (b*MidvRate u)]
  unfold Midhv MidcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Midmv_eq (hs : 33*MidvRate u ≤ s) (b a w : ℕ) :
    (Midmv b u s a w:ℚ) = MidcostM b u s a w := by
  have he : 220*u*w*MidvRate u ≤ 20*MidvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*MidvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*MidvRate u)]
  unfold Midmv MidcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def midGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117540*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (midGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold midGateI;dsimp only;infer_instance

theorem midGateI.sound (hg : midGateI b u r t z n m L₀ s f κ ε p q j) :
    MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Midhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Midmv_eq hs]
    exact_mod_cast hk
  · rw [←Midmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
      (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := startValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def midWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 251 ∧ 0 < D.eps ∧
    midGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    midGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (midWindowI D u r t z n f) := by
  unfold midWindowI;dsimp only;infer_instance

theorem midWindowI.sound (h : midWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Midhv : b ≤ D.hi) :
    MidLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv


def midFee (b u : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ price7110 b u ∧
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
    MidLicensed 144500 63000 b u 0 0 0 n 4495000000 freshSum

def midI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ midWindowI D u 0 0 0 (price7110 D.lo u) 4495000000

instance : Decidable (midI u D) := by unfold midI;infer_instance

theorem midI.sound (h : midI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    midFee b u := by
  refine ⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
  · unfold price7110
    have : 0 < max u (3*D.lo-657) := by omega
    positivity
  unfold price7110
  apply Nat.mul_le_mul_right
  omega

end Aster71.Tests
end
