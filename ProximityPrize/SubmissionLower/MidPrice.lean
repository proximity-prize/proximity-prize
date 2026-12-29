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
    117485*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
    MidLicensed 144500 63000 b u 0 0 0 n 4550000000 freshSum

def midI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ midWindowI D u 0 0 0 (price7110 D.lo u) 4550000000

instance : Decidable (midI u D) := by unfold midI;infer_instance

theorem midI.sound (h : midI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    midFee b u := by
  refine ⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
  · unfold price7110
    have : 0 < max u (3*D.lo-644) := by omega
    positivity
  unfold price7110
  apply Nat.mul_le_mul_right
  omega

def midCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ midI u D) && midCover u v (D.hi+1) L

theorem midCover.sound {L : List Window} (hc : midCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : midFee b u := by
  induction L generalizing l with
  | nil =>
    rw [midCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [midCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def midScan : ℕ → List (List Window) → Bool
  | i,[] => decide (64 < i)
  | i,L::M => midCover i 251 198 L && midScan (i+1) M

theorem midScan.sound {M : List (List Window)} (hc : midScan i M=true)
    (hi : i≤u) (hu : 42≤u) (hu' : u≤64) (hl : 198 ≤ b) (hb : b≤251) : midFee b u := by
  induction M generalizing i with
  | nil =>
    rw [midScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [midScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact midCover.sound hc.1 (by omega) hl hb
    exact ih hc.2 he

def midRows : List (List Window) := [
  [⟨198,240,7880,9560,184715562461,1,1⟩,⟨241,251,9600,10000,218342818167,1,1⟩],
  [⟨198,241,7880,9600,189151034106,1,1⟩,⟨242,251,9640,10000,223489802884,1,1⟩],
  [⟨198,243,7880,9680,194275969668,1,1⟩,⟨244,251,9720,10000,230536188630,1,1⟩],
  [⟨198,245,7880,9760,199475446899,1,1⟩,⟨246,251,9800,10000,237542563036,1,1⟩],
  [⟨198,246,7880,9800,204076724337,1,1⟩,⟨247,251,9840,10000,242676267061,1,1⟩],
  [⟨198,248,7880,9880,209412246565,1,1⟩,⟨249,251,9920,10000,249641116432,1,1⟩],
  [⟨198,249,7880,9920,214121026401,1,1⟩,⟨250,251,9960,10000,254777039025,1,1⟩],
  [⟨198,250,7880,9960,218141119648,1,1⟩,⟨251,251,10000,10000,259921268561,1,1⟩],
  [⟨198,251,7880,10000,222154673783,1,1⟩],
  [⟨198,251,7880,10000,225653107231,1,1⟩],
  [⟨198,251,7880,10000,229157779032,1,1⟩],
  [⟨198,251,7880,10000,232668697790,1,1⟩],
  [⟨198,251,7880,10000,236185871097,1,1⟩],
  [⟨198,251,7880,10000,239709305615,1,1⟩],
  [⟨198,251,7880,10000,243239007135,1,1⟩],
  [⟨198,251,7880,10000,246774980637,1,1⟩],
  [⟨198,251,7880,10000,251834446337,1,1⟩],
  [⟨198,251,7880,10000,256942318212,1,1⟩],
  [⟨198,251,7880,10000,262098985593,1,1⟩],
  [⟨198,251,7880,10000,267304820524,1,1⟩],
  [⟨198,251,7880,10000,272560178210,1,1⟩],
  [⟨198,250,7880,9960,277168752812,1,1⟩,⟨251,251,10000,10000,327105003171,1,1⟩],
  [⟨198,249,7880,9920,281791947264,1,1⟩,⟨250,251,9960,10000,332400730131,1,1⟩]
]

theorem midReady : midScan 42 midRows = true := by decide +kernel
end Aster71.Tests
end
