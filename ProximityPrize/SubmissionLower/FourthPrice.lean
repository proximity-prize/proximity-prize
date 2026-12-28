import ProximityPrize.SubmissionLower.FourthGate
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
def fastSlopes : ℕ → List SlopeBand
  | 2 => [⟨176,0,135124035509,135124035509⟩,⟨294,28,131960719004,882578194733⟩,⟨439,17,128073592791,583805631626⟩,⟨649,11,122443961723,417329398617⟩,⟨969,7,113865476286,301519845219⟩,⟨1482,4,100113091820,207344159782⟩,⟨1870,2,79458221359,133073755340⟩]
  | _ => []
def Fasthv (b u s : ℕ) :=
  let v := FastvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Fastmv (b u s a w : ℕ) :=
  let v := FastvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Fasthv_eq (hs : 33*FastvRate u ≤ s) (b : ℕ) : (Fasthv b u s:ℚ) = FastcostH b u s := by
  have he : 220*u*FastvRate u ≤ 120*b*FastvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*FastvRate u),Nat.zero_le (b*FastvRate u)]
  unfold Fasthv FastcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Fastmv_eq (hs : 33*FastvRate u ≤ s) (b a w : ℕ) :
    (Fastmv b u s a w:ℚ) = FastcostM b u s a w := by
  have he : 220*u*w*FastvRate u ≤ 20*FastvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*FastvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*FastvRate u)]
  unfold Fastmv FastcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def fastValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j) = true)
instance : Decidable (fastValidI A h k c z d f κ n l j) := by unfold fastValidI;infer_instance
theorem fastValidI.sound (Fasthv : fastValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Fasthv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Fastmv b u s b u
  let c := Fastmv b u s r t
  let y := Fastmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*FastvRate u ≤ s ∧ 7760 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*FastvRate u ∧
    117445*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    fastValidI (occI 144500 63000 b u r t z) (Fasthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold fastGateI;dsimp only;infer_instance

theorem fastGateI.sound (hg : fastGateI b u r t z n m L₀ s f κ ε p q j) :
    FastGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Fasthv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Fastmv_eq hs]
    exact_mod_cast hk
  · rw [←Fastmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Fasthv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Fasthv b u s) (Fastmv b u s b u) (Fastmv b u s r t)
      (↑(Fastmv b u s 144503 63003+ε+z*Fastmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := fastValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def fastWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Fastmv D.lo u D.left D.lo u) (Fastmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := FastvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 247 ∧ 0 < D.eps ∧
    fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (fastWindowI D u r t z n f) := by
  unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound (h : fastWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Fasthv : b ≤ D.hi) :
    FastLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv


def enlarged (b u : ℕ) := max u (3*b-635)

def fastFee (b u : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ price7110 (enlarged b u) ∧
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
    FastLicensed 144500 63000 b u 0 0 0 n 4120000000 freshSum

def fastI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ fastWindowI D u 0 0 0 (price7110 (enlarged D.lo u)) 4120000000

instance : Decidable (fastI u D) := by unfold fastI;infer_instance

theorem fastI.sound (h : fastI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    fastFee b u := by
  refine ⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
  · have : 0 < enlarged D.lo u := by unfold enlarged;omega
    unfold price7110
    positivity
  unfold price7110
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold enlarged;omega))

def fastCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ fastI u D) && fastCover u v (D.hi+1) L

theorem fastCover.sound {L : List Window} (hc : fastCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : fastFee b u := by
  induction L generalizing l with
  | nil =>
    rw [fastCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [fastCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def fastScan : ℕ → List (List Window) → Bool
  | i,[] => decide (106 < i)
  | i,L::M => fastCover i 247 ((i+2)/3) L && fastScan (i+1) M

theorem fastScan.sound {M : List (List Window)} (hc : fastScan i M=true)
    (hi : i≤u) (hu' : u≤106) (hh : u≤3*b) (hb : b≤247) (hl : 3≤u) : fastFee b u := by
  induction M generalizing i with
  | nil =>
    rw [fastScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [fastScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact fastCover.sound hc.1 hl (by omega) hb
    exact ih hc.2 hi'

def fastRows : List (List Window) := [
  [⟨22,199,7760,7760,298323308264,1,1⟩,⟨200,228,7760,7760,310510019208,1,1⟩,⟨229,236,7760,7760,313863379102,1,2⟩,⟨237,247,7760,7760,336549619896,1,1⟩],
  [⟨22,210,7760,7760,306921661805,1,1⟩,⟨211,234,7760,7760,317059921650,1,1⟩,⟨235,247,7760,7760,329204993555,1,1⟩],
  [⟨23,226,7760,7760,317699047155,1,1⟩,⟨227,239,7760,7760,323218009350,1,1⟩,⟨240,247,7760,7760,355524478796,1,1⟩],
  [⟨23,237,7760,7760,326415968688,1,1⟩,⟨238,247,7760,7760,348582328656,1,1⟩],
  [⟨23,247,7760,7760,334758271149,1,1⟩],
  [⟨24,247,7760,7760,338835261428,1,1⟩],
  [⟨24,247,7760,7760,342914269546,1,1⟩],
  [⟨24,247,7760,7760,346995380614,1,1⟩],
  [⟨25,247,7760,7760,351078675751,1,1⟩],
  [⟨25,247,7760,7760,355164232305,1,1⟩],
  [⟨25,247,7760,7760,359252124062,1,1⟩],
  [⟨26,247,7760,7760,363342421448,1,1⟩],
  [⟨26,247,7760,7760,367435191701,1,1⟩],
  [⟨26,247,7760,7760,371530499053,1,1⟩],
  [⟨27,247,7760,7760,375628404879,1,1⟩],
  [⟨27,247,7760,7760,379728967858,1,1⟩],
  [⟨27,247,7760,7760,383832244101,1,1⟩],
  [⟨28,247,7760,7760,387938287294,1,1⟩],
  [⟨28,247,7760,7760,392047148814,1,1⟩],
  [⟨28,247,7760,7760,396158877845,1,1⟩],
  [⟨29,247,7760,7760,400273521494,1,1⟩],
  [⟨29,247,7760,7760,404391124883,1,1⟩],
  [⟨29,247,7760,7760,408511731256,1,1⟩],
  [⟨30,247,7760,7760,412635382061,1,1⟩],
  [⟨30,247,7760,7760,416762117041,1,1⟩],
  [⟨30,247,7760,7760,420891974313,1,1⟩],
  [⟨31,247,7760,7760,425024990445,1,1⟩],
  [⟨31,247,7760,7760,429161200526,1,1⟩],
  [⟨31,247,7760,7760,433300638234,1,1⟩],
  [⟨32,247,7760,7760,437443335905,1,1⟩],
  [⟨32,247,7760,7760,441589324587,1,1⟩],
  [⟨32,247,7760,7760,445738634099,1,1⟩],
  [⟨33,247,7760,7760,449891293091,1,1⟩],
  [⟨33,247,7760,7760,454047329089,1,1⟩],
  [⟨33,247,7760,7760,458206768544,1,1⟩],
  [⟨34,247,7760,7760,462369636885,1,1⟩],
  [⟨34,247,7760,7760,466535958554,1,1⟩],
  [⟨34,247,7760,7760,470705757054,1,1⟩],
  [⟨35,247,7760,7760,474879054986,1,1⟩],
  [⟨35,247,7760,7760,479055874088,1,1⟩],
  [⟨35,247,7760,7760,483236235268,1,1⟩],
  [⟨36,247,7760,7760,487420158641,1,1⟩]
]

set_option maxHeartbeats 48000000 in
theorem fastReady : fastScan 65 fastRows = true := by decide +kernel

end Aster71.Tests
end
