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
  | 2 => [⟨221,0,122064472707,122064472707⟩,⟨408,26,118075634690,672673433855⟩,⟨710,13,111633767945,388932667528⟩,⟨1217,7,100819110862,250133902945⟩,⟨1914,4,85951623707,171274362040⟩,⟨1991,3,84309160994,148301214744⟩]
  | 3 => [⟨204,0,124023780925,124023780925⟩,⟨373,28,120418895230,717678063561⟩,⟨631,15,114915578607,434875847356⟩,⟨1088,8,105167455753,275812932419⟩,⟨1846,4,88998796839,174321535172⟩,⟨2004,3,85628548675,149620602425⟩]
  | 4 => [⟨194,0,124635977130,124635977130⟩,⟨350,30,121308390335,761228927833⟩,⟨589,16,116210356720,457501310052⟩,⟨995,9,107550098779,299526260029⟩,⟨1629,5,94026444753,200679867670⟩,⟨2007,3,85963445981,149955499731⟩]
  | 5 => [⟨185,0,125226842652,125226842652⟩,⟨332,31,122091232018,783342454099⟩,⟨552,17,117398481410,480020119326⟩,⟨914,10,109676773590,322983619423⟩,⟨1455,6,98136873231,226120980731⟩,⟨2010,3,86298343287,150290397037⟩]
  | 6 => [⟨229,0,126630391061,126630391061⟩,⟨435,25,122174381009,662952300021⟩,⟨758,13,115187530295,396392048182⟩,⟨1292,7,103636513945,255054331269⟩,⟨2010,4,88105372111,174629839153⟩,⟨2014,3,88018847644,152912197926⟩]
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
    33*FastvRate u ≤ s ∧ 7280 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*FastvRate u ∧
    117300*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
  D.hi ≤ 229 ∧ 0 < D.eps ∧
    fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (fastWindowI D u r t z n f) := by
  unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound (h : fastWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Fasthv : b ≤ D.hi) :
    FastLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv


def enlarged (b u : ℕ) := max u (3*b-589)

def fastFee (b u : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ price7110 (enlarged b u) ∧
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
    FastLicensed 144500 63000 b u 0 0 0 n 6127972100 freshSum

def fastI (u : ℕ) (D : Window) :=
  openingLight D.lo u 0 0 0 ∧ fastWindowI D u 0 0 0 (price7110 (enlarged D.lo u)) 6127972100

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

def fastScan : ℕ → List (List Window × List Window) → Bool
  | i,[] => decide (98 < i)
  | i,L::M =>
      (fastCover i (bottom7110 i-1) ((i+2)/3) L.1 &&
       fastCover i 229 (max ((i+2)/3) (top7110 i+1)) L.2) && fastScan (i+1) M

theorem fastScan.sound {M : List (List Window × List Window)} (hc : fastScan i M=true)
    (hi : i≤u) (hu : 65≤u) (hu' : u≤98) (hh : u≤3*b) (hb : b≤229)
    (he : b < bottom7110 u ∨ top7110 u < b) : fastFee b u := by
  induction M generalizing i with
  | nil =>
    rw [fastScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    simp only [fastScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · rcases he with he|he
      · exact fastCover.sound hc.1.1 (by omega) (by omega) (by omega)
      exact fastCover.sound hc.1.2 (by omega) (by omega) hb
    exact ih hc.2 hi'
def fastRows : List (List Window × List Window) := [
  ([], [⟨228,229,7280,7280,246736618256,1,1⟩]),
  ([], [⟨227,229,7280,7280,245583325470,1,1⟩]),
  ([], [⟨225,229,7280,7280,241391856957,1,1⟩]),
  ([], [⟨223,229,7280,7280,237032491443,1,1⟩]),
  ([], [⟨222,229,7280,7280,235660022516,1,1⟩]),
  ([], [⟨220,220,7280,7280,228220055065,2,2⟩, ⟨221,229,7280,7280,234240836328,1,1⟩]),
  ([], [⟨218,218,7280,7280,229323507346,3,3⟩, ⟨219,219,7280,7280,229637330659,4,4⟩, ⟨220,220,7280,7280,229951128998,5,5⟩, ⟨221,229,7280,7280,235990196136,1,1⟩]),
  ([], [⟨217,219,7280,7280,232446128404,1,1⟩, ⟨220,220,7280,7280,232761853123,6,6⟩, ⟨221,229,7280,7280,237744020662,1,1⟩]),
  ([], [⟨215,223,7280,7280,236527676011,1,1⟩, ⟨224,229,7280,7280,248923135918,1,1⟩]),
  ([], [⟨213,228,7280,7280,240945830417,1,1⟩, ⟨229,229,7280,7280,265676777976,1,1⟩]),
  ([], [⟨211,229,7280,7280,244100037608,1,1⟩]),
  ([], [⟨209,229,7280,7280,246937249960,1,1⟩]),
  ([], [⟨207,229,7280,7280,249776846852,1,1⟩]),
  ([], [⟨206,229,7280,7280,252618866254,1,1⟩]),
  ([], [⟨203,229,7280,7280,255463344380,1,1⟩]),
  ([], [⟨201,229,7280,7280,258310315777,1,1⟩]),
  ([], [⟨199,229,7280,7280,261159813416,1,1⟩]),
  ([], [⟨197,229,7280,7280,264011868774,1,1⟩]),
  ([], [⟨195,229,7280,7280,266866511908,1,1⟩]),
  ([], [⟨192,229,7280,7280,269723771528,1,1⟩]),
  ([], [⟨195,229,7280,7280,272583675067,1,1⟩]),
  ([], [⟨193,229,7280,7280,275446248742,1,1⟩]),
  ([], [⟨190,229,7280,7280,278311517616,1,1⟩]),
  ([], [⟨188,229,7280,7280,281179505652,1,1⟩]),
  ([], [⟨185,229,7280,7280,284050235770,1,1⟩]),
  ([], [⟨182,229,7280,7280,286923729890,1,1⟩]),
  ([], [⟨179,229,7280,7280,289800008989,1,1⟩]),
  ([⟨31,34,7280,7280,223734731164,1,1⟩], [⟨175,229,7280,7280,292679093138,1,1⟩]),
  ([⟨31,44,7280,7280,229861456763,1,1⟩], [⟨172,229,7280,7280,295561001546,1,1⟩]),
  ([⟨32,57,7280,7280,237096689400,1,1⟩], [⟨168,229,7280,7280,298445752602,1,1⟩]),
  ([⟨32,72,7280,7280,245093039766,1,1⟩], [⟨163,229,7280,7280,301333363908,1,1⟩]),
  ([⟨32,91,7280,7280,254580583066,1,1⟩], [⟨156,229,7280,7280,304223852319,1,1⟩]),
  ([], [⟨33,229,7280,7280,307117233976,1,1⟩]),
  ([], [⟨33,229,7280,7280,310013524335,1,1⟩])]

set_option maxHeartbeats 48000000 in
theorem fastReady : fastScan 65 fastRows = true := by decide +kernel

end Aster71.Tests
end
