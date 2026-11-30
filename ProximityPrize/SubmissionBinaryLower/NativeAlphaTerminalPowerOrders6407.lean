import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPowers6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCoreOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 580000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

noncomputable def terminalDerivativeCharge (j : ℕ) (a : K[X]) (x : L) : ℤ :=
  ((2^j:ℕ):ℤ)*(((a.map jK).rootMultiplicity x:ℤ)-((a.map jK).rootMultiplicity x:ℤ)%2)

private theorem pow_ord_extended (a : K[X]) (an : a≠0) (j : ℕ) (x : L) :
    ord x (ext (planeMap (a^(2^j))))=((2^j:ℕ):ℤ)*(ord x (ext (planeMap a))) := by
  have non : ext (planeMap a)≠0 := (_root_.map_ne_zero ext).mpr
    ((_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr an)
  rw [map_pow,map_pow,ord_pow x non]

theorem terminal_power_order (j : ℕ) (a : K[X]) (an : a≠0) (x : L) :
    let H := ((2^j:ℕ):ℤ)
    let g := ord x (ext (planeMap (a^(2^j))))
    let charge := terminalDerivativeCharge j a x
    0≤g ∧ g%H=0 ∧ charge=H*(g/H-(g/H)%2) ∧
      0≤charge ∧ g-H≤charge ∧ (g≤0 ∨ H≤g) ∧ (g≤H ∨ 2*H≤g) := by
  let H : ℤ := ((2^j:ℕ):ℤ)
  let n : ℤ := (a.map jK).rootMultiplicity x
  have hn : 0≤n := by positivity
  have hp : 0<H := by positivity
  have g : ord x (ext (planeMap (a^(2^j))))=H*n := by
    rw [pow_ord_extended a an,extended_polynomial_order]
  change 0≤ord x (ext (planeMap (a^(2^j)))) ∧
    ord x (ext (planeMap (a^(2^j))))%H=0 ∧
    terminalDerivativeCharge j a x=H*(ord x (ext (planeMap (a^(2^j))))/H-
      (ord x (ext (planeMap (a^(2^j))))/H)%2) ∧ _
  rw [g]
  have div : H*n/H=n := Int.mul_ediv_cancel_left _ (ne_of_gt hp)
  have mod : (H*n)%H=0 := by rw [Int.mul_emod_right]
  have e0 : 0≤n-n%2 := by omega
  have e1 : n-1≤n-n%2 := by omega
  refine ⟨mul_nonneg hp.le hn,mod,?_,mul_nonneg hp.le e0,?_,?_,?_⟩
  · rw [div]
    rfl
  · have b := mul_le_mul_of_nonneg_left e1 hp.le
    change H*n-H≤H*(n-n%2)
    linarith only [b]
  · rcases eq_or_lt_of_le hn with e|e
    · left
      rw [←e,mul_zero]
    · right
      have h : 1≤n := by omega
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hp.le
  · by_cases h : n≤1
    · left
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hp.le
    · right
      have e : 2≤n := by omega
      simpa only [mul_comm H (2:ℤ)] using mul_le_mul_of_nonneg_left e hp.le

theorem terminal_power_multiple (j k : ℕ) (level : k≤j) (a : K[X])
    (an : a≠0) (x : L) :
    ord x (ext (planeMap (a^(2^j))))%((2^k:ℕ):ℤ)=0 := by
  have e : (2:ℕ)^j=2^k*2^(j-k) := by
    rw [←pow_add,Nat.add_sub_of_le level]
  have w : ((2^j:ℕ):ℤ)=((2^k:ℕ):ℤ)*((2^(j-k):ℕ):ℤ) := by
    exact_mod_cast e
  rw [pow_ord_extended a an,w,mul_assoc,Int.mul_emod_right]

theorem terminal_small_power_charge (j : ℕ) (level : j=3 ∨ j=4)
    (a : K[X]) (an : a≠0) (x : L) :
    let g := ord x (ext (planeMap (a^(2^j))))
    let charge := terminalDerivativeCharge j a x
    g%8=0 ∧ 0≤charge ∧ g-16≤charge ∧ (g%16≠0→g-8≤charge) := by
  have orders := terminal_power_order j a an x
  have h8 := terminal_power_multiple j 3 (by omega) a an x
  have lower := orders.2.2.2.2.1
  dsimp only
  refine ⟨h8,orders.2.2.2.1,?_,?_⟩
  · rcases level with e|e
    · subst j
      change ord x (ext (planeMap (a^8)))-8≤terminalDerivativeCharge 3 a x at lower
      change ord x (ext (planeMap (a^8)))-16≤terminalDerivativeCharge 3 a x
      linarith only [lower]
    · subst j
      exact lower
  · intro nd
    rcases level with e|e
    · subst j
      exact lower
    · subst j
      exact (nd orders.2.1).elim

theorem terminal_power_ratio_gap (j : ℕ) (level : 4≤j) (az z : ℤ)
    (p : az=((2^(j-4):ℕ):ℤ)*z) :
    16*az≤5*((2^j:ℕ):ℤ) ∨ 6*((2^j:ℕ):ℤ)≤16*az := by
  have e : (2:ℕ)^j=16*2^(j-4) := by
    rw [←show (2:ℕ)^4=16 by decide,←pow_add,Nat.add_sub_of_le level]
  have w : ((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ) := by exact_mod_cast e
  have pos : 0≤16*((2^(j-4):ℕ):ℤ) := by positivity
  by_cases h : z≤5
  · left
    rw [p,w]
    calc
      _ = (16*((2^(j-4):ℕ):ℤ))*z := by ring
      _ ≤ (16*((2^(j-4):ℕ):ℤ))*5 := mul_le_mul_of_nonneg_left h pos
      _ = _ := by ring
  · right
    rw [p,w]
    calc
      _ = (16*((2^(j-4):ℕ):ℤ))*6 := by ring
      _ ≤ (16*((2^(j-4):ℕ):ℤ))*z := mul_le_mul_of_nonneg_left (by omega) pos
      _ = _ := by ring


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
