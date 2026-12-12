import ProximityPrize.SubmissionBinaryLower.TerminalPowerNear6416
import ProximityPrize.SubmissionBinaryLower.TerminalPowerPoint6416_2
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_li (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_power_point2
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (i : ℕ) (hi : i+4=j) (dv : rationalDerivative root≠0)
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ i)) (x : L) :
    10000 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) ≤
      2209 * ord x (ext (nativeDeterminantValue p q r)) +
      29561 * ord x (ext (A.terminalD B)) + 9011 * ord x (ext (A.terminalY B)) +
      1461 * terminalDerivativeCharge j J x + terminalLossPowerBonus6416_2 D x +
      174 * (4 * ((2^i:ℕ):ℤ) * ord x (rationalDerivative root / root)) -
      174 * ord x (ext (planeMap (A.secondG B))) := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have nz₀ (f : E) (h : f ≠ 0) : ext f ≠ 0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_li _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root ≠ 0 := fun e => ratioN (by unfold ratio; rw [ratioPow, e, zero_pow (by positivity)])
  have pow : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 4).trans level)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pow, dPow, map_pow, map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  rw [← site_lossPowerBonus6416_2 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [← gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
    have base : 16 ≤ (2 ^ j : ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level
    exact_mod_cast base
  have atOne : terminalNormalizedV A B j e C₄+1≠0 := by
    have non : root+1≠0 := by
      intro eq
      have t := (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
      apply dv
      rw [t,←map_one (algebraMap L[X] G),rationalDerivative_algebraMap,derivative_one,map_zero]
    rw [ratioPow]
    simpa only [add_pow_char_pow _ _ 2 i,one_pow] using pow_ne_zero (2^i) non
  have div : 8*((2^i:ℕ):ℤ) ∣ ord x zd := by
    have eq : 8*((2^i:ℕ):ℤ)=((2^(i+3):ℕ):ℤ) := by rw [pow_add,Nat.cast_mul]; ring
    have dh : 8*((2^i:ℕ):ℤ) ∣ ((2^j:ℕ):ℤ) := by
      rw [eq]
      exact_mod_cast pow_dvd_pow 2 (show i+3≤j by omega)
    apply dh.trans
    unfold zd
    rw [dPow,map_pow,map_pow,ord_pow x (nz₀ _ (nz_li _ en))]
    exact dvd_mul_right _ _
  let n := data.pointNumbers x m
  have bounds := power_log_bounds6416 x rn dv i ratioPow n.logFirst n.logSecond (ord x zd)
    (power_near6416 data j level e dPow C₄ cPow atOne x m) div
  let I : ℤ := (2^i:ℕ)
  let H : ℤ := (2^j:ℕ)
  let lg := 4*I*ord x (rationalDerivative root/root)
  let az := ord x ratio
  change -4*I ≤ lg ∧ (az ≤ 5*I ∨ 7*I ≤ az ∨ 0 ≤ lg) ∧
    (0 ≤ lg ∨ 4*I ≤ 4*az-n.secondDenominator ∨ 4*az-n.secondDenominator ≤ -4*I) ∧
    (n.logFirst ≤ 12*I ∨ n.logSecond ≤ 12*I ∨ 16*I ≤ lg) ∧
    (4*az-n.secondDenominator ≤ lg ∨ n.secondDenominator-4*az ≤ lg) ∧
    (n.logFirst ≤ lg+4*I ∨ n.logSecond ≤ lg+4*I) at bounds
  obtain ⟨lo,ev,far,high,away,near⟩ := bounds
  have eqH : H=16*I := by
    unfold I H
    rw [←hi,pow_add,Nat.cast_mul]
    ring
  have od : ord x ratio=((2^i:ℕ):ℤ)*ord x root := by
    unfold ratio; rw [ratioPow,ord_pow x rn]
  have gap : 16*az≤5*H ∨ 6*H≤16*az :=
    terminal_power_ratio_gap j level az (ord x root) (by rw [show j-4=i by omega]; exact od)
  have h := pr.powerStep6416_2 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap lg (by change -H≤4*lg; omega)
      (by change 16*az≤5*H ∨ 7*H≤16*az ∨ 0≤lg; omega)
      (by change 0≤lg ∨ H≤4*(4*az-n.secondDenominator) ∨ 4*(4*az-n.secondDenominator)≤-H; omega)
      (Or.inr (by change 4*n.logFirst≤3*H ∨ 4*n.logSecond≤3*H ∨ H≤lg; omega))
  change 10000 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) ≤
    2209 * ord x (ext (nativeDeterminantValue p q r)) +
    29561 * ord x (ext (A.terminalD B)) + 9011 * ord x (ext (A.terminalY B)) +
    1461 * terminalDerivativeCharge j J x + kind.lossPowerBonus6416_2 +
    174 * (4 * ((2^i:ℕ):ℤ) * ord x (rationalDerivative root / root) -
    ord x (ext (planeMap (A.secondG B)))) at h
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
