import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.BandTransportLossLocal6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 5100

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz (u : K[X]) (h : u≠0) : planeMap u≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem site_lossFBonus6411 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossFBonus6411 = terminalLossFBonus6411 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossFBonus6411
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]
    decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3:ℕ)≠0 by decide, show (3:ℕ)≠1 by decide, ite_false]
    decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1:ℕ)≠0 by decide, ite_true, ite_false]
    decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0:ℕ)≠1 by decide, ite_true, ite_false]
    decide

theorem native_terminal_loss_F_6411
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    6*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))≤
      2*ord x (ext (nativeDeterminantValue p q r))+
      15*ord x (ext (A.terminalD B))+3*ord x (ext (A.terminalY B))+
      2*((2^j:ℕ):ℤ)*(μ-μ%2)+terminalLossFBonus6411 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by
    unfold ratio
    rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  dsimp only
  rw [←site_lossFBonus6411 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level
    exact_mod_cast base
  let n := data.pointNumbers x m
  have g16 : n.secondNumerator % 16 = 0 := by
    have h := terminal_power_multiple j 4 level J Jn x
    change ord x (ext (planeMap (A.secondG B))) % 16 = 0
    rwa [←gPow] at h
  have charge32 : terminalDerivativeCharge j J x % 32 = 0 := by
    let m₀ : ℤ := ((J.map (algebraMap K L)).rootMultiplicity x : ℤ)
    have hpow : ((2^j : ℕ) : ℤ) = 16 * ((2^(j-4) : ℕ) : ℤ) := by
      rw [← Nat.cast_ofNat (R := ℤ) (n := 16), ← Nat.cast_mul]
      congr 1
      rw [show (16:ℕ) = 2^4 by decide, ←pow_add]
      congr 1
      omega
    change (((2^j : ℕ) : ℤ) * (m₀ - m₀ % 2)) % 32 = 0
    have heven : m₀ - m₀ % 2 = 2 * (m₀ / 2) := by omega
    rw [hpow, heven]
    have hmul : 16 * ((2^(j-4) : ℕ) : ℤ) * (2 * (m₀ / 2)) =
        32 * (((2^(j-4) : ℕ) : ℤ) * (m₀ / 2)) := by ring
    rw [hmul, Int.mul_emod_right]
  have quartic : (n.terminalVOrder+n.resultantDirection+n.finalSource)%4=0 := by
    change (ord x v + ord x S + ord x y) % 4 = 0
    have hc := congrArg (ord x) cPow
    change ord x (C₄^4) = ord x (v*S*y) at hc
    rw [ord_pow x cn, ord_mul x (mul_ne_zero vn sn) yn, ord_mul x vn sn] at hc
    rw [←hc]
    change (4 * ord x C₄) % 4 = 0
    exact Int.mul_emod_right _ _
  have three : kind = .three →
      2*n.poleV - 2*n.terminalDenominator + n.signedCost ≤ -5 := by
    rintro rfl
    exact pr.three_denominator_five
  have hd := pr.loss_D_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have he := pr.loss_E_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have h := pr.loss_F_6411 (terminalDerivativeCharge j J x) g16 nativeCharge.2.2.2.1
    charge32 quartic three hd he
  change 6*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R)) ≤
    15*ord x (ext (A.terminalD B))+3*ord x (ext (A.terminalY B))+
    2*ord x (ext (nativeDeterminantValue p q r))+2*terminalDerivativeCharge j J x+
    kind.lossFBonus6411 at h
  have charge : 2*terminalDerivativeCharge j J x=2*((2^j:ℕ):ℤ)*
      (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
    ring
  rw [charge] at h
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
