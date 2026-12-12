import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.R3LossTwelve6416
import ProximityPrize.SubmissionBinaryLower.R3HighTransportX16416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalLossIBonusTwelve6416 (D : KerD45Data) (x : L) : ℤ :=
  (0) * alphaThreeCredit D x + 10 * terminalSiteCredit (fun i => D.k i = 1) x +
    10 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_lossI (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card_lossI (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalLossIBonusTwelve6416_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossIBonusTwelve6416 D x) =
      (0) * (D.n3 : ℤ) + 10 * (D.n1 : ℤ) + 10 * (D.n0 : ℤ) := by
  unfold terminalLossIBonusTwelve6416
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_lossI, zero_card_lossI]

theorem site_lossIBonusTwelve6416 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossIBonusTwelve6416 = terminalLossIBonusTwelve6416 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossIBonusTwelve6416
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_li (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem twelve_derivative_charge_zero (j : ℕ) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (df : (J*e).derivative≠0) (d0 : (J*e).derivative.natDegree=0) (x : L) :
    terminalDerivativeCharge j J x=0 := by
  let f := algebraMap K L
  have a₀ := (Polynomial.map_ne_zero_iff f.injective).mpr Jn
  have e₀ := (Polynomial.map_ne_zero_iff f.injective).mpr en
  have diff : (J.map f*e.map f).derivative=((J*e).derivative).map f := by
    rw [←Polynomial.map_mul,derivative_map]
  have nz : (J.map f*e.map f).derivative≠0 := by rw [diff];exact (Polynomial.map_ne_zero_iff f.injective).mpr df
  have h := even_root_mass_le_derivative (J.map f) (e.map f) a₀ e₀ nz {x}
  rw [diff,natDegree_map_eq_of_injective f.injective,d0] at h
  simp only [Finset.sum_singleton,Nat.cast_zero] at h
  have nn : (0:ℤ)≤((J.map f).rootMultiplicity x:ℤ) := by positivity
  have eq : ((J.map f).rootMultiplicity x:ℤ)-((J.map f).rootMultiplicity x:ℤ)%2=0 := by omega
  unfold terminalDerivativeCharge
  change _*((((J.map f).rootMultiplicity x:ℤ))-((J.map f).rootMultiplicity x:ℤ)%2)=0
  rw [eq,mul_zero]

theorem native_terminal_loss_I_Twelve6416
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
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) (jj : j=12) (dn0 : B.den.natDegree=0) (dv0 : (J*e).derivative.natDegree=0) (df : (J*e).derivative≠0) (x : L) :
    let μ := ord x (ext (planeMap J))
    24 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) ≤
      11 * ord x (ext (nativeDeterminantValue p q r)) + 33 * ord x (ext (A.terminalD B)) + 5 * ord x (ext (A.terminalY B)) +
      9 * ord x (ext (terminalCost s p q r)) + terminalLossIBonusTwelve6416 D x := by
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
  have ordBase : ord x ratio = ((2 ^ (j - 4) : ℕ) : ℤ) * ord x root := by
    unfold ratio
    rw [ratioPow, ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  dsimp only
  rw [terminalCost_order s p q r (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne]
  rw [← site_lossIBonusTwelve6416 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [← gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
    have base : 16 ≤ (2 ^ j : ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level
    exact_mod_cast base
  have h := pr.loss_I_Twelve6416 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
    (ord x root) (by subst j; decide) (by simpa [jj] using ordBase)
    (show ord x (ext (planeMap B.den))=0 by rw [extended_polynomial_order,eq_C_of_natDegree_eq_zero dn0,Polynomial.map_C,rootMultiplicity_C]; rfl)
    (twelve_derivative_charge_zero j J e Jn en df dv0 x)
  exact h

open scoped Classical BigOperators
theorem native_terminal_twelve_site6416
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
    (df : (J*e).derivative≠0) (jj : j=12) (dn0 : B.den.natDegree=0) (dv0 : (J*e).derivative.natDegree=0) (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    48*(524288+((terminalCoordinates A B r 18)-(terminalCoordinates A B r 19))/2-(terminalCoordinates A B r 14)) ≤ 22*(terminalCoordinates A B r 10)+33*((terminalCoordinates A B r 17)+(terminalCoordinates A B r 19))+10*((terminalCoordinates A B r 15)-2*(terminalCoordinates A B r 19))+18*(1048576+(terminalCoordinates A B r 13)-(terminalCoordinates A B r 11)-(terminalCoordinates A B r 10))+0*(terminalCoordinates A B r 6)+20*(terminalCoordinates A B r 5)+20*(terminalCoordinates A B r 4) := by
  let d := ext (A.terminalD B)
  let c := ext (terminalCost s p q r)
  let yV := ext (A.terminalY B)
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let detV := ext (nativeDeterminantValue p q r)
  let th := alphaThreeSites D
  let o := terminalMarkedSites (fun i => D.k i=1)
  let z := terminalMarkedSites (fun i => D.k i=0)
  let sup1 := (terminalSupport d∪terminalSupport c)∪(terminalSupport yV∪terminalSupport gV)
  let sup2 := (terminalSupport rV∪terminalSupport detV)∪(th∪(o∪z))
  let sites := sup1∪sup2
  have dh : terminalSupport d⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have ch : terminalSupport c⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have yh : terminalSupport yV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have gh : terminalSupport gV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have rh : terminalSupport rV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right
  have deth : terminalSupport detV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have thh : th⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have oh : o⊆sites := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  have zh : z⊆sites := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  let w (x : L) := ((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2)
  have rootMass : ∑ x∈sites,w x=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    unfold w
    rw [extended_polynomial_order]
    exact twelve_derivative_charge_zero j J e Jn en df dv0 x
  have marker := terminalLossIBonusTwelve6416_sum D cap sites thh oh zh
  have point (z : L) (_ : z∈sites) : 24*(ord z gV-ord z rV)≤11*ord z detV+33*ord z d+5*ord z yV+9*ord z c+terminalLossIBonusTwelve6416 D z := by
    have hh := native_terminal_loss_I_Twelve6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en gPow dPow C₄ root cPow ratioPow jj dn0 dv0 df z
    linarith only [hh]
  have bounds := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,terminal_sum_degree _ sites gh,terminal_sum_degree _ sites rh,terminal_sum_degree _ sites deth,terminal_sum_degree _ sites dh,terminal_sum_degree _ sites yh,terminal_sum_degree _ sites ch,marker] at bounds
  have bnd : 48*(spatialDegree gV-spatialDegree rV)≤22*spatialDegree detV+66*spatialDegree d+10*spatialDegree yV+18*spatialDegree c+0*(D.n3:ℤ)+20*(D.n1:ℤ)+20*(D.n0:ℤ) := by linarith only [bounds]
  have gn : planeMap (A.secondG B)≠0 := nz_li _ (A.second_G_degree B bn width).1
  have rn := data.R_ne
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  dsimp only [gV,rV,detV,d,yV,c] at bnd
  rw [spatialDegree_extend _ _ gn,spatialDegree_extend _ _ rn,spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,spatialDegree_extend _ _ (A.terminalY_ne B),spatialDegree_extend _ _ cn] at bnd
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hb := Int.cast_le (R:=ℚ).mpr bnd
  push_cast at hb
  change 48*((spatialDegree (planeMap (A.secondG B)):ℚ)-(terminalCoordinates A B r 14))≤22*(terminalCoordinates A B r 10)+66*(spatialDegree (A.terminalD B):ℚ)+10*(spatialDegree (A.terminalY B):ℚ)+18*(spatialDegree (terminalCost s p q r):ℚ)+0*(terminalCoordinates A B r 6)+20*(terminalCoordinates A B r 5)+20*(terminalCoordinates A B r 4) at hb
  rw [NativeAlphaData.terminalY,links.degree_G,links.degree_D,links.degree_Y,links.degree_cost] at hb
  linarith only [hb]

open scoped Classical BigOperators
theorem native_terminal_twelve_cost6416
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
    (df : (J*e).derivative≠0) (jj : j=12) (dn0 : B.den.natDegree=0) (dv0 : (J*e).derivative.natDegree=0) (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    48*(524288+((terminalCoordinates A B r 18)-(terminalCoordinates A B r 19))/2-(terminalCoordinates A B r 14)) ≤ 16*(terminalCoordinates A B r 10)+51*((terminalCoordinates A B r 17)+(terminalCoordinates A B r 19))+32*((terminalCoordinates A B r 15)-2*(terminalCoordinates A B r 19))+10*(1048576+(terminalCoordinates A B r 13)-(terminalCoordinates A B r 11)-(terminalCoordinates A B r 10))+(-76)*(terminalCoordinates A B r 6)+50*(terminalCoordinates A B r 5)+70*(terminalCoordinates A B r 4) := by
  let d := ext (A.terminalD B)
  let c := ext (terminalCost s p q r)
  let yV := ext (A.terminalY B)
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let detV := ext (nativeDeterminantValue p q r)
  let th := alphaThreeSites D
  let o := terminalMarkedSites (fun i => D.k i=1)
  let z := terminalMarkedSites (fun i => D.k i=0)
  let sup1 := (terminalSupport d∪terminalSupport c)∪(terminalSupport yV∪terminalSupport gV)
  let sup2 := (terminalSupport rV∪terminalSupport detV)∪(th∪(o∪z))
  let sites := sup1∪sup2
  have dh : terminalSupport d⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have ch : terminalSupport c⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have yh : terminalSupport yV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have gh : terminalSupport gV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have rh : terminalSupport rV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right
  have deth : terminalSupport detV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have thh : th⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have oh : o⊆sites := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  have zh : z⊆sites := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  let w (x : L) := ((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2)
  have rootMass : ∑ x∈sites,w x=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    unfold w
    rw [extended_polynomial_order]
    exact twelve_derivative_charge_zero j J e Jn en df dv0 x
  have marker := terminalLossIBonusX16416_sum D cap sites thh oh zh
  have point (z : L) (_ : z∈sites) : 24*(ord z gV-ord z rV)≤8*ord z detV+51*ord z d+16*ord z yV+2*w z+5*ord z c+terminalLossIBonusX16416 D z := by
    have hh := native_terminal_loss_I_X16416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en gPow dPow C₄ root cPow ratioPow z
    dsimp only [w]
    dsimp only at hh
    linarith only [hh]
  have bounds := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,terminal_sum_degree _ sites gh,terminal_sum_degree _ sites rh,terminal_sum_degree _ sites deth,terminal_sum_degree _ sites dh,terminal_sum_degree _ sites yh,terminal_sum_degree _ sites ch,marker] at bounds
  have bnd : 48*(spatialDegree gV-spatialDegree rV)≤16*spatialDegree detV+102*spatialDegree d+32*spatialDegree yV+10*spatialDegree c+(-76)*(D.n3:ℤ)+50*(D.n1:ℤ)+70*(D.n0:ℤ) := by linarith only [rootMass,bounds]
  have gn : planeMap (A.secondG B)≠0 := nz_li _ (A.second_G_degree B bn width).1
  have rn := data.R_ne
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  dsimp only [gV,rV,detV,d,yV,c] at bnd
  rw [spatialDegree_extend _ _ gn,spatialDegree_extend _ _ rn,spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,spatialDegree_extend _ _ (A.terminalY_ne B),spatialDegree_extend _ _ cn] at bnd
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hb := Int.cast_le (R:=ℚ).mpr bnd
  push_cast at hb
  change 48*((spatialDegree (planeMap (A.secondG B)):ℚ)-(terminalCoordinates A B r 14))≤16*(terminalCoordinates A B r 10)+102*(spatialDegree (A.terminalD B):ℚ)+32*(spatialDegree (A.terminalY B):ℚ)+10*(spatialDegree (terminalCost s p q r):ℚ)+(-76)*(terminalCoordinates A B r 6)+50*(terminalCoordinates A B r 5)+70*(terminalCoordinates A B r 4) at hb
  rw [NativeAlphaData.terminalY,links.degree_G,links.degree_D,links.degree_Y,links.degree_cost] at hb
  linarith only [hb]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
