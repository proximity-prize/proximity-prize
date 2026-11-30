import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalTransport
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

theorem TerminalComparisonRows.transport_log_degree_positive {x : ℕ→ℚ} (rows : TerminalComparisonRows x)
    {g d k cost v s y : ℤ} (links : TerminalHighDegrees x g d k cost v s y)
    (b : ℤ) (credits : x 7+7*x 6-7*x 5-7*x 4≤(b:ℚ)) :
    0<7*g-24*d-8*k+8*cost+8*b := by
  by_contra! bad
  apply rows.exclude_transport_log
  unfold terminalTransportLog.Predicate18
  have h := Int.cast_le (R:=ℚ).mpr bad
  push_cast at h
  linarith only [h,credits,links.degree_G,links.degree_D,links.degree_K,links.degree_cost]

theorem TerminalComparisonRows.transport_loss_degree_contradiction {x : ℕ→ℚ} (rows : TerminalComparisonRows x)
    {g d k cost v s y : ℤ} (links : TerminalHighDegrees x g d k cost v s y)
    (bonus : ℤ) (credit : (bonus:ℚ)≤4*x 7-168*x 6+116*x 5+168*x 4)
    (loss : 56*cost≤96*d+7*y+2*bonus) : False := by
  apply rows.exclude_transport_loss
  unfold terminalTransportLoss.Predicate17
  have h := Int.cast_le (R:=ℚ).mpr loss
  push_cast at h
  linarith only [h,credit,links.degree_D,links.degree_cost,links.degree_Y]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_transport_log (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) (cap : ∀ i,D.k i≤3)
    (j : ℕ) (level : 5≤j) (J e : K[X]) (Jn : J≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ : EL) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (localRows : TerminalLogPlaceRows data (terminalTransportLogBonus D)) :
    ∃ root : EL,terminalNormalizedV A B j e C₄=root^(2^(j-4)) := by
  let b : ℤ := (B6407H16Total.nativeExceptional D:ℤ)+7*D.n3-7*((D.n0+D.n1:ℕ):ℤ)
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have credit : (terminalCoordinates A B r) 7+7*(terminalCoordinates A B r) 6-
      7*(terminalCoordinates A B r) 5-7*(terminalCoordinates A B r) 4≤(b:ℚ) := by
    change (B6407H16Total.nativeExceptional D:ℚ)+7*D.n3-7*D.n1-7*D.n0≤(b:ℚ)
    unfold b
    push_cast
    ring_nf
    exact le_rfl
  have pos := rows.transport_log_degree_positive links b credit
  exact native_terminal_log_lift data p0 q2 r2 j level J e Jn gPow dPow C₄ cPow
    (terminalTransportLogBonus D) localRows (terminalTransportLogSites D)
    (fun x out => terminalTransportLogBonus_zero D x out) b
    (terminalTransportLogBonus_sum D cap) pos

theorem native_terminal_transport_loss_excluded (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) (cap : ∀ i,D.k i≤3)
    (j : ℕ) (J e : K[X]) (Jn : J≠0) (en : e≠0) (df : (J*e).derivative≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (localRow : ∀ z : L, let m := ord z (ext (planeMap J));
      28*ord z (ext (terminalCost s p q r))≤48*ord z (ext (A.terminalD B))+
        7*((2^j:ℕ):ℤ)*(m-m%2)+terminalTransportLossBonus D z) : False := by
  let d := ext (A.terminalD B)
  let c := ext (terminalCost s p q r)
  let ex := terminalMarkedSites (terminalExceptional D)
  let th := alphaThreeSites D
  let o := terminalMarkedSites (fun i => D.k i=1)
  let z := terminalMarkedSites (fun i => D.k i=0)
  let marks := (ex∪th)∪(o∪z)
  let sites := (terminalSupport d∪terminalSupport c)∪marks
  have dh : terminalSupport d⊆sites := Finset.subset_union_left.trans Finset.subset_union_left
  have ch : terminalSupport c⊆sites := Finset.subset_union_right.trans Finset.subset_union_left
  have eh : ex⊆sites :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have thh : th⊆sites :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have oh : o⊆sites :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have zh : z⊆sites :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  let b : ℤ := 4*(B6407H16Total.nativeExceptional D:ℤ)-168*(D.n3:ℤ)+116*D.n1+168*D.n0
  let y := (alphaY (C A.eta) B.num B.den).natDegree
  have sum : (∑ z∈sites,terminalTransportLossBonus D z)≤b :=
    (terminalTransportLossBonus_sum D cap sites eh thh oh zh).le
  let w (x : L) := ((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2)
  have mass : 2*(∑ x∈sites,w x)≤(y:ℤ) := by
    unfold w y
    rw [←Finset.mul_sum,←mul_assoc]
    simpa only [extended_polynomial_order] using A.second_ratio_even_root_cap B j J e Jn en df gPow dPow sites
  have lim := terminal_loss_degree_bound d c sites dh ch w (terminalTransportLossBonus D)
    y b sum mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRow x)
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero un data.det_ne)
  unfold c d at lim
  rw [spatialDegree_extend _ _ cn,spatialDegree_extend _ _ data.den_ne] at lim
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  apply rows.transport_loss_degree_contradiction links b
  · change (b:ℚ)≤4*(B6407H16Total.nativeExceptional D:ℚ)-168*(D.n3:ℚ)+116*D.n1+168*D.n0
    unfold b
    push_cast
    exact le_rfl
  · rw [spatialDegree_algebraMap]
    exact lim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
