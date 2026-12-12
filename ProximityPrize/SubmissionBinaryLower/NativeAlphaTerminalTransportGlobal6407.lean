import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalTransport
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogTight6413
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossI6413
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
    (b bTight : ℤ) (credits : x 7+7*x 6-7*x 5-7*x 4≤(b:ℚ))
    (creditsTight : 6*x 6-4*x 5-6*x 4≤(bTight:ℚ)) :
    0<7*g-24*d-8*k+8*cost+8*b ∨ 0<7*g-32*d+4*cost-12*y+4*bTight := by
  by_contra! bad
  obtain ⟨bad1,bad2⟩ := bad
  apply rows.exclude_transport_log
  · unfold terminalTransportLog.Predicate18
    have h := Int.cast_le (R:=ℚ).mpr bad1
    push_cast at h
    linarith only [h,credits,links.degree_G,links.degree_D,links.degree_K,links.degree_cost]
  · unfold terminalTransportLog.Predicate18Tight
    have h := Int.cast_le (R:=ℚ).mpr bad2
    push_cast at h
    linarith only [h,creditsTight,links.degree_G,links.degree_D,links.degree_cost,links.degree_Y]

theorem TerminalComparisonRows.transport_loss_degree_contradiction {x : ℕ→ℚ} (rows : TerminalComparisonRows x)
    {g d k cost v s y : ℤ} (links : TerminalHighDegrees x g d k cost v s y) (newLoss : DeepLossBound6415 x)
    (rDeg detDeg bonusD bonusE bonusF bonusG bonusH bonusI : ℤ)
    (rEq : (rDeg:ℚ)=x 14) (detEq : (detDeg:ℚ)=x 10)
    (creditD : (bonusD:ℚ)≤-126*x 6+141*x 5+152*x 4)
    (creditE : (bonusE:ℚ)≤-13*x 6+28*x 5+30*x 4)
    (creditF : (bonusF:ℚ)≤-13*x 6+14*x 5+16*x 4)
    (creditG : (bonusG:ℚ)≤-33*x 6+45*x 5+42*x 4)
    (creditH : (bonusH:ℚ)≤-17*x 6+26*x 5+28*x 4)
    (creditI : (bonusI:ℚ)≤-24*x 6+15*x 5+23*x 4)
    (lossG : 34*(g-rDeg)≤10*detDeg+90*d+29*y+2*bonusG)
    (lossH : 22*(g-rDeg)≤6*detDeg+60*d+19*y+2*bonusH)
    (lossF : 6*(g-rDeg)≤2*detDeg+15*d+4*y+bonusF)
    (lossD : 56*cost≤96*d+15*y+2*bonusD)
    (lossE : 22*(g-rDeg)≤6*detDeg+60*d+15*y+2*bonusE)
    (lossI : 18*(g-rDeg)≤4*detDeg+52*d+19*y+2*bonusI) : False := by
  refine rows.exclude_transport_loss ?_ ?_ ?_ ?_ ?_ ?_ newLoss
  · unfold terminalTransportLoss.Predicate17
    have h := Int.cast_le (R:=ℚ).mpr lossD
    push_cast at h
    linarith only [h,creditD,links.degree_D,links.degree_cost,links.degree_Y]
  · unfold terminalTransportLoss.Predicate26
    have h := Int.cast_le (R:=ℚ).mpr lossE
    push_cast at h
    linarith only [h,creditE,rEq,detEq,links.degree_G,links.degree_D,links.degree_Y]
  · unfold terminalTransportLoss.Predicate28
    have h := Int.cast_le (R:=ℚ).mpr lossF
    push_cast at h
    linarith only [h,creditF,rEq,detEq,links.degree_G,links.degree_D,links.degree_Y]
  · unfold terminalTransportLoss.Predicate1350
    have h := Int.cast_le (R:=ℚ).mpr lossG
    push_cast at h
    linarith only [h,creditG,rEq,detEq,links.degree_G,links.degree_D,links.degree_Y]
  · unfold terminalTransportLoss.Predicate1351
    have h := Int.cast_le (R:=ℚ).mpr lossH
    push_cast at h
    linarith only [h,creditH,rEq,detEq,links.degree_G,links.degree_D,links.degree_Y]
  · unfold terminalTransportLoss.Predicate1352
    have h := Int.cast_le (R:=ℚ).mpr lossI
    push_cast at h
    linarith only [h,creditI,rEq,detEq,links.degree_G,links.degree_D,links.degree_Y]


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
    (localRows : TerminalLogPlaceRows data (terminalTransportLogBonus D))
    (localRowsTight : TerminalLogTightPlaceRows data (terminalTransportLogTightBonus D)) :
    ∃ root : EL,terminalNormalizedV A B j e C₄=root^(2^(j-4)) := by
  let b : ℤ := (B6407H16Total.nativeExceptional D:ℤ)+7*D.n3-7*((D.n0+D.n1:ℕ):ℤ)
  let bTight : ℤ := 6*(D.n3:ℤ)-4*(D.n1:ℤ)-6*(D.n0:ℤ)
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have credit : (terminalCoordinates A B r) 7+7*(terminalCoordinates A B r) 6-
      7*(terminalCoordinates A B r) 5-7*(terminalCoordinates A B r) 4≤(b:ℚ) := by
    change (B6407H16Total.nativeExceptional D:ℚ)+7*D.n3-7*D.n1-7*D.n0≤(b:ℚ)
    unfold b
    push_cast
    ring_nf
    exact le_rfl
  have creditTight : 6*(terminalCoordinates A B r) 6-4*(terminalCoordinates A B r) 5-
      6*(terminalCoordinates A B r) 4≤(bTight:ℚ) := by
    change 6*(D.n3:ℚ)-4*(D.n1:ℚ)-6*(D.n0:ℚ)≤(bTight:ℚ)
    unfold bTight
    push_cast
    exact le_rfl
  rcases rows.transport_log_degree_positive links b bTight credit creditTight with pos|posTight
  · exact native_terminal_log_lift data p0 q2 r2 j level J e Jn gPow dPow C₄ cPow
      (terminalTransportLogBonus D) localRows (terminalTransportLogSites D)
      (fun x out => terminalTransportLogBonus_zero D x out) b
      (terminalTransportLogBonus_sum D cap) pos
  · exact native_terminal_log_lift_tight data p0 q2 r2 j level J e Jn gPow dPow C₄ cPow
      (terminalTransportLogTightBonus D) localRowsTight (terminalTransportLogTightSites D)
      (fun x out => terminalTransportLogTightBonus_zero D x out) bTight
      (terminalTransportLogTightBonus_sum D cap) posTight

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

private theorem terminal_loss_D_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (d c y : FractionRing F[X]) (sites : Finset F)
    (hd : terminalSupport d⊆sites) (hc : terminalSupport c⊆sites) (hy : terminalSupport y⊆sites)
    (w bonus : F→ℤ) (b : ℤ)
    (sum : (∑ z∈sites,bonus z)≤b) (mass : 2*(∑ x∈sites,w x)≤spatialDegree y)
    (point : ∀ x∈sites, 28*ord x c≤48*ord x d+7*w x+4*ord x y+bonus x) :
    56*spatialDegree c≤96*spatialDegree d+15*spatialDegree y+2*b := by
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,terminal_sum_degree d sites hd,
    terminal_sum_degree c sites hc,terminal_sum_degree y sites hy] at h
  linarith only [h,sum,mass]

private theorem terminal_loss_E_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (g rV det d y : FractionRing F[X]) (sites : Finset F)
    (hg : terminalSupport g⊆sites) (hr : terminalSupport rV⊆sites)
    (hdet : terminalSupport det⊆sites) (hd : terminalSupport d⊆sites) (hy : terminalSupport y⊆sites)
    (w bonus : F→ℤ) (b : ℤ)
    (sum : (∑ z∈sites,bonus z)≤b) (mass : 2*(∑ x∈sites,w x)≤spatialDegree y)
    (point : ∀ x∈sites, 11*(ord x g-ord x rV)≤3*ord x det+30*ord x d+6*ord x y+3*w x+bonus x) :
    22*(spatialDegree g-spatialDegree rV)≤6*spatialDegree det+60*spatialDegree d+15*spatialDegree y+2*b := by
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree g sites hg,terminal_sum_degree rV sites hr,
    terminal_sum_degree det sites hdet,terminal_sum_degree d sites hd,
    terminal_sum_degree y sites hy] at h
  linarith only [h,sum,mass]

private theorem terminal_loss_F_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (g rV det d y : FractionRing F[X]) (sites : Finset F)
    (hg : terminalSupport g⊆sites) (hr : terminalSupport rV⊆sites)
    (hdet : terminalSupport det⊆sites) (hd : terminalSupport d⊆sites) (hy : terminalSupport y⊆sites)
    (w bonus : F→ℤ) (b : ℤ)
    (sum : (∑ z∈sites,bonus z)≤b) (mass : 2*(∑ x∈sites,w x)≤spatialDegree y)
    (point : ∀ x∈sites, 6*(ord x g-ord x rV)≤2*ord x det+15*ord x d+3*ord x y+2*w x+bonus x) :
    6*(spatialDegree g-spatialDegree rV)≤2*spatialDegree det+15*spatialDegree d+4*spatialDegree y+b := by
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree g sites hg,terminal_sum_degree rV sites hr,
    terminal_sum_degree det sites hdet,terminal_sum_degree d sites hd,
    terminal_sum_degree y sites hy] at h
  linarith only [h,sum,mass]

private theorem terminal_loss_G_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (g rV det d y : FractionRing F[X]) (sites : Finset F)
    (hg : terminalSupport g⊆sites) (hr : terminalSupport rV⊆sites)
    (hdet : terminalSupport det⊆sites) (hd : terminalSupport d⊆sites) (hy : terminalSupport y⊆sites)
    (w bonus : F→ℤ) (b : ℤ)
    (sum : (∑ z∈sites,bonus z)≤b) (mass : 2*(∑ x∈sites,w x)≤spatialDegree y)
    (point : ∀ x∈sites, 17*(ord x g-ord x rV)≤5*ord x det+45*ord x d+12*ord x y+5*w x+bonus x) :
    34*(spatialDegree g-spatialDegree rV)≤10*spatialDegree det+90*spatialDegree d+29*spatialDegree y+2*b := by
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree g sites hg,terminal_sum_degree rV sites hr,
    terminal_sum_degree det sites hdet,terminal_sum_degree d sites hd,
    terminal_sum_degree y sites hy] at h
  linarith only [h,sum,mass]

private theorem terminal_loss_H_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (g rV det d y : FractionRing F[X]) (sites : Finset F)
    (hg : terminalSupport g⊆sites) (hr : terminalSupport rV⊆sites)
    (hdet : terminalSupport det⊆sites) (hd : terminalSupport d⊆sites) (hy : terminalSupport y⊆sites)
    (w bonus : F→ℤ) (b : ℤ)
    (sum : (∑ z∈sites,bonus z)≤b) (mass : 2*(∑ x∈sites,w x)≤spatialDegree y)
    (point : ∀ x∈sites, 11*(ord x g-ord x rV)≤3*ord x det+30*ord x d+8*ord x y+3*w x+bonus x) :
    22*(spatialDegree g-spatialDegree rV)≤6*spatialDegree det+60*spatialDegree d+19*spatialDegree y+2*b := by
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree g sites hg,terminal_sum_degree rV sites hr,
    terminal_sum_degree det sites hdet,terminal_sum_degree d sites hd,
    terminal_sum_degree y sites hy] at h
  linarith only [h,sum,mass]

private theorem terminal_loss_I_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (g rV det d y : FractionRing F[X]) (sites : Finset F)
    (hg : terminalSupport g⊆sites) (hr : terminalSupport rV⊆sites)
    (hdet : terminalSupport det⊆sites) (hd : terminalSupport d⊆sites) (hy : terminalSupport y⊆sites)
    (w bonus : F→ℤ) (b : ℤ)
    (sum : (∑ z∈sites,bonus z)≤b) (mass : 2*(∑ x∈sites,w x)≤spatialDegree y)
    (point : ∀ x∈sites, 9*(ord x g-ord x rV)≤2*ord x det+26*ord x d+8*ord x y+3*w x+bonus x) :
    18*(spatialDegree g-spatialDegree rV)≤4*spatialDegree det+52*spatialDegree d+19*spatialDegree y+2*b := by
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree g sites hg,terminal_sum_degree rV sites hr,
    terminal_sum_degree det sites hdet,terminal_sum_degree d sites hd,
    terminal_sum_degree y sites hy] at h
  linarith only [h,sum,mass]

theorem native_terminal_transport_loss_excluded (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) (cap : ∀ i,D.k i≤3)
    (j : ℕ) (J e : K[X]) (Jn : J≠0) (en : e≠0) (df : (J*e).derivative≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (localRowD : ∀ z : L, let m := ord z (ext (planeMap J));
      28*ord z (ext (terminalCost s p q r))≤48*ord z (ext (A.terminalD B))+
        7*((2^j:ℕ):ℤ)*(m-m%2)+4*ord z (ext (A.terminalY B))+terminalLossDBonus6410 D z)
    (localRowE : ∀ z : L, let m := ord z (ext (planeMap J));
      11*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))≤
        3*ord z (ext (nativeDeterminantValue p q r))+30*ord z (ext (A.terminalD B))+
        6*ord z (ext (A.terminalY B))+3*((2^j:ℕ):ℤ)*(m-m%2)+terminalLossEBonus6410 D z)
    (localRowF : ∀ z : L, let m := ord z (ext (planeMap J));
      6*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))≤
        2*ord z (ext (nativeDeterminantValue p q r))+15*ord z (ext (A.terminalD B))+
        3*ord z (ext (A.terminalY B))+2*((2^j:ℕ):ℤ)*(m-m%2)+terminalLossFBonus6411 D z)
    (localRowG : ∀ z : L, let m := ord z (ext (planeMap J));
      17*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))≤
        5*ord z (ext (nativeDeterminantValue p q r))+45*ord z (ext (A.terminalD B))+
        12*ord z (ext (A.terminalY B))+5*((2^j:ℕ):ℤ)*(m-m%2)+terminalLossGBonus6412 D z)
    (localRowH : ∀ z : L, let m := ord z (ext (planeMap J));
      11*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))≤
        3*ord z (ext (nativeDeterminantValue p q r))+30*ord z (ext (A.terminalD B))+
        8*ord z (ext (A.terminalY B))+3*((2^j:ℕ):ℤ)*(m-m%2)+terminalLossHBonus6412 D z)
    (localRowI : ∀ z : L, let m := ord z (ext (planeMap J));
      9*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))≤
        2*ord z (ext (nativeDeterminantValue p q r))+26*ord z (ext (A.terminalD B))+
        8*ord z (ext (A.terminalY B))+3*((2^j:ℕ):ℤ)*(m-m%2)+terminalLossIBonus6413 D z)
    (localRowJ : ∀ z : L, let m := ord z (ext (planeMap J));
      14*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R)) ≤
        3*ord z (ext (nativeDeterminantValue p q r))+42*ord z (ext (A.terminalD B))+
          6*((2^j:ℕ):ℤ)*(m-m%2)+30*squarePolarAllowance D z) : False := by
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
  let bD : ℤ := -126*(D.n3:ℤ)+141*D.n1+152*D.n0
  let bE : ℤ := -13*(D.n3:ℤ)+28*D.n1+30*D.n0
  let bF : ℤ := -13*(D.n3:ℤ)+14*D.n1+16*D.n0
  let bG : ℤ := -33*(D.n3:ℤ)+45*D.n1+42*D.n0
  let bH : ℤ := -17*(D.n3:ℤ)+26*D.n1+28*D.n0
  let bI : ℤ := -24*(D.n3:ℤ)+15*D.n1+23*D.n0
  have sumD : (∑ x∈sites,terminalLossDBonus6410 D x)≤bD :=
    (terminalLossDBonus6410_sum D cap sites thh oh zh).le
  have sumE : (∑ x∈sites,terminalLossEBonus6410 D x)≤bE :=
    (terminalLossEBonus6410_sum D cap sites thh oh zh).le
  have sumF : (∑ x∈sites,terminalLossFBonus6411 D x)≤bF :=
    (terminalLossFBonus6411_sum D cap sites thh oh zh).le
  have sumG : (∑ x∈sites,terminalLossGBonus6412 D x)≤bG :=
    (terminalLossGBonus6412_sum D cap sites thh oh zh).le
  have sumH : (∑ x∈sites,terminalLossHBonus6412 D x)≤bH :=
    (terminalLossHBonus6412_sum D cap sites thh oh zh).le
  have sumI : (∑ x∈sites,terminalLossIBonus6413 D x)≤bI :=
    (terminalLossIBonus6413_sum D cap sites thh oh zh).le
  let w (x : L) := ((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2)
  have yDeg : spatialDegree yV=(alphaY (C A.eta) B.num B.den).natDegree := by
    dsimp only [yV]
    rw [spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact spatialDegree_algebraMap _
  have mass : 2*(∑ x∈sites,w x)≤spatialDegree yV := by
    rw [yDeg]
    unfold w
    rw [←Finset.mul_sum,←mul_assoc]
    simpa only [extended_polynomial_order] using A.second_ratio_even_root_cap B j J e Jn en df gPow dPow sites
  have jpoint : ∀ x∈sites, 14*(ord x gV-ord x rV) ≤
      3*ord x detV+42*ord x d+6*w x+30*squarePolarAllowance D x :=
    fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowJ x
  have limJ : 14*(spatialDegree gV-spatialDegree rV) ≤
      3*spatialDegree detV+42*spatialDegree d+3*spatialDegree yV+30*((D.n0+D.n1:ℕ):ℤ) := by
    have sumJ := Finset.sum_le_sum jpoint
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
      terminal_sum_degree detV sites deth,terminal_sum_degree d sites dh] at sumJ
    linarith only [sumJ,mass,sum_allowance_le D sites]
  have limD := terminal_loss_D_degree_bound d c yV sites dh ch yh w (terminalLossDBonus6410 D)
    bD sumD mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowD x)
  have limE := terminal_loss_E_degree_bound gV rV detV d yV sites gh rh deth dh yh w (terminalLossEBonus6410 D)
    bE sumE mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowE x)
  have limF := terminal_loss_F_degree_bound gV rV detV d yV sites gh rh deth dh yh w (terminalLossFBonus6411 D)
    bF sumF mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowF x)
  have limG := terminal_loss_G_degree_bound gV rV detV d yV sites gh rh deth dh yh w (terminalLossGBonus6412 D)
    bG sumG mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowG x)
  have limH := terminal_loss_H_degree_bound gV rV detV d yV sites gh rh deth dh yh w (terminalLossHBonus6412 D)
    bH sumH mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowH x)
  have limI := terminal_loss_I_degree_bound gV rV detV d yV sites gh rh deth dh yh w (terminalLossIBonus6413 D)
    bI sumI mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowI x)
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero un data.det_ne)
  unfold c d yV at limD
  unfold gV rV detV d yV at limE limF limG limH limI limJ
  rw [spatialDegree_extend _ _ cn,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at limD
  rw [spatialDegree_extend _ _ (nz _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
    spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at limE limF limG limH limI limJ
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have deep : DeepLossBound6415 (terminalCoordinates A B r) := by
    unfold DeepLossBound6415
    have hi := Int.cast_le (R:=ℚ).mpr limJ
    have counts : terminalCoordinates A B r 3=(((D.n0+D.n1:ℕ):ℤ):ℚ) := rfl
    have rCoord : terminalCoordinates A B r 14=(spatialDegree R:ℚ) := rfl
    have kCoord : terminalCoordinates A B r 10=(spatialDegree (nativeDeterminantValue p q r):ℚ) := rfl
    rw [counts,rCoord,kCoord,←links.degree_G,←links.degree_D,←links.degree_Y]
    push_cast at hi ⊢
    exact hi
  apply rows.transport_loss_degree_contradiction links deep (spatialDegree R) (spatialDegree (nativeDeterminantValue p q r)) bD bE bF bG bH bI
  · rfl
  · rfl
  · change (bD:ℚ)≤-126*(D.n3:ℚ)+141*D.n1+152*D.n0
    unfold bD
    push_cast
    exact le_rfl
  · change (bE:ℚ)≤-13*(D.n3:ℚ)+28*D.n1+30*D.n0
    unfold bE
    push_cast
    exact le_rfl
  · change (bF:ℚ)≤-13*(D.n3:ℚ)+14*D.n1+16*D.n0
    unfold bF
    push_cast
    exact le_rfl
  · change (bG:ℚ)≤-33*(D.n3:ℚ)+45*D.n1+42*D.n0
    unfold bG
    push_cast
    exact le_rfl
  · change (bH:ℚ)≤-17*(D.n3:ℚ)+26*D.n1+28*D.n0
    unfold bH
    push_cast
    exact le_rfl
  · change (bI:ℚ)≤-24*(D.n3:ℚ)+15*D.n1+23*D.n0
    unfold bI
    push_cast
    exact le_rfl
  · exact limG
  · exact limH
  · exact limF
  · exact limD
  · exact limE
  · exact limI

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
