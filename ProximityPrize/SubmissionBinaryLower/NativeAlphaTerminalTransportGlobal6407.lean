import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossF6411Bridge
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
    (rDeg detDeg bonusD bonusE bonusF1 bonusF3 bonusF4 : ℤ)
    (rEq : (rDeg:ℚ)=x 14) (detEq : (detDeg:ℚ)=x 10)
    (creditD : (bonusD:ℚ)≤-126*x 6+141*x 5+152*x 4)
    (creditE : (bonusE:ℚ)≤-13*x 6+28*x 5+30*x 4)
    (creditF1 : (bonusF1:ℚ)≤-38*x 6+68*x 5+72*x 4)
    (creditF3 : (bonusF3:ℚ)≤-3060*x 6+2834*x 5+3060*x 4)
    (creditF4 : (bonusF4:ℚ)≤-118*x 6+123*x 5+132*x 4)
    (lossD : 56*cost≤96*d+15*y+2*bonusD)
    (lossE : 22*(g-rDeg)≤6*detDeg+60*d+15*y+2*bonusE)
    (lossF1 : (-48)*(g-rDeg)+52*cost+38*detDeg-52*d≤2*bonusF1)
    (lossF3 : (-202)*g+160*rDeg+1208*cost-40*detDeg-1208*d-14*y≤2*bonusF3)
    (lossF4 : (-8)*(g-rDeg)+52*cost-2*detDeg-52*d≤2*bonusF4) : False := by
  refine rows.exclude_transport_loss ?_ ?_ ?_ ?_ ?_
  · unfold terminalTransportLoss.Predicate17
    have h := Int.cast_le (R:=ℚ).mpr lossD
    push_cast at h
    linarith only [h,creditD,links.degree_D,links.degree_cost,links.degree_Y]
  · unfold terminalTransportLoss.Predicate26
    have h := Int.cast_le (R:=ℚ).mpr lossE
    push_cast at h
    linarith only [h,creditE,rEq,detEq,links.degree_G,links.degree_D,links.degree_Y]
  · unfold terminalTransportLoss.Predicate28
    have h := Int.cast_le (R:=ℚ).mpr lossF1
    push_cast at h
    linarith only [h,creditF1,rEq,detEq,links.degree_G,links.degree_D,links.degree_cost]
  · unfold terminalTransportLoss.Predicate29
    have h := Int.cast_le (R:=ℚ).mpr lossF3
    push_cast at h
    linarith only [h,creditF3,rEq,detEq,links.degree_G,links.degree_D,links.degree_cost,links.degree_Y]
  · unfold terminalTransportLoss.Predicate30
    have h := Int.cast_le (R:=ℚ).mpr lossF4
    push_cast at h
    linarith only [h,creditF4,rEq,detEq,links.degree_G,links.degree_D,links.degree_cost]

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
    (localRowF1 : ∀ z : L, let m := ord z (ext (planeMap J));
      (-24)*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))+
        26*ord z (ext (terminalCost s p q r))+19*ord z (ext (nativeDeterminantValue p q r))-
        26*ord z (ext (A.terminalD B))+2*ord z (ext (A.terminalY B))-
        4*((2^j:ℕ):ℤ)*(m-m%2)≤terminalLossF1Bonus6411 D z)
    (localRowF3 : ∀ z : L, let m := ord z (ext (planeMap J));
      (-101)*ord z (ext (planeMap (A.secondG B)))+80*ord z (ext R)+
        604*ord z (ext (terminalCost s p q r))-20*ord z (ext (nativeDeterminantValue p q r))-
        604*ord z (ext (A.terminalD B))+40*ord z (ext (A.terminalY B))-
        94*((2^j:ℕ):ℤ)*(m-m%2)≤terminalLossF3Bonus6411 D z)
    (localRowF4 : ∀ z : L, let m := ord z (ext (planeMap J));
      (-4)*(ord z (ext (planeMap (A.secondG B)))-ord z (ext R))+
        26*ord z (ext (terminalCost s p q r))-ord z (ext (nativeDeterminantValue p q r))-
        26*ord z (ext (A.terminalD B))+2*ord z (ext (A.terminalY B))-
        4*((2^j:ℕ):ℤ)*(m-m%2)≤terminalLossF4Bonus6411 D z) : False := by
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
  have sumD : (∑ x∈sites,terminalLossDBonus6410 D x)≤bD :=
    (terminalLossDBonus6410_sum D cap sites thh oh zh).le
  have sumE : (∑ x∈sites,terminalLossEBonus6410 D x)≤bE :=
    (terminalLossEBonus6410_sum D cap sites thh oh zh).le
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
  have limD := terminal_loss_D_degree_bound d c yV sites dh ch yh w (terminalLossDBonus6410 D)
    bD sumD mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowD x)
  have limE := terminal_loss_E_degree_bound gV rV detV d yV sites gh rh deth dh yh w (terminalLossEBonus6410 D)
    bE sumE mass (fun x _ => by dsimp only [w]; simpa only [mul_assoc] using localRowE x)
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero un data.det_ne)
  unfold c d yV at limD
  unfold gV rV detV d yV at limE
  rw [spatialDegree_extend _ _ cn,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at limD
  rw [spatialDegree_extend _ _ (nz _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
    spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at limE
  let bF1 : ℤ := -38*(D.n3:ℤ)+68*D.n1+72*D.n0
  let bF3 : ℤ := -3060*(D.n3:ℤ)+2834*D.n1+3060*D.n0
  let bF4 : ℤ := -118*(D.n3:ℤ)+123*D.n1+132*D.n0
  have sumF1 : (∑ x∈sites,terminalLossF1Bonus6411 D x)≤bF1 := (terminalLossF1Bonus6411_sum D cap sites thh oh zh).le
  have sumF3 : (∑ x∈sites,terminalLossF3Bonus6411 D x)≤bF3 := (terminalLossF3Bonus6411_sum D cap sites thh oh zh).le
  have sumF4 : (∑ x∈sites,terminalLossF4Bonus6411 D x)≤bF4 := (terminalLossF4Bonus6411_sum D cap sites thh oh zh).le
  have limF1 : (-48)*(spatialDegree (planeMap (A.secondG B))-spatialDegree R)+
      52*spatialDegree (terminalCost s p q r)+38*spatialDegree (nativeDeterminantValue p q r)-
      52*spatialDegree (A.terminalD B)≤2*bF1 := by
    have h := Finset.sum_le_sum (fun x (_ : x∈sites) => by dsimp only [w]; simpa only [mul_assoc] using localRowF1 x)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
      terminal_sum_degree c sites ch,terminal_sum_degree detV sites deth,
      terminal_sum_degree d sites dh,terminal_sum_degree yV sites yh] at h
    have h2 : (-48)*(spatialDegree gV-spatialDegree rV)+52*spatialDegree c+38*spatialDegree detV-52*spatialDegree d≤2*bF1 := by
      linarith only [h,sumF1,mass]
    dsimp only [gV,rV,c,detV,d] at h2
    rwa [spatialDegree_extend _ _ (nz _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
      spatialDegree_extend _ _ cn,spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne] at h2
  have limF3 : (-202)*spatialDegree (planeMap (A.secondG B))+160*spatialDegree R+
      1208*spatialDegree (terminalCost s p q r)-40*spatialDegree (nativeDeterminantValue p q r)-
      1208*spatialDegree (A.terminalD B)-14*spatialDegree (A.terminalY B)≤2*bF3 := by
    have h := Finset.sum_le_sum (fun x (_ : x∈sites) => by dsimp only [w]; simpa only [mul_assoc] using localRowF3 x)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
      terminal_sum_degree c sites ch,terminal_sum_degree detV sites deth,
      terminal_sum_degree d sites dh,terminal_sum_degree yV sites yh] at h
    have h2 : (-202)*spatialDegree gV+160*spatialDegree rV+1208*spatialDegree c-40*spatialDegree detV-
        1208*spatialDegree d-14*spatialDegree yV≤2*bF3 := by
      linarith only [h,sumF3,mass]
    dsimp only [gV,rV,c,detV,d,yV] at h2
    rwa [spatialDegree_extend _ _ (nz _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
      spatialDegree_extend _ _ cn,spatialDegree_extend _ _ data.det_ne,
      spatialDegree_extend _ _ data.den_ne,spatialDegree_extend _ _ (A.terminalY_ne B)] at h2
  have limF4 : (-8)*(spatialDegree (planeMap (A.secondG B))-spatialDegree R)+
      52*spatialDegree (terminalCost s p q r)-2*spatialDegree (nativeDeterminantValue p q r)-
      52*spatialDegree (A.terminalD B)≤2*bF4 := by
    have h := Finset.sum_le_sum (fun x (_ : x∈sites) => by dsimp only [w]; simpa only [mul_assoc] using localRowF4 x)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
      terminal_sum_degree c sites ch,terminal_sum_degree detV sites deth,
      terminal_sum_degree d sites dh,terminal_sum_degree yV sites yh] at h
    have h2 : (-8)*(spatialDegree gV-spatialDegree rV)+52*spatialDegree c-2*spatialDegree detV-52*spatialDegree d≤2*bF4 := by
      linarith only [h,sumF4,mass]
    dsimp only [gV,rV,c,detV,d] at h2
    rwa [spatialDegree_extend _ _ (nz _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
      spatialDegree_extend _ _ cn,spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne] at h2
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  apply rows.transport_loss_degree_contradiction links (spatialDegree R) (spatialDegree (nativeDeterminantValue p q r)) bD bE bF1 bF3 bF4
  · rfl
  · rfl
  · change (bD:ℚ)≤-126*(D.n3:ℚ)+141*D.n1+152*D.n0; unfold bD; push_cast; exact le_rfl
  · change (bE:ℚ)≤-13*(D.n3:ℚ)+28*D.n1+30*D.n0; unfold bE; push_cast; exact le_rfl
  · change (bF1:ℚ)≤-38*(D.n3:ℚ)+68*D.n1+72*D.n0; unfold bF1; push_cast; exact le_rfl
  · change (bF3:ℚ)≤-3060*(D.n3:ℚ)+2834*D.n1+3060*D.n0; unfold bF3; push_cast; exact le_rfl
  · change (bF4:ℚ)≤-118*(D.n3:ℚ)+123*D.n1+132*D.n0; unfold bF4; push_cast; exact le_rfl
  · exact limD
  · exact limE
  · exact limF1
  · exact limF3
  · exact limF4

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
