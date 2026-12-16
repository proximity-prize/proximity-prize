import ProximityPrize.SubmissionLower.AxisHighCost89
import ProximityPrize.SubmissionLower.AxisFlatCost89
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open KoalaRect (rectPower rectEvaluated rectDebit)
open SpreadInterval (D maxOrder)
open HelperWindowPrefix (volume)
open _root_.Research6969

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:rectDebit lo nodes moment U+KoalaRect.area U*(2*lo)*sum<KoalaRect.area U*raw s A lo)
    (last:rectDebit hi nodes moment U+KoalaRect.area U*(2*hi)*sum<KoalaRect.area U*raw s A hi) :
    rectDebit h nodes moment U+KoalaRect.area U*(2*h)*sum<KoalaRect.area U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*KoalaRect.area U*sum
  have charge (t:ℕ) : rectDebit t nodes moment U+KoalaRect.area U*(2*t)*sum=KoalaRect.area U*nodes+t*B := by
    unfold rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : KoalaRect.area U*raw s A t =
      KoalaRect.area U*raw s A lo+(t-lo)*(KoalaRect.area U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change rectDebit h nodes moment U+KoalaRect.area U*(2*h)*sum<KoalaRect.area U*raw s A h
  rwa [charge,supply h left right]

def nodes : ℕ := 780113223614464
def moment : ℕ := 7866172868362
private theorem nodes_ok : P1_7_1.nodeRows plan ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows plan (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (plan.m - 2*plan.J) plan.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_ok : P1_7_1.groupedPoleMoment plan.B plan.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)


theorem first : rectDebit 2401 nodes moment box + area*(2*2401)*budget <
    area*volume (plan.m*179555) plan.B plan.J (D-2401) := by decide +kernel
theorem last : rectDebit 2575 nodes moment box + area*(2*2575)*budget <
    area*volume (plan.m*179555) plan.B plan.J (D-2575) := by decide +kernel

theorem charged {h:ℕ} (left:2401≤h) (right:h≤2575)
    {Dt:PoleData h} (Crt:CRTLift Dt) (word:K1.I→L)
    (geo:Parent q) (pass:TerminalBanks.Pass Crt word 179555 envelope q)
    (prod:ProjectedProduct {q} H) (deg:34≤H.natDegree)
    (scale:ℕ) (price:ℕ→ℕ)
    (live:∀ W<plan.m*179555, rectPower 179555 h plan W ≤ 1021 →
      finrank FX (rectEvaluated Crt word plan W box) ≤ scale*price (rectPower 179555 h plan W))
    (account:scale*(∑ k∈range 1021,price (k+1)) ≤ area*budget):False := by
  let s:=plan
  let A:=179555
  let U:=box
  let e:=34
  let f:=H
  let lo:=2401
  let hi:=2575
  have hp:0<h:=by omega
  have hl:h≤131070:=by omega
  have hc:h<K1.p:=by change h<2130706433;omega
  have ep:0<e:=by decide
  have top:0<s.m*A:=by decide
  have small:s.m*A<K1.p:=by decide
  have hbox:U 0+U 1≤s.U:=by decide
  have bs:s.B<K1.p:=by decide
  have fits:TerminalBanks.inside s envelope:=by unfold TerminalBanks.inside;decide
  have wide:s.B*(D-lo)≤s.m*A:=by decide
  have width:s.B*(D-h)≤s.m*A:=(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left left D)).trans wide
  have narrow:s.J<D-hi:=by decide
  have hiD:hi<D:=by decide
  have nodeCap:=nodes_ok
  have poleCap:=pole_ok
  have geoA:∀ p∈({q}:Finset Surface),Parent p:=by simpa using geo
  have passA:∀ p∈({q}:Finset Surface),TerminalBanks.Pass Crt word A envelope p:=by simpa using pass
  let N:=s.m*A
  have recover:N-1+1=N:=by dsimp [N];omega
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=KoalaRect.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor

  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
  have far (W:ℕ) (inside:W<s.m*A) (past:maxOrder s e<rectPower A h s W) : F W=0 := by
    have bounded : finrank FX (rectEvaluated Crt word s W U) ≤ KoalaRect.rectCapacity A h s e U (fun _=>0) W := by
      apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ prod.primitive.ne_zero deg (by omega) ep
      · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U hP)
      · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
      · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word s W P (KoalaRect.rectEvaluated_le Crt word s W U hP) hn
      · intro P hP hn
        exact KoalaRect.rectDivides hp Crt word A s U small geoA (fun q hq=>passA q hq s fits) prod inside hP hn
      · intro z
        simpa [KoalaRect.rectSlots,KoalaRect.area] using
          KoalaRect.rectSlots_antitone U (KoalaRect.axisDegree f) (Nat.zero_le z)
    rw [SpreadWindow.rect_zero A h e W s U (by omega) ep past] at bounded
    exact Nat.eq_zero_of_le_zero bounded

  rw [show maxOrder s e=1021 by decide] at far
  have estimate:=SpreadBucket.sum_by_order (s:=s) (A:=A) (K:=1021) (scale:=scale) hp F price live far
  have cap:∑ W∈range (s.m*A), F W ≤ area*(2*h)*budget := by
    refine estimate.trans ?_
    rw [mul_right_comm scale,mul_right_comm area]
    exact Nat.mul_le_mul_right _ account
  have first : rectDebit lo nodes moment U + KoalaRect.area U*(2*lo)*budget < KoalaRect.area U*volume (s.m*A) s.B s.J (D-lo) := first
  have last : rectDebit hi nodes moment U + KoalaRect.area U*(2*hi)*budget < KoalaRect.area U*volume (s.m*A) s.B s.J (D-hi) := last
  have rlo : volume (s.m*A) s.B s.J (D-lo) = raw s A lo := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [raw,lo,D,Nat.mul_comm (131071-2401)]
  have rhi : volume (s.m*A) s.B s.J (D-hi) = raw s A hi := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [raw,Nat.mul_comm (D-hi)]
  rw [rlo] at first
  rw [rhi] at last
  have contra := endcheck left right hiD.le wide first last
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)) contra


end Research6966.AxisWitness89
end

