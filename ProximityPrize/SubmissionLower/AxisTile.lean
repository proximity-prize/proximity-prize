import ProximityPrize.SubmissionLower.AxisOverlap
import ProximityPrize.SubmissionLower.AxisFlatCost89
import ProximityPrize.SubmissionLower.AxisStep89
import ProximityPrize.SubmissionLower.AxisBoost89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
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
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)


open Mix86
open HelperWindowGrouping (sumCount sumCount_eq)
def cutCost (d e k : ℕ) := 3545*high d e k + 60001*overlap k

theorem overlap_paid : ∑ k ∈ range 1026, overlap (k+1) ≤ 41245428 := by
  have est : sumCount (fun i => (i+28)*(601-i)) 601 ≤ 41245428 := by decide +kernel
  rw [sumCount_eq] at est
  simp only [overlap]
  rw [sum_comm]
  exact (sum_le_sum fun i _ => count_yes (601-i) (i+28) 1026).trans est

theorem cut_paid (d:ℕ) (lo : 160≤d) (hi:d≤6000) :
    431001*(∑ k ∈ range 1026,cutCost d (e0 d) (k+1)) ≤ area*budget := by
  simp only [cutCost,sum_add_distrib,← mul_sum]
  exact (Nat.mul_le_mul_left 431001 (Nat.add_le_add
    (Nat.mul_le_mul_left 3545 (highBound d 1026 lo hi))
    (Nat.mul_le_mul_left 60001 overlap_paid))).trans (by decide)

variable {G:Pade.Row SeedField} {d e k:ℕ}

theorem high_overlap (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (hz:2100 ≤ axisDegree H 1) (lo:160≤d)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4145 900 431000 60000)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ 431001*cutCost d e k := by
  apply finite_rank_or_zero
  intro instanceV
  have pay : finrank FX V - 431001*60001*overlap k ≤ 3545*431001*high d e k := by
    refine scale_out _ _ (601+900*G.graphDegree) (900*axis N.poly 0) _ _ ?_
    intro t
    obtain ⟨T,fT,bnd,mT,oT⟩ := tile h.1 hz V shape ord t
    obtain ⟨R,rn,mR,rd⟩:=shift_seed 431001
    have sep (P:Jet) (vp:P∈T) (dv:R∣P) : P=0 := by
      by_contra pn
      obtain ⟨A,rfl⟩:=dv
      have r:=(mT _ vp).fst
      rw [axis_mul rn (right_ne_zero_of_mul pn),rd] at r
      omega
    obtain ⟨T',f',dim,sh,good⟩ := stretch T mT oT R rn _ _ mR sep t
    simp only [Nat.mul_zero,Nat.add_zero] at sh
    let w:Shelf q T' (4145+t*3545) (431000+t*431001) d k 0 :=
      ⟨by simpa using sh,good,by simp⟩
    have est:=count_tail N gp dd h hy lo (Nat.zero_le _) w
    rw [dim] at est
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left (t+1) bnd).trans
    simpa only [wide,tailBill,Nat.Ico_zero_eq_range,high,
      show 4145+t*3545+900*G.graphDegree+1=(t+1)*3545+(601+900*G.graphDegree) by ring,
      show 431000+t*431001+900*axis N.poly 0+1=(t+1)*431001+900*axis N.poly 0 by ring] using est
  apply (Nat.sub_le_iff_le_add.mp pay).trans
  unfold cutCost
  exact le_of_eq (by ring)
#print axioms high_overlap
end Research6966.AxisWitness89
end
