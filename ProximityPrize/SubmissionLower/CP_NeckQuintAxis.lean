import ProximityPrize.SubmissionLower.CP_NeckGraphAxes
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.NeckQuintAxis
noncomputable section

open Finset Polynomial
open K1 (I p)
open K1_14 (Equation L triangle shapeSum)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open K1_14_3 (Parent SeedField Surface)
open Lower6960.HelperSource (WidthGuard width_at_height)
open Research6966
open PadeNativeQuotient (Native)
open Research6969
open Research6966.NearBook (owning)
open HelperAvoidance (debitAt triSlots)
open HelperWindowIntervals (cutoff slotLimit)
open HelperWindowPrefix (volume)
open scoped Classical

private def seedFloor (i : Fin 4) : ℕ := ![6,98,481,786] i
private def seedCeiling (i : Fin 4) : ℕ := ![97,480,785,827] i

private def bank (i : Fin 4) : P1_7.Bank := ![
  ⟨⟨2700,3761,840,91474⟩,605764266229760,5628637917726⟩,
  ⟨⟨2700,3758,840,40111⟩,605764266229760,5614189150025⟩,
  ⟨⟨2100,2919,634,59747⟩,278729860055040,1999748588633⟩,
  ⟨⟨2100,2919,613,48280⟩,271655559233536,1947844181055⟩] i

private def reserve (i : Fin 4) : ℕ := ![60,155,195,195] i
private def ends (_ : Fin 4) : List ℕ := [2333]

private abbrev top (i : Fin 4) (h : ℕ) :=
  cutoff (bank i).shape 179720 h (reserve i)

private abbrev weight := 5*(131071-2333)-1

private theorem nodes (i : Fin 4) : P1_7_1.nodeRows (bank i).shape = (bank i).nodeRows := by
  have rank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have exactRank :
      262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodeRows := by fin_cases i <;> decide +kernel
  omega

private theorem pole (i : Fin 4) : P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J ≤ (bank i).poleMoment := by
  apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private abbrev slots (i : Fin 4) := triSlots (bank i).shape.U (seedFloor i)

private def Positive (i : Fin 4) (lo hi : ℕ) : Prop :=
  let b := bank i
  triangle b.shape.U*b.nodeRows+hi*(2*(b.shape.U+1))*b.poleMoment+
      HelperWindowIntervals.bound b.shape 179720 (reserve i) lo hi 5 1 weight
        (slotLimit b.shape b.shape.U (seedFloor i)) (slots i) <
    triangle b.shape.U*volume (top i hi) b.shape.B b.shape.J (131071-lo)

private instance (i : Fin 4) (lo hi : ℕ) : Decidable (Positive i lo hi) := by
  unfold Positive
  infer_instance

private def Cover (i : Fin 4) (lo : ℕ) : List ℕ → Prop
  | [] => lo = 2334
  | hi :: rest => lo ≤ hi ∧ hi ≤ 2333 ∧ Positive i lo hi ∧ Cover i (hi+1) rest

private instance (i : Fin 4) (lo : ℕ) (ends : List ℕ) : Decidable (Cover i lo ends) := by
  induction ends generalizing lo with
  | nil => change Decidable (lo=2334); infer_instance
  | cons hi rest ih =>
    change Decidable (lo ≤ hi ∧ hi ≤ 2333 ∧ Positive i lo hi ∧ Cover i (hi+1) rest)
    letI := ih (hi+1)
    infer_instance

private theorem covered (i : Fin 4) {ends : List ℕ} {lo h : ℕ}
    (cert : Cover i lo ends) (lower : lo ≤ h) (upper : h ≤ 2333) :
    ∃ a b, a ≤ h ∧ h ≤ b ∧ b ≤ 2333 ∧ Positive i a b := by
  induction ends generalizing lo with
  | nil => change lo=2334 at cert; omega
  | cons hi rest ih =>
    obtain ⟨_, bound, receipt, rest⟩ := cert
    by_cases small : h ≤ hi
    · exact ⟨lo,hi,lower,small,bound,receipt⟩
    · exact ih rest (by omega)

private theorem checked (i : Fin 4) : Cover i 2329 (ends i) := by
  fin_cases i <;> decide +kernel

private theorem surplus (i : Fin 4) {h : ℕ} (lo : 2329 ≤ h) (hi : h ≤ 2333) :
    P1_7.debit h (bank i) +
      ∑ W ∈ range (top i h), debitAt (bank i).shape h (top i h) W 5 1
        weight (slots i) <
      triangle (bank i).shape.U * shapeSum (bank i).shape (fun q j => top i h+j-q*(131071-h)) := by
  obtain ⟨a,b,lower,upper,endpoint,cert⟩ := covered i (checked i) lo hi
  have maxJ : (bank i).shape.J ≤ 900 := by fin_cases i <;> decide
  have narrow : (bank i).shape.J < 131071-b := by omega
  have pos := HelperWindowIntervals.positive (bank i).shape 179720 (reserve i) a b h
    5 1 weight (slotLimit (bank i).shape (bank i).shape.U (seedFloor i))
    (triangle (bank i).shape.U) (2*((bank i).shape.U+1)) (bank i).nodeRows (bank i).poleMoment
    (slots i) (by omega) lower upper narrow
    (HelperWindowIntervals.triangle_tail (bank i).shape 5 (bank i).shape.U (seedFloor i))
    cert
  simpa only [P1_7.debit, Nat.mul_left_comm h 2, Nat.mul_assoc] using pos

private theorem bound_bank {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (degree : G.graphDegree = 5)
    (i : Fin 4) (seed : seedFloor i ≤ seedDegree N.poly) (seedHi : seedDegree N.poly ≤ seedCeiling i)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S, Parent q)
    (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    KoalaRect.axisDegree H 1 ≤ 2844 := by
  have slope := NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp, degree, slope] at wt
  have monotoneWidth := Nat.mul_le_mul_right 5 (Nat.sub_le_sub_left hi 131071)
  have physical : weight ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by
    calc
      weight = (131071-2333)*5-1 := by rw [weight, Nat.mul_comm]
      _ ≤ (131071-h)*5-1 := Nat.sub_le_sub_right monotoneWidth _
      _ ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  have push : 2*reserve i ≤ (bank i).shape.B := by fin_cases i <;> decide
  have base : WidthGuard (bank i) 179720 2329 (reserve i) := by
    unfold WidthGuard
    fin_cases i <;> decide
  have width := width_at_height (bank i) 179720 2329 h (reserve i) lo (by omega) push base
  change (bank i).shape.B*(131071-h) < top i h at width
  have cut : top i h-1+2*h*reserve i < (bank i).shape.m*179720 := by
    have positive : 0 < top i h := (Nat.zero_le _).trans_lt width
    change 0 < (bank i).shape.m*179720-2*h*reserve i at positive
    change (bank i).shape.m*179720-2*h*reserve i-1+2*h*reserve i < _
    omega
  have uses : K1_14_2.UsesSeed N.poly := by
    have pos : 0 < seedDegree N.poly := (show 0 < seedFloor i by fin_cases i <;> decide).trans_le seed
    unfold K1_14_2.UsesSeed
    by_contra! none
    exact (Nat.not_le_of_lt pos) ((seedDegree_le N.poly 0).mpr none)
  have high (j k : ℕ) (axis : Fin 2) : ((N.poly.coeff j).coeff k).degreeOf axis ≤ seedCeiling i :=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans (((seedDegree_le ..).mp le_rfl j k).trans seedHi)
  have inside : TerminalBanks.inside (bank i).shape SpreadCatalogue.shape := by
    fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide⟩
  have positive := surplus i lo hi
  rw [←degree] at positive
  have paid := (NativeWitnessBank.triangular (agreement:=179720) (r:=reserve i) (top:=top i h) (by omega) (by omega) crt word N gp phys on (bank i)
    (fun _=>seedCeiling i) uses (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    physical seed high width.le ((Nat.zero_le _).trans_lt width) (nodes i) (pole i) positive cut inside
    (by fin_cases i <;> decide)
    (fun q hq=>geo q (mem_filter.mp hq).1)
    (fun q hq=>pass q (mem_filter.mp hq).1)).2 1
  have quotient : ((bank i).shape.U+(bank i).shape.J*seedCeiling i)/(reserve i+1) ≤ 2844 := by
    fin_cases i <;> decide +kernel
  have sorted : KoalaRect.axisDegree H 1 ≤
      ((bank i).shape.U+(bank i).shape.J*seedCeiling i)/(reserve i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos (reserve i))).mpr
      (by simpa only [Nat.mul_comm (KoalaRect.axisDegree H 1)] using paid)
  exact sorted.trans quotient

/-- Every middle-width degree-five graph bounds the expensive seed axis of
the product witnessed on its owning parents at the actual 69.71 agreement. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (degreeFive : G.graphDegree = 5)
    (low : 6 ≤ seedDegree N.poly) (high : seedDegree N.poly ≤ 827)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S, Parent q)
    (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    KoalaRect.axisDegree H 1 ≤ 2844 := by
  by_cases edge₁ : seedDegree N.poly ≤ 97
  · exact bound_bank crt word lo hi N gp degreeFive 0 low edge₁ on geo pass
  by_cases edge₂ : seedDegree N.poly ≤ 480
  · exact bound_bank crt word lo hi N gp degreeFive 1 (by change 98 ≤ _; omega) edge₂ on geo pass
  by_cases edge₃ : seedDegree N.poly ≤ 785
  · exact bound_bank crt word lo hi N gp degreeFive 2 (by change 481 ≤ _; omega) edge₃ on geo pass
  exact bound_bank crt word lo hi N gp degreeFive 3 (by change 786 ≤ _; omega) high on geo pass

#print axioms bound

end
end Checkpoint.NeckQuintAxis
