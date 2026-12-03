import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_Batch_GraphOnDegree_ceeba156ecb98de4
section Merged_CP_Batch_GraphOnDegree_ceeba156ecb98de4

/- Transported from Checkpoint.GraphOnDegree. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.GraphOnDegree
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

/-- Index zero is graph degree one. Each floor is the minimum native
seed degree for its triangular avoiding row. -/
def seedFloor (i : Fin 6) : ℕ := ![105,148,227,395,828,2638] i

private def bank (i : Fin 6) : P1_7.Bank := ![
  ⟨⟨2820,3915,880,42286⟩,691712633077760,6641011315273⟩,
  ⟨⟨2880,3999,899,49626⟩,736956815769600,7229995401940⟩,
  ⟨⟨2880,3999,900,63094⟩,737577216245760,7236237213692⟩,
  ⟨⟨2850,3957,889,80216⟩,713791967068160,6927787389771⟩,
  ⟨⟨2900,4027,893,119691⟩,744683800887296,7355955566330⟩,
  ⟨⟨2950,4097,900,209599⟩,778340368384000,7823059143491⟩] i

private def reserve (i : Fin 6) : ℕ := ![156,195,231,264,303,343] i
private def ends (i : Fin 6) : List ℕ := ![
  [2295,2298,2306,2328],
  [2295,2298,2306,2328],
  [2295,2297,2303,2321,2328],
  [2295,2298,2307,2328],
  [2295,2298,2306,2328],
  [2295,2297,2303,2321,2328]] i

private abbrev top (i : Fin 6) (h : ℕ) :=
  cutoff (bank i).shape 179720 h (reserve i)

private abbrev weight (i : Fin 6) := (i.val+1)*(131071-2328)-1

private theorem nodes (i : Fin 6) : P1_7_1.nodeRows (bank i).shape = (bank i).nodeRows := by
  have rank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have exactRank :
      262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodeRows := by fin_cases i <;> decide +kernel
  omega

private theorem pole (i : Fin 6) : P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J ≤ (bank i).poleMoment := by
  apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private abbrev slots (i : Fin 6) := triSlots (bank i).shape.U (seedFloor i)

private def Positive (i : Fin 6) (lo hi : ℕ) : Prop :=
  let b := bank i
  triangle b.shape.U*b.nodeRows+hi*(2*(b.shape.U+1))*b.poleMoment+
      HelperWindowIntervals.bound b.shape 179720 (reserve i) lo hi (i.val+1) 1 (weight i)
        (slotLimit b.shape b.shape.U (seedFloor i)) (slots i) <
    triangle b.shape.U*volume (top i hi) b.shape.B b.shape.J (131071-lo)

private instance (i : Fin 6) (lo hi : ℕ) : Decidable (Positive i lo hi) := by
  unfold Positive
  infer_instance

private def Cover (i : Fin 6) (lo : ℕ) : List ℕ → Prop
  | [] => lo = 2329
  | hi :: rest => lo ≤ hi ∧ hi ≤ 2328 ∧ Positive i lo hi ∧ Cover i (hi+1) rest

private instance (i : Fin 6) (lo : ℕ) (ends : List ℕ) : Decidable (Cover i lo ends) := by
  induction ends generalizing lo with
  | nil => change Decidable (lo=2329); infer_instance
  | cons hi rest ih =>
    change Decidable (lo ≤ hi ∧ hi ≤ 2328 ∧ Positive i lo hi ∧ Cover i (hi+1) rest)
    letI := ih (hi+1)
    infer_instance

private theorem covered (i : Fin 6) {ends : List ℕ} {lo h : ℕ}
    (cert : Cover i lo ends) (lower : lo ≤ h) (upper : h ≤ 2328) :
    ∃ a b, a ≤ h ∧ h ≤ b ∧ b ≤ 2328 ∧ Positive i a b := by
  induction ends generalizing lo with
  | nil => change lo=2329 at cert; omega
  | cons hi rest ih =>
    obtain ⟨_, bound, receipt, rest⟩ := cert
    by_cases small : h ≤ hi
    · exact ⟨lo,hi,lower,small,bound,receipt⟩
    · exact ih rest (by omega)

private theorem checked (i : Fin 6) : Cover i 2295 (ends i) := by
  fin_cases i <;> decide +kernel

private theorem surplus (i : Fin 6) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2328) :
    P1_7.debit h (bank i) +
      ∑ W ∈ range (top i h), debitAt (bank i).shape h (top i h) W (i.val+1) 1
        (weight i) (slots i) <
      triangle (bank i).shape.U * shapeSum (bank i).shape (fun q j => top i h+j-q*(131071-h)) := by
  obtain ⟨a,b,lower,upper,endpoint,cert⟩ := covered i (checked i) lo hi
  have maxJ : (bank i).shape.J ≤ 900 := by fin_cases i <;> decide
  have narrow : (bank i).shape.J < 131071-b := by omega
  have pos := HelperWindowIntervals.positive (bank i).shape 179720 (reserve i) a b h
    (i.val+1) 1 (weight i) (slotLimit (bank i).shape (bank i).shape.U (seedFloor i))
    (triangle (bank i).shape.U) (2*((bank i).shape.U+1)) (bank i).nodeRows (bank i).poleMoment
    (slots i) (by omega) lower upper narrow
    (HelperWindowIntervals.triangle_tail (bank i).shape (i.val+1) (bank i).shape.U (seedFloor i))
    cert
  simpa only [P1_7.debit, Nat.mul_left_comm h 2, Nat.mul_assoc] using pos

/-- The cut pays the actual witnessed factor on the graph-owning parents.
The terminal passes, physical interpolation, and numerical certificate all
use the agreement 179720. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (i : Fin 6)
    (degree : G.graphDegree = i.val+1) (seed : seedFloor i ≤ seedDegree N.poly)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S, Parent q)
    (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    H.natDegree ≤ 24 := by
  have slope := NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp, degree, slope] at wt
  have monotoneWidth := Nat.mul_le_mul_right (i.val+1) (Nat.sub_le_sub_left hi 131071)
  have physical : weight i ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by
    calc
      weight i = (131071-2328)*(i.val+1)-1 := by rw [weight, Nat.mul_comm]
      _ ≤ (131071-h)*(i.val+1)-1 := Nat.sub_le_sub_right monotoneWidth _
      _ ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  have push : 2*reserve i ≤ (bank i).shape.B := by fin_cases i <;> decide
  have base : WidthGuard (bank i) 179720 2295 (reserve i) := by
    unfold WidthGuard
    fin_cases i <;> decide
  have width := width_at_height (bank i) 179720 2295 h (reserve i) lo (by omega) push base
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
  have high (j k : ℕ) (axis : Fin 2) : ((N.poly.coeff j).coeff k).degreeOf axis ≤ seedDegree N.poly :=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le ..).mp le_rfl j k)
  have inside : TerminalBanks.inside (bank i).shape SpreadCatalogue.shape := by
    fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide⟩
  have positive := surplus i lo hi
  rw [←degree] at positive
  have paid := (NativeWitnessBank.triangular (agreement:=179720) (r:=reserve i) (top:=top i h) (by omega) (by omega) crt word N gp phys on (bank i)
    (fun _=>seedDegree N.poly) uses (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    physical seed high width.le ((Nat.zero_le _).trans_lt width) (nodes i) (pole i) positive cut inside
    (by fin_cases i <;> decide)
    (fun q hq=>geo q (mem_filter.mp hq).1)
    (fun q hq=>pass q (mem_filter.mp hq).1)).1
  rw [degree] at paid
  have quotient : ((bank i).shape.B+i.val*(bank i).shape.J)/(reserve i+1) ≤ 24 := by
    fin_cases i <;> decide
  have sorted : H.natDegree ≤ ((bank i).shape.B+i.val*(bank i).shape.J)/(reserve i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos (reserve i))).mpr
    (by simpa only [Nat.add_sub_cancel, Nat.mul_comm H.natDegree] using paid)
  exact sorted.trans quotient

#print axioms bound

end
end Checkpoint.GraphOnDegree

end PackedOriginalSource

/- Transported from Checkpoint.QuintAxis. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.QuintAxis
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
private def ends (i : Fin 4) : List ℕ := ![
  [2300,2317,2328],
  [2295,2298,2307,2328],
  [2301,2322,2328],
  [2297,2306,2328]] i

private abbrev top (i : Fin 4) (h : ℕ) :=
  cutoff (bank i).shape 179720 h (reserve i)

private abbrev weight := 5*(131071-2328)-1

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
  | [] => lo = 2329
  | hi :: rest => lo ≤ hi ∧ hi ≤ 2328 ∧ Positive i lo hi ∧ Cover i (hi+1) rest

private instance (i : Fin 4) (lo : ℕ) (ends : List ℕ) : Decidable (Cover i lo ends) := by
  induction ends generalizing lo with
  | nil => change Decidable (lo=2329); infer_instance
  | cons hi rest ih =>
    change Decidable (lo ≤ hi ∧ hi ≤ 2328 ∧ Positive i lo hi ∧ Cover i (hi+1) rest)
    letI := ih (hi+1)
    infer_instance

private theorem covered (i : Fin 4) {ends : List ℕ} {lo h : ℕ}
    (cert : Cover i lo ends) (lower : lo ≤ h) (upper : h ≤ 2328) :
    ∃ a b, a ≤ h ∧ h ≤ b ∧ b ≤ 2328 ∧ Positive i a b := by
  induction ends generalizing lo with
  | nil => change lo=2329 at cert; omega
  | cons hi rest ih =>
    obtain ⟨_, bound, receipt, rest⟩ := cert
    by_cases small : h ≤ hi
    · exact ⟨lo,hi,lower,small,bound,receipt⟩
    · exact ih rest (by omega)

private theorem checked (i : Fin 4) : Cover i 2295 (ends i) := by
  fin_cases i <;> decide +kernel

private theorem surplus (i : Fin 4) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2328) :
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
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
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
      weight = (131071-2328)*5-1 := by rw [weight, Nat.mul_comm]
      _ ≤ (131071-h)*5-1 := Nat.sub_le_sub_right monotoneWidth _
      _ ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  have push : 2*reserve i ≤ (bank i).shape.B := by fin_cases i <;> decide
  have base : WidthGuard (bank i) 179720 2295 (reserve i) := by
    unfold WidthGuard
    fin_cases i <;> decide
  have width := width_at_height (bank i) 179720 2295 h (reserve i) lo (by omega) push base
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
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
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
end Checkpoint.QuintAxis

end PackedOriginalSource

/- Transported from Checkpoint.GraphAxes. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.GraphAxes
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
open KoalaRect (area rectDebit)
open PadeNativeQuotient (axis)
open scoped Classical

private def seedFloor (i : Fin 7) : ℕ := ![0,18,110,376,21,41,17] i
private def seedCeiling (i : Fin 7) : ℕ := ![17,109,375,394,40,226,20] i

private def bank (i : Fin 7) : P1_7.Bank := ![
  ⟨⟨2950,4111,900,530820⟩,778340368384000,7909447957828⟩,
  ⟨⟨2450,3413,740,530820⟩,442621248143360,3730877294539⟩,
  ⟨⟨2850,3964,886,530820⟩,711967114788864,6949078864589⟩,
  ⟨⟨2850,3962,861,530820⟩,696659851608064,6784995001915⟩,
  ⟨⟨2700,3761,840,530820⟩,605764266229760,5628637917726⟩,
  ⟨⟨2850,3967,861,530820⟩,696659851608064,6812591561255⟩,
  ⟨⟨2700,3765,840,530820⟩,605764266229760,5647942293960⟩] i

private def reserve (i : Fin 7) : ℕ := ![42,60,240,295,85,155,60] i
private def ends (i : Fin 7) : List ℕ := ![
  [2295,2298,2307,2328], [2312,2328], [2299,2314,2328], [2313,2328], [2297,2306,2328], [2316,2328], [2299,2313,2328]] i

private abbrev top (i : Fin 7) (h : ℕ) :=
  cutoff (bank i).shape 179720 h (reserve i)

private def a (i : Fin 7) : ℕ := ![4,4,4,4,3,3,3] i
private def axisCap (i : Fin 7) : ℕ := ![1437,1437,1437,1437,492,1318,411] i
private abbrev weight (i : Fin 7) := a i*(131071-2328)-1

private theorem nodes (i : Fin 7) : P1_7_1.nodeRows (bank i).shape = (bank i).nodeRows := by
  have rank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have exactRank :
      262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodeRows := by fin_cases i <;> decide +kernel
  omega

private theorem pole (i : Fin 7) : P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J ≤ (bank i).poleMoment := by
  apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private def box (i : Fin 7) : Fin 2 → ℕ := ![![484287,46533],![523763,7057],![516513,14307],![498416,32404],![522023,8797],![519668,11152],![522525,8295]] i
private def lower (i : Fin 7) : Fin 2 → ℕ := ![0,seedFloor i]
private abbrev slots (i : Fin 7) := HelperAvoidance.rectSlots (box i) (lower i)

private def Positive (i : Fin 7) (lo hi : ℕ) : Prop :=
  let b := bank i
  area (box i)*b.nodeRows+hi*(box i 0+box i 1+2)*b.poleMoment+
      HelperWindowIntervals.bound b.shape 179720 (reserve i) lo hi (a i) 1 (weight i)
        b.shape.J (slots i) <
    area (box i)*volume (top i hi) b.shape.B b.shape.J (131071-lo)

private instance (i : Fin 7) (lo hi : ℕ) : Decidable (Positive i lo hi) := by
  unfold Positive
  infer_instance

private def Cover (i : Fin 7) (lo : ℕ) : List ℕ → Prop
  | [] => lo = 2329
  | hi :: rest => lo ≤ hi ∧ hi ≤ 2328 ∧ Positive i lo hi ∧ Cover i (hi+1) rest

private instance (i : Fin 7) (lo : ℕ) (ends : List ℕ) : Decidable (Cover i lo ends) := by
  induction ends generalizing lo with
  | nil => change Decidable (lo=2329); infer_instance
  | cons hi rest ih =>
    change Decidable (lo ≤ hi ∧ hi ≤ 2328 ∧ Positive i lo hi ∧ Cover i (hi+1) rest)
    letI := ih (hi+1)
    infer_instance

private theorem covered (i : Fin 7) {ends : List ℕ} {lo h : ℕ}
    (cert : Cover i lo ends) (lower : lo ≤ h) (upper : h ≤ 2328) :
    ∃ a b, a ≤ h ∧ h ≤ b ∧ b ≤ 2328 ∧ Positive i a b := by
  induction ends generalizing lo with
  | nil => change lo=2329 at cert; omega
  | cons hi rest ih =>
    obtain ⟨_, bound, receipt, rest⟩ := cert
    by_cases small : h ≤ hi
    · exact ⟨lo,hi,lower,small,bound,receipt⟩
    · exact ih rest (by omega)

private theorem checked (i : Fin 7) : Cover i 2295 (ends i) := by
  fin_cases i <;> decide +kernel

private theorem surplus (i : Fin 7) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2328) :
    rectDebit h (bank i).nodeRows (bank i).poleMoment (box i) +
      ∑ W ∈ range (top i h), debitAt (bank i).shape h (top i h) W (a i) 1
        (weight i) (slots i) <
      area (box i) * shapeSum (bank i).shape (fun q j => top i h+j-q*(131071-h)) := by
  obtain ⟨a,b,lower,upper,endpoint,cert⟩ := covered i (checked i) lo hi
  have maxJ : (bank i).shape.J ≤ 900 := by fin_cases i <;> decide
  have narrow : (bank i).shape.J < 131071-b := by omega
  have pos := HelperWindowIntervals.positive (bank i).shape 179720 (reserve i) a b h
    (Checkpoint.GraphAxes.a i) 1 (weight i) (bank i).shape.J
    (area (box i)) (box i 0+box i 1+2) (bank i).nodeRows (bank i).poleMoment
    (slots i) (by omega) lower upper narrow
    (fun k hk => Or.inr (Or.inr (by simpa using hk)))
    cert
  simpa only [rectDebit, Nat.mul_assoc] using pos

private theorem bound_bank {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (i : Fin 7) (degree : G.graphDegree = a i)
    (live : 0<seedDegree N.poly) (seed : seedFloor i ≤ axis N.poly 1) (seedHi : axis N.poly 1 ≤ seedCeiling i)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S, Parent q)
    (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    H.natDegree ≤ ((bank i).shape.B+(a i-1)*(bank i).shape.J)/(reserve i+1) ∧
      KoalaRect.axisDegree H 1 ≤ axisCap i := by
  have slope := NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp, degree, slope] at wt
  have monotoneWidth := Nat.mul_le_mul_right (a i) (Nat.sub_le_sub_left hi 131071)
  have physical : weight i ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by
    calc
      weight i = (131071-2328)*a i-1 := by rw [weight, Nat.mul_comm]
      _ ≤ (131071-h)*a i-1 := Nat.sub_le_sub_right monotoneWidth _
      _ ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  have push : 2*reserve i ≤ (bank i).shape.B := by fin_cases i <;> decide
  have base : WidthGuard (bank i) 179720 2295 (reserve i) := by
    unfold WidthGuard
    fin_cases i <;> decide
  have width := width_at_height (bank i) 179720 2295 h (reserve i) lo (by omega) push base
  change (bank i).shape.B*(131071-h) < top i h at width
  have cut : top i h-1+2*h*reserve i < (bank i).shape.m*179720 := by
    have positive : 0 < top i h := (Nat.zero_le _).trans_lt width
    change 0 < (bank i).shape.m*179720-2*h*reserve i at positive
    change (bank i).shape.m*179720-2*h*reserve i-1+2*h*reserve i < _
    omega
  have uses : K1_14_2.UsesSeed N.poly := by
    have pos := live
    unfold K1_14_2.UsesSeed
    by_contra! none
    exact (Nat.not_le_of_lt pos) ((seedDegree_le N.poly 0).mpr none)
  have axisLow (z : Fin 2) : lower i z≤axis N.poly z := by
    fin_cases z
    · exact Nat.zero_le _
    · exact seed
  have high (j k : ℕ) (z : Fin 2) : ((N.poly.coeff j).coeff k).degreeOf z≤axis N.poly z :=
    (PadeNativeQuotient.axis_le ..).mp le_rfl j k
  have inside : TerminalBanks.inside (bank i).shape SpreadCatalogue.shape := by
    fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide⟩
  have positive := surplus i lo hi
  rw [←degree] at positive
  have paid := (NativeWitnessBank.rectangle (s:=(bank i).shape) (agreement:=179720) (r:=reserve i) (top:=top i h) (by omega) (by omega) crt word N gp phys on (box i) (lower i) (axis N.poly) uses
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) physical axisLow high (by fin_cases i <;> decide)
    width.le ((Nat.zero_le _).trans_lt width) (nodes i).le (pole i) positive cut inside
    (by fin_cases i <;> decide)
    (fun q hq=>geo q (mem_filter.mp hq).1)
    (fun q hq=>pass q (mem_filter.mp hq).1))
  have quotient : (box i 1+(bank i).shape.J*seedCeiling i)/(reserve i+1) ≤ axisCap i := by
    fin_cases i <;> decide +kernel
  have sorted : KoalaRect.axisDegree H 1 ≤
      (box i 1+(bank i).shape.J*seedCeiling i)/(reserve i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos (reserve i))).mpr
      (by rw [Nat.mul_comm]; exact (paid.2 1).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ seedHi) _))
  refine ⟨?_,sorted.trans quotient⟩
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos (reserve i))).mpr
  rw [Nat.mul_comm,←degree]
  exact paid.1

/-- Bound the expensive seed axis on the owning parents of the middle-width quartic graph. -/
theorem quart {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (degreeFour : G.graphDegree = 4)
    (low : 8 ≤ seedDegree N.poly) (high : seedDegree N.poly ≤ 394)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S, Parent q)
    (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    KoalaRect.axisDegree H 1 ≤ 1437 := by
  have live : 0<seedDegree N.poly := by omega
  have largest : axis N.poly 1≤394 := ((PadeNativeQuotient.axis_le ..).mpr fun j k =>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le ..).mp high j k))
  by_cases e₀ : axis N.poly 1≤17
  · exact (bound_bank crt word lo hi N gp 0 degreeFour live (Nat.zero_le _) e₀ on geo pass).2
  by_cases e₁ : axis N.poly 1≤109
  · exact (bound_bank crt word lo hi N gp 1 degreeFour live (by change 18≤_; omega) e₁ on geo pass).2
  by_cases e₂ : axis N.poly 1≤375
  · exact (bound_bank crt word lo hi N gp 2 degreeFour live (by change 110≤_; omega) e₂ on geo pass).2
  exact (bound_bank crt word lo hi N gp 3 degreeFour live (by change 376≤_; omega) largest on geo pass).2

/-- A cubic using at least 21 degrees on the Frobenius-powered seed admits
one of two joint ordinate and expensive-axis bounds. -/
theorem cubic {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree=3)
    (low : 21≤axis N.poly 1) (high : seedDegree N.poly≤226)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S,Parent q) (pass : ∀ q∈S,TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    (H.natDegree≤63 ∧ KoalaRect.axisDegree H 1≤492) ∨ (H.natDegree≤36 ∧ KoalaRect.axisDegree H 1≤1318) := by
  have ax : axis N.poly 1≤seedDegree N.poly := (PadeNativeQuotient.axis_le ..).mpr fun j k =>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le ..).mp le_rfl j k)
  have live : 0<seedDegree N.poly := by omega
  by_cases small : axis N.poly 1≤40
  · exact Or.inl (bound_bank crt word lo hi N gp 4 deg live low small on geo pass)
  · exact Or.inr (bound_bank crt word lo hi N gp 5 deg live (by change 41≤_; omega) (ax.trans high) on geo pass)

theorem cubic_middle {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree=3)
    (low : 17≤axis N.poly 1) (high : axis N.poly 1≤20)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S,Parent q) (pass : ∀ q∈S,TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    KoalaRect.axisDegree H 1≤411 := by
  have ax : axis N.poly 1≤seedDegree N.poly := (PadeNativeQuotient.axis_le ..).mpr fun j k =>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le ..).mp le_rfl j k)
  exact (bound_bank crt word lo hi N gp 6 deg (by omega) low high on geo pass).2

#print axioms cubic_middle
#print axioms quart
#print axioms cubic
end
end Checkpoint.GraphAxes

end PackedOriginalSource

end Merged_CP_Batch_GraphOnDegree_ceeba156ecb98de4

-- merge9 module CP_MidJoinStockWindow
section Merged_CP_MidJoinStockWindow

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockWindow

open K1_14 (Shape shapeSum triangle)
open Research6966
open HelperAvoidance (debitAt triSlots rectSlots)
open HelperWindowIntervals (bound cutoff slotLimit box axis)
open HelperWindowGrouping (sumCount)
open HelperWindowPrefix (volume)
open Finset Research6969.PhysicalWindow.Fast

abbrev Request := Research6969.PhysicalWindow.Request
abbrev agreement : ℕ := 179720
abbrev top (b : Request) (h : ℕ) := cutoff b.shape agreement h b.reserve

def Triangular (b:Request) (lo hi:ℕ) : Prop :=
  triangle b.shape.U*b.bank.nodeRows+hi*(2*(b.shape.U+1))*b.bank.poleMoment+
    bound b.shape agreement b.reserve lo hi b.jet b.slope b.weight (b.limit b.shape.U) (triSlots b.shape.U b.seed) <
  triangle b.shape.U*volume (top b hi) b.shape.B b.shape.J (131071-lo)

instance (b:Request) (lo hi:ℕ) : Decidable (Triangular b lo hi) := by unfold Triangular;infer_instance

def Rectangle (b:Request) (width lo hi:ℕ) : Prop :=
  let U:=box b.shape.U width
  KoalaRect.area U*b.bank.nodeRows+hi*(U 0+U 1+2)*b.bank.poleMoment+
    bound b.shape agreement b.reserve lo hi b.jet b.slope b.weight (b.limit width) (rectSlots U (axis b.seed)) <
  KoalaRect.area U*volume (top b hi) b.shape.B b.shape.J (131071-lo)

instance (b:Request) (width lo hi:ℕ) : Decidable (Rectangle b width lo hi) := by unfold Rectangle;infer_instance

/-- A subdivision only chooses which pair of endpoints proves a uniform
source inequality. Every height in the covered interval is admitted. -/
def Cover (test:ℕ→ℕ→Prop) (last:ℕ) : ℕ→List ℕ→Prop
  | lo,[] => lo=last+1
  | lo,hi::ends => lo≤hi ∧ hi≤last ∧ test lo hi ∧ Cover test last (hi+1) ends

theorem covered {test:ℕ→ℕ→Prop} {first last h:ℕ} {ends:List ℕ}
    (cert:Cover test last first ends) (lo:first≤h) (hi:h≤last) :
    ∃ left right,left≤h ∧ h≤right ∧ right≤last ∧ test left right := by
  induction ends generalizing first with
  | nil => change first=last+1 at cert;omega
  | cons right rest ih =>
    obtain ⟨_,stop,ok,tail⟩:=cert
    by_cases earlier:h≤right
    · exact ⟨_,right,lo,earlier,stop,ok⟩
    · exact ih tail (by omega)

theorem covered_from {test:ℕ→ℕ→Prop} {first last h:ℕ} {ends:List ℕ}
    (cert:Cover test last first ends) (lo:first≤h) (hi:h≤last) :
    ∃ left right,first≤left ∧ left≤h ∧ h≤right ∧ right≤last ∧ test left right := by
  induction ends generalizing first with
  | nil => change first=last+1 at cert;omega
  | cons right rest ih =>
    obtain ⟨start,stop,ok,tail⟩:=cert
    by_cases early:h≤right
    · exact ⟨_,right,le_rfl,lo,early,stop,ok⟩
    · obtain ⟨l,r,ll,lh,hr,rs,p⟩:=ih tail (by omega)
      exact ⟨l,r,by omega,lh,hr,rs,p⟩

private theorem slope_tail {s:Shape} {a b k:ℕ} {slots:ℕ→ℕ} (positive:0<b)
    (h:slots k=0 ∨ s.B<k*a ∨ s.J<k*1) : slots k=0 ∨ s.B<k*a ∨ s.J<k*b := by
  exact h.imp_right (fun h=>h.imp_right fun h=>h.trans_le (Nat.mul_le_mul_left k positive))

theorem triangle_positive (b:Request) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (slope:0<b.slope) (checked:Triangular b lo hi) :
    P1_7.debit h b.bank+
      (∑ W∈range (top b h), debitAt b.shape h (top b h) W b.jet b.slope b.weight (triSlots b.shape.U b.seed)) <
    triangle b.shape.U * shapeSum b.shape (fun q j=>top b h+j-q*(131071-h)) := by
  have tail:=HelperWindowIntervals.triangle_tail b.shape b.jet b.shape.U b.seed
  have pos:=HelperWindowIntervals.positive b.shape agreement b.reserve lo hi h b.jet b.slope b.weight (b.limit b.shape.U)
    (triangle b.shape.U) (2*(b.shape.U+1)) b.bank.nodeRows b.bank.poleMoment _ hh low high narrow
    (fun k large=>slope_tail slope (tail k large)) checked
  simpa only [P1_7.debit,Nat.mul_left_comm h 2,Nat.mul_assoc] using pos

theorem rectangle_positive (b:Request) (width:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (slope:0<b.slope) (checked:Rectangle b width lo hi) :
    KoalaRect.rectDebit h b.bank.nodeRows b.bank.poleMoment (box b.shape.U width)+
      (∑ W∈range (top b h),debitAt b.shape h (top b h) W b.jet b.slope b.weight
        (rectSlots (box b.shape.U width) (axis b.seed))) <
    KoalaRect.area (box b.shape.U width)*shapeSum b.shape (fun q j=>top b h+j-q*(131071-h)) := by
  have tail:=HelperWindowIntervals.rectangle_tail b.shape b.jet b.shape.U width b.seed
  exact HelperWindowIntervals.positive b.shape agreement b.reserve lo hi h b.jet b.slope b.weight (b.limit width)
    _ _ b.bank.nodeRows b.bank.poleMoment _ hh low high narrow (fun k large=>slope_tail slope (tail k large)) checked


def boundG (sl : ℕ → ℕ) (m B J reserve lo hi a b wt limit : ℕ) : ℕ :=
  let w := Nat.sub 131071 hi
  let c := Nat.sub (Nat.mul m 179720) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit

theorem boundG_eq (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    boundG sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s agreement reserve lo hi a b wt limit slots := by
  unfold boundG Research6966.HelperWindowIntervals.bound
  apply rec_eq
  intro k
  unfold termG Research6966.HelperWindowIntervals.layerBound
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Research6966.HelperWindowIntervals.cutoff, volF_eq,
    hs]
  by_cases h1 : (k+1)*a ≤ s.B <;> by_cases h2 : (k+1)*b ≤ s.J <;>
    simp [h1, h2, Nat.ble_eq, agreement]

def TF (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (boundG (slotT U seed) m B J reserve lo hi jet slope weight (limF J U seed)))
    (Nat.mul (triF U)
      (volF (Nat.sub (Nat.mul m 179720) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

/-- Rectangle certificate; `v` is the width. -/
def RF (m B J U v rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.sub U v) 1) (Nat.add v 1)) rows)
        (Nat.mul (Nat.mul hi (Nat.add (Nat.add (Nat.sub U v) v) 2)) pole))
      (boundG (slotR U v seed) m B J reserve lo hi jet slope weight (limF J v seed)))
    (Nat.mul (Nat.mul (Nat.add (Nat.sub U v) 1) (Nat.add v 1))
      (volF (Nat.sub (Nat.mul m 179720) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

def TFB (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (lp (termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179720) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope)))
    (Nat.mul (triF U)
      (volA (Nat.sub (Nat.mul m 179720) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

theorem TFB_eq (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) :
    TFB m B J U rows pole reserve jet slope weight seed lo hi =
      TF m B J U rows pole reserve jet slope weight seed lo hi := by
  have key : lp (termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179720) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope) =
      boundG (slotT U seed) m B J reserve lo hi jet slope weight (limF J U seed) := by
    unfold boundG
    show lp _ _ = lp (fun k => termG (slotT U seed) B J reserve lo hi jet slope weight _ _ k) _
    refine Eq.trans ?_ (lp_trunc _ (capL (limF J U seed) B J jet slope) (limF J U seed)
      (capL_le _ _ _ _ _) (fun k h1 h2 => termG_zero _ _ _ _ _ _ _ _ _ _ _ _ _
        (capL_ge (limF J U seed) B J jet slope k h1 h2))).symm
    apply lp_congr
    intro k hk
    obtain ⟨c1, c2⟩ := capL_lt _ _ _ _ _ _ hk
    exact termB_eq _ _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 (limF_slot _ _ _ _ (lt_of_lt_of_le hk (capL_le _ _ _ _ _)))
  unfold TFB TF
  rw [key, volA_eq]

/-- Kernel-fast certificate for `Triangular`. -/
theorem triangular_of_fast (b : Request) (lo hi : ℕ)
    (h : TFB b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Triangular b lo hi := by
  rw [TFB_eq] at h
  unfold TF at h
  rw [Nat.blt_eq] at h
  unfold Triangular
  rw [boundG_eq b.shape _ (Research6966.HelperAvoidance.triSlots b.shape.U b.seed) (fun j => slotT_eq _ _ _), limF_eq] at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, volF_eq, triF] at h
  simp only [top, Research6969.PhysicalWindow.Request.limit, Research6969.PhysicalWindow.Request.shape] at *
  simpa [K1_14.triangle, Research6966.HelperWindowIntervals.cutoff, agreement, Nat.mul_assoc] using h

/-- Kernel-fast certificate for `Rectangle`. -/
theorem rectangle_of_fast (b : Request) (width lo hi : ℕ)
    (h : RF b.shape.m b.shape.B b.shape.J b.shape.U width b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Rectangle b width lo hi := by
  unfold RF at h
  rw [Nat.blt_eq] at h
  unfold Rectangle
  rw [boundG_eq b.shape _ _ (fun j => slotR_eq _ _ _ _), limF_eq] at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, volF_eq] at h
  simp only [top, Research6969.PhysicalWindow.Request.limit, Research6969.PhysicalWindow.Request.shape, Research6966.HelperWindowIntervals.box,
    KoalaRect.area] at *
  simpa [Research6966.HelperWindowIntervals.cutoff, agreement, Nat.mul_assoc] using h

theorem triangle_surplus (b : Request) {ends : List ℕ} {h : ℕ}
    (lo : 2433 ≤ h) (hi : h ≤ 2579) (narrow : b.shape.J < 131071 - 2579) (slope : 0 < b.slope)
    (checks : Cover (Triangular b) 2579 2433 ends) :
    P1_7.debit h b.bank +
      (∑ W ∈ range (top b h), debitAt b.shape h (top b h) W b.jet b.slope b.weight
        (triSlots b.shape.U b.seed)) <
    triangle b.shape.U * shapeSum b.shape (fun q j => top b h+j-q*(131071-h)) := by
  obtain ⟨a,c,lower,upper,endFit,test⟩ := covered checks lo hi
  exact triangle_positive b (by omega) lower upper
    (narrow.trans_le (Nat.sub_le_sub_left endFit _)) slope test


namespace TotalSeedWitness
noncomputable section
open Polynomial Finset
open K1_14 (Jet Equation Shape L SeedBound)
open K1_14_4 (seedView seedDegree seedDegree_le_iff seedDegree_pow)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface Parent)
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open scoped BigOperators Classical

theorem cleared_bound (A B:Equation) (Q:Jet) (J U u:ℕ)
    (ay:SeedBound A u) (byDeg:SeedBound B u) (degree:Q.natDegree≤J)
    (caps:∀ j,SeedBound (Q.coeff j) U) :
    seedDegree (TerminalProjection.cleared A B Q J)≤U+J*u := by
  have a: (seedView A).totalDegree≤u:=(seedDegree_le_iff ..).mpr ay
  have b: (seedView B).totalDegree≤u:=(seedDegree_le_iff ..).mpr byDeg
  unfold seedDegree TerminalProjection.cleared
  rw [Polynomial.sum_def,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have bound:j≤J:=(le_natDegree_of_mem_supp j hj).trans degree
  have row:(seedView (Q.coeff j)).totalDegree≤U:=(seedDegree_le_iff ..).mpr (caps j)
  rw [map_mul,map_mul,map_pow,map_pow]
  calc _ ≤ ((seedView (Q.coeff j)).totalDegree+(seedView B^j).totalDegree)+
        (seedView A^(J-j)).totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)
    _ ≤ (U+j*u)+(J-j)*u :=
      Nat.add_le_add (Nat.add_le_add row ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ b)))
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ a))
    _ = _ := by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le bound]

/-- A triangular test controls the total degree across the two seeds on
the very same native projected product used in all the other tests. -/
theorem triangular {h agreement r top:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {parents:Finset Surface} {H:Equation}
    (chosen:NativeWitnessBank.witnessed N parents H) (bank:P1_7.Bank) {envelope:Shape}
    (u:ℕ) (seeded:K1_14_2.UsesSeed N.poly) (char:bank.shape.U<K1.p) (charB:bank.shape.B<K1.p)
    {L0 lower:ℕ} (physical:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (ulo:lower≤K1_14_2_2_2_1.seedDegree N.poly) (uhi:∀ j,SeedBound (N.poly.coeff j) u)
    (wide:bank.shape.B*(131071-h)≤top) (pos:0<top)
    (nodes:P1_7_1.nodeRows bank.shape=bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment bank.shape.B bank.shape.J≤bank.poleMoment)
    (surplus:P1_7.debit h bank + ∑ W∈range top,HelperAvoidance.debitAt bank.shape h top W
      G.graphDegree 1 L0 (HelperAvoidance.triSlots bank.shape.U lower) <
      K1_14.triangle bank.shape.U*K1_14.shapeSum bank.shape (fun q j=>top+j-q*(131071-h)))
    (cut:top-1+2*h*r<bank.shape.m*agreement) (fits:TerminalBanks.inside bank.shape envelope)
    (small:r+1<K1.p) (geo:∀ q∈parents,Parent q) (pass:∀ q∈parents,TerminalBanks.Pass Crt word agreement envelope q) :
    (r+1)*seedDegree H≤bank.shape.U+bank.shape.J*u := by
  have nd:=NativeGraphMarks.slope_degree N gp
  obtain ⟨Q,mem,avoid⟩:=HelperAvoidance.triangle_avoiding hp hl Crt word bank phys (NativeWitnessBank.irreducible N gp)
    (by omega) seeded char (HelperWeightCap.native_degree N gp).ge nd.ge physical ulo charB pos wide nodes pole surplus
  have qn:Q≠0:=fun eq=>avoid (eq ▸ dvd_zero _)
  have coeff (j i:ℕ) (nz:(Q.coeff j).coeff i≠0):=
    K1_14_1.evaluated_shape Crt word mem j i nz
  have cap:Q.natDegree≤bank.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree≠0 := by
      rw [Polynomial.coeff_natDegree,Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have qs (j):SeedBound (Q.coeff j) bank.shape.U:=by
    intro i
    by_cases nz:(Q.coeff j).coeff i=0
    · simp [nz]
    · exact (coeff j i nz).2.2
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  have eq:=NativeProjectedWitness.graph_eq N gp
  have nz:=TerminalProjection.integral_nonzero_of_avoids (den N) (rhs N) Q bank.shape.J cap
    (NativeGraphExceptional.den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
  have div:=chosen.2 Q bank.shape.J (r+1) cap (fun q hq=>TerminalBanks.retained_order
    Crt word (geo q hq) (pass q hq) fits small cut mem)
  have le:=MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd seedView div)
    ((map_ne_zero_iff _ seedView.injective).mpr nz)
  change seedDegree (H^(r+1))≤seedDegree (TerminalProjection.cleared _ _ Q _) at le
  rw [seedDegree_pow chosen.1.primitive.ne_zero] at le
  exact le.trans (cleared_bound (den N) (rhs N) Q _ _ _ (uhi 1)
    (fun i=>by simpa [rhs,coeff_neg] using uhi 0 i) cap qs)

end
end TotalSeedWitness

namespace TerminalWitness
noncomputable section
open Finset
open K1_14 (L Shape Equation SeedBound)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree)
open PadeNativeQuotient (Native)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

structure Fits (b:Request) (first last:ℕ) (env:Shape):Prop where
  rank:P3_7_1.BankOK b.bank
  shape:TerminalBanks.inside b.shape env
  narrow:b.shape.J<131071-last
  slope:b.slope=1
  seedChar:b.shape.U<K1.p
  order:b.reserve+1<K1.p
  push:2*b.reserve≤b.shape.B
  wide:Lower6960.HelperSource.WidthGuard b.bank agreement first b.reserve

private theorem room {b:Request} {first last h:ℕ} {env:Shape} (fit:Fits b first last env)
    (lo:first≤h) (hi:h≤131070) :
    b.shape.B*(131071-h)≤top b h ∧ 0<top b h ∧ top b h-1+2*h*b.reserve<b.shape.m*agreement := by
  have v:=Lower6960.HelperSource.width_at_height b.bank agreement first h b.reserve lo (by omega) fit.push fit.wide
  change b.shape.B*(131071-h)<top b h at v
  have nt:0<top b h:=(Nat.zero_le _).trans_lt v
  refine ⟨v.le,nt,?_⟩
  change 0<b.shape.m*agreement-2*h*b.reserve at nt
  change b.shape.m*agreement-2*h*b.reserve-1+2*h*b.reserve<b.shape.m*agreement
  omega

theorem triangular {b:Request} {first last h:ℕ} {env:Shape} (fits:Fits b first last env) {ends:List ℕ}
    (checked:Cover (Triangular b) last first ends) (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (low:b.seed≤seedDegree N.poly) {u:ℕ} (high:∀j,SeedBound (N.poly.coeff j) u)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*K1_14_4.seedDegree H≤b.shape.U+b.shape.J*u := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=covered checked lo hi
  have s:=triangle_positive b pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  have axisHigh (j i:ℕ) (z:Fin 2):((N.poly.coeff j).coeff i).degreeOf z≤u:=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans (high j i)
  have d:=NativeWitnessBank.triangular pos legal Crt word N gp phys project b.bank (fun _=>u) seeded
    fits.seedChar fits.rank.moment.2 physical low axisHigh wide nt fits.rank.nodes fits.rank.moment.1
    s cut fits.shape fits.order geo pass
  exact ⟨d.1,TotalSeedWitness.triangular pos legal Crt word N gp phys project b.bank u seeded fits.seedChar
    fits.rank.moment.2 physical low high wide nt fits.rank.nodes fits.rank.moment.1 s cut fits.shape fits.order geo pass⟩


#print axioms triangular
end
end TerminalWitness
end Checkpoint.MidJoinStockWindow

end Merged_CP_MidJoinStockWindow
