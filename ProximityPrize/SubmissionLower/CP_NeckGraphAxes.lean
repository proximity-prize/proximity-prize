import ProximityPrize.SubmissionLower.CP_NeckGraphOnDegree
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.NeckGraphAxes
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
private def ends (_ : Fin 7) : List ℕ := [2333]

private abbrev top (i : Fin 7) (h : ℕ) :=
  cutoff (bank i).shape 179720 h (reserve i)

private def a (i : Fin 7) : ℕ := ![4,4,4,4,3,3,3] i
private def axisCap (i : Fin 7) : ℕ := ![1437,1437,1437,1437,492,1318,411] i
private abbrev weight (i : Fin 7) := a i*(131071-2333)-1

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
  | [] => lo = 2334
  | hi :: rest => lo ≤ hi ∧ hi ≤ 2333 ∧ Positive i lo hi ∧ Cover i (hi+1) rest

private instance (i : Fin 7) (lo : ℕ) (ends : List ℕ) : Decidable (Cover i lo ends) := by
  induction ends generalizing lo with
  | nil => change Decidable (lo=2334); infer_instance
  | cons hi rest ih =>
    change Decidable (lo ≤ hi ∧ hi ≤ 2333 ∧ Positive i lo hi ∧ Cover i (hi+1) rest)
    letI := ih (hi+1)
    infer_instance

private theorem covered (i : Fin 7) {ends : List ℕ} {lo h : ℕ}
    (cert : Cover i lo ends) (lower : lo ≤ h) (upper : h ≤ 2333) :
    ∃ a b, a ≤ h ∧ h ≤ b ∧ b ≤ 2333 ∧ Positive i a b := by
  induction ends generalizing lo with
  | nil => change lo=2334 at cert; omega
  | cons hi rest ih =>
    obtain ⟨_, bound, receipt, rest⟩ := cert
    by_cases small : h ≤ hi
    · exact ⟨lo,hi,lower,small,bound,receipt⟩
    · exact ih rest (by omega)

private theorem checked (i : Fin 7) : Cover i 2329 (ends i) := by
  fin_cases i <;> decide +kernel

private theorem surplus (i : Fin 7) {h : ℕ} (lo : 2329 ≤ h) (hi : h ≤ 2333) :
    rectDebit h (bank i).nodeRows (bank i).poleMoment (box i) +
      ∑ W ∈ range (top i h), debitAt (bank i).shape h (top i h) W (a i) 1
        (weight i) (slots i) <
      area (box i) * shapeSum (bank i).shape (fun q j => top i h+j-q*(131071-h)) := by
  obtain ⟨a,b,lower,upper,endpoint,cert⟩ := covered i (checked i) lo hi
  have maxJ : (bank i).shape.J ≤ 900 := by fin_cases i <;> decide
  have narrow : (bank i).shape.J < 131071-b := by omega
  have pos := HelperWindowIntervals.positive (bank i).shape 179720 (reserve i) a b h
    (Checkpoint.NeckGraphAxes.a i) 1 (weight i) (bank i).shape.J
    (area (box i)) (box i 0+box i 1+2) (bank i).nodeRows (bank i).poleMoment
    (slots i) (by omega) lower upper narrow
    (fun k hk => Or.inr (Or.inr (by simpa using hk)))
    cert
  simpa only [rectDebit, Nat.mul_assoc] using pos

private theorem bound_bank {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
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
      weight i = (131071-2333)*a i-1 := by rw [weight, Nat.mul_comm]
      _ ≤ (131071-h)*a i-1 := Nat.sub_le_sub_right monotoneWidth _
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
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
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
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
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
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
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
end Checkpoint.NeckGraphAxes
