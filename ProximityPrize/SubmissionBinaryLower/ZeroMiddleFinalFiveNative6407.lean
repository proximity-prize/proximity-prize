import ProximityPrize.SubmissionBinaryLower.ZeroMiddleFinalFiveSupply6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridNativeAffine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6407GradedShear B6407MixedTotal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem alphabet_to_model {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤89241) :
    (ex1 f).card+2*(ex2 f).card+6*(three f).card≤89241 := by
  have h1 : (ex1 f).card=finiteOnes d.D := by
    have b : B6407BetaMarked.finiteOnes f=ex1 f := by simp only [B6407BetaMarked.finiteOnes,ex1,ite_true]
    exact (congrArg Finset.card (b.symm.trans (native_representative_marker_sites d).1.symm))
  have h2 : (ex2 f).card=exceptional d.D := by
    have c4 := (class_counts f cap).2.2.2.2.1
    have eqEx := B6407H16Total.exceptional_eq_native d
    have e2eq : ex2 f=classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := cap i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass,h,e]
    rw [e2eq]
    exact c4.trans eqEx
  have h3 : (three f).card=d.D.n3 := by
    change B6407GateOrdinary.count f.k 3=d.D.n3
    exact (B6407GateOrdinary.same_counts d cap).2.2.2.symm
  rw [h1,h2,h3]
  exact alphabet

private theorem hi_gap_bound {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z z₀ : K} {P P₀ : K[X]} {Az Az₀ : Finset I}
    (d : NativeAt f z P Az) (d₀ : NativeAt f z₀ P₀ Az₀)
    (cap : ∀ i, f.k i ≤ 3) (hhi : 11500 < G_val f.WF f.k Az₀) :
    (5506159 : ℚ) ≤ (d.D.W_F : ℚ) + 4 * d.D.n0 + 2 * d.D.n1 := by
  have hg : G_val d₀.D.W_F d₀.D.k d₀.D.Az = G_val f.WF f.k Az₀ := by
    rw [d₀.weight, d₀.orders, d₀.fitSet]
  rw [← hg, gap_native] at hhi
  have hcard : 1482028 ≤ d₀.D.a0 + d₀.D.a1 + d₀.D.a2 + d₀.D.a3 := by
    rw [d₀.D.a_sum_eq_card]; exact d₀.D.hAz_card
  have hle := d₀.D.a_le_n
  have hw : d₀.D.W_F = d.D.W_F := d₀.weight.trans d.weight.symm
  have hn0 : d₀.D.n0 = d.D.n0 :=
    (B6407GateOrdinary.same_counts d₀ cap).1.trans (B6407GateOrdinary.same_counts d cap).1.symm
  have hn1 : d₀.D.n1 = d.D.n1 :=
    (B6407GateOrdinary.same_counts d₀ cap).2.1.trans (B6407GateOrdinary.same_counts d cap).2.1.symm
  have hZ : (5506159 : ℤ) ≤ (d.D.W_F : ℤ) + 4 * d.D.n0 + 2 * d.D.n1 := by omega
  exact_mod_cast hZ

/-- The clean zero-middle representative pays by the P64 hybrid ticket.
Case-splits on whether some `z₀ ∈ S` has gap `> 11500` so each branch uses a single ticket. -/
theorem payment_of_middle_zero {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<23000)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤31829)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤89241)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  let a := nativeProfile d den.natDegree
  have k (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
  have mzero := d.generic_middle_zero clean mid
  have hwf : (a.wf : ℚ) = (d.D.W_F : ℚ) := by simp [a, nativeProfile]
  have htau : (a.tau : ℚ) = (tax d.D : ℚ) := by simp [a, nativeProfile, stable]
  have hn0 : (a.n0 : ℚ) = (d.D.n0 : ℚ) := by simp [a, nativeProfile]
  have hn1 : (a.n1 : ℚ) = (d.D.n1 : ℚ) := by simp [a, nativeProfile]
  have hn3 : (a.n3 : ℚ) = (d.D.n3 : ℚ) := by simp [a, nativeProfile]
  have he2 : (a.e2 : ℚ) = (exceptional d.D : ℚ) := by simp [a, nativeProfile, exceptional]
  by_cases hhi : ∃ z₀ ∈ S, 11500 < G_val f.WF f.k (Az z₀)
  · by_cases pass16 : LowerPass true a
    · exact plan16_payment hq f window mzero den red k hi (alphabet_to_model d k alphabet) S P Az native gap
        (surplus_of_lower true hq f window d k den red pass16)
    · obtain ⟨z₀, hz₀, hgt⟩ := hhi
      obtain ⟨d₀⟩ := native z₀ hz₀
      obtain ⟨w, rem⟩ := remaining_of_middle_zero d window low s mid unpaid
      have hgap : (5506159 : ℚ) ≤ (d.D.W_F : ℚ) + 4 * d.D.n0 + 2 * d.D.n1 :=
        hi_gap_bound d d₀ k hgt
      have two := fail16 a pass16
      rw [hwf, htau, hn0, hn1, hn3, he2] at two
      exact (impossible_of_witness_hi d window low geom mid s w rem tangent alphabet hgap two).elim
  · have gap13 : ∀ z' ∈ S, G_val f.WF f.k (Az z') ≤ 11500 := by
      intro z' hz'
      by_contra hlt
      exact hhi ⟨z', hz', by omega⟩
    by_cases pass13 : LowerPass false a
    · exact plan13_payment hq f window mzero den red k hi (alphabet_to_model d k alphabet) S P Az native gap13
        (surplus_of_lower false hq f window d k den red pass13)
    · obtain ⟨w, rem⟩ := remaining_of_middle_zero d window low s mid unpaid
      have one := fail13 a pass13
      rw [hwf, htau, hn0, hn1, hn3, he2] at one
      exact (impossible_of_witness_low d window low geom mid s w rem tangent alphabet one).elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
