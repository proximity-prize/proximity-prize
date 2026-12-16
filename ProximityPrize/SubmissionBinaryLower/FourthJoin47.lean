-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthFixP047
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthFixP047
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



open B6407NativeLabelAssembly
open B6407GateOrdinary (count)
attribute [local irreducible] Ndom

theorem Twin.deriv_zero {S : KerD45Syzygy D} (f : Twin S) (small : (tags47 D).card≤120000) :
    f.C0.derivative=0 := by
  by_contra nz
  exact f.endContradiction (algebraMap K (AlgebraicClosure K)) small nz
    (f.HK nz) (f.KC nz) (f.WZ nz)

theorem form47 (D : KerD45Data)
    (sh : 1000*cost D+1310*(D.n0+D.n1) ≤ 301115000+1195*D.n3)
    (plane : cost D + 2*(D.n0+D.n1)<471100) (small : 2097163+11*D.n3 ≤ 7*cost D+8*(D.n0+D.n1) → 23500*(tags47 D).card + 925400*cost D + 1208000*(D.n0+D.n1) ≤ 278850000000+1135000*D.n3) :
    FourthForm47 D := by
  intro S
  by_cases gate : FourthGate47 S
  · exact Or.inl gate
  obtain ⟨κ,kd,mh⟩ := locator_operator_coefficient
  have pass : OpSite S κ=0 → FourthGate47 S := fun h => ⟨κ,kd,mh,h⟩
  by_cases p0 : S.P0=0
  · exact Or.inl (pass (op_zero_p0 S p0 κ sh plane small mh kd))
  by_cases mid : D.gj 1=0
  · exact Or.inl (pass (middle_zero_opSite S κ mid plane mh kd))
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots mid plane
  by_cases hn : OpSite S κ=0
  · exact Or.inl (pass hn)
  obtain ⟨f⟩ := twin47 S p q r κ p0 p2 q2 r2 mid qn sh mh kd hn
  refine Or.inr ⟨p0,?_,mid,gate⟩
  intro sq
  unfold FourthSquare47 at sq
  have coeff : Ndom.coeff 1=f.μ := by
    have d := congrArg (fun p : K[X] => p.coeff 0) f.md
    simpa [coeff_derivative] using d
  rw [coeff,←f.q2] at sq
  have eq : (f.q*loc (low D))^2=C f.μ*D.gj 2*f.m := by
    apply mul_left_cancel₀ ndomN
    linear_combination -(loc (low D))^2*sq+C f.μ*D.gj 2*f.mm
  have kill : Ndom*f.g^2=0 := by linear_combination eq-f.qq
  exact mul_ne_zero ndomN (pow_ne_zero _ f.gn) kill

open B6407H16Total (exceptionalCount)
open B6407MixedTotal (regular)
theorem tags_tight48 {u₀ u₁ : I→ K} {q : ℕ} {f : B6402HardFactor.Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,d.D.k i≤3) :
    (tags47 d.D).card ≤ exceptionalCount f + count f.k 3 := by
  have sub : tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f := by
    intro i hi
    obtain ⟨hb,ha⟩ := (Finset.mem_filter.mp hi).2
    have hc := cap i
    by_cases h : d.D.k i=2
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
      exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
        (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←d.orders];omega⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (B6407LabelFibre.exceptional f)
  have e : B.filter (B6407LabelFibre.exceptional f) = B6407LabelAlphabet.exceptions f := by
    unfold B B6407LabelAlphabet.exceptions
    rw [Finset.filter_filter]
  have r : B.filter (fun i => ¬ B6407LabelFibre.exceptional f i) = regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  rw [e,r] at eq
  have he : exceptionalCount f = B.card - (regular f).card := rfl
  change (tags47 d.D).card ≤ (B6407LabelAlphabet.exceptions f).card + count f.k 3 at this
  omega

theorem native47 {u₀ u₁ : I→ K} {q : ℕ} {f : B6402HardFactor.Model u₀ u₁ q}
    (charge : B6407LabelAlphabet.charge f < 187257)
    (short : 1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1) ≤ 301115000+1195*count f.k 3)
    (pl : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099)
    (save : 2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
      23500*(exceptionalCount f + count f.k 3)+925400*(f.WF-5242874)+1208000*(count f.k 0+count f.k 1) ≤ 278850000000+1135000*count f.k 3)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,d.D.k i≤3) : FourthForm47 d.D := by
  have hc : ∀i, f.k i≤3 := fun i => d.orders ▸ cap i
  have hs := B6407GateOrdinary.same_counts d hc
  refine form47 _ ?_ ?_ ?_
  · rw [cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
    norm_num [wY];omega
  · rw [cost,d.weight,hs.1,hs.2.1]
    norm_num [wY];omega
  · intro j
    have tg:=tags_tight48 d cap
    rw [cost,d.weight,hs.1,hs.2.1,hs.2.2.2] at j ⊢
    norm_num [wY] at j ⊢
    specialize save (by omega)
    omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
