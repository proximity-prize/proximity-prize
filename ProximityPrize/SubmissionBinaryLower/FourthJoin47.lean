-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.Z45SimpleExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthFixP047
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthFixP047
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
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

theorem Twin.deriv_zero {S : KerD45Syzygy D} (f : Twin S) (small : (tags47 D).card≤179966) :
    f.C0.derivative=0 := by
  by_contra nz
  exact f.endContradiction (algebraMap K (AlgebraicClosure K)) small nz
    (f.HK nz) (f.KC nz) (f.WZ nz)

theorem form47 (D : KerD45Data)
    (sh : 1000*cost D+1310*(D.n0+D.n1) ≤ 299825000+1195*D.n3)
    (plane : cost D + 2*(D.n0+D.n1)<469000) (small : (tags47 D).card≤179966) :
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

theorem native47 {u₀ u₁ : I→K} {q : ℕ} {f : B6402HardFactor.Model u₀ u₁ q}
    (charge : B6407LabelAlphabet.charge f < 179967)
    (short : 1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1) ≤ 299825000+1195*count f.k 3)
    (pl : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 467199)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,d.D.k i≤3) : FourthForm47 d.D := by
  have hc : ∀i, f.k i≤3 := fun i => d.orders ▸ cap i
  have hs := B6407GateOrdinary.same_counts d hc
  apply form47 _ _ _ (tags_small d cap charge)
  · rw [cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
    norm_num [wY];omega
  · rw [cost,d.weight,hs.1,hs.2.1]
    norm_num [wY];omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
