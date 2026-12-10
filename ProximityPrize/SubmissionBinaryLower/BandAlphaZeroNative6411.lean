import ProximityPrize.SubmissionBinaryLower.BandCollarAlpha6411
import ProximityPrize.SubmissionBinaryLower.BandCollarPayment6411
import ProximityPrize.SubmissionBinaryLower.BandAlphaCrossWindowPass6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407GradedShear B6407ScaledShearPullback B6407TerminalResultant B6407ExteriorNative
open B6407MixedTotal (three)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count same_counts)
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option autoImplicit false
set_option maxHeartbeats 2750000

theorem payment_of_alpha_zero_window {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, G_val f.WF f.k (Az z)<21790)
    {z : K} (hz : z∈S) (d : NativeAt f z (P z) (Az z))
    (cap : ∀ i, f.k i≤3) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    {s : KerD45Syzygy d.D} {p Q : K[X]} {R T : FractionRing K[X]} (A : NativeAlphaData s p Q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (middle : d.D.gj 1≠0) (cross : A.P=0)
    (high : 271390≤(d.D.W_F:ℤ)-5242874+2*d.D.n0+d.D.n1-d.D.n3)
    (low : d.D.n0+d.D.n1≤8000) (top : d.D.W_F≤5517600)
    (charge : B6407H16Total.nativeExceptional d.D+3*d.D.n3≤44420) :
    FamilyPayment u₀ u₁ q S P Az (114000000000000000*q) := by
  classical
  have part := d.D.n_sum_eq_N
  change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at part
  have hasse : 7*d.D.W_F+2097152+8<8*(d.D.n2+d.D.n3)+23*wY := by
    change 7*d.D.W_F+2097152+8<8*(d.D.n2+d.D.n3)+23*1048575
    omega
  have tax := alpha_cross_zero_denominator A B cross middle hasse
  rw [nativeExceptionalTwoSites_fibre,stable] at tax
  change 3*(den.natDegree:ℤ)≤(d.D.W_F:ℤ)-5242874+
    2*(B6407H16Total.nativeExceptional d.D+d.D.n0+d.D.n1+d.D.n3:ℕ)+
    2*((G_val d.D.W_F d.D.k d.D.Az).toNat:ℤ) at tax
  have gap' : G_val d.D.W_F d.D.k d.D.Az<21790 := by
    simpa only [d.weight,d.orders,d.fitSet] using (gap z hz)
  have base := window.lower
  rw [←d.weight] at base
  have fp := pass_of_cross_zero_window hq (wf:=d.D.W_F) (n₀:=d.D.n0) (n₁:=d.D.n1)
    (n₃:=d.D.n3) (e:=B6407H16Total.nativeExceptional d.D) (tau:=den.natDegree) (g:=(G_val d.D.W_F d.D.k d.D.Az).toNat)
    (by exact_mod_cast base) (by exact_mod_cast top) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by exact_mod_cast charge) high (by exact_mod_cast low) (by push_cast at tax; omega)
  obtain ⟨c0,c1,_,c3⟩ := same_counts d cap
  have n3 : (three f).card≤14806 := by
    change count f.k 3≤14806
    omega
  have hfi : (B6407BetaMarked.finiteOnes f false).card=0 := by simp [B6407BetaMarked.finiteOnes]
  rw [d.weight,c0,c1,c3,←B6407H16Total.exceptional_eq_native d] at fp
  have ht : B6402MixedDegree.mixed q f.F≤106*q := by have := window.height; omega
  apply B6411BandCollarShear.payment_of_native_surplus (marks:=false) hq f window den red cap
    (d.weight ▸ top) n3 (by omega) S P Az native gap
  apply B6411BandCollarShear.surplus_of_affine hq f window.lower ht cap den red
  simpa only [B6411BandCollarShear.AffinePassFor,hfi,Nat.cast_zero] using fp

end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
