import ProximityPrize.SubmissionBinaryLower.BandFullPureNative6411
import ProximityPrize.SubmissionBinaryLower.BandFullPayment6411
import ProximityPrize.SubmissionBinaryLower.BandCollarAlpha6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
set_option maxHeartbeats 4000000
theorem pass_of_cross_tax_full {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5517295)
    (z0 : 0≤n₀) (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (zt : 0≤tau)
    (gl : 20972≤g) (gu : g≤26999) (charge : e+3*n₃≤44420)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (mid : mid0 wf n₀ n₁ n₃ e≤0 ∨ mid1 wf n₀ n₁ n₃ e≤0 ∨ mid2 wf n₀ n₁ n₃ e≤0 ∨ mid3 wf n₀ n₁ n₃ e≤0)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    (tax : 3*tau≤wf-5242874+2*(e+n₀+n₁+n₃)+2*g) :
    B6411FullBandShear.AffinePass q (wf-5242874) n₀ n₁ n₃ e 0 tau := by
  by_contra fail
  rw [B6411FullBandShear.affine_failure q hq] at fail
  rcases hq with rfl|rfl <;> rcases fail with f|f|f|f|f
  all_goals norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
  all_goals rcases mid with h|h|h|h <;> rcases upper with k|k|k|k
  all_goals simp only [mid0,mid1,mid2,mid3,upper0,upper1,upper2,upper3] at h k
  all_goals linarith only [wflo,wfhi,z0,z1,z3,ze,zt,gl,gu,charge,fit,h,k,tax,f]

end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandShear


open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407NativeLabelAssembly B6407GradedShear
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open B6407BetaMarked (finiteOnes)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem payment_of_cross_tax {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 14806)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<27000)
    {wf n₀ n₁ n₃ e tau g : ℤ}
    (hw : wf=(f.WF:ℤ)) (h0 : n₀=(B6407GateOrdinary.count f.k 0:ℤ))
    (h1 : n₁=(B6407GateOrdinary.count f.k 1:ℤ))
    (h3 : n₃=(B6407GateOrdinary.count f.k 3:ℤ))
    (he : e=(B6407H16Total.exceptionalCount f:ℤ)) (htax : tau=(den.natDegree:ℤ))
    (wflo : 5454043≤wf) (wfhi : wf≤5517295)
    (gl : 20972≤g) (gu : g≤26999) (charge : e+3*n₃≤44420)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (mid : B6411BandCollar.mid0 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.mid1 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.mid2 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.mid3 wf n₀ n₁ n₃ e≤0)
    (upper : B6411BandCollar.upper0 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.upper1 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.upper2 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.upper3 wf n₀ n₁ n₃ e≤0)
    (tax : 3*tau≤wf-5242874+2*(e+n₀+n₁+n₃)+2*g) :
    FamilyPayment u₀ u₁ q S P Az (114000000000000000*q) := by
  subst wf n₀ n₁ n₃ e tau
  have fp := B6411BandCollar.pass_of_cross_tax_full hq wflo wfhi (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) gl gu charge fit mid upper tax
  have ht : mixed q f.F ≤ 106*q := by have := window.height; omega
  have hfi : (finiteOnes f false).card=0 := by simp [finiteOnes]
  have hwf : f.WF≤5517295 := by omega
  apply payment_of_native_surplus (marks:=false) hq f window den red cap hwf n3
    (by omega) S P Az native gap
  apply surplus_of_affine hq f window.lower ht cap den red
  simpa only [AffinePassFor,hfi,Nat.cast_zero] using fp
end ProximityPrize.SubmissionBinaryLower.B6411FullBandShear
namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407GradedShear B6407ScaledShearPullback B6407ExteriorNative
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count same_counts)
open B6411BandCollar
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2500000

theorem payment_of_cross_zero {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (lo : 5454043≤f.WF) (hi : f.WF≤5517295)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (failMid : ¬∀ up : Bool, 0<B6410Band1Mid.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (failUpper : ¬∀ up : Bool, 0<B6410Band1b.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤26999)
    {z : K} (hz : z∈S) (d : NativeAt f z (P z) (Az z))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    {s : KerD45Syzygy d.D} {p Q : K[X]} {R T : FractionRing K[X]}
    (A : NativeAlphaData s p Q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu B6401Params.Ndom A.layer.next A.Q)
    (middle : d.D.gj 1≠0) (cross : A.P=0) :
    FamilyPayment u₀ u₁ q S P Az (114000000000000000*q) := by
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  obtain ⟨c0,c1,c2,c3⟩ := same_counts d cap
  have f4 := geom.fourth
  unfold B6407GateOrdinary.FourthGate at f4
  have gate : 7*d.D.W_F+2097152+8<8*(d.D.n2+d.D.n3)+23*wY := by simpa only [d.weight,c2,c3] using f4
  have tax := alpha_cross_zero_denominator A B cross middle gate
  rw [nativeExceptionalTwoSites_fibre,stable] at tax
  change 3*(den.natDegree:ℤ)≤(d.D.W_F:ℤ)-5242874+
    2*(B6407H16Total.nativeExceptional d.D+d.D.n0+d.D.n1+d.D.n3:ℕ)+
    2*((G_val d.D.W_F d.D.k d.D.Az).toNat:ℤ) at tax
  rw [d.weight,c0,c1,c3,←B6407H16Total.exceptional_eq_native d,d.orders,d.fitSet] at tax
  have gp := (gap z hz).1
  rw [Int.toNat_of_nonneg (by omega)] at tax
  push_cast at tax
  have e := equals_exceptions f
  have nforced : (B6407LabelAlphabet.forced f).card=count f.k 3 := rfl
  have n3eq : (three f).card=count f.k 3 := rfl
  have budget := window.charge
  unfold B6407LabelAlphabet.charge at budget
  rw [nforced] at budget
  have cap3 : (three f).card≤14806 := by rw [n3eq]; omega
  have charge : (B6407H16Total.exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤44420 := by omega
  have a := d.D.a_sum_eq_card
  have n := d.D.hAz_card
  have paid3 := B6407GateOrdinary.forced_a3 d cap
  have g := gap_native d.D
  rw [d.weight,d.orders,d.fitSet] at g
  obtain ⟨a0,a1,_,_⟩ := d.D.a_le_n
  rw [c0] at a0; rw [c1] at a1; rw [c3] at paid3
  push_cast at g; change 1482028≤d.D.Az.card at n
  have fit : 3*1482028+1048574+G_val f.WF f.k (Az z)-(f.WF:ℤ)≤4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ) := by omega
  rw [←e] at failMid failUpper
  exact B6411FullBandShear.payment_of_cross_tax hq f window den red cap cap3 S P Az native
    (fun u h => by have := (gap u h).2; omega) rfl rfl rfl rfl rfl rfl
    (by exact_mod_cast lo) (by exact_mod_cast hi) (gap z hz).1 (gap z hz).2 charge fit
    (mid_failure q hq _ _ _ _ _ failMid) (upper_failure q hq _ _ _ _ _ failUpper) tax

#print axioms payment_of_cross_zero
end ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
