import ProximityPrize.SubmissionBinaryLower.BandSpatialPayment6411
import ProximityPrize.SubmissionBinaryLower.GateOrdinaryLabels6407

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarDensity
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HybridP64 (A)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407NativeLabelAssembly B6407StationaryQuartic B6407QuarticResidue B6407Density BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem dense (k : I → ℕ) (T : Finset I) (W : ℕ)
    (pair : B6407GateOrdinary.count k 0+B6407GateOrdinary.count k 1≤97035)
    (many : A≤T.card) (weight : W≤5535838) (plane : W-5242874+2*(B6407GateOrdinary.count k 0+B6407GateOrdinary.count k 1)<350000) :
    2*(W:ℤ)-6*wY+2<density k T := by
  classical
  let ac := BinaryLargeGap.fittedCount k T
  let nc := B6402OrderProfile.count k
  have splitA := BinaryLargeGap.weighted_partition k T (fun _ => (1:ℤ))
  have splitN := BinaryLargeGap.weighted_partition k Finset.univ (fun _ => (1:ℤ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at splitA splitN
  change (T.card:ℤ)=(ac 0:ℤ)+ac 1+ac 2+ac 3 at splitA
  change (2097152:ℤ)=(nc 0:ℤ)+nc 1+nc 2+nc 3 at splitN
  have alc (j : ℕ) : ac j≤nc j :=
    Finset.card_le_card (Finset.filter_subset_filter (fun i => min (k i) 3=j) (Finset.subset_univ T))
  have eqc {j : ℕ} (small : j<3) : nc j=B6407GateOrdinary.count k j := by
    unfold nc B6402OrderProfile.count B6407GateOrdinary.count
    apply congrArg Finset.card; ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; omega
  rw [←eqc (j:=0) (by decide), ←eqc (j:=1) (by decide)] at pair plane
  change 1481386≤T.card at many
  change 2*(W:ℤ)-6*1048575+2 < (ac 1:ℤ)+2*ac 2+4*ac 3+nc 2+2*nc 3
  have := alc 0; have := alc 1; omega

theorem nonstationary_payment {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5535838) (seed : wYZ q f.F≤1902)
    (stat : ¬ Stationary f) (pair : B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1≤97035)
    (plane : f.WF-5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1)<350000)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (fit : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    FamilyPayment u₀ u₁ q S P Az (130000000000000000*q) := by
  classical
  unfold Stationary at stat
  push Not at stat
  obtain ⟨r,s,ne⟩ := stat
  let G := minor (2*q) r s (f.F.coeff 1)
  have roots (z : K) (hz : z∈S) : triEval G z (P z)=0 := by
    by_contra hne
    exact (not_le_of_gt (dense f.k (Az z) f.WF pair (many z hz) hi plane))
      (mild_of_nonzero f lo r s z (P z) (Az z) (deg z hz) (fit z hz) hne)
  have height : ∀ j i,((G.coeff j).coeff i).natDegree≤3804 :=
    minor_seed (2*q) r s (f.F.coeff 1) 1902 (natDegree_Z_le_of_wYZ seed 1)
  let b := 130000000000000000*q
  have price : max (3804:ℚ) (B6407HybridP64.arklibBoundPowQ q 2 3804)≤(b:ℕ) := by
    rcases hq with rfl|rfl <;> decide +kernel
  have t : SliceTicket u₀ u₁ q S P Az b := SliceTicket.ordinary G 2 3804 ne (minor_degree _ _ _ _) height roots price
  refine ⟨∅,1,fun _ => S,fun _ => b,fun _ => Finset.Subset.rfl,?_, fun _ => t,?_⟩
  · intro z hz; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · simp [b]
end ProximityPrize.SubmissionBinaryLower.B6411BandCollarDensity
