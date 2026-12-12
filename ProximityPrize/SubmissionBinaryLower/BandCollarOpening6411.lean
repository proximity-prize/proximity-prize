import ProximityPrize.SubmissionBinaryLower.BandCollarDensity6411
import ProximityPrize.SubmissionBinaryLower.BandHighFitPrice6411
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarOpening
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HybridP64 (A)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407NativeLabelAssembly B6407StationaryQuartic B6407SpatialStationary B6407SmallGateOrdinary
open B6407GateOrdinary B6407Table4Common
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

theorem outside {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (Az : Finset I)
    (many : A≤Az.card) (gap : 20972≤G_val f.WF f.k Az) : B6407UniformProtocol.Outside f := by
  rintro ⟨weight, uniform⟩
  unfold G_val at gap
  have h3 : (Az.filter fun i => 3≤f.k i)=∅ := by ext i; simp [uniform]
  have h2 : (Az.filter fun i => f.k i=2)=Az := by ext i; simp [uniform]
  have h1 : (Az.filter fun i => f.k i=1)=∅ := by ext i; simp [uniform]
  have h0 : (Az.filter fun i => f.k i=0)=∅ := by ext i; simp [uniform]
  rw [weight,h0,h1,h2,h3] at gap
  norm_num [wY] at gap
  change 1481386≤Az.card at many; omega

private theorem geom_det (wf n0 n1 n2 n3 : ℕ)
    (lo : 5397001≤wf) (part : 2097152=n0+n1+n2+n3)
    (corr : 7*wf+8*(n0+n1)<38797281+8*n3) (_plane : wf-5242874+2*(n0+n1)<350000) :
    3*wf-8*1048575+1<2*(n2*2+n3*5) := by
  have h1 : 8*1048575 ≤ 3*wf := by linarith
  zify [h1] at part corr ⊢
  linarith

private theorem geom_fourth (wf n0 n1 n2 n3 : ℕ)
    (part : 2097152=n0+n1+n2+n3) (corr : 7*wf+8*(n0+n1)<38797281+8*n3) :
    7*wf+2097152+8<8*(n2+2*n3)+23*1048575 := by
  zify at part corr ⊢
  linarith

theorem geometry {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5397001≤f.WF) (hi : f.WF≤5535838) (pair : count f.k 0+count f.k 1≤97035)
    (corr : 7*f.WF+8*(count f.k 0+count f.k 1)<38797281+8*count f.k 3)
    (plane : f.WF-5242874+2*(count f.k 0+count f.k 1)<350000) :
    Geometry f ∧ DerivativeGate f ∧ f.WF-5242874+2*(count f.k 0+count f.k 1)<397000 := by
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have part := sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
  have ds := determinant_sum f.k cap
  refine ⟨⟨?_,?_,by omega,by omega,by omega,by omega⟩,?_,by omega⟩
  · unfold DeterminantGate; rw [ds, show wY = 1048575 from rfl]; exact geom_det _ _ _ _ _ lo part corr plane
  · unfold FourthGate; rw [show wY = 1048575 from rfl]; exact geom_fourth _ _ _ _ _ part corr
  · unfold DerivativeGate; omega

theorem paid_or_geometric_representative {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lo : 5397001≤f.WF) (hi : f.WF≤5535838)
    (seed : wYZ q f.F≤1902) (ht : mixed q f.F<40*q) (charge : B6407LabelAlphabet.charge f<75002)
    (pair : count f.k 0+count f.k 1≤97035)
    (corr : 7*f.WF+8*(count f.k 0+count f.k 1)<38797281+8*count f.k 3)
    (plane : f.WF-5242874+2*(count f.k 0+count f.k 1)<350000)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (fit : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤34999) :
    FamilyPayment u₀ u₁ q S P Az (130000000000000000*q) ∨
      (ResidualWindow f ∧ Geometry f ∧ DerivativeGate f ∧
       f.WF-5242874+2*(count f.k 0+count f.k 1)<397000 ∧
       (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) ∧
       ∃ z, z∈S ∧ Nonempty (NativeAt f z (P z) (Az z)) ∧ (Az z).card<1483000) := by
  classical
  by_cases anylow : ∃ z, z∈S ∧ (Az z).card<1483000
  · obtain ⟨z,hz,hfit⟩ := anylow
    by_cases stat : Stationary f
    · by_cases spatial : SpatialStationary f
      · exact Or.inl (B6411BandSpatial.payment hq f (by omega) (by omega) seed spatial S P Az
          deg many fit (fun i h => (gap i h).2))
      · obtain ⟨g,d,p⟩ := geometry f lo hi pair corr plane
        exact Or.inr ⟨⟨by omega,by omega,by omega,seed,ht,
          outside f (Az z) (many z hz) (gap z hz).1,stat,spatial,charge⟩,g,d,p,
          fun i h => B6411BandCollarDensity.dense _ _ _ pair (many i h) hi plane,z,hz,native z hz,hfit⟩
    · exact Or.inl (B6411BandCollarDensity.nonstationary_payment hq f (by omega) hi seed stat pair plane S P Az deg many fit)
  · have high (z : K) (hz : z∈S) : 1483000≤(Az z).card := Nat.le_of_not_gt fun h => anylow ⟨z,hz,h⟩
    obtain ⟨E,n,parts,cost,sub,cov,tickets,tot⟩ := B6411HighFitPrice.payment hq S P Az deg high fit
    exact Or.inl ⟨E,n,parts,cost,sub,cov,tickets,by omega⟩
end ProximityPrize.SubmissionBinaryLower.B6411BandCollarOpening
