import ProximityPrize.SubmissionBinaryLower.ReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6402MixedDegree ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- The common divisor persists through all exceptional and unseen labels. Each native logarithmic
degree and the fixed rational receiver denominator spend against the same leading degree. -/
theorem native_receiver_global6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)<S.card)
    (many : mixed q f.F + (f.WF-5242874)/3 < S.card) :
    ∃ (recv : ↥S → K[X]) (d u v : L[X]), d≠0 ∧ 3*d.natDegree≤f.WF-5242874 ∧
      (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
         (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
      (∀ z : ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
          d*(recv z).map jK) ∧
      (∀ t : K, d^3∣((((f.F.coeff 1).coeff 4).map (evalRingHom t)).map jK)) ∧
      ∀ (t:K) (p:K[X]) (A:Finset I) (nt:NativeAt f t p A),
          2*d.natDegree + (B6407ScaledShearPullback.denominator (nt.D.gj 2)).natDegree ≤ (nt.D.gj 2).natDegree := by
  classical
  obtain ⟨b,d,u,v,E,dn,cap,exc,fit,rep,div⟩ :=
    native_receiver_pencil_third6411 hq S P Az native h₀ h₁ sep low geom clean mid large
  let G : Finset K := ((Finset.univ : Finset (↥S)) \ E).image Subtype.val
  have gcard : G.card=S.card-E.card := by
    rw [show G = ((Finset.univ : Finset (↥S)) \ E).image Subtype.val from rfl,
      Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_coe]
  have room : mixed q f.F<G.card := by rw [gcard]; omega
  have good (z:K) (hz:z∈G) :
      d^3 ∣ ((((f.F.coeff 1).coeff 4).map (evalRingHom z)).map jK) := by
    obtain ⟨s,hs,rs⟩ := Finset.mem_image.mp hz
    subst z
    rw [←(native s.val s.property).leading_specialization]
    exact div s (Finset.mem_sdiff.mp hs).2
  have allDiv (z:K) := divisor_interpolate jK ((f.F.coeff 1).coeff 4) (d^3) G
    (fun n => (coefficient_mixed_height f.F q _ 1 4 n le_rfl).trans_lt room) good z
  refine ⟨b,d,u,v,dn,cap,fit,rep,allDiv,?_⟩
  intro t p A nt
  apply cubic_den_log_budget jK (nt.D.gj 2) nt.D.g2_ne_zero
  rw [nt.leading_specialization]
  exact allDiv t

#print axioms native_receiver_global6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
