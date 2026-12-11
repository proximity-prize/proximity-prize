import ProximityPrize.SubmissionBinaryLower.ScalarListCore6410
import ProximityPrize.SubmissionBinaryLower.NativeLabelAssembly6407

namespace ProximityPrize.SubmissionBinaryLower.B6412JointBandScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HybridP64 (A)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (cLiftZ evalZContact_cLiftZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly B6410ScalarListHelpers
open scoped Classical

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- A native family payer applies to scalar roots by replicating each root at sufficiently
many seeds. The exceptional seeds removed by retained supply are paid in the block size. -/
theorem scalar_of_native_payment {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (lo : 5242874 ≤ f.WF) (hi : f.WF ≤ 5872020)
    (seed : wYZ 1 f.F ≤ 1902) (ht : mixed 1 f.F ≤ 106 * 1)
    (S : Finset (K[X])) (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (pay : ∀ (labels : Finset K) (Pmap : K → K[X]),
      (∀ z ∈ labels, Pmap z ∈ S) →
      (∀ z ∈ labels, Nonempty (NativeAt f z (Pmap z) (fits u (Pmap z)))) →
      FamilyPayment u (fun _ => 0) 1 labels Pmap (fun z => fits u (Pmap z)) 5299500000500000000) :
    S.card ≤ 5053997040271 := by
  classical
  by_contra hbig
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5053997040272 ≤ S.card by omega)
  let size : ℕ := 5299500001000000001
  have room : T.card * size ≤ Fintype.card K := by rw [hT, BF64.card_ext3]; norm_num [size]
  obtain ⟨B, Pmap, hcard, hinv⟩ := exists_disjoint_blocks T size room
  let labels := T.biUnion B
  let Az := fun z => fits u (Pmap z)
  have memS (z : K) (hz : z ∈ labels) : Pmap z ∈ S := by
    obtain ⟨P, hP, hzP⟩ := Finset.mem_biUnion.mp hz
    rw [hinv P hP z hzP]; exact hTS hP
  obtain ⟨E, hE, native⟩ := retained_supply (Or.inl rfl) f lo hi seed ht labels Pmap Az
    (fun z hz => deg _ (memS z hz))
    (fun z hz => by rw [lift, evalZContact_cLiftZ]; exact roots _ (memS z hz))
    (fun z hz => many _ (memS z hz)) (fun z _ i => by simp [Az, fits])
  let B1 := fun P => B P \ E
  have uniq : T.biUnion B1 = labels \ E := by
    ext z; simp only [B1, labels, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨P, hP, hzP, hzE⟩; exact ⟨⟨P, hP, hzP⟩, hzE⟩
    · rintro ⟨⟨P, hP, hzP⟩, hzE⟩; exact ⟨P, hP, hzP, hzE⟩
  have paid := pay (labels \ E) Pmap (fun z hz => memS z (Finset.mem_sdiff.mp hz).1) native
  rw [← uniq] at paid
  have large (P : K[X]) (hP : P ∈ T) : 5299500000500000000 < (B1 P).card := by
    have hsum : (B P).card ≤ (B1 P).card + E.card := Finset.card_le_card_sdiff_add_card
    have hs := hcard P hP
    unfold size at hs; omega
  have budget : 5299500000500000000 < Fintype.card K := by rw [BF64.card_ext3]; norm_num
  have bound := scalar_card_of_family_payment budget T B1 large Pmap
    (fun P hP z hz => hinv P hP z (Finset.mem_sdiff.mp hz).1) Az paid
  omega

#print axioms scalar_of_native_payment
end ProximityPrize.SubmissionBinaryLower.B6412JointBandScalar
