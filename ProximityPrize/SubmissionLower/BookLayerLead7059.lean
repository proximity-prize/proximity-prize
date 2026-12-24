import ProximityPrize.SubmissionLower.BookLayerEdge7059
import ProximityPrize.SubmissionLower.Anchor25QCodimOrd
import ProximityPrize.SubmissionLower.BookLayerForce7059

set_option autoImplicit false
set_option Elab.async false

section LayerLead7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

def multi (b : Polynomial L) (r : ℕ) : Slice :=
 ∑ l ∈ range (r+1), MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)

lemma multi_eq (b : Polynomial L) (hr : b.natDegree ≤ r) :
    embedL4 (multi b r) = MvPolynomial.C (algebraMap (Polynomial L) BaseField b) := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
  unfold multi
  rw [map_sum]
  conv => rhs; rw [hh, map_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Koala7000.FloorBeforeFrob.embedL4_monomial,Polynomial.C_mul_X_pow_eq_monomial]
  simp [MvPolynomial.monomial_zero']

lemma part_add (x : Index) (a : ℕ) (hl : l ≤ r) :
    part x (a+r) = part x (a+(r-l)) + Finsupp.single 3 l := by
  unfold part
  conv => rhs; rw [add_assoc, ←Finsupp.single_add, show a+(r-l)+l=a+r by omega]

lemma high_eq (x : Index) (a : ℕ) (u : Tag) (b : Polynomial L) (r : ℕ)
    (hn : ∀ t : ℕ, a < t → coeffAt2 P x t u = 0) :
    (zvCoeff4 P (u 0) (u 1) * multi b r).coeff (part x (a+r)) =
      b.coeff r * coeffAt2 P x a u := by
  rw [multi, mul_sum, MvPolynomial.coeff_sum]
  rw [sum_eq_single_of_mem r (by simp)]
  · rw [part_add x a (le_refl r), MvPolynomial.coeff_mul_monomial,read,
        Nat.sub_self, Nat.add_zero,mul_comm]
  · intro l hl hd
    replace hl := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [part_add x a hl, MvPolynomial.coeff_mul_monomial,read, hn _ (by omega), zero_mul]

lemma read_sum (T : Finset ι) (c : ι → L) (f : ι → Source2) (x : Index) (a : ℕ) (u : Tag) :
    coeffAt2 (∑ i ∈ T, c i • f i) x a u = ∑ i ∈ T, c i * coeffAt2 (f i) x a u := by
  induction T using Finset.induction_on with
  | empty => simp [Koala6971.Order2.coeffAt2_zero]
  | insert i s h ih =>
    rw [sum_insert h,sum_insert h,Koala6971.Order2.coeffAt2_add,
      Koala6971.Order2.coeffAt2_smul,ih]

end
end Koala7054.Layer

end LayerLead7059

section LayerTop7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

variable [Fintype ι] {f : ι → Source2}

lemma relation (hf : ∀ i, f i ∈ Amb D w A k (W+1)) (b : ι → Polynomial L)
    (hb : ∀ i, (b i).natDegree ≤ r)
    (hz : ∀ j ≤ A, ∑ i, algebraMap (Polynomial L) BaseField (b i) • col (f i) j = 0) :
    (∑ i, (b i).coeff r • f i) ∈ Amb D w A k W := by
  intro x a u hn
  rw [read_sum]
  by_cases hc : ∀ i, coeffAt2 (f i) x a u = 0
  · simp [hc]
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨ha,hj,he⟩ := tag_right (hf i) hi hn
  have hu : ∀ i t, a < t → coeffAt2 (f i) x t u = 0 := by
    intro i t h
    apply hf i
    intro hq
    have hv := hq.2.2
    omega
  have hz' : ∑ i, zvCoeff4 (f i) (u 0) (u 1) * multi (b i) r = 0 := by
    apply embedL4_injective
    rw [map_sum, map_zero embedL4, ←hz _ ha]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, multi_eq _ (hb i), hj, col, zCoeff_coeff_sourceToPoly5,
        MvPolynomial.smul_eq_C_mul, mul_comm]
  have hn' := congrArg (fun q : Slice => q.coeff (part x (a+r))) hz'
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hn'
  refine Eq.trans ?_ hn'
  exact sum_congr rfl fun i _ => (high_eq x a u (b i) r (hu i)).symm

lemma free_col (hf : ∀ i, f i ∈ Amb D w A k (W+1))
    (ht : ∀ c : ι → L, (∑ i, c i • f i) ∈ Amb D w A k W → ∀ i, c i = 0) :
    LinearIndependent BaseField (fun i j => col (f i) (j : Fin (A+1))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  by_contra hk
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial L)) c
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS,Algebra.smul_def] at hd
  choose b hb using hd
  have hd0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hbk : b k ≠ 0 := by
    intro h
    have h' := hb k
    rw [h,map_zero] at h'
    exact mul_ne_zero hd0 hk h'.symm
  let S := univ.filter fun i => b i ≠ 0
  have hS : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _,hbk⟩⟩
  let r := S.sup fun i => (b i).natDegree
  obtain ⟨i,hi,hr⟩ := exists_mem_eq_sup S hS fun i => (b i).natDegree
  have hu : ∀ l, (b l).natDegree ≤ r := by
    intro l
    by_cases h : b l = 0
    · simp [h]
    exact le_sup (f := fun i => (b i).natDegree) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hz : ∀ j ≤ A, ∑ i, algebraMap (Polynomial L) BaseField (b i) • col (f i) j = 0 := by
    intro j hj
    have h' := congrFun hc (⟨j,by omega⟩ : Fin (A+1))
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h'
    simp_rw [hb,mul_smul]
    rw [←Finset.smul_sum,h',smul_zero]
  have he := ht _ (relation hf b hu hz) i
  change r = _ at hr
  rw [hr, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at he
  exact (mem_filter.mp hi).2 he

end
end Koala7054.Layer

end LayerTop7059

section LayerRank7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Module
lemma project {𝕂 𝔽 X₁ X₂ : Type} [Field 𝕂] [Field 𝔽] [AddCommGroup X₁] [AddCommGroup X₂]
    [Module 𝕂 X₁] [Module 𝔽 X₂] (U W : Submodule 𝕂 X₁) (V : Submodule 𝔽 X₂)
    [Module.Finite 𝕂 U] [Module.Finite 𝔽 V] (cc : X₁ → ℕ → X₂)
    (hV : ∀ x ∈ U, ∀ i ≤ A, cc x i ∈ V)
    (hfree : ∀ {ι : Type} [Fintype ι] (f : ι → X₁), (∀ i, f i ∈ U) →
      (∀ c : ι → 𝕂, (∑ i, c i • f i) ∈ W → ∀ i, c i = 0) →
      LinearIndependent 𝔽 (fun i j => cc (f i) (j : Fin (A+1)))) :
    finrank 𝕂 U ≤ finrank 𝕂 ↥(U ⊓ W) + (A+1) * finrank 𝔽 V := by
  let U₀ := (W).comap U.subtype
  obtain ⟨T,hT⟩ := U₀.exists_isCompl
  have hz := (Submodule.equivMapOfInjective U.subtype U.subtype_injective U₀).finrank_eq
  dsimp only [U₀] at hz
  rw [Submodule.map_comap_subtype] at hz
  rw [←Submodule.finrank_add_eq_of_isCompl hT, ←hz]
  apply Nat.add_le_add_left
  let B := finBasis 𝕂 T
  let f := fun i => U.subtype (T.subtype (B i))
  have hs : ∀ i, f i ∈ U := fun _ => Subtype.property _
  have hf : LinearIndependent 𝔽 (fun i j => cc (f i) (j : Fin (A+1))) := by
    apply hfree _ hs
    intro c hc
    apply (Fintype.linearIndependent_iff.mp B.linearIndependent c)
    apply T.subtype_injective
    rw [map_zero]
    apply Submodule.disjoint_def.mp hT.disjoint _ _ (Subtype.property _)
    change U.subtype (T.subtype _) ∈ W
    simp only [map_sum,map_smul]
    exact hc
  let g : Fin (finrank 𝕂 T) → Fin (A+1) → V :=
    fun i j => ⟨cc (f i) j, hV _ (hs i) _ (by omega)⟩
  have hg : LinearIndependent 𝔽 g :=
    LinearIndependent.of_comp (V.subtype.compLeft (Fin (A+1))) hf
  simpa [Module.finrank_pi_fintype] using hg.fintype_card_le_finrank

lemma ranks (U : Submodule L Source2) (V : Submodule BaseField Poly4)
    [Module.Finite BaseField V] (hU : U ≤ Amb D w A k (W+1))
    (hV : ∀ P ∈ U, ∀ i ≤ A, col P i ∈ V) :
    finrank L U ≤ finrank L ↥(U ⊓ Amb D w A k W) + (A+1) * finrank BaseField V := by
  have hu : Module.Finite L U := Koala7000.Anchor25Q.finite_submodule_triWeighted _ hU
  refine @project A L BaseField Source2 Poly4 _ _ _ _ _ _ U (Amb D w A k W) V hu inferInstance col hV ?_
  intro ι _ f hf
  exact free_col (fun i => hU (hf i))

end
end Koala7054.Layer

end LayerRank7059

section LayerDrop7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Motion Module
open Koala7000.StaticSurface (exactCap4)

variable {g : Poly4}

def group (g : Poly4) (D w : ℕ) : Submodule BaseField Poly4 :=
  (plane (spaceLeft D w (exactCap4 g)) 0).map (LinearMap.mulLeft BaseField g)

theorem drop_bound (U : Submodule L Source2) (hU : U ≤ Amb D w A k (W+1))
    (hg : g ≠ 0) (hd : ∀ P ∈ U, ∀ i ≤ A, g ∣ col P i) :
    finrank L U ≤ finrank L ↥(U ⊓ Amb D w A k W) +
      (A+1) * Slim.count (spaceLeft D w (exactCap4 g)) := by
  let C := spaceLeft D w (exactCap4 g)
  have hc : Chamber4 C := pack_ch ..
  have hu := plane_fin hc
  have ht : Module.Finite BaseField (group g D w) :=
    Module.Finite.map _ _
  have he : finrank BaseField (group g D w) ≤ Slim.count C := by
    refine (Submodule.finrank_map_le (LinearMap.mulLeft BaseField g) (plane C 0)).trans ?_
    rw [plane_rank hc]
    simp
  apply le_trans (ranks U (group g D w) hU ?_) (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)
  intro P hP i hi
  obtain ⟨q,hq⟩ := hd P hP i hi
  have hv := col_cap (hU hP) i
  rw [hq] at hv
  exact ⟨q,left_cap hv hg,hq.symm⟩

end
end Koala7054.Layer

end LayerDrop7059

section LayerJoint7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

variable {z₁ : Poly4} {α : Factors z₁} {t₀ : ℕ → ℕ}

open Roof
open Koala7000.StaticDiff (staticJetPoint Cstat)
variable {T G₀ G₂ : ℚ} {s : Finset Poly4}

variable {a₁ b₁ f₁ : ℕ → ℚ} {u₁ u₂ : ℚ} {N : ℕ}

theorem Test.loss (h : Test M F D w A T G₀ G₂ r u₁)
    (ht : Tariff (Slim.box D w) T G₀ G₂) (he : D < p7000)
    (hv : r ≤ v) (hq : Hold M F D w A v q) (hn : zCoeff i q ≠ 0)
    (hw : weighted M (zCoeff i q)) :
    ∃ g : Poly4, g ≠ 0 ∧ leCap4 (exactCap4 g) (Slim.box D w) ∧
      u₁ ≤ stake (Slim.box D w) (exactCap4 g) ∧
      ∀ q, Hold M F D w A v q → ∀ j, g ∣ zCoeff j q := by
  obtain ⟨s,n,b,f,hs,hn',hr,hb,hf,hu⟩ := h.path
  obtain ⟨α⟩ := factors_exist hn
  have hz := hasCap4_zCoeff hq.cap i
  have hr' : s n ≤ v+47758 := by omega
  have hd := pile_dvd α he hn hz hs hn' hr' hq i
  refine ⟨_,pile_live α,exact_le hn hz hd,?_,
    fun q hq j => pile_dvd α he hn hz hs hn' hr' hq j⟩
  rw [pile_coins]
  let groups := fun j => fixed M F D w A (s j) α.s
  have hm : Monotone s := monotone_nat_of_le_succ fun j => by have := hs j;omega
  have hg : Monotone groups := fun _ _ h => fixed_mono _ (hm h)
  apply hu.trans
  apply hf.sound ht hg
  intro j hj
  have h₁ : s (j+1) ≤ s n := hm (Nat.succ_le_of_lt hj)
  have h₂ := hs j
  have h₃ : s j ≤ v := by omega
  exact hb j hj q (hq.mono h₃) i hn hw α

lemma Test.mono (h : Test M F D w A T G₀ G₂ r u₁)
    (hv : r ≤ v) (hu : u₂ ≤ u₁) : Test M F D w A T G₀ G₂ v u₂ := by
  obtain ⟨s,n,b,f,hs,hn,hr,hb,hf,hu'⟩ := h.path
  exact ⟨s,n,b,f,hs,hn,by omega,hb,hf,hu.trans hu'⟩

lemma Test.trivial : Test M F D w A T G₀ G₂ r 0 :=
  ⟨fun i => i*47758,0,fun _ => 0,fun _ => 0,fun _ => by dsimp;omega,
    Nat.zero_le _,by simp,by simp,⟨rfl,rfl,by simp⟩,le_rfl⟩

lemma Test.single (h : Force M F D w A T r u₁) (h₂ : 0 ≤ u₂)
    (hx : price G₀ G₂ u₂ ≤ u₁) :
    Test M F D w A T G₀ G₂ r u₂ := by
  refine ⟨fun i => r+i*47758,1,fun i => (i:ℚ)*u₁,fun i => (i:ℚ)*u₂,fun _ => by dsimp;omega,
    by decide,by simp,?_,⟨by simp,by simp,?_⟩,by simp⟩
  · intro i hi
    have : i = 0 := by omega
    simpa [this] using h
  intro i hi j hj
  have : i = 1 := by omega
  have : j = 0 := by omega
  subst i;subst j
  exact ⟨u₂,h₂,by simp [weight],by simpa using hx⟩

end
end Koala7054.Layer

end LayerJoint7059

section LayerBound7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

variable {z₁ : Poly4} {α : Factors z₁} {t₀ : ℕ → ℕ}

open Roof
open Koala7000.StaticDiff (staticJetPoint Cstat)
variable {T G₀ G₂ : ℚ} {s : Finset Poly4}

variable {a₁ b₁ f₁ : ℕ → ℚ} {u₁ u₂ : ℚ} {N : ℕ}

open Module
variable {U : Submodule L Source2}

abbrev shelf (M : P1.ModelAt 35561 u del) (U : Submodule L Source2)
    (D w A W v : ℕ) := pool U D w A (b7000+M.overhead.toNat) W v

structure Limit (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (D w A W : ℕ) (T G₀ G₂ : ℚ) (U : Submodule L Source2) : Prop where
  tariff : Tariff (Slim.box D w) T G₀ G₂
  low : D < p7000
  narrow : W ≤ p7000
  pay : ∀ r, ∀ P ∈ shelf M U D w A W r, P ≠ 0 →
      ∀ γ ∈ Γ, reserve (liftIdeal (mark M F γ)) 47758 (3*M.overhead.toNat) r (entry P)

lemma Limit.tally (h : Limit M F D w A W T G₀ G₂ U)
    (ht : Test M F D w A T G₀ G₂ r u₁)
    (hn : shelf M U D w A W r ≠ ⊥) :
    ∃ g : Poly4, g ≠ 0 ∧ leCap4 (exactCap4 g) (Slim.box D w) ∧
      u₁ ≤ stake (Slim.box D w) (exactCap4 g) ∧
      ∀ P ∈ shelf M U D w A W r, ∀ i ≤ A, g ∣ col P i := by
  obtain ⟨P,hP,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i,hi⟩ := live_col hP.1 hne
  have hw := weighed (M:=M) hP.1 ((Nat.sub_le _ _).trans h.narrow) hi
  have hq := chosen hP.1 (h.pay _ _ hP hne)
  obtain ⟨g,hg,hb,hl,hd⟩ := ht.loss h.tariff h.low le_rfl hq hi hw
  refine ⟨g,hg,hb,hl,?_⟩
  intro Q hQ i _
  by_cases h₀ : Q = 0
  · subst Q
    rw [col,zCoeff_coeff_sourceToPoly5]
    have he : zvCoeff4 0 i 0 = 0 := by
      ext x
      rw [coeff_zvCoeff4]
      simp [Koala6971.Order2.coeffAt2_zero]
    rw [he,map_zero]
    exact dvd_zero _
  exact hd _ (chosen hQ.1 (h.pay _ _ hQ h₀)) i

lemma Limit.gap (h : Limit M F D w A W T G₀ G₂ U)
    (ht : Test M F D w A T G₀ G₂ r u₁)
    (hx : 1 + stake (Slim.box D w) ray4 ≤ u₁ + u₂) (hn : shelf M U D w A W r ≠ ⊥) :
    ∃ g : Poly4, g ≠ 0 ∧ (∀ P ∈ shelf M U D w A W r, ∀ i ≤ A, g ∣ col P i) ∧
      24 * (Slim.count (spaceLeft D w (exactCap4 g)) : ℚ) ≤ power (Slim.box D w)*u₂^3 := by
  obtain ⟨g,hg,hb,hl,hd⟩ := h.tally ht hn
  refine ⟨g,hg,hd,?_⟩
  have ht' := h.tariff
  have hp := power_pos ht'.ok ht'.pos
  have he : w ≤ D := ht'.ok.2.1
  have hs := space_price hb he ht'.pos
  have hc : Chamber4 (spaceLeft D w (exactCap4 g)) := pack_ch ..
  refine (count_tangent hc ht'.ok ht'.pos).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (stake_pos ht'.ok _) (stake_pos ht'.ok _)) ?_ 3) hp.le)
  linarith only [hs,hl,hx]

end
end Koala7054.Layer

end LayerBound7059

section LayerGap7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

variable {z₁ : Poly4} {α : Factors z₁} {t₀ : ℕ → ℕ}

open Roof
open Koala7000.StaticDiff (staticJetPoint Cstat)
variable {T G₀ G₂ : ℚ} {s : Finset Poly4}

variable {a₁ b₁ f₁ : ℕ → ℚ} {u₁ u₂ : ℚ} {N : ℕ}

open Module
variable {U : Submodule L Source2}


def rank (M : P1.ModelAt 35561 u del) (U : Submodule L Source2)
    (D w A W v : ℕ) : ℚ :=
  24 * (finrank L ↥(shelf M U D w A W v) : ℚ)

lemma shelf_next (h : r < W) :
    shelf M U D w A W r ⊓ Amb D w A (b7000+M.overhead.toNat) (W-(r+1)) =
      shelf M U D w A W (r+1) := by
  have hu : Amb D w A (b7000+M.overhead.toNat) (W-(r+1)) ≤
      Amb D w A (b7000+M.overhead.toNat) (W-r) := down_amb (by omega)
  unfold shelf pool
  rw [inf_right_comm, inf_eq_right.mpr hu]

lemma rank_zero (h : shelf M U D w A W r = ⊥) : rank M U D w A W r = 0 := by
  rw [rank,h,finrank_bot];simp

lemma Limit.one (h : Limit M F D w A W T G₀ G₂ U)
    (ht : Test M F D w A T G₀ G₂ r u₁)
    (hy : 0 ≤ u₂) (hx : 1 + stake (Slim.box D w) ray4 ≤ u₁ + u₂) :
    rank M U D w A W r ≤ rank M U D w A W (r+1) +
      ((A:ℚ)+1) * power (Slim.box D w) * u₂^3 := by
  by_cases hz : shelf M U D w A W r = ⊥
  · rw [rank_zero hz,rank]
    have := power_pos h.tariff.ok h.tariff.pos
    positivity
  have hr : r < W := by
    by_contra! he
    exact hz (pool_gone (by have : b7000 = 131071 := rfl;omega) he)
  obtain ⟨g,hg,hd,hq⟩ := h.gap ht hx hz
  have hl : shelf M U D w A W r ≤ Amb D w A (b7000+M.overhead.toNat) (W-(r+1)+1) := by
    rw [show W-(r+1)+1=W-r by omega]
    exact inf_le_left
  have hh := drop_bound _ hl hg hd
  rw [shelf_next hr] at hh
  have he := (Nat.cast_le (α:=ℚ)).mpr hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  unfold rank
  linarith only [he,mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (A:ℚ)+1)]

end
end Koala7054.Layer

end LayerGap7059

section LayerSum7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

variable {z₁ : Poly4} {α : Factors z₁} {t₀ : ℕ → ℕ}

open Roof
open Koala7000.StaticDiff (staticJetPoint Cstat)
variable {T G₀ G₂ : ℚ} {s : Finset Poly4}

variable {a₁ b₁ f₁ : ℕ → ℚ} {u₁ u₂ : ℚ} {N : ℕ}

open Module
variable {U : Submodule L Source2}


lemma Limit.block (h : Limit M F D w A W T G₀ G₂ U)
    (ht : Test M F D w A T G₀ G₂ r u₁)
    (hy : 0 ≤ u₂) (hx : 1 + stake (Slim.box D w) ray4 ≤ u₁ + u₂) (n : ℕ) :
    rank M U D w A W r ≤ rank M U D w A W (r+n) +
      ((A:ℚ)+1) * power (Slim.box D w) * (n * u₂^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h.one (ht.mono (Nat.le_add_right r n) le_rfl) hy hx
    rw [←Nat.add_assoc r n 1,Nat.cast_succ]
    linarith only [ih,he]

lemma Limit.close (h : Limit M F D w A W T G₀ G₂ U)
    (ht : Test M F D w A T G₀ G₂ r u₁)
    (hx : 1 + stake (Slim.box D w) ray4 ≤ u₁) :
    rank M U D w A W r ≤ 0 := by
  have he := h.block ht (le_refl 0) (by simpa) W
  have hv : shelf M U D w A W (r+W) = ⊥ :=
    pool_gone (by have : b7000 = 131071 := rfl;omega) (by omega)
  simpa [rank_zero hv] using he

def SumOK (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (D w A : ℕ) (T G₀ G₂ : ℚ) (r : ℕ) (y : ℚ) : Prop :=
  ∀ {W U}, Limit M F D w A W T G₀ G₂ U →
    rank M U D w A W r ≤ ((A:ℚ)+1) * power (Slim.box D w) * y

lemma SumOK.endAt (ht : Test M F D w A T G₀ G₂ r u₁)
    (hx : 1 + stake (Slim.box D w) ray4 ≤ u₁) : SumOK M F D w A T G₀ G₂ r 0 := by
  intro W U h
  rw [mul_zero]
  exact h.close ht hx

lemma SumOK.add {x' : ℚ} (ht : Test M F D w A T G₀ G₂ r u₁)
    (hy : 0 ≤ u₂) (hx : 1 + stake (Slim.box D w) ray4 ≤ u₁ + u₂)
    (hs : SumOK M F D w A T G₀ G₂ (r+n) x') :
    SumOK M F D w A T G₀ G₂ r (n*u₂^3+x') := by
  intro W U h
  rw [add_comm ((n:ℚ)*_),mul_add]
  exact (h.block ht hy hx n).trans (add_le_add (hs h) le_rfl)

lemma SumOK.finish (ht : Tariff (Slim.box D w) T G₀ G₂) (hd : D < p7000)
    (hw : W ≤ p7000) (hs : SumOK M F D w A T G₀ G₂ 0 u₁)
    (he : power (Slim.box D w)*u₁ ≤ 24 * (triCount D w w (w/2):ℚ)*v)
    (hp : Supply M F D w A W v) : False := by
  obtain ⟨U,hu,h⟩ := hp
  have hi := hs (U:=U) (W:=W) ⟨ht,hd,hw,h⟩
  have hx := (Nat.cast_lt (α:=ℚ)).mpr hu
  push_cast at hx
  unfold rank shelf at hi
  linarith only [hi,hx,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (A:ℚ)+1)]

end
end Koala7054.Layer

end LayerSum7059
