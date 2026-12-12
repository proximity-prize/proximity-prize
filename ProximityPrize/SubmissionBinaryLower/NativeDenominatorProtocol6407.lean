import ProximityPrize.SubmissionBinaryLower.NativeNonescapeProtocol6407
import ProximityPrize.SubmissionBinaryLower.ZeroP0Protocol6407
set_option Elab.async false

-- merged module NativeDenominator6407
section Merged_NativeDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback B6407ZeroP0P64
open B6401ListAndMCA (evalZBiPoly)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem NativeAt.leading_specialization {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z) := by
  have even : n.D.f1.coeff 4=n.D.gj 2 := by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem coefficient_mixed_height (F : ContactPoly (Polynomial K)) (q H k j a : ℕ)
    (height : mixed q F≤H) : (((F.coeff k).coeff j).coeff a).natDegree≤H := by
  by_cases zero : ((F.coeff k).coeff j).coeff a=0
  · simp [zero]
  · have h := (mixed_le_iff q H F).mp height k j a zero
    exact (Nat.le_add_right _ _).trans h

private theorem exception_bound (t q : ℕ) (ht : t≤299317) :
    (2*t+3)*(106*q)≤100000000*q := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right q (by omega : (2*t+3)*106≤100000000)

/-- The native degree of the logarithmic denominator is constant across the
remaining seeds after excluding a finite set of at most one hundred million per power. -/
theorem stable_denominator_small {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (weightHi : f.WF≤5542191) (height : mixed q f.F<106*q) :
    ∃ (den : K[X][X]) (E : Finset K), IsReduced ((f.F.coeff 1).coeff 4) den ∧
      E.card≤100000000*q ∧
      ∀ z∉E,∀ (P : K[X]) (Az : Finset I),∀ d : NativeAt f z P Az,
        (denominator (d.D.gj 2)).natDegree=den.natDegree := by
  let a := (f.F.coeff 1).coeff 4
  have an : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨g,d,gn,dn,_,ad,ae,prim⟩ := exists_primitive_denominator a an
  have red : IsReduced a d := ⟨dn,prim,g,gn,ad,ae⟩
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red
  have ddeg : d.natDegree≤299317 := by
    have w := part.2.1
    rw [f.fw] at w
    change d.natDegree+4*1048575+(1048575-1)≤f.WF at w
    omega
  have asd (i : ℕ) : (a.coeff i).natDegree≤106*q := coefficient_mixed_height f.F q _ 1 4 i height.le
  have dsd (i : ℕ) : (d.coeff i).natDegree≤106*q := by
    apply (seedDegree_le d (106*q)).mp
    have u := part.2.2
    omega
  obtain ⟨E,ec,keep⟩ := reduced_denominator_stable a d an red (106*q) asd dsd
  refine ⟨d,E,red,ec.trans (exception_bound _ _ ddeg),?_⟩
  intro z hz P Az n
  rw [n.leading_specialization]
  exact (keep z hz).2


theorem NativeAt.middle_specialization {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z) := by
  have even : n.D.f1.coeff 2=n.D.gj 1 := by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

def MiddleStable {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) : Prop :=
  (((f.F.coeff 1).coeff 2).map (evalRingHom z)=0) → (f.F.coeff 1).coeff 2=0

theorem stable_middle {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤106*q) :
    ∃ E : Finset K,E.card≤106*q ∧ ∀ z∉E,MiddleStable f z := by
  let b := (f.F.coeff 1).coeff 2
  by_cases zero : b=0
  · exact ⟨∅,by simp,fun _ _ _ => zero⟩
  let E := b.leadingCoeff.roots.toFinset
  have cap := coefficient_mixed_height f.F q (106*q) 1 2 b.natDegree height
  change (b.coeff b.natDegree).natDegree≤106*q at cap
  rw [coeff_natDegree] at cap
  refine ⟨E,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap),?_⟩
  intro z hz vanish
  have nz : b.leadingCoeff.eval z≠0 := fun h =>
    hz (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr zero)).mpr h))
  have lead : (b.map (evalRingHom z)).leadingCoeff≠0 := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ nz]
    exact nz
  change b.map (evalRingHom z)=0 at vanish
  exact (lead (by rw [vanish,leadingCoeff_zero])).elim

theorem NativeAt.generic_middle_zero {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az)
    (clean : MiddleStable f z) (zero : n.D.gj 1=0) :
    (f.F.coeff 1).coeff 2=0 :=
  clean (n.middle_specialization.symm.trans zero)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_NativeDenominator6407

-- merged module NativeDenominatorProtocol6407
section Merged_NativeDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev denominatorReserve (q : ℕ) := 2000000000*q


private theorem widen {u₀ u₁ : I→K} {q : ℕ} {S E : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {cap total : ℕ}
    (p : FamilyPayment u₀ u₁ q (S\E) P Az cap)
    (r : E.card+cap≤total) : FamilyPayment u₀ u₁ q S P Az total := by
  classical
  obtain ⟨E',n,parts,cost,sub,cov,price,num⟩ := p
  refine ⟨E∪E',n,parts,cost,fun i => (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
  · intro z hz
    by_cases he : z∈E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
  · have h := Finset.card_union_le E E'
    omega

private theorem small_payment {u₀ u₁ : I→K} {q : ℕ} {S : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {cap : ℕ} (h : S.card≤cap) :
    FamilyPayment u₀ u₁ q S P Az cap := by
  exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,
    fun i => Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩



end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_NativeDenominatorProtocol6407
