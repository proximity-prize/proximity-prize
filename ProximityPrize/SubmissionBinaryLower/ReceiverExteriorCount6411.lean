import ProximityPrize.SubmissionBinaryLower.ReceiverPoleCount6411
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407ZeroMiddle B6407P0Profile B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

private theorem mapsGCD (p q:K[X]) (x:L) (a:(p.map jK).eval x=0) (b:(q.map jK).eval x=0) :
    ((EuclideanDomain.gcd p q).map jK).eval x=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  simp [a,b]

/-- The same exterior common roots are charged to both the locator and the resultant. -/
def ExteriorLoss6430 (D : KerD45Data) (r : ℕ) : Prop :=
  ∃ B : Finset L,
    B.card ≤ D.W_F-wY+1-fitLoad D ∧
    (denominator (D.gj 2)).natDegree ≤ r+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+B.card ∧
    ∀ x ∈ B, (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧
      ((D.gj 2).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0

theorem ExteriorLoss6430.weaken {D : KerD45Data} {r : ℕ} (h : ExteriorLoss6430 D r) :
    (denominator (D.gj 2)).natDegree ≤ r+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+(D.W_F-wY+1-fitLoad D) := by
  obtain ⟨_,budget,count,_⟩ := h
  omega

/-- All but the explicit domain and fit slack charges of the native logarithmic denominator
give distinct exterior odd poles, each with nonzero free slope constant. -/
theorem odd_exterior_supply6411 (D : KerD45Data) (mid : D.gj 1=0) :
    ∃ E : Finset L,
      ExteriorLoss6430 D E.card ∧
      ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
          (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 := by
  classical
  let a := (D.gj 2).map jK
  let c := (D.gj 0).map jK
  let U := a.roots.toFinset
  let O := U.filter fun x => a.rootMultiplicity x%2=1
  let node : I ↪ L := ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
  let dom := (Finset.univ:Finset I).map node
  let Good := (O \ dom).filter fun x => c.eval x≠0
  let Bad := (O \ dom).filter fun x => c.eval x=0
  let Occ := Finset.univ.filter fun i : I => (D.gj 2).eval (BinaryIRSProfile.domain i)=0
  let Sites₂ := Finset.univ.filter fun i:I=>D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
  let Sites₀ := Finset.univ.filter fun i:I=>D.k i=0
  let Sites₃ := Finset.univ.filter fun i:I=>3≤D.k i
  have an : a≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
  have oCard : (denominator (D.gj 2)).natDegree=O.card := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero U (Finset.Subset.refl _)
    have e (x:L) : a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0) := by split_ifs <;> omega
    change (denominator (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
    rw [h]
    calc
      _ = ∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0 := Finset.sum_congr rfl (fun x _ => e x)
      _ = _ := by rw [←Finset.sum_filter]; simp [O]
  have away (x:L) (hx:x∉dom) (i:I) : jK (BinaryIRSProfile.domain i)≠x :=
    fun eq => hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  have badPrice : Bad.card ≤ D.W_F-wY+1-fitLoad D := by
    apply exterior_content_card_le
    · intro x hx; exact away _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    · intro x hx
      obtain ⟨mm,cx⟩ := Finset.mem_filter.mp hx
      have hO := Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
      have ax : a.eval x=0 := (rootMultiplicity_pos an).mp (by omega)
      apply mapsGCD _ _ _ ax
      apply mapsGCD _ _ _ _ cx
      simp [mid]
  have occBound : Occ.card≤D.n0+(nativeFiniteOneSites D).card+B6407H16Total.nativeExceptional D+D.n3 := by
    have ineq : Occ⊆Sites₀∪nativeFiniteOneSites D∪Sites₂∪Sites₃ := by
      intro i hi
      have az := (Finset.mem_filter.mp hi).2
      by_cases k0 : D.k i=0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
      by_cases k3 : 3≤D.k i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
      have fibre : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 :=
        (slope_fibre_zero_iff_of_positive i (by omega) (by omega)).mpr ⟨az,by simp [mid]⟩
      by_cases k1 : D.k i=1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,fibre⟩)))
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,fibre⟩))
    have h₀ := Finset.card_le_card ineq
    have h₁ := Finset.card_union_le (Sites₀∪nativeFiniteOneSites D∪Sites₂) Sites₃
    have h₂ := Finset.card_union_le (Sites₀∪nativeFiniteOneSites D) Sites₂
    have h₃ := Finset.card_union_le Sites₀ (nativeFiniteOneSites D)
    have e₀ : D.n0=Sites₀.card := by unfold KerD45Data.n0; congr 1
    have e₂ : B6407H16Total.nativeExceptional D=Sites₂.card := by unfold B6407H16Total.nativeExceptional; congr 1
    have e₃ : D.n3=Sites₃.card := by unfold KerD45Data.n3; congr 1
    rw [e₀,e₂,e₃]
    omega
  have cov : O⊆Good∪Bad∪Occ.map node := by
    intro x hx
    by_cases inside : x∈dom
    · obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp inside
      have odd := (Finset.mem_filter.mp hx).2
      have root : (a.eval (node i))=0 := (rootMultiplicity_pos an).mp (by omega)
      change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at root
      rw [eval_map_apply] at root
      have az : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 := (jK).injective (by simpa using root)
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,az⟩,rfl⟩)
    · have ff := Finset.mem_sdiff.mpr ⟨hx,inside⟩
      by_cases cc : c.eval x=0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
  have n := Finset.card_le_card cov
  have h := Finset.card_union_le (Good∪Bad) (Occ.map node)
  rw [Finset.card_map] at h
  have h' := Finset.card_union_le Good Bad
  refine ⟨Good,⟨Bad,badPrice,by omega,?_⟩,?_⟩
  · intro x hx
    obtain ⟨mm,cx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ho,hd⟩ := Finset.mem_sdiff.mp mm
    have odd := (Finset.mem_filter.mp ho).2
    exact ⟨away x hd,(rootMultiplicity_pos an).mp (by omega),cx⟩
  intro x hx
  obtain ⟨hh,hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨ho,hd⟩ := Finset.mem_sdiff.mp hh
  exact ⟨(Finset.mem_filter.mp ho).2,away x hd,hc⟩

#print axioms odd_exterior_supply6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
