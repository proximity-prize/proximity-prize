import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407P0Profile B6407ExteriorNative
open B6407ScaledShearPullback B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "ι" => (algebraMap K L)

/-- The native global 27-fold charge. Original nodes and exterior roots spend
the same leading and resultant degrees. The exterior content refund uses the
unspent native witness graph degree. -/
theorem native_global_odd_degree_charge (D : KerD45Data) (site : I → OddChargeSite)
    (original : ∀ i : I, let x := BinaryIRSProfile.domain i
      27*(((D.gj 2).rootMultiplicity x : ℤ)%2) ≤ 7*((D.gj 2).rootMultiplicity x : ℤ) +
        2*((D.ResY.rootMultiplicity x : ℤ)-(site i).base)+(site i).allowance)
    (ext : ∀ x : L, (∀ i : I, ι (BinaryIRSProfile.domain i) ≠ x) →
      27*((((D.gj 2).map ι).rootMultiplicity x : ℤ)%2) ≤
        7*(((D.gj 2).map ι).rootMultiplicity x : ℤ) + 2*((D.ResY.map ι).rootMultiplicity x : ℤ) +
        (if ((spatialContent D).map ι).IsRoot x then (10 : ℤ) else 0)) :
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      7*((D.gj 2).natDegree : ℤ) + 2*((D.ResY.natDegree : ℤ) - ∑ i : I, (site i).base) +
        10*((D.W_F-wY+1-fitLoad D : ℕ) : ℤ) + ∑ i : I, (site i).allowance := by
  let a := (D.gj 2).map ι
  let R := D.ResY.map ι
  let ϕ : I ↪ L := ⟨fun i => ι (BinaryIRSProfile.domain i), ι.injective.comp BinaryIRSProfile.domain.injective⟩
  let dom := (Finset.univ : Finset I).map ϕ
  let E := a.roots.toFinset \ dom
  let S := dom ∪ E
  let T := E.filter ((spatialContent D).map ι).IsRoot
  have dis : Disjoint dom E := Finset.disjoint_sdiff
  have cover : a.roots.toFinset ⊆ S := by
    intro x hx
    by_cases h : x ∈ dom
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have away (x : L) (hx : x ∈ E) (i : I) : ι (BinaryIRSProfile.domain i) ≠ x := by
    intro eq
    apply (Finset.mem_sdiff.mp hx).2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩
  have tcap := exterior_content_card_le (D := D) T
    (fun x hx => away x (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
  let defect (x : L) := 27*((a.rootMultiplicity x : ℤ)%2) -
    7*(a.rootMultiplicity x : ℤ) - 2*(R.rootMultiplicity x : ℤ)
  have orig : (∑ x ∈ dom, defect x) ≤ (∑ i : I, (site i).allowance) - 2*(∑ i : I, (site i).base) := by
    have d (i : I) : defect (ϕ i) ≤ (site i).allowance - 2*(site i).base := by
      have loc := original i
      dsimp only at loc
      change 27*(((a.rootMultiplicity (ι (BinaryIRSProfile.domain i))) : ℤ)%2) -
        7*(a.rootMultiplicity (ι (BinaryIRSProfile.domain i)) : ℤ) -
        2*(R.rootMultiplicity (ι (BinaryIRSProfile.domain i)) : ℤ) ≤ _
      dsimp only [a,R]
      rw [← eq_rootMultiplicity_map ι.injective, ← eq_rootMultiplicity_map ι.injective]
      omega
    rw [show dom = Finset.univ.map ϕ from rfl, Finset.sum_map]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => d i)).trans_eq (by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum])
  have exterior : (∑ x ∈ E, defect x) ≤ 10*(T.card : ℤ) := by
    have d (x : L) (hx : x ∈ E) : defect x ≤ if ((spatialContent D).map ι).IsRoot x then 10 else 0 := by
      have h := ext x (away x hx)
      change 27*((a.rootMultiplicity x : ℤ)%2) ≤
        7*(a.rootMultiplicity x : ℤ)+2*(R.rootMultiplicity x : ℤ)+_ at h
      dsimp only [defect]
      omega
    calc
      _ ≤ ∑ x ∈ E, if ((spatialContent D).map ι).IsRoot x then (10 : ℤ) else 0 := Finset.sum_le_sum d
      _ = _ := by simp [T, mul_comm]
  have sumDef : (∑ x ∈ S, defect x) ≤ (∑ i : I, (site i).allowance) - 2*(∑ i : I, (site i).base)+
      10*((D.W_F-wY+1-fitLoad D : ℕ) : ℤ) := by
    rw [show S=dom∪E from rfl, Finset.sum_union dis]
    omega
  have aDeg := sum_multiplicities_le_degree a S
  have rDeg := sum_multiplicities_le_degree R S
  rw [show a.natDegree = (D.gj 2).natDegree from natDegree_map_eq_of_injective ι.injective _] at aDeg
  rw [show R.natDegree = D.ResY.natDegree from natDegree_map_eq_of_injective ι.injective _] at rDeg
  have tau := reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero S cover
  change (denominator (D.gj 2)).natDegree = ∑ x ∈ S, (a.rootMultiplicity x)%2 at tau
  have tauCast : ((denominator (D.gj 2)).natDegree : ℤ) =
      ∑ x ∈ S, (a.rootMultiplicity x : ℤ)%2 := by exact_mod_cast tau
  have aCast : ((∑ x ∈ S, a.rootMultiplicity x : ℕ) : ℤ) ≤ (D.gj 2).natDegree := by exact_mod_cast aDeg
  have rCast : ((∑ x ∈ S, R.rootMultiplicity x : ℕ) : ℤ) ≤ D.ResY.natDegree := by exact_mod_cast rDeg
  simp only [defect, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    ← tauCast] at sumDef
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
