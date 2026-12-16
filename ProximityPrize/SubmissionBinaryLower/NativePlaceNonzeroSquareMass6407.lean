import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
set_option Elab.async false

-- merged module NativePlaceNonzeroSquarePlaces6407
section Merged_NativePlaceNonzeroSquarePlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4NonK B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)

noncomputable def squarePolarLowNodes (D : KerD45Data) : Finset L :=
  ((Finset.univ : Finset I).filter fun i => D.k i<2).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),fun _ _ h =>
      BinaryIRSProfile.domain.injective ((jK).injective h)⟩

noncomputable def squarePolarAllowance (D : KerD45Data) (x : L) : ℤ :=
  if x∈squarePolarLowNodes D then 1 else 0

private theorem nz (p : K[X]) (pn : p≠0) : ext (planeMap p)≠0 :=
  (_root_.map_ne_zero ext).mpr (fun z =>
    pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))

theorem extended_polynomial_order (x : L) (p : K[X]) :
    ord x (ext (planeMap p))=((p.map jK).rootMultiplicity x:ℤ) := by
  rw [show planeMap p=algebraMap K[X] E p from rfl,extend_algebraMap,ord_algebraMap]

theorem extended_constant_order (x : L) (c : K) : ord x (ext (planeMap (C c)))=0 := by
  rw [extended_polynomial_order,Polynomial.map_C,rootMultiplicity_C,Nat.cast_zero]

theorem extended_order_at_least (x : K) (z : E) (n : ℤ)
    (bound : z=0 ∨ n≤ ord x z) :
    ext z=0 ∨ n≤ ord (jK x) (ext z) := by
  by_cases h : z=0
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (ord_extend jK x z h ▸ bound.resolve_left h)

theorem square_polar_order_locator (x : L) :
    (∃ i : I, x=jK (BinaryIRSProfile.domain i)) → ord x (ext (planeMap Ndom))=1 := by
  rintro ⟨i,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,root,_⟩ := Ndom_decomp
  rw [extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective,root i,Nat.cast_one]

theorem square_polar_order_locator_exterior (x : L)
    (away : ¬∃ i : I, x=jK (BinaryIRSProfile.domain i)) :
    ord x (ext (planeMap Ndom))=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,root⟩ := Ndom_decomp
  rw [extended_polynomial_order,rootMultiplicity_eq_zero (mt (root x).mp away),Nat.cast_zero]

theorem polynomial_product_regular
    {D : KerD45Data} (S : KerD45Syzygy D) (a q : Fin 3) (p : K[X])
    (sq : p^2=(D.gj a*D.gj q).derivative) (x : L) :
    0≤ ord x ((ext (planeMap p))^2*ext (planeValue S)) := by
  rw [←map_pow,←map_pow,sq,←map_mul,native_plane_wronskian_product,extended_polynomial_order]
  positivity

theorem coefficient_derivative_regular {D : KerD45Data} (S : KerD45Syzygy D)
    (a : Fin 3) (x : L) :
    0≤ ord x (rationalDerivative (ext (planeMap (D.gj a))*ext (planeValue S))) := by
  rw [←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative,extended_polynomial_order]
  positivity




end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquarePlaces6407

-- merged module NativePlaceNonzeroSquareMass6407
section Merged_NativePlaceNonzeroSquareMass6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)


theorem squarePolarLowNodes_card (D : KerD45Data) : (squarePolarLowNodes D).card=D.n0+D.n1 := by
  unfold squarePolarLowNodes
  rw [Finset.card_map]
  let z := (Finset.univ : Finset I).filter (fun i => D.k i=0)
  let o := (Finset.univ : Finset I).filter (fun i => D.k i=1)
  have eq : (Finset.univ.filter fun i => D.k i<2)=z∪o := by
    ext i
    simp only [z,o,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have dis : Disjoint z o := by
    apply Finset.disjoint_left.mpr
    intro i iz io
    have hz := (Finset.mem_filter.mp iz).2
    have ho := (Finset.mem_filter.mp io).2
    omega
  rw [eq,Finset.card_union_of_disjoint dis]
  have z0 : z.card=D.n0 := by unfold n0; rfl
  have o1 : o.card=D.n1 := by unfold n1; rfl
  rw [z0,o1]

theorem sum_allowance_le (D : KerD45Data) (S : Finset L) :
    (∑ x∈S,squarePolarAllowance D x)≤((D.n0+D.n1:ℕ):ℤ) := by
  unfold squarePolarAllowance
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  rw [←squarePolarLowNodes_card D]
  exact_mod_cast Finset.card_le_card (show S.filter (·∈squarePolarLowNodes D)⊆squarePolarLowNodes D from
    fun x hx => (Finset.mem_filter.mp hx).2)












end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquareMass6407
