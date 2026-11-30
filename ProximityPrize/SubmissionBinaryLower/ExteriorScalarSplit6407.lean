import ProximityPrize.SubmissionBinaryLower.ExteriorHighArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorIncidence

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HardScalarResidual (fits)
open B6407HybridP64 (A)
open scoped Classical
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev LowFactorCap : ℕ := 19248242900000000

/-- Combine the checked high-fit count with the complementary low-fit bound
on the same native exterior sites and prescribed ordinates. -/
theorem split_list_of_cell_over {J L : Type*} [Fintype J] [Field L] (ι : K→+*L)
    (x : J↪L) (u : I→K) (v : J→L)
    (apart : ∀ i j,ι (BinaryIRSProfile.domain i)≠x j)
    {l h n r : ℕ} (row : (l,h,n,r)∈highCells) (nJ : Fintype.card J=n)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card)
    (low : (S.filter fun P => (exteriorFitsOver ι x v P).card<r).card≤10031) :
    S.card≤LowFactorCap := by
  let H := S.filter fun P => r≤(exteriorFitsOver ι x v P).card
  let L := S.filter fun P => (exteriorFitsOver ι x v P).card<r
  have high : H.card≤19248242894222223 := high_filter_of_cell_over ι x u v apart row nJ S pd pa
  have sub : S⊆H∪L := by
    intro P hP
    rcases le_or_gt r (exteriorFitsOver ι x v P).card with hh | ll
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,ll⟩)
  have eq := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change L.card≤10031 at low
  change S.card≤19248242900000000
  omega


end ProximityPrize.SubmissionBinaryLower.B6407ExteriorIncidence
