-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart077
import Mathlib.FieldTheory.PolynomialGaloisGroup

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {L A : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {E F : Type*} [Field E] [Field F] [Algebra E L] {p : ℕ}
    [Algebra F (ResidueField A)] [CharP F p]
local notation "S₀" => separableClosure F (ResidueField A)
open IntermediateField
variable {q : E[X]}
theorem adjoining (h : Good F E A L) (x : L) (hx : x ∈ q.rootSet L) (hd : q.natDegree < p) :
    ∀ b : A, ι b ∈ E⟮x⟯ → IsSeparable F (residue A b) := by
  obtain ⟨hn,he⟩ := mem_rootSet.mp hx
  have hi := isAlgebraic_iff_isIntegral.mp (show IsAlgebraic E x from ⟨q,hn,he⟩)
  have := IntermediateField.adjoin.finiteDimensional hi
  have hlt : finrank E E⟮x⟯ < p := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd E _ he) hn).trans_lt hd
  intro b hb
  let y : E⟮x⟯ := ⟨ι b,hb⟩
  apply down_step h (minpoly.ne_zero (IsIntegral.of_finite E y))
    ((minpoly.natDegree_le y).trans_lt hlt)
  change aeval (algebraMap E⟮x⟯ L y) (minpoly E y) = 0
  rw [aeval_algebraMap_apply,minpoly.aeval,map_zero]
theorem successive (h : Good F E A L) (s : Finset L) (hs : (s:Set L) ⊆ q.rootSet L)
    (hd : q.natDegree < p) :
    ∀ b : A, ι b ∈ adjoin E (s:Set L) → IsSeparable F (residue A b) := by
  induction s using Finset.induction_on with
  | empty =>
    intro b hb
    rw [coe_empty,adjoin_empty,IntermediateField.mem_bot] at hb
    exact h b hb
  | @insert x s _ ih =>
    rw [coe_insert] at hs ⊢
    let J := adjoin E (s:Set L)
    have hh : Good F J A L := by
      rintro b ⟨y,hy⟩
      apply ih (Set.Subset.trans (Set.subset_insert x _) hs)
      rw [← hy]
      exact y.property
    have hx : x ∈ (q.map (algebraMap E J)).rootSet L := by
      obtain ⟨hn,hz⟩ := mem_rootSet.mp (hs (Set.mem_insert ..))
      exact mem_rootSet.mpr ⟨(Polynomial.map_ne_zero_iff
        (algebraMap E J).injective).mpr hn, by rw [aeval_map_algebraMap,hz]⟩
    have he : (adjoin J ({x} : Set L)).restrictScalars E = adjoin E (insert x (s:Set L)) := by
      rw [restrictScalars_adjoin,Set.union_singleton]
      exact adjoin_insert_adjoin E (s:Set L) x
    rw [← he]
    exact adjoining hh x hx (natDegree_map_le.trans_lt hd)
end Koala73.Polar
end
end
