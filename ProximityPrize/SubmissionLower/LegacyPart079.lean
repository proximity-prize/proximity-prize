-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart078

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
def SmallSplit (E L : Type*) [Field E] [Field L] [Algebra E L] (p : ℕ) : Prop :=
  ∃ q : E[X], q.natDegree < p ∧ IsSplittingField E L q
theorem split_safe (h : Good F E A L) (ht : SmallSplit E L p) :
    Algebra.IsSeparable F (ResidueField A) := by
  obtain ⟨q,hd,hi⟩ := ht
  have hs : adjoin E (q.rootSet L) = ⊤ := by
    apply top_unique
    have hl : Algebra.adjoin E (q.rootSet L) ≤
        (adjoin E (q.rootSet L)).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin E _)
    rw [IsSplittingField.adjoin_rootSet] at hl
    exact fun _ hx => hl hx
  constructor
  intro z
  obtain ⟨b,rfl⟩ := residue_surjective z
  have hh := q.rootSet_finite L
  apply successive h hh.toFinset (by rw [Set.Finite.coe_toFinset]) hd b
  rw [Set.Finite.coe_toFinset,hs]
  exact mem_top
variable [Algebra F[X] E] [IsFractionRing F[X] E] [Algebra F[X] L]
  [IsScalarTower F[X] E L] [Algebra F[X] A] [IsScalarTower F[X] A L]
  [Algebra F A] [IsScalarTower F F[X] A] [IsScalarTower F A (ResidueField A)]
variable {G : F[X]}
theorem ground_safe (E L : Type*) [Field E] [Field L]
    [Algebra F[X] E] [IsFractionRing F[X] E] [Algebra E L]
    [Algebra F[X] L] [IsScalarTower F[X] E L] [Algebra A L] [IsFractionRing A L]
    [IsScalarTower F[X] A L]
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (he : residue A (algebraMap F[X] A G) = 0) : Good F E A L := by
  let x := residue A (algebraMap F[X] A X)
  have hz : aeval x G = 0 := by
    change ((aeval (R:=F) (residue A (algebraMap F[X] A X))).toRingHom G) = 0
    rw [← read_at]
    exact he
  let t : S₀ := ⟨x,mem_separableClosure_iff.mpr (sep_below hn hd hz)⟩
  have hp : 1 < p := by
    have ht : p ≠ 1 := fun ht => one_ne_zero (α:=F) (by simpa [ht] using CharP.cast_eq_zero F p)
    omega
  have : CharP S₀ p := CharP.of_ringHom_of_ne_zero (algebraMap F S₀) p (by omega)
  rintro b ⟨y,hy⟩
  obtain ⟨v,hv,hlt,hev⟩ := primitive_relation F (K:=E) (L:=E)
    (by rwa [Module.finrank_self]) y
  have hb : aeval b v = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero,← aeval_algebraMap_apply,← hy,aeval_algebraMap_apply,hev,map_zero]
  apply IsSeparable.of_algebra_isSeparable_of_isSeparable F
    (sep_below (p:=p) (primitive_map hv t) (natDegree_map_le.trans_lt hlt)
      (x:=residue A b) ?_)
  rw [aeval_def,eval₂_eq_eval_map,Polynomial.map_map]
  have hc : (algebraMap S₀ (ResidueField A)).comp (aeval (R:=F) t).toRingHom =
      (aeval (R:=F) x).toRingHom := by
    apply RingHom.ext
    intro z
    exact (aeval_algHom_apply (separableClosure F (ResidueField A)).val t z).symm
  rw [hc]
  change eval _ (v.map (aeval (R:=F) (residue A (algebraMap F[X] A X))).toRingHom) = _
  rw [eval_map,← read_at,← Polynomial.hom_eval₂,← aeval_def,hb,map_zero]
end Koala73.Polar
end
end
