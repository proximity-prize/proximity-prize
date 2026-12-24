-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart076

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
def Good (F E A L : Type*) [Field F] [Field E] [CommRing A] [IsLocalRing A] [Field L]
    [Algebra E L] [Algebra A L] [Algebra F (ResidueField A)] : Prop :=
  ∀ b : A, algebraMap A L b ∈ Set.range (algebraMap E L) → IsSeparable F (residue A b)
theorem down_step (h : Good F E A L) {q : E[X]} (hq : q ≠ 0) (hd : q.natDegree < p)
    (b : A) (hb : aeval (ι b) q = 0) : IsSeparable F (residue A b) := by
  obtain ⟨c,f,j,hf,hj,ht⟩ := model_poly (L:=L) A hq
  have hv : f.eval b = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero,← eval₂_at_apply,eval₂_eq_eval_map,hf,← eval₂_eq_eval_map,← aeval_def,map_mul,hb,mul_zero]
  have hs : f.map (residue A) ∈ lifts (algebraMap S₀ (ResidueField A)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    have hh : ι (f.coeff i) ∈ Set.range (algebraMap E L) :=
      ⟨(C c*q).coeff i,by rw [← coeff_map,← hf,coeff_map]⟩
    exact ⟨⟨_,mem_separableClosure_iff.mpr (h _ hh)⟩,rfl⟩
  obtain ⟨g,hg⟩ := hs
  change g.map (algebraMap S₀ (ResidueField A)) = f.map (residue A) at hg
  have hn : g ≠ 0 := by
    intro he
    rw [he,Polynomial.map_zero] at hg
    have hh := congrArg (fun v : (ResidueField A)[X] => v.coeff j) hg
    simp only [coeff_zero,coeff_map,hj,map_one,zero_ne_one] at hh
  have hh : g.natDegree < p := by
    rw [← natDegree_map_eq_of_injective (algebraMap S₀ (ResidueField A)).injective,hg]
    exact natDegree_map_le.trans_lt (ht.trans_lt hd)
  have : CharP S₀ p := CharP.of_ringHom_of_ne_zero (algebraMap F S₀) p (by omega)
  apply IsSeparable.of_algebra_isSeparable_of_isSeparable F
    (sep_below hn hh (x:=residue A b) ?_)
  rw [aeval_def,eval₂_eq_eval_map,hg,eval_map,eval₂_at_apply,hv,map_zero]
end Koala73.Polar
end
end
