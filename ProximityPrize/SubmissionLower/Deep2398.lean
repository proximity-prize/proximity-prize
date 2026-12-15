import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Proof08Core

/-! The aggregate mass only forces layer 320 unconditionally. If an
early factor exists, its powers shrink all the boxes after layer ten.
A truncated rectangle sum then forces layer 333. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Koala6979.Join03
noncomputable section
open Finset
open K1_13 (Row)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4)

theorem Head.deep {w:Word} (H:Head w) {f:Jets} (hf:f ∈ H.factors) :
    ∃ W:Row 4, W ≠ 0 ∧ W ∈ Part21.bank w (Part21.limit 333) ∧
      Part21.generic W ∈ Part21.U w 333:=by
  classical
  by_contra hn
  have hz : Part21.U w 333 = ⊥ := by
    unfold Part21.U Part21.spanAt
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨P, rfl⟩
    have h0 : P.val = 0 := by
      by_contra hne
      exact hn ⟨P.val, hne, P.property, Part21.generator_mem P.property⟩
    change Part21.generic P.val = 0
    rw [h0, map_zero]
  have hs:=shifted_mass_fixed w
  rw [show 93434 = 322 + 93112 by decide, sum_range_add] at hs
  have tail : (∑ i ∈ range 93112, dim w (10+(322+i)+1)) = 0:=by
    refine sum_eq_zero fun i _ => ?_
    have he : Part21.U w (10+(322+i)+1) = ⊥ := le_bot_iff.mp
      ((Part21.nested w (show 333 ≤ 10+(322+i)+1 by omega)).trans hz.le)
    rw [dim,he,finrank_bot]
  rw [tail,add_zero] at hs
  have hu:Proof08.Source (Part21.U w):=
    ⟨⟨Part21.layers,source_mass w⟩,Part21.dim_le w,fun i _ h => bank_box i h⟩
  have ht:= (H.top f hf).1
  have hp : Proof08.ByDelay (Part21.U w) f 10 := by
    intro k g hg
    exact (pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun g:Jets => g) hf) _).trans
      (H.early.span k hg)
  let d:=Part28.earlyLayer (shape4 f).b (shape4 f).j
  have hsum:Part28.mass ≤ 10*Part28.supportSize + Part41.prefixMass d 322:=by
    refine hs.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
    intro i _
    rw [Nat.add_assoc]
    exact Proof08.individual_rank hu (H.irr f hf).ne_zero ht hp (i+1)
  have hb:1 ≤ (shape4 f).b:=ht.trans_le (f.degreeOf_le_totalDegree 3)
  have hj:3 ≤ (shape4 f).j:=by
    have:=Part42.top_le_index f
    change 3*(shape4 f).t ≤ (shape4 f).j at this
    omega
  have h:=Proof08.rect_segment (b:=1) (j:=3) (d:=d) (Proof08.early_caps hb hj).box
    32160 1 0 322 (by decide) (by decide) (by decide) (by intros; omega)
  rw [show Part41.prefixMass d 0 = 0 by simp [Part41.prefixMass]] at h
  have strict : 51840*(10*Part28.supportSize) + Proof08.rectSum 32160 1 3 0 322 <
      51840*Part28.mass:=by decide
  omega

end
end Koala6979.Join03

