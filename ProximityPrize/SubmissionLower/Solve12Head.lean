import ProximityPrize.SubmissionLower.Proof08Pricing
import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Proof04

/-!
Head prices at orders 8949, 11017, 11648, 12363 and 12600. Each of the three volume formulae
is converted to an integer numerator over the same denominator.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Koala6979.Solve12
noncomputable section
open K1_13 (Shape)
open Join03
open Koala6978.Jet4.Subcase2bCore (shape4)

theorem factor_state {w:Word} {H:Head w} {g:Jets} (hg:g ∈ H.factors) :
    State (shape4 g).b (shape4 g).j:=by
  apply subproduct (H:=H)
  have h: ({g}:Finset Jets) ⊆ H.factors:=Finset.singleton_subset_iff.mpr hg
  refine ⟨?_,{g},h,by simp,by simp⟩
  simpa only [Finset.sum_singleton] using H.feasible {g} h

theorem factor_delayed {w:Word} {H:Head w} {f:Jets} (hf:f ∈ H.factors)
    (hnew:oldLastB (shape4 f).j < (shape4 f).b) : 4 ≤ delay w f := by
  obtain ⟨hlo,hhi,hmax,_⟩ := Or.resolve_left (factor_state (H:=H) hf) (by omega)
  exact Duo.companion duoFacts (duoData w) (by decide) (H.irr f hf).ne_zero
    (le_refl (shape4 f).b) (le_refl (shape4 f).j) (H.top f hf).1
    hlo hhi hmax hnew (fun k _ h => (delay_spec w f).span k h)

theorem extra_cutoff {w:Word} {H:Head w} {f:Jets}
    (hi : Irreducible f) (hnot : ¬ f ∣ H.product) {e : ℕ}
    (h : Proof08.Extra (shape4 H.product) (shape4 f) e) : e ≤ delay w f := by
  obtain ⟨_,g,b,j,t,B,J,T,n,c,hg,hb,hj,ht,hB,hJ,hT⟩ := h
  exact hg.trans (Duo.pair_delay duoFacts (duoData w) (by decide)
    hi.ne_zero H.ne (hi.isRelPrime_iff_not_dvd.mpr hnot)
    (fun k _ h => (delay_spec w f).span k h)
    (fun k _ h => H.early.span k h) c hb hj ht hB hJ hT)

end
end Koala6979.Solve12
