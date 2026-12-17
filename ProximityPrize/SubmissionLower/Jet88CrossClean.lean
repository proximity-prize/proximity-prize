import ProximityPrize.SubmissionLower.Jet88CrossRef
import ProximityPrize.SubmissionLower.Jet88Clean

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] {G H : Word F} {r s w g v : ℕ}

theorem chargesCross (p : Prime G) (nh : ¬ G ∣ H) (hr : 0 < r) (hs : 0 < s)
    (bG : G ∈ box F 1 (r+1) s) (bH : H ∈ box F w g v) :
    (∑ Q ∈ ((cut G H).comap (pack F r s)).minimalPrimesFinset, affineDegree Q) ≤
      (rateCross r s w g v : ℚ) := by
  rcases ((cut G H).comap (pack F r s)).minimalPrimesFinset.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,Finset.sum_empty]; exact Nat.cast_nonneg _
  have hv := (clean p nh hr hs q hq).2
  refine (sum_affineDegree_minimalPrimes_le fun Q hQ => (clean p nh hr hs Q hQ).1.trans hv.symm).trans ?_
  obtain ⟨h0,h1,h2⟩ := mem_box.mp bH
  refine (incidenceCross p nh bG rfl rfl rfl hr hs hv).trans ?_
  rw [Nat.cast_le]
  unfold rateCross
  gcongr

end Research6969.Jet88

