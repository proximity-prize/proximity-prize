-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart100

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
namespace Weights
variable (W : Weights c j w P L) {n : ℕ} {g : MvPolynomial σ k}
def trim (hu : u ⊆ c) : Weights u j w P L where
  m := W.m
  pos := fun z hz => W.pos z (hu hz)
  cut := by
    intro g n hg hc t ht hv
    let r (z : Z) := if z ∈ u then t z else 0
    have h1 (z : Z) (_ : z ∈ c) : r z ≤ L := by
      unfold r
      split
      · exact ht _ (by assumption)
      · exact Nat.zero_le _
    have h2 (z : Z) (_ : z ∈ c) : g ∈ thick (j z) (r z) := by
      unfold r
      split
      · exact hv _ (by assumption)
      · exact in_thick.mpr fun _ h => by omega
    refine le_trans (le_of_eq ?_) (W.cut hg hc r h1 h2)
    calc
      _ = ∑ z ∈ u, W.m z * r z := sum_congr rfl fun z hz => by simp [r,hz]
      _ = _ := sum_subset hu fun z _ hz => by simp [r,hz]
theorem cost (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g) (hv : ∀ z ∈ c, eval (j z) g = 0) :
    (∑ z ∈ c, W.m z) ≤ n+1 := by
  simpa using W.cut hg hc (fun _ => 1) (fun _ _ => hl)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval]; exact hv z hz))
theorem atom (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g) {z : Z} (hz : z ∈ c)
    (hv : eval (j z) g = 0) : W.m z ≤ n+1 := by
  simpa only [sum_singleton,trim] using (W.trim (singleton_subset_iff.mpr hz)).cost
    hl hg hc (fun i hi => by rwa [mem_singleton.mp hi])
theorem retain (hu : u ⊆ c) (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g)
    (hv : ∀ z ∈ c, z ∉ u → eval (j z) g = 0) :
    (∑ z ∈ c, W.m z) - (n+1) ≤ ∑ z ∈ u, (W.trim hu).m z := by
  have hh : (∑ z ∈ c \ u, W.m z) ≤ n+1 :=
    (W.trim sdiff_subset).cost hl hg hc
      (fun z hz => hv z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
  change _ ≤ ∑ z ∈ u, W.m z
  rw [sum_sdiff_eq_sub hu] at hh
  linarith
end Weights
end Koala73.Geometry
end
end
