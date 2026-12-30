import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Query7108
import ProximityPrize.SubmissionLower.Tiny7101

set_option linter.all false
set_option Elab.async false
/- Restriction retains the chord anchor. -/
set_option autoImplicit false
section
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
  {F : Decoders} {a : ℕ} {w : K}
theorem restrict {n : ℕ} (h : Chord r g t B V F a w)
    (hn : 132973481616967378 ≤ n) (ht : n ≤ t.card) :
    ∃ s ⊆ t, n = s.card ∧ Chord r g s B V F a w := by
  have hu : n - 1 ≤ (t.erase w).card := by
    rw [Finset.card_erase_of_mem h.anchor]
    omega
  obtain ⟨u, hus, he⟩ := Finset.exists_subset_card_eq hu
  have hw : w ∉ u := fun m => (Finset.mem_erase.mp (hus m)).1 rfl
  have hsub : insert w u ⊆ t :=
    Finset.insert_subset h.anchor (Finset.Subset.trans hus (Finset.erase_subset w t))
  have heq : n = (insert w u).card := by
    rw [Finset.card_insert_of_notMem hw, he]
    omega
  refine ⟨_, hsub, heq, ?_⟩
  exact {
    inj := fun _ hx _ hy => h.inj (hsub hx) (hsub hy)
    degree := fun z hz => h.degree z (hsub hz)
    mass := fun z hz => h.mass z (hsub hz)
    large := heq ▸ hn
    prime := h.prime
    fixed := fun z hz => h.fixed z (hsub hz)
    anchor := Finset.mem_insert_self _ _
    zero := h.zero
    nonzero := h.nonzero
    sites := h.sites
    sep := h.sep
    width := h.width
    cap := h.cap
    price := h.price
    slope := h.slope
    affine := h.affine
    safe := fun z hz => h.safe z (hsub hz)
    height := fun z hz => h.height z (hsub hz)
    clean := fun z hz => h.clean z (hsub hz)
    apart := fun z hz y hy => h.apart z (hsub hz) y (hsub hy)
    residue := fun z hz => h.residue z (hsub hz)
  }
theorem exclude_large {n l u : ℕ} (proof : ExcludeAt n l u)
    (hn : 132973481616967378 ≤ n)
    (h : Chord r g t B V F a w) (ht : n ≤ t.card)
    (mass : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + l ≤ B.natDegree) (hi : B.natDegree ≤ a + u) : False := by
  obtain ⟨s, hs, eq, small⟩ := restrict h hn ht
  exact proof small eq (fun z hz => mass z (hs hz)) lo hi
end GoalPacket7101
end


namespace ProximityPrize.Benchmark
open Koala73.Slices.Orbit.Hemlock7101

theorem join7115 (scalar : CJ0.ScalarList 178315 9999999999999999)
    (lower : GoalPacket7101.ExcludeAt 264940000000000000 1 1049)
    (upper : GoalPacket7101.ExcludeAt 264940000000000000 1049 5516) :
    ProtocolClaim 7116 417 1304 := by
  apply reduction scalar
  intro r g t B V F a w h ht hm lo hi
  have hb := pole_bound h (by omega) hm hi
  by_cases cut : B.natDegree ≤ a + 1049
  · exact GoalPacket7101.exclude_large lower (by decide) h ht hm (by omega) cut
  exact GoalPacket7101.exclude_large upper (by decide) h ht hm (by omega) (by omega)
theorem join7116 (h₀ : ℕ) (scalar : CJ0.ScalarList 178315 9999999999999999)
    (lower : GoalPacket7101.ExcludeAt 264940000000000000 1 h₀)
    (upper : GoalPacket7101.ExcludeAt 264940000000000000 (h₀+1) 5516) :
    ProtocolClaim 7116 417 1304 := by
  apply reduction scalar
  intro r g t B V F a w h ht hm lo hi
  have hb := pole_bound h (by omega) hm hi
  by_cases cut : B.natDegree ≤ a + h₀
  · exact GoalPacket7101.exclude_large lower (by decide) h ht hm (by omega) cut
  exact GoalPacket7101.exclude_large upper (by decide) h ht hm (by omega) (by omega)
end ProximityPrize.Benchmark
