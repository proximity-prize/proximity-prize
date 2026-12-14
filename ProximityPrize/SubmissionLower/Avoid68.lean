import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false

theorem avoid_finite_subspaces68 {k E ι : Type*} [Field k] [Infinite k] [AddCommGroup E]
    [Module k E] (p : ι → Submodule k E) (hp : ∀ i, p i ≠ ⊤) (s : Finset ι) :
    ∃ x : E, ∀ i ∈ s, x ∉ p i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ : ∃ y, y ∉ p j := by
      by_contra! h
      exact hp j (top_unique fun z _ => h z)
    let B (i : ι) := {c : k | x + c • y ∈ p i}
    have hf (i) (hi : i ∈ insert j s) : (B i).Finite := by
      apply Set.Subsingleton.finite
      intro c hc d hd
      by_contra h
      have hsub : (c - d) • y ∈ p i := by
        simpa [sub_smul] using (p i).sub_mem (show x + c • y ∈ p i from hc)
          (show x + d • y ∈ p i from hd)
      have hmem : y ∈ p i := by
        simpa [smul_smul, sub_ne_zero.mpr h] using (p i).smul_mem (c - d)⁻¹ hsub
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hy hmem
      · exact hx i hi (by simpa using (p i).sub_mem (show x + c • y ∈ p i from hc) ((p i).smul_mem c hmem))
    obtain ⟨c, hc⟩ := ((insert j s).finite_toSet.biUnion hf).exists_notMem
    exact ⟨x + c • y, fun i hi h => hc (Set.mem_biUnion hi h)⟩
