import ProximityPrize.SubmissionLower.TwinRank0
import ProximityPrize.SubmissionLower.TwinRank1
import ProximityPrize.SubmissionLower.TwinRank2
import ProximityPrize.SubmissionLower.TwinRank3
section set_option autoImplicit false
namespace TwinCone.Fixed

noncomputable def broad : Finset Vec := lattice 5 P0.m ∪ lattice 6 P2.m
noncomputable def kernel : Finset Vec := lattice 5 P1.m ∪ lattice 6 P3.m

theorem separate (m n : Mat) : Disjoint (lattice 5 m) (lattice 6 n) := by
  rw [Finset.disjoint_left]
  intro x h k
  have a := lattice_dim h
  have b := lattice_dim k
  omega

theorem broad_card : broad.card = 20524906356465580634 + 367990682520535942 := by
  rw [broad,Finset.card_union_of_disjoint (separate _ _),card0,card2]
theorem kernel_card : kernel.card = 8206102292170824502 + 273875841166697244 := by
  rw [kernel,Finset.card_union_of_disjoint (separate _ _),card1,card3]

theorem broad_mem (x : Vec) : x ∈ broad ↔ region false x := by
  rw [broad,Finset.mem_union,region,mem0,mem2]
theorem kernel_mem (x : Vec) : x ∈ kernel ↔ region true x := by
  rw [kernel,Finset.mem_union,region,mem1,mem3]

theorem subset : kernel ⊆ broad := by
  intro x h
  rw [kernel_mem,region] at h
  rw [broad_mem,region]
  rcases h with h|h
  · obtain ⟨q,b,c,f,t,rfl⟩ := length5 x (low_len h)
    exact Or.inl ⟨h.1,h.2.1,relax h.2.2⟩
  · obtain ⟨q,b,c,f,t,d,rfl⟩ := length6 x (high_len h)
    exact Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      good_signs h.2.2.2.2.2.2⟩

theorem debit : (broad \ kernel).card = 12412918905648594830 := by
  rw [Finset.card_sdiff_of_subset subset,broad_card,kernel_card]

end TwinCone.Fixed
end
