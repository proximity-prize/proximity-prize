import ProximityPrize.SubmissionLower.ThinDef
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2.Thin
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def tax (a k : ℕ) := a*(a+1)/2+k*(k+1)/2

private theorem fiber_card (B J q k : ℕ) (hq : q ≤ B) (hk : k ≤ min q J) :
    ((gradeExpFinset2 B J q).filter (fun e => e 1 + e 2 = k)).card = min k (J-k)+1 := by
  refine Eq.trans ?_ (Finset.card_range _)
  apply Finset.card_bij (fun e _ => e 2)
  · intro e he
    simp only [gradeExpFinset2,Finset.mem_filter,mem_jetExpFinset,grade2,jetOrder2] at he
    rw [Finset.mem_range];omega
  · intro e he f hf hef
    simp only [gradeExpFinset2,Finset.mem_filter,mem_jetExpFinset,grade2,jetOrder2] at he hf
    ext n
    fin_cases n
    · change e 0 = f 0; omega
    · change e 1 = f 1; omega
    · exact hef
  · intro u hu
    have hu' := Finset.mem_range.mp hu
    refine ⟨Finsupp.equivFunOnFinite.symm ![q-k,k-u,u],?_,rfl⟩
    simp [gradeExpFinset2, mem_jetExpFinset,grade2,jetOrder2]
    omega

theorem grade_tax (B J q : ℕ) (hq : q ≤ B) :
    (∑ e ∈ gradeExpFinset2 B J q,tax (e 0) (e 1 + e 2)) =
      ∑ k ∈ Finset.range (min q J+1), tax (q-k) k * (min k (J-k)+1) := by
  let l := fun e : Fin 3 →₀ ℕ => e 1 + e 2
  have him : ∀ e ∈ gradeExpFinset2 B J q, l e ∈ Finset.range (min q J+1) := by
    intro e he
    simp only [gradeExpFinset2,Finset.mem_filter,mem_jetExpFinset,grade2,jetOrder2] at he
    rw [Finset.mem_range];unfold l; omega
  rw [← Finset.sum_fiberwise_of_maps_to him]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← fiber_card B J q k hq hkk,Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro e he
  simp only [gradeExpFinset2,Finset.mem_filter,mem_jetExpFinset,grade2] at he
  rw [show e 0 = q-k by omega,show e 1 + e 2 = k by omega]

end
end Koala6971.Order2.Thin
