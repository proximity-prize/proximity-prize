import ProximityPrize.SubmissionLower.P16Arc029
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Pine71.Contact
open ProximityPrize.Benchmark Koala73.Protocol Finset
variable {k : Type} [Field k] {z : K}

def grid (ρ : K →+* k) := fun i => ρ (P1.node i)
def word (ρ : K →+* k) (fam : Family) := fun i => ρ (fam.r i)

theorem grid_inj (ρ : K →+* k) : Function.Injective (grid ρ) :=
  ρ.injective.comp P1.node.injective

def Fits (fam : Family) (d : ℕ) :=
  ∀ z ∈ fam.labels,(fam.g z).natDegree ≤ d

theorem chosen (ρ : K →+* k) (fam : Family) (hz : z ∈ fam.labels) :
    ∃ s : Finset I,s.card=178305 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

end Pine71.Contact
end
