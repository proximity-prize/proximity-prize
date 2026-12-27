import ProximityPrize.SubmissionLower.LiftChoose
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AtlasFiltration71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K L : Type} [Field K] [Field L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)}
variable (e : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → K))
def zoomSections (w : σ → ℕ) (t : ℕ) : Submodule K R where
  carrier := {f | f ∈ boxSpace e K 880210 289350 A ∧ ∀ x ∈ Γ, WOrd w x f t}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => WOrd.zero _ _ _⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1,fun x hx => (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1,fun x hx => (hf.2 x hx).smul c⟩
theorem zoomSections_le (w : σ → ℕ) (t : ℕ) :
    zoomSections e A Γ w t ≤ boxSpace e K 880210 289350 A := fun _ hf => hf.1
instance finite_zoomSections [Fintype σ] [Fintype ι] (w : σ → ℕ) (t : ℕ) :
    Module.Finite K (zoomSections e A Γ w t) := by
  have := (box_good e K 880210 289350 A).2
  exact Submodule.finiteDimensional_of_le (zoomSections_le e A Γ w t)
theorem zoomSections_rank [Fintype σ] [Fintype ι] [Algebra L K] (ord : MonomialOrder σ)
    (n : ℕ) (p : Fin n → MvPolynomial σ L)
    (li : LinearIndependent L p) (hb : ∀ j, p j ∈ boxSpace e L 880210 289350 A)
    (ho : ∀ j x, x ∈ Γ → ∃ y : σ → L, algebraMap L K ∘ y = x ∧ WOrd w y (p j) t) :
    n ≤ Module.finrank K (zoomSections e A Γ w t) := by
  let V := Submodule.span L (Set.range p)
  have hn : n = Module.finrank L V := by
    simpa [V] using (finrank_span_eq_card li).symm
  rw [hn]
  have : Module.Finite L V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  apply larger_rank K ord
  have h : V ≤ ((zoomSections e A Γ w t).restrictScalars L).comap
      (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change MvPolynomial.map (algebraMap L K) (p j) ∈ zoomSections e A Γ w t
    refine ⟨(mem_restrictSupport_iff _).mpr
      (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
    intro x hx
    obtain ⟨y,rfl,hy⟩ := ho j x hx
    exact hy.map _
  exact fun f hf => h hf
end Atlas71.Multi
end
end
noncomputable section
namespace Atlas71.Lift
open Atlas71 Atlas71.Multi Iris71.Geo Koala73.Geometry
open Atlas71.Physical (marks5 loadWeights)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)

def zoomLayers (g : Decoders) (w : K) (t : Finset K) (h A B i τ C : ℕ) : System :=
  zoomSections slots ![A-1,B-1] (marks5 g w t) (loadWeights τ C) (i+1)

end Atlas71.Lift
end
