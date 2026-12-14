import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open MeasureTheory
namespace Cells67
noncomputable section
abbrev E := Fin 4 →₀ ℕ
abbrev V := Fin 4 → ℝ
def cell (n : ℕ) (e : E) : Set V :=
  Set.univ.pi fun i => Set.Ico ((e i : ℝ) / n) (((e i : ℝ)+1) / n)
def region (n : ℕ) (S : Set E) : Set V := ⋃ e : S, cell n e.val
theorem value (n : ℕ) (S : Set E) (hn : 0 < n) (hs : S.Finite) :
    volume.real (region n S) = (S.ncard : ℝ) / (n:ℝ)^4 := by
  classical
  letI := hs.fintype
  have hn' : 0 < (n : ℝ) := by positivity
  have hdis : Pairwise (fun i j : S => Disjoint (cell n i.val) (cell n j.val)) := by
    intro i j h
    refine Set.disjoint_left.mpr fun {x} hi hj => h ?_
    have he (e : E) (hx : x ∈ cell n e) (l : Fin 4) : ⌊x l * n⌋₊ = e l := by
      have hh := hx l (Set.mem_univ _)
      have hl := (div_le_iff₀ hn').mp hh.1
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr ⟨hl,(lt_div_iff₀ hn').mp hh.2⟩
    exact Subtype.ext (Finsupp.ext fun l => (he _ hi l).symm.trans (he _ hj l))
  have hvol (e : E) : volume (cell n e) = ENNReal.ofReal ((n:ℝ)⁻¹)^4 := by
    rw [cell,Real.volume_pi_Ico]
    simp [add_div,one_div]
  unfold region
  rw [measureReal_iUnion_fintype hdis (fun i => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      (fun i => by rw [hvol]; finiteness)]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simp [measureReal_def,hvol,ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)⁻¹),
    div_eq_mul_inv]
end
end Cells67
