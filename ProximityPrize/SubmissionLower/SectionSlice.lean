import ProximityPrize.SubmissionLower.SectionAxis
import ProximityPrize.SubmissionLower.SectionTheorem
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical
universe u
section
variable {σ τ K : Type u} [Field K]
variable {j : σ} (e : {x : σ // x ≠ j} ≃ τ) (c : K)

def keep : τ ↪ σ := e.symm.toEmbedding.trans (Function.Embedding.subtype _)

def cut : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  aeval fun x => if h : x ≠ j then «X» (e ⟨x,h⟩) else C c

theorem cut_keep (x : τ) : cut e c («X» (keep e x)) = «X» x := by
  change cut e c («X» (e.symm x).val) = _
  rw [cut, aeval_X, dif_pos (e.symm x).property]
  simp

theorem cut_factor : cut e c (factor j c) = 0 := by
  simp [factor,cut]

theorem cut_axis : (rename (keep e)).comp (cut e c) = axis j c := by
  apply MvPolynomial.algHom_ext
  intro x
  by_cases h : x = j
  · subst x
    simp [cut]
  simp only [AlgHom.comp_apply,axis_X,if_neg h,cut,aeval_X,dif_pos h,rename_X]
  change («X» (e.symm (e ⟨x,h⟩)).val : MvPolynomial σ K) = «X» x
  simp

theorem cut_rank (V : Submodule K (MvPolynomial σ K)) :
    finrank K (V.map (axis j c).toLinearMap) = finrank K (V.map (cut e c).toLinearMap) := by
  let r := (rename (keep e) : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toLinearMap
  have hr : Function.Injective r := rename_injective _ (keep e).injective
  rw [← cut_axis e c]
  change finrank K (V.map (r.comp (cut e c).toLinearMap)) = _
  rw [Submodule.map_comp]
  exact ((V.map (cut e c).toLinearMap).equivMapOfInjective r hr).symm.finrank_eq
end

variable {σ K : Type u} {ι : Type*} [Field K] [Fintype σ]
variable {n a b : ℕ} {d : ℕ → ℕ}
variable {D V : Submodule K (MvPolynomial σ K)}

theorem axis_rank_bound [Module.Finite K V] (s : Finset ι) (j : ι → σ) (c : ι → K)
    (hn : Fintype.card σ = n) (hp : 0 < n)
    (hstage : Stage D (enlarge V) ⊥ n d)
    (hab : (∏ i ∈ s, two K (factor (j i) (c i)))^a ≤ D^b) :
    (n-1).factorial * (a * ∑ i ∈ s, finrank K (V.map (axis (j i) (c i)).toLinearMap)) ≤
      b * d (n-1) := by
  let τ := ULift.{u} (Fin (n-1))
  have ht : Fintype.card τ = n-1 := by simp [τ]
  have hsize (i : ι) : Fintype.card {x : σ // x ≠ j i} = n-1 := by
    rw [Fintype.card_subtype_compl (fun x => x = j i), Fintype.card_subtype_eq, hn]
  let e (i : ι) : {x : σ // x ≠ j i} ≃ τ :=
    (Fintype.equivFinOfCardEq (hsize i)).trans Equiv.ulift.symm
  letI := hstage.good.2
  letI := hstage.finite
  have hm : Motion D (enlarge V) ⊥ (Fintype.card τ + 1) d := by
    rw [ht,Nat.sub_add_cancel hp]
    exact hstage.motion
  have h := motion_sections (s:=s) (V:=V) MonomialOrder.lex _ (fraction_model K τ).injective
    (fun i => keep (e i)) (fun i => cut (e i) (c i)) (fun i _ => cut_keep _ _)
    (le_refl (enlarge V)) (fun i => factor (j i) (c i)) (fun i _ => factor_ne _ _)
    (fun i _ => cut_factor _ _) hstage.good.1 hab hm
  rw [ht] at h
  have he (i : ι) : finrank K (V.map (axis (j i) (c i)).toLinearMap) =
      finrank K (V.map (cut (e i) (c i)).toLinearMap) := cut_rank (e i) (c i) V
  simpa only [he] using h

theorem slice_rank [Module.Finite K V] (s : Finset ι) (j : ι → σ) (c : ι → K)
    (hn : Fintype.card σ = n) (hp : 0 < n)
    (hstage : Stage D (enlarge V) ⊥ n d)
    (hpair : Set.InjOn (fun i => (j i,c i)) ↑s)
    (hab : (∏ i ∈ s, two K (factor (j i) (c i)))^a ≤ D^b) :
    a * (n-1).factorial * finrank K V ≤
      a * (n-1).factorial * finrank K (slice V (∏ i ∈ s, factor (j i) (c i))) +
      b * d (n-1) := by
  have h := Nat.mul_le_mul_left (a * (n-1).factorial) (slice_rank_sum V s j c hpair)
  rw [Nat.mul_add] at h
  apply h.trans
  apply Nat.add_le_add_left
  rw [Nat.mul_comm a, Nat.mul_assoc]
  exact axis_rank_bound s j c hn hp hstage hab

end Koala29.Sections
end
