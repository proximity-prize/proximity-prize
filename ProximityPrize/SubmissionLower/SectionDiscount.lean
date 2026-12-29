import ProximityPrize.SubmissionLower.SectionProject
import ProximityPrize.SubmissionLower.SectionSlice
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)} {ρ : Type*}

private theorem sum_bound {s : Finset ρ} {u v : ρ → ℕ} {r r' a b m n z : ℕ}
    (hr : r ≤ r' + ∑ i ∈ s, u i) (hv : ∀ i ∈ s, u i ≤ m * v i)
    (h : n.factorial * (a * ∑ i ∈ s, v i) ≤ b * z) :
    a * n.factorial * r ≤ a * n.factorial * r' + b * m * z := by
  apply (Nat.mul_le_mul_left (a*n.factorial) hr).trans
  rw [mul_add]
  apply Nat.add_le_add_left
  have hx := Finset.sum_le_sum hv
  rw [← Finset.mul_sum] at hx
  apply (Nat.mul_le_mul_left (a*n.factorial) hx).trans
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m h

variable [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {H : Submodule (Param K ν) (MvPolynomial τ (Param K ν))}
variable {n a b : ℕ} {d : ℕ → ℕ}

theorem Aligned.discount_rank (h : Aligned E F e j) (ord : MonomialOrder τ)
    [Module.Finite K V] (hv : V ≤ boxSpace E K D w A)
    (s : Finset ρ) (j₀ : ρ → τ) (c : ρ → K) (hd : Fintype.card τ = n+1)
    (hstage : Stage H (enlarge (liftSystem (Param K ν) (generic e K) V)) ⊥ (n+1) d)
    (hpair : Set.InjOn (fun i => (j₀ i,c i)) ↑s)
    (hab : (∏ i ∈ s, two (Param K ν) (factor (j₀ i)
      (algebraMap K (Param K ν) (c i))))^a ≤ H^b) :
    a * n.factorial * finrank K V ≤
      a * n.factorial * finrank K (discount V
        (∏ i ∈ s, factor (e (.inl (j₀ i))) (c i))) +
      b * (∏ i, (gone j A i+1)) * d n := by
  have hp : Set.InjOn (fun i => (e (.inl (j₀ i)),c i)) ↑s := by
    intro i hi l hl he
    apply hpair hi hl
    simpa only [Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
  have hs := slice_rank_sum V s (fun i => e (.inl (j₀ i))) c hp
  have hb := axis_rank_bound s j₀ (fun i => algebraMap K (Param K ν) (c i))
    hd (Nat.zero_lt_succ _) hstage hab
  exact sum_bound (m := ∏ i, (gone j A i+1)) hs
    (fun i _ => h.axis_rank ord hv (j₀ i) (c i)) hb
end Atlas71.Multi
end

