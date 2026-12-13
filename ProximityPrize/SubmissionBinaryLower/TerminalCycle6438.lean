import ProximityPrize.SubmissionBinaryLower.Terminal512Cut6436

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6438Cycle
open Polynomial Module
open scoped BigOperators
variable {K I : Type*} [Field K] [CharP K 2]

/-- A cyclic recurrence of length six puts the Frobenius powers in a space of dimension at most eight. -/
theorem closes (u : I → K) (a b c r : K) (rn : r ≠ 0)
    (h : ∀ i, (u i ^ 2048) ^ 2 = a * (u i ^ 2048) + b * (u i ^ 2) + c * u i)
    (period : ∀ i, u i ^ (2 ^ 64 : ℕ) = r * u i)
    (li : LinearIndependent K (fun n : Fin 9 => u ^ (2 ^ n.val : ℕ))) : False := by
  classical
  let v (k : ℕ) := u ^ (2 ^ (11*k) : ℕ)
  let g : Fin 8 → I → K := fun n =>
    if n.val = 0 then u^2 else if n.val = 1 then u^4 else v (n.val-2)
  let M := Submodule.span K (Set.range g)
  have gen (n : Fin 8) : g n ∈ M := Submodule.subset_span ⟨n,rfl⟩
  have two : u^2 ∈ M := gen 0
  have four : u^4 ∈ M := gen 1
  have last : v 6 = r^4 • (u^4) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    unfold v
    rw [Pi.pow_apply, show (2^(11*6):ℕ)=2^64*4 by decide, pow_mul, period i, mul_pow]
  have low (k : ℕ) (hk : k < 6) : v k ∈ M := by
    have gg : g ⟨k+2,by omega⟩ = v k := by simp [g]
    exact gg ▸ gen _
  have mem (k : ℕ) (hk : k ≤ 6) : v k ∈ M := by
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact low k hlt
    · exact last.symm ▸ M.smul_mem (r^4) four
  have recu (k : ℕ) (hk : k ≤ 6) : (v k)^2 ∈ M := by
    induction k with
    | zero => simpa [v] using two
    | succ k ih =>
      let N : ℕ := 2 ^ (11*k)
      have step : (v (k+1))^2 =
          (a^N) • v (k+1) + (b^N) • (v k)^2 + (c^N) • v k := by
        funext i
        have hi := congrArg (fun z : K => z ^ (2^(11*k) : ℕ)) (h i)
        simp only [add_pow_char_pow, mul_pow] at hi
        have eq : 2^(11*(k+1)) = 2048*N := by
          unfold N
          rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
          rfl
        simp only [v, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eq, pow_mul _ 2048]
        rw [pow_right_comm, pow_right_comm (u i) (2^(11*k)) 2]
        exact hi
      rw [step]
      exact M.add_mem (M.add_mem (M.smul_mem _ (mem _ hk)) (M.smul_mem _ (ih (by omega))))
        (M.smul_mem _ (mem _ (by omega)))
  have eight : (u^4)^2 ∈ M := by
    have h6 := recu 6 le_rfl
    rw [last, smul_pow] at h6
    exact (M.smul_mem_iff (pow_ne_zero _ (pow_ne_zero _ rn))).mp h6
  have stable (x : I → K) (hx : x ∈ M) : x^2 ∈ M := by
    refine Submodule.span_induction (p := fun y _ => y^2 ∈ M) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩
      unfold g
      split
      · simpa only [← pow_mul] using four
      split
      · exact eight
      exact recu _ (by omega)
    · rw [zero_pow (by decide)]
      exact M.zero_mem
    · intro x y _ _ hx hy
      have hh : (x+y)^2=x^2+y^2 := by
        funext i
        simp only [Pi.pow_apply, Pi.add_apply]
        rw [add_sq, CharTwo.two_eq_zero (R:=K), zero_mul, zero_mul, add_zero]
      rw [hh]
      exact M.add_mem hx hy
    · intro t x _ hx
      rw [smul_pow]
      exact M.smul_mem _ hx
  have all (n : ℕ) : u^(2^n : ℕ) ∈ M := by
    induction n with
    | zero => simpa [v] using mem 0 (by decide)
    | succ n ih =>
      rw [pow_succ, pow_mul]
      exact stable _ ih
  have sub : Submodule.span K (Set.range (fun n : Fin 9 => u ^ (2 ^ n.val : ℕ))) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact all _
  letI : Module.Finite K M := Module.Finite.span_of_finite K (Set.finite_range g)
  have bound := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R:=K) g)
  rw [finrank_span_eq_card li, Fintype.card_fin, Fintype.card_fin] at bound
  omega

end ProximityPrize.SubmissionBinaryLower.B6438Cycle
