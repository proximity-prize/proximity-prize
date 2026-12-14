import ProximityPrize.Benchmark.TargetLower

/-!
For two commuting contractions on a decreasing filtration, the dimensions
of the successive quotients, divided by their layer number plus one, decrease.
The ambient space itself need not be finite dimensional.
-/

namespace Koala6977.Shadow

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
open Module

/-- A map that detects the lower piece induces an injection of subquotients. -/
theorem step_le (f : E →ₗ[K] E) (U upperX T upperY : Submodule K E)
    [FiniteDimensional K upperX] [FiniteDimensional K upperY]
    (hUX : U ≤ upperX) (hTY : T ≤ upperY)
    (hxy : ∀ x ∈ upperX, f x ∈ upperY) (hu : ∀ x ∈ upperX, f x ∈ T → x ∈ U) :
    finrank K upperX - finrank K U ≤ finrank K upperY - finrank K T := by
  let g : upperX →ₗ[K] E ⧸ T := (T.mkQ.comp f).domRestrict upperX
  let p : upperY →ₗ[K] E ⧸ T := T.mkQ.domRestrict upperY
  have hr : LinearMap.range g ≤ LinearMap.range p := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨f x, hxy x x.property⟩, rfl⟩
  let i : LinearMap.ker g →ₗ[K] U :=
    (upperX.subtype.comp (LinearMap.ker g).subtype).codRestrict U (by
      intro x
      apply hu x.val x.val.property
      exact (Submodule.Quotient.mk_eq_zero T).mp x.property)
  let j : T →ₗ[K] LinearMap.ker p :=
    (Submodule.inclusion hTY).codRestrict _ (by
      intro x
      exact (Submodule.Quotient.mk_eq_zero T).mpr x.property)
  have hi : Function.Injective i := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun v : U => v.val) h))
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun v : LinearMap.ker p => v.val.val) h)
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le hUX
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have ht := LinearMap.finrank_le_finrank_of_injective hj
  have hs := Submodule.finrank_mono hr
  have hg := g.finrank_range_add_finrank_ker
  have hp := p.finrank_range_add_finrank_ker
  omega

variable (V : ℕ → Submodule K E) (A B : E →ₗ[K] E)

def flag : ℕ → ℕ → Submodule K E
  | n, 0 => V (n+1)
  | 0, _+1 => V 0
  | n+1, j+1 => V (n+1) ⊓ (flag n j).comap A

theorem flag_le (hv : Antitone V) (n j : ℕ) : flag V A n j ≤ V n := by
  cases j with
  | zero => rw [flag]; exact hv (Nat.le_succ _)
  | succ j => cases n with
    | zero => rw [flag]
    | succ n => rw [flag]; exact inf_le_left

theorem flag_mono (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (n j : ℕ) : flag V A n j ≤ flag V A n (j+1) := by
  induction n generalizing j with
  | zero =>
    rw [flag]
    exact flag_le V A hv 0 j
  | succ n ih =>
    cases j with
    | zero =>
      rw [flag, flag, flag]
      exact fun x hx => ⟨hv (Nat.le_succ _) hx, ha (n+1) x hx⟩
    | succ j =>
      rw [flag, flag]
      exact fun _ hx => ⟨hx.1, ih j hx.2⟩

theorem flag_full (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n) (n : ℕ) :
    flag V A n (n+1) = V n := by
  induction n with
  | zero => rw [flag]
  | succ n ih =>
    rw [flag, ih]
    exact le_antisymm inf_le_left (fun x hx => ⟨hx, ha n x hx⟩)

theorem flag_B (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x))
    (n j : ℕ) (x : E) (hx : x ∈ flag V A (n+1) j) :
    B x ∈ flag V A n j := by
  induction j generalizing n x with
  | zero =>
    rw [flag] at hx ⊢
    exact hb (n+1) x hx
  | succ j ih =>
    rw [flag] at hx
    cases n with
    | zero => rw [flag]; exact hb 0 x hx.1
    | succ n =>
      rw [flag]
      refine ⟨hb (n+1) x hx.1, ?_⟩
      change A (B x) ∈ flag V A n j
      rw [comm]
      exact ih n (A x) hx.2

theorem flag_detect (comm : ∀ x, A (B x) = B (A x))
    {N : ℕ} (detect : ∀ n < N, ∀ x ∈ V (n+1), A x ∈ V (n+1) →
      B x ∈ V (n+1) → x ∈ V (n+2))
    (n j : ℕ) (hn : n < N) (hj : j ≤ n) (x : E)
    (hx : x ∈ flag V A (n+1) (j+1)) (hy : B x ∈ flag V A n j) :
    x ∈ flag V A (n+1) j := by
  induction j generalizing n x with
  | zero =>
    rw [flag, flag] at hx
    rw [flag] at hy ⊢
    exact detect n hn x hx.1 hx.2 hy
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [flag] at hx hy ⊢
      refine ⟨hx.1, ih n (by omega) (by omega) (A x) hx.2 ?_⟩
      rw [← comm]
      exact hy.2

private theorem adjacent_sum (n : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ j ≤ n, b (j+1) ≤ a j) (hb : ∀ j ≤ n, b j ≤ a j) :
    (n+1) * (∑ j ∈ Finset.range (n+2), b j) ≤
    (n+2) * (∑ j ∈ Finset.range (n+1), a j) := by
  calc
    _ = (∑ j ∈ Finset.range (n+2), j * b j) +
        ∑ j ∈ Finset.range (n+2), (n+1-j) * b j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Nat.add_mul, Nat.add_sub_of_le (by have := Finset.mem_range.mp hj; omega)]
    _ = ∑ j ∈ Finset.range (n+1), ((j+1) * b (j+1) + (n+1-j) * b j) := by
      rw [Finset.sum_range_succ' (fun j => j * b j),
        Finset.sum_range_succ (fun j => (n+1-j) * b j), zero_mul,
        Nat.sub_self, zero_mul, add_zero, add_zero, Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      apply (Nat.add_le_add (Nat.mul_le_mul_left _ (ha j hj'))
        (Nat.mul_le_mul_left _ (hb j hj'))).trans
      rw [← Nat.add_mul, show j + 1 + (n + 1 - j) = n + 2 by omega]

noncomputable def inc (n j : ℕ) := finrank K (flag V A n (j+1)) - finrank K (flag V A n j)

theorem sum_inc (hv : Antitone V) [∀ i, FiniteDimensional K (V i)]
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), inc V A n j) =
      finrank K (V n) - finrank K (V (n+1)) := by
  have hs (m : ℕ) : (∑ j ∈ Finset.range m, inc V A n j) + finrank K (V (n+1)) =
      finrank K (flag V A n m) := by
    induction m with
    | zero => rw [Finset.sum_range_zero, zero_add, flag]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_comm _ (inc V A n m), add_assoc, ih, inc]
      have : FiniteDimensional K (flag V A n (m+1)) :=
        Submodule.finiteDimensional_of_le (flag_le V A hv n (m+1))
      exact Nat.sub_add_cancel (Submodule.finrank_mono (flag_mono V A hv ha n m))
  have h := hs (n+1)
  rw [flag_full V A ha n] at h
  omega

/-- Two commuting directions, jointly injective on each positive graded piece,
give the binary homogeneous shadow inequality. -/
theorem shadow_two (hv : Antitone V) [∀ i, FiniteDimensional K (V i)]
    (ha : ∀ n, ∀ x ∈ V (n+1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n+1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x)) (n : ℕ)
    (detect : ∀ i < n+1, ∀ x ∈ V (i+1), A x ∈ V (i+1) →
      B x ∈ V (i+1) → x ∈ V (i+2)) :
    (n+1) * (finrank K (V (n+1)) - finrank K (V (n+2))) ≤
    (n+2) * (finrank K (V n) - finrank K (V (n+1))) := by
  have hfinite (m j : ℕ) : FiniteDimensional K (flag V A m j) :=
    Submodule.finiteDimensional_of_le (flag_le V A hv m j)
  rw [← sum_inc V A hv ha (n+1), ← sum_inc V A hv ha n]
  apply adjacent_sum
  · intro j hj
    apply step_le A _ _ _ _ (flag_mono V A hv ha _ _) (flag_mono V A hv ha _ _)
    · intro x hx
      rw [flag] at hx
      exact hx.2
    · intro x hx h
      rw [flag] at hx ⊢
      exact ⟨hx.1, h⟩
  · intro j hj
    exact step_le B _ _ _ _ (flag_mono V A hv ha _ _) (flag_mono V A hv ha _ _)
      (flag_B V A B hb comm n (j+1))
      (flag_detect V A B comm detect n j (Nat.lt_succ_self _) hj)

end Koala6977.Shadow
