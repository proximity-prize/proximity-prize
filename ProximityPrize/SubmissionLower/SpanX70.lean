import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false

namespace MvPolynomial
theorem cancel_X70 {σ k : Type} [Field k] {s : Set σ} {i : σ} (hi : i ∉ s)
    (p : MvPolynomial σ k) (hp : MvPolynomial.X i * p ∈ Ideal.span (MvPolynomial.X '' s)) :
    p ∈ Ideal.span (MvPolynomial.X '' s) := by
  classical
  let I := Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ k))
  let e : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    aeval fun j => if j ∈ s then 0 else MvPolynomial.X j
  have he (j) : e (MvPolynomial.X j) = if j ∈ s then 0 else MvPolynomial.X j := aeval_X _ _
  have hker : I ≤ RingHom.ker e.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    change e (MvPolynomial.X j) = 0
    simp [he,hj]
  have hz : e (MvPolynomial.X i * p) = 0 := hker hp
  rw [map_mul,he,if_neg hi] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
  let q := Ideal.Quotient.mk I
  have hq : q.comp e.toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (e (C a)) = q (C a)
      rw [show e (C a) = C a from e.commutes a]
    · intro j
      change q (e (MvPolynomial.X j)) = _
      rw [he]
      split
      · rw [map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (show MvPolynomial.X j ∈ I from Ideal.subset_span ⟨j,by assumption,rfl⟩)).symm
      · rfl
  change p ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q p = 0
  rw [← hq, RingHom.comp_apply]
  exact (congrArg q hzero).trans (map_zero q)
end MvPolynomial
