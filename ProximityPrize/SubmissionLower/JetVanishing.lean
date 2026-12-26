import ProximityPrize.SubmissionLower.JetFrame
set_option linter.all false
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JetInfinity
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {d n m : ℕ} {F G : Form k} {x y : Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Z" => (Polynomial.X : Polynomial k)
variable {P : Polynomial k} {S : Finset Shape}

theorem turn_mono_degree (hd : 3 ≤ d) (hp : P.natDegree ≤ d)
    (x : Shape) (p : Polynomial k) :
    (eval (state P) (twist d (monomial x p))).natDegree + ord x ≤ p.natDegree + d*x.degree := by
  have h₀ (i : Coord) := Polynomial.natDegree_pow_le_of_le (x i) (turn_eval_degree hd hp i)
  have he := Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le (le_refl p.natDegree) (h₀ 0))
        (h₀ 1)) (h₀ 2)) (h₀ 3)
  have eq :
      eval (state P) (twist d (monomial x p)) =
      p * (eval (state P) (twist d (xx 0)))^(x 0) *
      (eval (state P) (twist d (xx 1)))^(x 1) *
      (eval (state P) (twist d (xx 2)))^(x 2) *
      (eval (state P) (twist d (xx 3)))^(x 3) := by
    rw [mono_eq]
    simp only [twisted,map_mul,map_pow,algHom_C,algebraMap_eq,eval_C]
  rw [eq,ord_eq,deg_eq]
  apply le_trans (Nat.add_le_add_right he _)
  change p.natDegree+x 0*(d-0)+x 1*(d-1)+x 2*(d-2)+x 3*(d-3) +
      (x 1+2*x 2+3*x 3) ≤ _
  rcases Nat.exists_eq_add_of_le hd with ⟨q,rfl⟩
  rw [Nat.sub_zero,show 3+q-1=q+2 by omega,show 3+q-2=q+1 by omega,
    show 3+q-3=q by omega]
  exact le_of_eq (by ring)

theorem plain_mono_degree (hp : P.natDegree ≤ d) (x : Shape) (p : Polynomial k) :
    (eval (state P) (monomial x p)).natDegree ≤ p.natDegree + d*x.degree := by
  have h₁ := Polynomial.natDegree_derivative_le P
  have h₂ := Polynomial.natDegree_derivative_le (Polynomial.derivative P)
  have h₃ := Polynomial.natDegree_derivative_le (Polynomial.derivative (Polynomial.derivative P))
  have hb (i : Coord) : (state P i).natDegree ≤ d := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl|rfl|rfl|rfl <;> simp only [state,Matrix.cons_val] <;> omega
  have h₀ (i : Coord) := Polynomial.natDegree_pow_le_of_le (x i) (hb i)
  rw [mono_eq,deg_eq]
  simp only [map_mul,map_pow,eval_C,eval_X]
  refine le_trans (Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le (le_refl p.natDegree) (h₀ 0))
        (h₀ 1)) (h₀ 2)) (h₀ 3)) ?_
  exact le_of_eq (by ring)

theorem eval_cap (hd : 3 ≤ d) (hp : P.natDegree ≤ d) (hn : 0 < n)
    (hs : ∀ x ∈ S,d*x.degree+ord x ≤ n) (hf : F ∈ frame k S d n) :
    (eval (state P) F).natDegree < n := by
  obtain ⟨L,U,hl,hu,rfl⟩ := pieces hf
  suffices (eval (state P) (L+twist d U)).natDegree ≤ n-1 by omega
  rw [map_add]
  apply Polynomial.natDegree_add_le_of_degree_le
  · conv_lhs => rw [L.as_sum,map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro x hx
    obtain ⟨h1,h2⟩ := series_mem.mp hl x hx
    exact (plain_mono_degree hp x _).trans (by have := hs x h1;omega)
  conv_lhs => rw [U.as_sum,map_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  have he := turn_mono_degree hd hp x (U.coeff x)
  have ht := (series_mem.mp hu x hx).2
  omega

variable {ι : Type} {pin msg : ι → k} {J : Finset ι}
theorem vanish [CharP k 2130706433] (hi : Function.Injective pin)
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (he : (eval (state P) F).natDegree < m * J.card) (ha : accepts pin msg m F) :
    eval (state P) F = 0 := by
  have ht : (locator pin J)^m ∣ eval (state P) F := by
    rw [locator,←Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
    intro i hx
    have h := state_moves (pin i) P
    rw [hits i hx] at h
    exact moves.passes (RingHom.id _) h (ha i)
  by_contra hn
  have h := Polynomial.natDegree_le_of_dvd ht hn
  rw [Polynomial.natDegree_pow,locator_degree] at h
  exact he.not_ge h

end Aster71.Contact.JetInfinity
end
