import ProximityPrize.SubmissionLower.Fast029

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
variable {R : Type*} [CommRing R] {D : R →+ R} {I : Ideal R} {x y : R}

def gone (D : R →+ R) (I : Ideal R) (n : ℕ) (u : R) : Prop :=
  ∀ i, i < n → (D : R → R)^[i] u ∈ I

lemma gone_first {n : ℕ} (h : gone D I (n+1) x) : x ∈ I :=
  h 0 (Nat.zero_lt_succ n)

lemma gone_lower {n : ℕ} (h : gone D I (n+1) x) : gone D I n (D x) :=
  fun i hi => (Function.iterate_succ_apply (D:R→R) i x) ▸ h (i+1) (by omega)

lemma gone_step {n : ℕ} (h : x ∈ I) (t : gone D I n (D x)) : gone D I (n+1) x := by
  rintro (_|i) hi
  · exact h
  · rw [Function.iterate_succ_apply]
    exact t i (by omega)

lemma diadd (D : R →+ R) (x y : R) (n : ℕ) :
    (D:R→R)^[n] (x+y) = (D:R→R)^[n] x + (D:R→R)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

lemma gone_add {n : ℕ} (u : gone D I n x) (v : gone D I n y) : gone D I n (x+y) := by
  intro i hi
  rw [diadd]
  exact I.add_mem (u i hi) (v i hi)

variable (prodD : ∀ a b, D (a * b) = D a*b+a*D b)
include prodD

lemma gone_mul {n : ℕ} (u : gone D I n x) (y : R) : gone D I n (x*y) := by
  induction n generalizing x y with
  | zero => intro i hi; omega
  | succ n ih =>
    refine gone_step (I.mul_mem_right _ (gone_first u)) ?_
    rw [prodD]
    exact gone_add (ih (gone_lower u) _) (ih (fun i hi => u i (by omega)) _)

lemma leading {n : ℕ} (u : gone D I n x) (y : R) :
    Ideal.Quotient.mk I ((D:R→R)^[n] (x*y)) =
      Ideal.Quotient.mk I ((D:R→R)^[n] x) * Ideal.Quotient.mk I y := by
  induction n generalizing x y with
  | zero => exact map_mul _ _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply,prodD,diadd,map_add,ih (gone_lower u),
      Ideal.Quotient.eq_zero_iff_mem.mpr (gone_mul prodD u (D y) n (by omega)),
      add_zero,Function.iterate_succ_apply]

lemma cross {n : ℕ} (u : gone D I n x) (v : y ∈ I) :
    Ideal.Quotient.mk I ((D:R→R)^[n+1] (x*y)) =
      ↑(n+1:ℕ) * Ideal.Quotient.mk I ((D:R→R)^[n] x) * Ideal.Quotient.mk I (D y) := by
  induction n generalizing x with
  | zero =>
    simp [prodD,Ideal.Quotient.eq_zero_iff_mem.mpr v]
  | succ n ih =>
    rw [Function.iterate_succ_apply,prodD,diadd,map_add,ih (gone_lower u),
      leading prodD u (D y),Function.iterate_succ_apply (D:R→R) n x]
    push_cast
    ring

lemma gone_strip {n : ℕ} (hp : I.IsPrime) (hn : ∀ j:ℕ, j ≤ n → j≠0 → (j:R) ∉ I)
    (c : y ∈ I) (d : D y ∉ I) (v : gone D I (n+1) (x*y)) : gone D I n x := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have prev := ih (fun j hj h => hn j (by omega) h) (fun i hi => v i (by omega))
    intro i hi
    by_cases h : i<n
    · exact prev _ h
    obtain rfl : i=n := by omega
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr (v (i+1) (by omega))
    rw [cross prodD prev c,← map_natCast (Ideal.Quotient.mk I),← map_mul,← map_mul] at e
    exact (hp.mem_or_mem ((hp.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.mp e)).resolve_right d)).resolve_left
      (hn (i+1) le_rfl (by omega))
theorem gone_ideal {n:ℕ} (u : gone D I n x) (v : gone D I n y)
    (z:R) (h : z ∈ Ideal.span ({x,y}:Set R)) : gone D I n z := by
  rw [Ideal.mem_span_pair] at h
  obtain ⟨a,b,rfl⟩ := h
  rw [mul_comm a,mul_comm b]
  exact gone_add (gone_mul prodD u _) (gone_mul prodD v _)

variable {F : Type*} [Field F] [Algebra F R]
lemma coeff_kill (sec : (R ⧸ I) →ₗ[F] R) (split : ∀ t, Ideal.Quotient.mk I (sec t) = t)
    {n:ℕ} (hp : I.IsPrime) (hn : ∀ j:ℕ, j ≤ n → j≠0 → (j:R) ∉ I)
    (c : y ∈ I) (d : D y ∉ I) (u : Fin n → R ⧸ I)
    (test : gone D I n (∑ i, sec (u i)*y^i.val)) : u=0 := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at test
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul] at test
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (gone_first test)
    rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr c,mul_zero,add_zero,split] at h
    rw [h,map_zero,zero_add] at test
    have low:∀ j:ℕ, j ≤ n → j≠0 → (j:R) ∉ I:=fun j hj => hn j (by omega)
    have rest:=ih low (fun i => u i.succ) (gone_strip prodD hp low c d test)
    ext i
    exact Fin.cases h (fun k => congrFun rest k) i
theorem length_lower (F : Type*) [Field F] [Algebra F R] {n:ℕ}
    (hp : I.IsPrime) (hn : ∀ j:ℕ, j ≤ n → j≠0 → (j:R) ∉ I)
    (c : y ∈ I) (d : D y ∉ I) {P Q:R}
    (u : gone D I n P) (v : gone D I n Q)
    [Module.Finite F (R ⧸ I)] [Module.Finite F (R ⧸ Ideal.span ({P,Q}:Set R))] :
    n*finrank F (R ⧸ I) ≤ finrank F (R ⧸ Ideal.span ({P,Q}:Set R)) := by
  let m: R →ₗ[F] R ⧸ I := (Ideal.Quotient.mkₐ F I).toLinearMap
  obtain ⟨sec,eq⟩:=m.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective F I))
  have hs : ∀ t, Ideal.Quotient.mk I (sec t) = t := fun t => DFunLike.congr_fun eq t
  let liftVec : (Fin n → R ⧸ I) →ₗ[F] R :=
    { toFun := fun g => ∑ i, sec (g i) * y^i.val
      map_add' := by intro a b; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a b; simp [smul_sum] }
  let injectVec := ((Ideal.Quotient.mkₐ F (Ideal.span ({P,Q}:Set R))).toLinearMap).comp liftVec
  have inj:Function.Injective injectVec:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    exact coeff_kill prodD sec hs hp hn c d w (gone_ideal prodD u v (liftVec w)
      (Ideal.Quotient.eq_zero_iff_mem.mp hw))
  have bound:=LinearMap.finrank_le_finrank_of_injective inj
  rwa [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound

end Band78A1.Chart90
end

