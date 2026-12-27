import ProximityPrize.SubmissionLower.LegacyPart168
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial Finset
open scoped Classical Pointwise

abbrev J (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R
abbrev Exp := Fin 3 →₀ ℕ
def wt (e : Exp) : ℕ := e 0 + 2 * e 1 + 3 * e 2
def idx (e : Exp) : ℕ := e 1 + 2 * e 2

variable {R : Type*} [CommRing R]
def small (P : J R) (n : ℕ) : Prop := ∀ e ∈ P.support, wt e ≤ n

theorem mon_eq (e : Exp) (c : R) :
    monomial e c = C c * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_three]
  ring

theorem small_add {P Q : J R} {n : ℕ} (hp : small P n) (hq : small Q n) : small (P+Q) n := by
  intro e he
  rcases mem_union.mp (support_add he) with h | h
  · exact hp _ h
  · exact hq _ h

theorem small_mul {P Q : J R} {n m : ℕ} (hp : small P n) (hq : small Q m) :
    small (P*Q) (n+m) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  have ha' := hp _ ha
  have hb' := hq _ hb
  simp only [wt, Finsupp.add_apply] at ha' hb' ⊢
  omega

theorem small_c (c : R) (n : ℕ) : small (C c) n := by
  intro e he
  have he' : e = 0 := mem_singleton.mp (support_monomial_subset he)
  simp [he',wt]

theorem small_cx (c : R) (i : Fin 3) (n : ℕ) (h : i.val + 1 ≤ n) :
    small (C c * MvPolynomial.X i) n := by
  intro e he
  rw [MvPolynomial.X, C_mul_monomial] at he
  have he' : e = Finsupp.single i 1 := mem_singleton.mp (support_monomial_subset he)
  subst e
  fin_cases i <;> simp [wt] at h ⊢ <;> omega

theorem small_pow {P : J R} {n : ℕ} (h : small P n) (m : ℕ) :
    small (P^m) (n*m) := by
  induction m with
  | zero => simpa using small_c (1 : R) 0
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact small_mul ih h

def transform (H A B G D E : R) : Fin 3 → J R :=
  ![C H * MvPolynomial.X 0 + C G,
    C H * MvPolynomial.X 1 + C A * MvPolynomial.X 0 + C D,
    C H * MvPolynomial.X 2 + C A * MvPolynomial.X 1 + C B * MvPolynomial.X 0 + C E]

def fwd (H A B G D E : R) : J R →+* J R :=
  eval₂Hom C (transform H A B G D E)

theorem fwd_small (H A B G D E : R) {P : J R} {L : ℕ} (hP : small P L) :
    small (fwd H A B G D E P) L := by
  have h0 : small (transform H A B G D E 0) 1 :=
    small_add (small_cx _ 0 1 (by decide)) (small_c _ _)
  have h1 : small (transform H A B G D E 1) 2 :=
    small_add (small_add (small_cx _ 1 2 (by decide)) (small_cx _ 0 2 (by decide))) (small_c _ _)
  have h2 : small (transform H A B G D E 2) 3 :=
    small_add (small_add (small_add (small_cx _ 2 3 (by decide))
      (small_cx _ 1 3 (by decide))) (small_cx _ 0 3 (by decide))) (small_c _ _)
  rw [P.as_sum, map_sum]
  intro e he
  obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp (support_sum he)
  simp only [mon_eq, fwd, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X'] at hx'
  have hm := small_mul (small_mul (small_mul (small_c (P.coeff x) 0)
      (small_pow h0 (x 0))) (small_pow h1 (x 1))) (small_pow h2 (x 2))
  have h := hm e hx'
  have hxl := hP _ hx
  unfold wt at hxl
  omega

end
end Atlas71.Crop.Pole
