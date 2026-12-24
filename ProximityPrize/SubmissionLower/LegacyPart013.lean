-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart012
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.FiniteZeroLocus

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
variable [Fintype σ] {F : Type*} [Field F] {p h : MvPolynomial σ k} {w : σ → ℕ}
  {l n : ℕ}
local notation "Poly" => MvPolynomial σ (Polynomial F)
omit [Fintype σ] in
theorem absence {i : σ} (hf : p ≠ 0) (hd : h ∣ p) (hi : i ∉ p.vars) : i ∉ h.vars := by
  obtain ⟨v,rfl⟩ := hd
  have he := mt mem_vars_iff_degreeOf_ne_zero.mpr hi
  rw [not_not,degreeOf_mul_eq (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at he
  exact fun hh => mem_vars_iff_degreeOf_ne_zero.mp hh (Nat.eq_zero_of_add_eq_zero_right he)
omit [Fintype σ] in
theorem support_degree {A : Type*} [CommSemiring A] {u : MvPolynomial σ A}
    (hs : u.support ⊆ h.support) : u.totalDegree ≤ h.totalDegree := by
  rw [totalDegree,Finset.sup_le_iff]
  exact fun a ha => le_totalDegree (hs ha)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
variable {F : Type*} [Field F] {ι : Type*} {g D E d m t W B H : ℕ}
theorem prescribe (x : ι ↪ F) (s : Finset ι) (hs : 0 < s.card)
    (a : F) (ha : ∀ i ∈ s, x i ≠ a) (b : Fin (d+1) → F) (v : ι → F) :
    ∃ h : F[X], h.natDegree ≤ s.card + d ∧ (∀ i ∈ s, h.eval (x i) = v i) ∧
      (∀ j : Fin (d+1), (hasseDeriv j.val h).eval a = b j) := by
  classical
  let T : F[X] := ∑ j : Fin (d+1), monomial j.val (b j)
  let U := taylor (-a) T
  have hU : U.natDegree ≤ d := by
    rw [show U = taylor (-a) T from rfl,natDegree_taylor]
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have hc (j : Fin (d+1)) : (taylor a U).coeff j.val = b j := by
    unfold U T
    rw [taylor_taylor,add_neg_cancel,taylor_zero,finsetSum_coeff]
    simp [coeff_monomial,Finsupp.single_apply,Fin.val_inj]
  let L := (X-C a)^(d+1)
  let r (i : ι) := (v i - U.eval (x i)) / L.eval (x i)
  let R := Lagrange.interpolate s (x : ι → F) r
  have hr : R.natDegree < s.card := by
    by_cases h : R = 0
    · simpa [h] using hs
    exact (natDegree_lt_iff_degree_lt h).mpr (Lagrange.degree_interpolate_lt r x.injective.injOn)
  refine ⟨U+L*R, ?_, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (hU.trans (Nat.le_add_left _ _))
      (natDegree_mul_le.trans ?_))
    unfold L
    rw [natDegree_pow,natDegree_X_sub_C, mul_one]
    omega
  · intro i hi
    have hn : L.eval (x i) ≠ 0 := by
      rw [show L = (X-C a)^(d+1) from rfl,eval_pow,eval_sub,eval_X,eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (ha i hi))
    rw [eval_add,eval_mul,Lagrange.eval_interpolate_at_node r x.injective.injOn hi]
    unfold r
    rw [mul_div_cancel₀ _ hn, add_sub_cancel]
  · intro j
    have hdv : X^(d+1) ∣ taylor a (L*R) := by
      rw [X_pow_dvd_taylor_iff_X_sub_C_pow_dvd]
      exact dvd_mul_right _ _
    rw [←taylor_coeff,map_add,coeff_add,hc,X_pow_dvd_iff.mp hdv _ j.isLt,add_zero]
def pencilSeed (z β : F) : F[X] →+* F[X] :=
  eval₂RingHom C (C z + X * C β)
@[simp] theorem seed_C (z β u : F) : pencilSeed z β (C u) = C u :=
  eval₂_C _ _
@[simp] theorem seed_X (z β : F) : pencilSeed z β X = C z + X * C β :=
  eval₂_X _ _
def ray (Q : DifferentialPolynomial F[X] d) (a z β : F) (f : F[X]) (b : Fin (d+1) → F) :=
  MvPolynomial.eval₂Hom (pencilSeed z β) (fun v : JetVariable d =>
    v.elim (C a) (fun j => C ((hasseDeriv j.val f).eval a) + X * C (b j))) Q
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable {σ E : Type*} [Field E] {w : σ → ℕ} {c : σ → E}
  {P : Ideal (RingN σ E)}
def downstairs (w : σ → ℕ) (c : σ → E) (P : Ideal (RingN σ E)) :=
  P.comap (pull w c).toRingHom
theorem prime_down (hp : P.IsPrime) :
    (downstairs w c P).IsPrime := hp.comap _
theorem point_down {x : σ → E} (hx : x ∈ zeroLocus E P) :
    project w c x ∈ zeroLocus E (downstairs w c P) := by
  intro g hg
  have he := hx _ (show pull w c g ∈ P from hg)
  rwa [aeval_eq_eval,eval_pull,←aeval_eq_eval] at he
theorem positive_down [Fintype σ] [IsAlgClosed E] (hp : 0 < dim P) (hw : ∀ i, 0 < w i) :
    0 < dim (downstairs w c P) := by
  by_contra! h
  have hf := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero
    (downstairs w c P)).mpr (Nat.eq_zero_of_le_zero h)
  have hx : zeroLocus E P ⊆
      (↑(hf.toFinset.biUnion (fibre w c)) : Set (σ → E)) := by
    intro x hx
    exact mem_biUnion.mpr ⟨project w c x, hf.mem_toFinset.mpr (point_down hx),
      (mem_fibre hw).mpr rfl⟩
  have hfin := (hf.toFinset.biUnion (fibre w c)).finite_toSet.subset hx
  exact hp.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp hfin)
end Koala73.Geometry
end
end
