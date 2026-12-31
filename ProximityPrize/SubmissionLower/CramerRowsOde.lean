import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.Rows
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Polynomial.Eval.Degree

section PackCramerSpace
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module

abbrev Poly (F : Type*) [Field F] := Polynomial.degreeLE F (132300 : ℕ)
abbrev Aug (F : Type*) [Field F] := Poly F × F
abbrev Rows (F : Type*) [Field F] := Module.Dual F (Aug F)

private def polyEquiv (F : Type*) [Field F] : Poly F ≃ₗ[F] (Fin 132301 → F) := by
  unfold Poly
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  exact Polynomial.degreeLTEquiv F 132301

instance finitePoly (F : Type*) [Field F] : FiniteDimensional F (Poly F) :=
  Module.Finite.of_injective (polyEquiv F).toLinearMap (polyEquiv F).injective

theorem poly_dim (F : Type*) [Field F] : Module.finrank F (Poly F) = 132301 := by
  rw [(polyEquiv F).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem rows_dim (F : Type*) [Field F] : Module.finrank F (Rows F) = 132302 := by
  unfold Rows Aug
  rw [Subspace.dual_finrank_eq, Module.finrank_prod, poly_dim, Module.finrank_self]

end Koala29.Cramer
end
end PackCramerSpace

section PackCramerUnique
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical

variable {F α ι : Type*} [Field F] {U : Finset α} {I : Finset ι} {hit : α → ι → Prop}

/-- Two distinct labels can share no more hits than the degree of their difference. -/
theorem unique_hits (p : α → Polynomial F) (pin msg : ι → F)
    (hdeg : ∀ z ∈ U, (p z).natDegree ≤ 132300)
    (hdist : Set.InjOn p ↑U) (hpin : Set.InjOn pin ↑I)
    (hpt : ∀ z ∈ U, ∀ i ∈ I, hit z i → (p z).eval (pin i) = msg i) :
    ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) → 1 < G.card → S.card ≤ 132300 := by
  intro S hS G hG hh hcard
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
  have hx' := hG hx
  have hy' := hG hy
  have hn : p x - p y ≠ 0 := sub_ne_zero.mpr (fun he => hxy (hdist hx' hy' he))
  have hi : Set.InjOn pin ↑S := fun _ ha _ hb => hpin (hS ha) (hS hb)
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ ((natDegree_sub_le (p x) (p y)).trans (max_le (hdeg x hx') (hdeg y hy')))
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨i,hnode,rfl⟩ := Finset.mem_image.mp hz
  rw [mem_roots hn, IsRoot.def, eval_sub, hpt x hx' i (hS hnode) (hh x hx i hnode),
    hpt y hy' i (hS hnode) (hh y hy i hnode), sub_self]

/-- A fixed hit equation, with the last coordinate homogenizing the target. -/
def hitRow (pin msg : ι → F) (i : ι) :
    Module.Dual F (Polynomial.degreeLE F 132300 × F) where
  toFun w := (w.1.val).eval (pin i) - w.2 * msg i
  map_add' w v := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, eval_add, add_mul]
    ring
  map_smul' c w := by
    simp [eval_smul, mul_sub, mul_assoc]

@[simp] theorem hitRow_apply (pin msg : ι → F) (i : ι)
    (w : Polynomial.degreeLE F 132300 × F) :
    hitRow pin msg i w = w.1.val.eval (pin i) - w.2 * msg i := rfl

/-- Lagrange interpolants with last coordinate zero separate the hit rows. -/
theorem hitRow_independent (pin msg : ι → F) (S : Finset ι)
    (hpin : Set.InjOn pin ↑S) (hs : S.card ≤ 132301) :
    LinearIndependent F (fun i : S => hitRow pin msg i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let q : Polynomial.degreeLE F 132300 := ⟨Lagrange.basis S pin i,
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
      (show (Lagrange.basis S pin i).natDegree ≤ 132300 by
        rw [Lagrange.natDegree_basis hpin i.property]
        omega))⟩
  have h := DFunLike.congr_fun hc (q,0)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    hitRow_apply, smul_eq_mul, zero_mul, sub_zero] at h
  rw [Finset.sum_eq_single i] at h
  · simpa only [q,Lagrange.eval_basis_self hpin i.property,mul_one] using h
  · intro j _ hji
    have hij : i.val ≠ j.val := fun e => hji (Subtype.ext e.symm)
    simp only [q,Lagrange.eval_basis_of_ne hij j.property,mul_zero]
  · simp

end Koala29.Cramer
end
end PackCramerUnique

section PackCramerMinor
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
section Minor

private theorem coordinateFamily {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq T] {v : T → V} (h : LinearIndependent F v) :
    ∃ a : T → V →ₗ[F] F, ∀ i j, a i (v j) = if i = j then 1 else 0 := by
  let b := Module.Basis.span h
  choose a ha using fun i => (b.coord i).exists_extend
  refine ⟨a,fun i j => ?_⟩
  have hx := DFunLike.congr_fun (ha i) (b j)
  simpa [b,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm] using hx

/-- A polynomial family of vectors, independent at one point, can lose
independence at no more points than the sum of its individual degrees. -/
private theorem dependent_count {F α V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype T] {A : α → T → V} {pt : α → F} {U : Finset α} {z : α} (hz : z ∈ U)
    (hpt : Set.InjOn pt (U : Set α)) (h : LinearIndependent F (A z)) (b : T → ℕ)
    (hpol : ∀ ℓ : V →ₗ[F] F, ∀ j, ∃ p : Polynomial F,
      p.natDegree ≤ b j ∧ ∀ x ∈ U, ℓ (A x j) = p.eval (pt x))
    {B : Finset α} (hb : B ⊆ U) (hdep : ∀ x ∈ B, ¬ LinearIndependent F (A x)) :
    B.card ≤ ∑ j, b j := by
  classical
  obtain ⟨a,ha⟩ := coordinateFamily h
  choose p hd hp using fun i j => hpol (a i) j
  let M : Matrix T T (Polynomial F) := Matrix.of p
  have hbound : M.det.natDegree ≤ ∑ j, b j := by
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hprod : (∏ i, M (σ i) i).natDegree ≤ ∑ j, b j :=
      (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _ => hd (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
      simpa [hs,Units.smul_def] using hprod
  have heval (x : α) (hx : x ∈ U) :
      M.det.eval (pt x) = (Matrix.of fun i j => a i (A x j)).det := by
    change Polynomial.evalRingHom (pt x) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (hp i j x hx).symm
  have hz' : M.det.eval (pt z) = 1 := by
    rw [heval z hz]
    have hm : (Matrix.of fun i j => a i (A z j)) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact ha i j
    rw [hm,Matrix.det_one]
  have hzero (x : α) (hx : x ∈ B) : M.det.eval (pt x) = 0 := by
    rw [heval x (hb hx)]
    by_contra hn
    apply hdep x hx
    apply LinearIndependent.of_comp (LinearMap.pi a)
    exact (Matrix.nonsingular_iff_det_ne_zero.mpr hn).linearIndependent_col
  apply le_trans _ hbound
  by_contra! hlt
  have hh : Function.Injective (fun i : B => pt i) :=
    fun i j hij => Subtype.ext (hpt (hb i.2) (hb j.2) hij)
  have hz0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero M.det hh
    (fun i => hzero i i.2) (by simpa using hlt)
  simp [hz0] at hz'

/-- Retaining all constant hit rows in the chosen basis saves one column
of degree at most e per hit. -/
theorem rowRank_minor (F : Type*) [Field F] {V α κ ι : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (original : α → κ → V) (hitRow : ι → V)
    (pt : α → F) (U : Finset α) (e : ℕ) (hpt : Set.InjOn pt (U : Set α))
    (hpol : ∀ ℓ : V →ₗ[F] F, ∀ w, ∃ p : Polynomial F,
      p.natDegree ≤ e ∧ ∀ x ∈ U, ℓ (original x w) = p.eval (pt x))
    (S : Finset ι) (hli : LinearIndependent F (fun i : S => hitRow i))
    (z : α) (hz : z ∈ U) (B : Finset α) (hb : B ⊆ U)
    (hdrop : ∀ x ∈ B, rowRank F original hitRow S x < rowRank F original hitRow S z) :
    B.card ≤ (Module.finrank F V - S.card)*e := by
  classical
  let C := hitRow '' (S : Set ι)
  let W (x : α) := Set.range (original x) ∪ C
  have hC : LinearIndepOn F id C :=
    (show LinearIndepOn F hitRow (S : Set ι) from hli).id_image
  have hs : C ⊆ W z := Set.subset_union_right
  let R := hC.extend hs
  have hr : LinearIndependent F ((↑) : R → V) := hC.linearIndepOn_extend hs
  letI : Finite R := hr.finite
  letI : Fintype R := Fintype.ofFinite R
  have hrank : rowRank F original hitRow S z = Fintype.card R := by
    change Module.finrank F (Submodule.span F (W z)) = _
    rw [← hC.span_extend_eq_span hs,← finrank_span_eq_card hr,Subtype.range_coe]
  let b (i : R) := if i.1 ∉ C then e else 0
  have hchoose (i : R) : ∃ f : α → V, f z = i.1 ∧ (∀ x, f x ∈ W x) ∧
      ∀ ℓ : V →ₗ[F] F, ∃ p : Polynomial F, p.natDegree ≤ b i ∧
        ∀ x ∈ U, ℓ (f x) = p.eval (pt x) := by
    by_cases hi : i.1 ∈ C
    · exact ⟨fun _ => i.1,rfl,fun _ => Or.inr hi,fun ℓ =>
        ⟨Polynomial.C (ℓ i.1),by simp,by simp⟩⟩
    obtain ⟨w,hw⟩ := (hC.extend_subset hs i.2).resolve_right hi
    refine ⟨fun x => original x w,hw,fun x => Or.inl (Set.mem_range_self w),?_⟩
    intro ℓ
    simpa [b,hi] using hpol ℓ w
  choose f hf hw hp using hchoose
  let A (x : α) (i : R) := f i x
  have hi : LinearIndependent F (A z) := by
    rw [show A z = ((↑) : R → V) from funext hf]
    exact hr
  have hdep (x : α) (hx : x ∈ B) : ¬ LinearIndependent F (A x) := by
    intro h
    have hle : Set.range (A x) ⊆ W x := Set.range_subset_iff.mpr (fun i => hw i x)
    have hh := Submodule.finrank_mono (Submodule.span_mono (R:=F) hle)
    rw [finrank_span_eq_card h] at hh
    exact (hdrop x hx).not_ge (hrank.le.trans hh)
  refine (dependent_count hz hpt hi b (fun ℓ i => hp i ℓ) hb hdep).trans ?_
  let fixed : Finset R := univ.filter fun i => i.1 ∈ C
  let ιmap : S → R := fun i => ⟨hitRow i,hC.subset_extend hs ⟨i,i.2,rfl⟩⟩
  have hinj : Function.Injective ιmap :=
    fun _ _ h => hli.injective (congrArg Subtype.val h)
  have hm : univ.image ιmap ⊆ fixed := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,i,i.2,rfl⟩
  have hst : S.card ≤ fixed.card := by
    simpa [card_image_of_injective _ hinj] using card_le_card hm
  have hct : fixed.card + (univ.filter fun i : R => i.1 ∉ C).card = Fintype.card R := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not _
  have htt := hct.trans_le hr.fintype_card_le_finrank
  change (∑ i : R, if i.1 ∉ C then e else 0) ≤ _
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply Nat.le_sub_of_add_le
  rw [add_comm]
  exact (Nat.add_le_add_right hst _).trans htt

end Minor

end Koala29.Cramer
end
end PackCramerMinor

section PackCramerConnect
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable {F α κ ι : Type*} [Field F] {U : Finset α} {I : Finset ι} {e : ℕ}

/-- Evaluate an augmented row at the solution with last coordinate one. -/
def solutionTest (p : α → Poly F) (z : α) : Rows F →ₗ[F] F where
  toFun r := r (p z, 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem solutionTest_ne (p : α → Poly F) (z : α) : solutionTest p z ≠ 0 := by
  intro h
  have ha := DFunLike.congr_fun h (LinearMap.snd F (Poly F) F)
  exact one_ne_zero (show (1:F) = 0 from ha)

theorem polynomial_rule
    (original : α → κ → Rows F) (p : α → Poly F) (pt : α → F) (pin msg : ι → F)
    (hpt : Set.InjOn pt ↑U) (hpin : Set.InjOn pin ↑I)
    (hdist : Set.InjOn (fun z => (p z).val) ↑U)
    (hpol : ∀ ℓ : Rows F →ₗ[F] F, ∀ w, ∃ P : Polynomial F, P.natDegree ≤ e ∧
      ∀ z ∈ U, ℓ (original z w) = P.eval (pt z))
    (horig : ∀ z ∈ U, ∀ w, original z w (p z,1) = 0) :
    Rule (fun z i => (p z).val.eval (pin i) = msg i) I e (Module.finrank F (Rows F))
      (rowRank F original (hitRow pin msg)) U := by
  apply row_rule original (hitRow pin msg) (solutionTest p) (fun z _ => solutionTest_ne p z) horig
  · intro z _ i _
    change ((p z).val.eval (pin i) = msg i) ↔ hitRow pin msg i (p z,1) = 0
    rw [hitRow_apply,one_mul,sub_eq_zero]
  · have hdeg (z : α) (_ : z ∈ U) : (p z).val.natDegree ≤ 132300 :=
      natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (p z).property)
    exact unique_hits (fun z => (p z).val) pin msg hdeg hdist hpin (fun _ _ _ _ h => h)
  · intro S hs hn z hz B hb hdrop
    have hi : Set.InjOn pin ↑S := fun _ ha _ hb => hpin (hs ha) (hs hb)
    have h := rowRank_minor F original (hitRow pin msg) pt U e hpt hpol S
      (hitRow_independent pin msg S hi hn) z hz B hb hdrop
    rw [rows_dim] at h
    exact h

end Koala29.Cramer
end
end PackCramerConnect

section PackCramerWronskian
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module
open scoped Classical
variable {F E : Type*} [Field F] [Field E]
private theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * (n : F) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
private theorem euler_degree (P : F[X]) :
    (X * P.derivative).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [euler_coeff, coeff_eq_zero_of_natDegree_lt h, zero_mul]
private theorem same_degree {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) :
    P.natDegree = Q.natDegree := by
  have eq : X * P.derivative * Q = P * (X * Q.derivative) := by
    rw [mul_assoc, wr, mul_left_comm]
  have h := congrArg (fun R : F[X] => R.coeff (P.natDegree + Q.natDegree)) eq
  rw [coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q), euler_coeff, euler_coeff,
    coeff_natDegree, coeff_natDegree] at h
  apply CharP.natCast_injOn_Iio F p pd qd
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  rw [h, mul_assoc, mul_comm (Q.natDegree : F)]
private theorem scalar_of_wedge {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) : ∃ c : F, c • P = Q := by
  by_cases hq : Q=0
  · exact ⟨0,by rw [zero_smul,hq]⟩
  have eq := same_degree hp hq pd qd wr
  let R := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  have rd : R.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans eq.ge)
      (natDegree_C_mul_le _ _))
  have zero : R = 0 := by
    by_contra hr
    have w : P.derivative * R = P * R.derivative := by
      simp only [R, derivative_sub, derivative_C_mul]
      linear_combination C P.leadingCoeff * wr
    have de := same_degree hp hr pd (lt_of_le_of_lt rd pd) w
    have vanish : R.coeff P.natDegree = 0 := by
      unfold R
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree, eq, coeff_natDegree,
        mul_comm, sub_self]
    rw [de, coeff_natDegree] at vanish
    exact leadingCoeff_ne_zero.mpr hr vanish
  have hh : P.leadingCoeff • Q = Q.leadingCoeff • P := by
    rw [smul_eq_C_mul,smul_eq_C_mul]
    exact sub_eq_zero.mp zero
  refine ⟨P.leadingCoeff⁻¹ * Q.leadingCoeff,?_⟩
  rw [mul_smul,←hh,inv_smul_smul₀ (leadingCoeff_ne_zero.mpr hp)]

private def wedge (p : F[X]) : F[X] →ₗ[F] F[X] where
  toFun q := p.derivative*q-p*q.derivative
  map_add' q r := by simp only [map_add,mul_add]; abel
  map_smul' c q := by simp only [RingHom.id_apply,map_smul,mul_smul_comm,smul_sub]

private lemma wedge_degree {p q : F[X]}
    (hp : p.natDegree ≤ 132300) (hq : q.natDegree ≤ 132300) :
    (wedge p q).natDegree < 2130706433 := by
  change (p.derivative*q-p*q.derivative).natDegree < _
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (natDegree_mul_le ..) (by have := natDegree_derivative_le p; omega)
  exact lt_of_le_of_lt (natDegree_mul_le ..) (by have := natDegree_derivative_le q; omega)

private lemma hasse_two (p : F[X]) :
    p.derivative.derivative = hasseDeriv 2 p + hasseDeriv 2 p := by
  have h := congrFun (factorial_smul_hasseDeriv (R:=F) 2) p
  simpa only [show Nat.factorial 2=2 by decide,LinearMap.smul_apply,two_smul,LinearMap.add_apply,
    Function.iterate_succ_apply,Function.iterate_zero_apply] using h.symm

variable [Algebra F E] {a b c : E}
private lemma wedge_ode (φ : F[X] →ₐ[F] E) {p q : F[X]}
    (hp : a*φ (hasseDeriv 2 p) + b*φ p.derivative + c*φ p = 0)
    (hq : a*φ (hasseDeriv 2 q) + b*φ q.derivative + c*φ q = 0) :
    a*φ ((wedge p q).derivative) + (2*b)*φ (wedge p q) = 0 := by
  change a*φ ((p.derivative*q-p*q.derivative).derivative) +
    (2*b)*φ (p.derivative*q-p*q.derivative) = 0
  rw [derivative_sub,derivative_mul,derivative_mul,hasse_two,hasse_two]
  simp only [map_add,map_mul,map_sub]
  linear_combination 2*φ q*hp - 2*φ p*hq

/-- Wedging with a nonzero solution leaves a first-order equation. -/
theorem ode_dim {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [CharP F 2130706433]
    (φ : F[X] →ₐ[F] E) (hi : Function.Injective φ) (ha : a≠0)
    (f : V →ₗ[F] F[X]) (hf : Function.Injective f)
    (hd : ∀ u,(f u).natDegree ≤ 132300)
    (hs : ∀ u,a*φ (hasseDeriv 2 (f u)) + b*φ ((f u).derivative) + c*φ (f u)=0) :
    finrank F V ≤ 2 := by
  by_cases hu : ∀ u,f u=0
  · have he : finrank F V ≤ 1 := finrank_le_one (0:V) fun v =>
      ⟨0,hf ((hu _).trans (hu v).symm)⟩
    omega
  push Not at hu
  obtain ⟨u,hu⟩ := hu
  let L := (wedge (f u)).comp f
  have hk : finrank F (LinearMap.ker L) ≤ 1 := by
    have hu' : u ∈ LinearMap.ker L := by
      change (f u).derivative*f u-f u*(f u).derivative=0
      rw [mul_comm,sub_self]
    apply finrank_le_one (R:=F) (⟨u,hu'⟩ : LinearMap.ker L)
    intro v
    have hw : (f u).derivative*f v.val-f u*(f v.val).derivative=0 := v.property
    obtain ⟨t,ht⟩ := scalar_of_wedge (p:=2130706433) hu ((hd u).trans_lt (by decide))
      ((hd v.val).trans_lt (by decide)) (sub_eq_zero.mp hw)
    exact ⟨t,Subtype.ext (hf ((map_smul f t u).trans ht))⟩
  have hr : finrank F (LinearMap.range L) ≤ 1 := by
    have key (w : LinearMap.range L) : w.val.natDegree < 2130706433 ∧
        a*φ w.val.derivative + (2*b)*φ w.val=0 := by
      obtain ⟨q,hq⟩ := w.property
      rw [← hq]
      exact ⟨wedge_degree (hd u) (hd q),wedge_ode φ (hs u) (hs q)⟩
    by_cases h : ∀ w : LinearMap.range L,w.val=0
    · exact finrank_le_one (0 : LinearMap.range L) fun v =>
        ⟨0,Subtype.ext ((h _).trans (h v).symm)⟩
    push Not at h
    obtain ⟨p,hp⟩ := h
    apply finrank_le_one (R:=F) p
    intro q
    obtain ⟨dp,ep⟩ := key p
    obtain ⟨dq,eq⟩ := key q
    have hw : p.val.derivative*q.val=p.val*q.val.derivative := by
      apply hi
      rw [map_mul,map_mul]
      apply mul_left_cancel₀ ha
      linear_combination φ q.val*ep - φ p.val*eq
    obtain ⟨t,ht⟩ := scalar_of_wedge hp dp dq hw
    exact ⟨t,Subtype.ext ht⟩
  have := L.finrank_range_add_finrank_ker
  omega
end Koala29.Cramer
end
end PackCramerWronskian

section PackCramerRowsOde
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module Finset
open scoped Classical
variable {F E α : Type*} [Field F] [Field E] [Algebra F E]

/-- A specialization of the parameter gives a linear functional over the
extension with a last coordinate for the inhomogeneous term. -/
def odeAt (φ : F[X] →ₐ[F] E) (a b c d : E) : Aug F →ₗ[F] E where
  toFun t := a*φ (hasseDeriv 2 t.1.val) + b*φ t.1.val.derivative +
    c*φ t.1.val + d*algebraMap F E t.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, mul_add]
    abel
  map_smul' x t := by
    change a*φ (hasseDeriv 2 (x • t.1.val)) + b*φ (derivative (x • t.1.val)) +
      c*φ (x • t.1.val) + d*algebraMap F E (x*t.2) =
      x • (a*φ (hasseDeriv 2 t.1.val) + b*φ t.1.val.derivative +
      c*φ t.1.val + d*algebraMap F E t.2)
    simp only [map_smul, map_mul]
    simp only [Algebra.smul_def]
    ring

private theorem kernel_bound [CharP F 2130706433] (φ : F[X] →ₐ[F] E)
    (hi : Function.Injective φ) {a b c : E} (ha : a ≠ 0)
    (T : Poly F →ₗ[F] E)
    (hT : ∀ u : Poly F, T u = 0 →
      a * φ (hasseDeriv 2 u.val) + b * φ u.val.derivative + c * φ u.val = 0) :
    finrank F (LinearMap.ker T) ≤ 2 := by
  let f : LinearMap.ker T →ₗ[F] F[X] := (Poly F).subtype.comp (LinearMap.ker T).subtype
  have hf : Function.Injective f :=
    (Poly F).injective_subtype.comp (LinearMap.ker T).injective_subtype
  have eq (u : LinearMap.ker T) : f u = u.val.val := rfl
  have hd (u : LinearMap.ker T) : (f u).natDegree ≤ 132300 := by
    rw [eq]
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp u.val.property)
  have hs (u : LinearMap.ker T) :
      a*φ (hasseDeriv 2 (f u)) + b*φ (f u).derivative + c*φ (f u) = 0 := by
    rw [eq]
    exact hT u.val u.property
  letI : FiniteDimensional F (LinearMap.ker T) :=
    FiniteDimensional.finiteDimensional_submodule (LinearMap.ker T)
  exact ode_dim (V := LinearMap.ker T) (b := b) (c := c) φ hi ha f hf hd hs

private theorem rank_of_kernel (L : Aug F →ₗ[F] E)
    (hk : finrank F (LinearMap.ker (L.comp (LinearMap.inl F (Poly F) F))) ≤ 2) :
    finrank F (Rows F) ≤ finrank F (Submodule.span F (Set.range L.dualMap)) + 3 := by
  let T := L.comp (LinearMap.inl F (Poly F) F)
  have hm : LinearMap.range T ≤ LinearMap.range L :=
    LinearMap.range_comp_le_range (LinearMap.inl F (Poly F) F) L
  have hr := Submodule.finrank_mono hm
  have h := Nat.add_le_add hr hk
  rw [T.finrank_range_add_finrank_ker, poly_dim] at h
  rw [rows_dim, ← LinearMap.coe_range, Submodule.span_eq,
    LinearMap.finrank_range_dualMap_eq_finrank_range]
  exact Nat.succ_le_succ h

/-- The rows coming from all base-field coordinates of this equation have
codimension at most three. -/
theorem odeAt_rank [CharP F 2130706433] (φ : F[X] →ₐ[F] E)
    (hi : Function.Injective φ) {a b c d : E} (ha : a ≠ 0) :
    finrank F (Rows F) ≤
      finrank F (Submodule.span F (Set.range (odeAt φ a b c d).dualMap)) + 3 := by
  apply rank_of_kernel
  apply kernel_bound φ hi ha (b := b) (c := c)
  intro u h
  change a*φ (hasseDeriv 2 u.val) + b*φ u.val.derivative + c*φ u.val +
    d*algebraMap F E 0 = 0 at h
  simpa only [map_zero, mul_zero, add_zero] using h

def odeRows (φ : F[X] →ₐ[F] E) (A B C D : E[X]) (pt : α → F) (z : α)
    (w : Dual F E) : Rows F :=
  (odeAt φ (A.eval (algebraMap F E (pt z))) (B.eval (algebraMap F E (pt z)))
    (C.eval (algebraMap F E (pt z))) (D.eval (algebraMap F E (pt z)))).dualMap w

/-- Apply an arbitrary linear functional to the coefficients before
evaluating at a base-field parameter. -/
private lemma scalar_entry {e : ℕ} (w : Dual F E) (u : E)
    (P : E[X]) (hp : P.natDegree ≤ e) :
    ∃ Q : F[X], Q.natDegree ≤ e ∧ ∀ x : F, w (P.eval (algebraMap F E x)*u) = Q.eval x := by
  let Q := ∑ i ∈ range (e+1), C (w (P.coeff i*u)) * X^i
  refine ⟨Q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  intro x
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul, map_sum]
  unfold Q
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm (P.coeff i),
    mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem odeRows_poly (φ : F[X] →ₐ[F] E) (A B C D : E[X]) (pt : α → F) {e : ℕ}
    (ha : A.natDegree ≤ e) (hb : B.natDegree ≤ e) (hc : C.natDegree ≤ e)
    (hd : D.natDegree ≤ e) (ℓ : Rows F →ₗ[F] F) (w : Dual F E) :
    ∃ P : Polynomial F, P.natDegree ≤ e ∧ ∀ z, ℓ (odeRows φ A B C D pt z w) = P.eval (pt z) := by
  let t := (Module.evalEquiv F (Aug F)).symm ℓ
  obtain ⟨P, hp, ap⟩ := scalar_entry w (φ (hasseDeriv 2 t.1.val)) A ha
  obtain ⟨Q, hq, aq⟩ := scalar_entry w (φ t.1.val.derivative) B hb
  obtain ⟨R, hr, ar⟩ := scalar_entry w (φ t.1.val) C hc
  obtain ⟨S, hs, as'⟩ := scalar_entry w (algebraMap F E t.2) D hd
  refine ⟨P+Q+R+S, ?_, ?_⟩
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le hp hq)) hr)) hs)
  intro z
  rw [← Module.apply_evalEquiv_symm_apply F (Aug F) (odeRows φ A B C D pt z w) ℓ]
  change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 t.1.val) +
      B.eval (algebraMap F E (pt z))*φ t.1.val.derivative +
      C.eval (algebraMap F E (pt z))*φ t.1.val +
      D.eval (algebraMap F E (pt z))*algebraMap F E t.2) = _
  simp only [map_add, eval_add, ap, aq, ar, as']

end Koala29.Cramer
end
end PackCramerRowsOde
