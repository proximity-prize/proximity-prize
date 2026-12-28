import ProximityPrize.SubmissionLower.Gate7101
import ProximityPrize.SubmissionLower.Bentcrop6_16
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Derivation.Basic
set_option linter.all false
set_option Elab.async false

section AgMerge_Arc064
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterLocal71 -/
section
/-! A finite local inequality on a curve. Every proper polynomial of every
degree is admitted at the same truncation level. Orders can be verified
modulo the prime independently at the different points. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Finite σ] {x : σ → E} {n t L : ℕ}
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}

theorem local_near (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x (n+t) ≤ localSize (P ⊔ Ideal.span {g}) x (n+t) + localSize P x n := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have hv' : v ∈ P ⊔ Ideal.span {g} := by
    have hh := (P ⊔ Ideal.span {g}).sub_mem (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
    rwa [←he,add_sub_cancel_left,he] at hh
  have heq : P ⊔ Ideal.span {v} = P ⊔ Ideal.span {g} := by
    apply le_antisymm
    · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
    refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    rw [←he]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self v))
  rw [←heq]
  exact local_step P P v x n t Ideal.le_colon hv

theorem local_small (h : g ∈ P ⊔ thick x t) (hn : n < t) :
    localSize P x n = localSize (P ⊔ Ideal.span {g}) x n := by
  have hh : g ∈ P ⊔ thick x (n+1) := (sup_le_sup_left (thick_anti x hn) _) h
  have he : P ⊔ Ideal.span {g} ⊔ thick x (n+1) = P ⊔ thick x (n+1) := by
    rw [sup_right_comm]
    exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
  rw [localSize,localSize,he]

theorem local_product (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x n * t ≤ (n+t)*localSize (P ⊔ Ideal.span {g}) x n := by
  by_cases ht : t = 0
  · rw [ht,mul_zero]
    exact Nat.zero_le _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < t
    · rw [local_small h hn,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have hu := ih (n-t) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    have hw := hu.trans (Nat.mul_le_mul_left n
      (local_mono (P ⊔ Ideal.span {g}) x (Nat.sub_le _ _)))
    have hh := local_near h (n-t)
    rw [Nat.sub_add_cancel (by omega)] at hh
    apply (Nat.mul_le_mul_right t hh).trans
    rw [add_mul,add_mul,mul_comm _ t,add_comm]
    exact Nat.add_le_add_right hw _

theorem site_sum {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, localSize P (u z) n * ord z) ≤
      (n+L) * volume (P ⊔ Ideal.span {g}) (T.image u) n := by
  rw [volume,sum_image hu,mul_sum]
  refine sum_le_sum fun z hz => ?_
  exact (local_product (hv z hz) n).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))

theorem site_degree {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hp : P.IsPrime) (hd : dim P = 1)
    (hg : g ∉ P) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff := by
  have h₁ : (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*volume (P ⊔ Ideal.span {g}) (T.image u) n := by
    exact_mod_cast site_sum hu hv hl n
  obtain ⟨h₂,h₃⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
    le_rfl
  rw [show (affineHilbertPolynomial P).natDegree = 1 from hd] at h₂ h₃
  have h₄ := volume_dim_zero _ (show dim (P ⊔ Ideal.span {g}) = 0 by exact Nat.eq_zero_of_le_zero h₂)
    (T.image u) n
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
  simpa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = 1 from hd] using h₃

end Aster71
end
end

/- AsterSum71 -/
section
/-! Exact discrete antiderivatives for leading-coefficient estimates.
The accumulated coefficient may lie exactly at the allowed bound. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Filter Koala73.Geometry
open scoped Classical

variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}

theorem top_difference (m : ℕ) (t c : ℚ) :
    (backwardDifference t (monomial (m+1) c)).coeff m = t*(m+1:ℕ)*c := by
  by_cases h : c = 0
  · simp [h,backwardDifference]
  have H := coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
  simpa only [natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H

theorem summation (t : ℚ) (ht : t ≠ 0) (d : ℕ)
    (P : ℚ[X]) (hp : P.natDegree ≤ d) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d+1 ∧ backwardDifference t Q = P ∧
      Q.coeff (d+1) = P.coeff d / (t*(d+1:ℕ)) := by
  induction d using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    let c := P.coeff d / (t*(d+1:ℕ))
    let M := monomial (d+1) c
    let R := P-backwardDifference t M
    have hm : M.natDegree ≤ d+1 := by unfold M; rw [natDegree_monomial];split <;> omega
    have hr : R.natDegree ≤ d :=
      (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
    have hc : R.coeff d = 0 := by
      unfold R M c
      rw [coeff_sub,top_difference,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
    by_cases hz : R = 0
    · refine ⟨M,hm,(sub_eq_zero.mp hz).symm,by simp [M,c]⟩
    have hh : R.natDegree < d := lt_of_le_of_ne hr fun e =>
      leadingCoeff_ne_zero.mpr hz (by rw [leadingCoeff,e,hc])
    obtain ⟨L,hL,he,_⟩ := ih (d-1) (by omega) R (by omega)
    refine ⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
    · rw [backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
      exact add_sub_cancel _ _
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < d+1),add_zero]
    simp [M,c]

theorem accumulate (hv : ∀ n, V (n+t) ≤ F (n+t) + V n)
    (hf : Cap F (d-1) c) (ht : 0 < t) (hd : 0 < d)
    (he : c ≤ t * (d:ℚ) * q) : Cap V d q := by
  obtain ⟨Q,hq,hc,hf⟩ := hf
  obtain ⟨P,hp,hP,hP'⟩ := summation t (by positivity) (d-1) Q hq
  rw [Nat.sub_add_cancel hd] at hp hP'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let diff := fun n : ℕ => (V n : ℚ) - P.eval (n:ℚ)
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (N+t)).image diff).bddAbove
  have hbd (n : ℕ) : diff n ≤ M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n (N+t) with hn|hn
      · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
      have hvt : (V n:ℚ) ≤ F n + (V (n-t):ℚ) := by
        have a := hv (n-t)
        rw [Nat.sub_add_cancel (by omega : t ≤ n)] at a
        exact_mod_cast a
      have h₁ := hN n (by omega)
      have hh := ih (n-t) (by omega)
      rw [←hP,eval_backwardDifference,←Nat.cast_sub (by omega : t ≤ n)] at h₁
      unfold diff at hh ⊢
      linarith only [hvt,h₁,hh]
  refine ⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
  · rw [coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
    exact hc.trans he
  filter_upwards with n
  rw [eval_add,eval_C,add_comm]
  exact sub_le_iff_le_add.mp (hbd n)

end Aster71
end
end

/- AsterWeighted71 -/
section
/-! Leading terms of weighted sums of local lengths. Orders can be checked
in the quotient at each point, and the bound is exact at the endpoint. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Finite σ]
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {F G : ℕ → ℕ}

theorem cap_mono (h : Cap F d c) (hg : ∀ n, G n ≤ F n) (hb : c ≤ b) : Cap G d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Q,hq,hc.trans hb,?_⟩
  filter_upwards [he] with n hn
  exact (show (G n:ℚ) ≤ F n by exact_mod_cast hg n).trans hn

theorem cap_scale (h : Cap F d c) (l : ℕ) :
    Cap (fun n => l*F n) d (l*c) := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ) * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem cap_cancel (h : Cap (fun n => l*F n) d c) (hl : 0 < l) (hb : c ≤ l*b) :
    Cap F d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ)⁻¹ * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
    exact hc.trans hb
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
  rwa [Nat.cast_mul] at hn

def load (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w : J → ℕ) (n : ℕ) := ∑ z ∈ T, w z * localSize P (u z) n

def band (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w v : J → ℕ) (n : ℕ) :=
  ∑ z ∈ T, w z * ∑ i ∈ range (v z), localSize P (u z) (n+i)

omit [Finite σ] in
theorem load_one (h : Set.InjOn u (T : Set J)) :
    load P T u (fun _ => 1) = volume P (T.image u) := by
  funext n
  rw [load,volume,sum_image h]
  simp

omit [Finite σ] in
theorem load_scale (l : ℕ) :
    load P T u (fun z => l*w z) = fun n => l*load P T u w n := by
  funext n
  rw [load,load,mul_sum]
  simp only [mul_assoc]

omit [Finite σ] in
theorem load_mono (hw : ∀ z ∈ T, w z ≤ v z) (n : ℕ) : load P T u w n ≤ load P T u v n :=
  sum_le_sum fun z hz => Nat.mul_le_mul_right _ (hw z hz)

theorem load_subadd (g : MvPolynomial σ E) (n : ℕ) :
    load P T u w n ≤ load (P ⊔ Ideal.span {g}) T u w n + load (P.colon {g}) T u w n := by
  rw [load,load,load,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ (by
    simpa [volume] using volume_subadd P g {u z} n)

theorem band_ge (n : ℕ) : load P T u (fun z => w z * v z) n ≤ band P T u w v n := by
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have he := sum_le_sum (s := range (v z)) (f := fun _ => localSize P (u z) n)
    (g := fun i => localSize P (u z) (n+i)) (fun i _ => local_mono P (u z) (by omega))
  simpa only [sum_const,card_range,smul_eq_mul] using he

theorem band_step (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) (hl : ∀ z ∈ T, v z ≤ l)
    (n : ℕ) : band P T u w v (n+1) ≤
      load (P ⊔ Ideal.span {g}) T u w (n+1+l) + band P T u w v n := by
  rw [band,load,band,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have he := sum_range_succ' (fun i => localSize P (u z) (n+i)) (v z)
  rw [sum_range_succ] at he
  have heq : (fun i => localSize P (u z) (n+(i+1))) = (fun i => localSize P (u z) (n+1+i)) := by
    funext i
    rw [show n + (i+1) = n+1+i by omega]
  rw [heq] at he
  simp only [Nat.add_zero] at he
  have hi := local_near (hv z hz) n
  have ht := local_mono (P ⊔ Ideal.span {g}) (u z)
    (show n+v z ≤ n+1+l by have := hl z hz; omega)
  refine Nat.add_le_add_iff_right.mp (show _ + localSize P (u z) n ≤ _ from ?_)
  rw [← he]
  omega

theorem load_cut (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z))
    (hd : 0 < d) (h : Cap (load (P ⊔ Ideal.span {g}) T u w) (d-1) c)
    (hb : c ≤ d * b) : Cap (load P T u (fun z => w z * v z)) d b := by
  let l := T.sup v
  have hh : ∀ z ∈ T, v z ≤ l := fun z hz => le_sup hz
  have ha : Cap (band P T u w v) d b :=
    accumulate (t := 1) (F := fun n => load (P ⊔ Ideal.span {g}) T u w (n+l))
      (band_step hv hh) (h.shift l) (by decide) hd (by simpa using hb)
  exact cap_mono ha band_ge le_rfl

end Aster71
end
end

end
end AgMerge_Arc064

section AgMerge_Arc002
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRect71 -/
section
/-! Consecutive singular orders give simultaneous proportionality for all
completions of the rectangular Taylor coefficient matrix. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71

open Polynomial Matrix
open scoped Classical

variable {E : Type} [Field E] {V W : Polynomial E} {x d a b m k n : ℕ}

theorem same_pair {v w : Col a b → E} (l : leftPoly v = leftPoly w)
    (r : rightPoly v = rightPoly w) : v = w := by
  have hl : v ∘ Sum.inl = w ∘ Sum.inl := injective_ofFn a l
  have hr : v ∘ Sum.inr = w ∘ Sum.inr := injective_ofFn b r
  funext j
  cases j with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j

namespace Primitive

variable (p : Primitive V W d x n)

theorem shift_injective (ha : a=x+d+k) (v : Fin k → E)
    (h : shifts p.A p.B a b k *ᵥ v = 0) : v = 0 := by
  have h' : p.A * ofFn k v = 0 := by
    rw [← read_left (b := b) p.A p.B v
      (show p.A.natDegree+k ≤ a from by have := p.capA; omega),h]
    exact ofFn_zero _
  exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.nonzeroA |>.trans
    (ofFn_zero _).symm)

theorem rectangular (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (v : Col a b → E) :
    tableau V W a b m *ᵥ v = 0 ↔ ∃ w, shifts p.A p.B a b k *ᵥ w = v := by
  have hd := p.capB
  have hl : p.A.natDegree+k ≤ a := by have := p.capA; omega
  have hr : p.B.natDegree+k ≤ b := by omega
  rw [tableau_kernel,hm]
  have H := p.kernel (L := leftPoly v) (M := rightPoly v) hv (by omega) hk
  constructor
  · intro h
    have h₁ : (leftPoly v).natDegree < a := ofFn_natDegree_lt (by omega) _
    have h₂ : (rightPoly v).natDegree < b := ofFn_natDegree_lt (by omega) _
    obtain ⟨C,hc,hA,hB⟩ := H.mp ⟨by omega,by omega,h⟩
    refine ⟨toFn k C, same_pair ?_ ?_⟩
    · rw [read_left _ _ _ hl, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hA,mul_comm]
    · rw [read_right _ _ _ hr, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hB,mul_comm]
  rintro ⟨w,hw⟩
  refine (H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
  · rw [← hw, read_left _ _ _ hl,mul_comm]
  · rw [← hw, read_right _ _ _ hr,mul_comm]

theorem multiplier (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix (Fin k) (Col a b) E,
      stackDet e (tableau V W a b m) N = c * (N*shifts p.A p.B a b k).det :=
  stack_factor e _ _ (p.rectangular hv ha hb hm hp hk) (p.shift_injective ha)

end Primitive
end Aster71
end
end

/- AsterDen71 -/
section
/-! Nonvanishing of the denominator of a primitive Padé pair at the center,
and nonempty support among grid sites. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical

variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J]
  {x w : J → E} {D n t d k : ℕ} {ρ : E →+* F}
  {V W A B : Polynomial F}

namespace Duo

variable (g : Duo x w univ D)

theorem unit_at_zero (hx : ∀ i, x i ≠ 0) :
    eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R ≠ 0 := by
  rw [←eval_mul,←eval_mul,←eval_sub,g.det,locator,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by
    rw [eval_sub,eval_X,eval_C,zero_sub]
    exact neg_ne_zero.mpr (hx _)

theorem mix_independent (hx : ∀ i, x i ≠ 0)
    (hp : eval 0 (g.mixP ρ A B) = 0) (hq : eval 0 (g.mixQ ρ A B) = 0) :
    eval 0 A = 0 ∧ eval 0 B = 0 := by
  let D := g.lift ρ
  have hh := D.unit_at_zero (fun i => (map_ne_zero_iff ρ ρ.injective).mpr (hx i))
  change eval 0 (D.P*A+D.R*B) = 0 at hp
  change eval 0 (D.Q*A+D.S*B) = 0 at hq
  rw [eval_add,eval_mul,eval_mul] at hp hq
  constructor
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.S * hp - eval 0 D.R * hq
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.P * hq - eval 0 D.Q * hp

theorem mix_degree (ρ : E →+* F) (A B : Polynomial F)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) :
    (g.mixQ ρ A B).natDegree + D ≤ n := by
  have H : Fit D n (g.mixP ρ A B) (g.mixQ ρ A B) :=
    (g.lift ρ).fitL.combine (g.lift ρ).fitR A B ha hb
  exact H.den.resolve_left hq

theorem active (hx : Function.Injective x)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) (hn : n < Fintype.card J + D) :
    (g.retained ρ A B).Nonempty := by
  by_contra hempty
  have hall (i : J) (_ : i ∈ (univ : Finset J)) : eval ((ρ ∘ x) i) (g.mixQ ρ A B) = 0 :=
    not_not.mp fun h => hempty ⟨i,(g.mem_retained _ _ _ _).mpr h⟩
  have hh := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
    (ρ.injective.comp hx).injOn hall
  rw [card_univ] at hh
  have := g.mix_degree _ _ _ ha hb hq
  omega

end Duo

theorem Primitive.mix_nonzero (p : Primitive V W d t n) (g : Duo x w univ D)
    (ρ : E →+* F) (u : F) (hx : ∀ i, x i ≠ 0) (hn : 0 < n)
    (hv : eval 0 V = eval 0 (g.P.map ρ) - u*eval 0 (g.Q.map ρ))
    (hw : eval 0 W = eval 0 (g.R.map ρ) - u*eval 0 (g.S.map ρ)) :
    g.mixQ ρ p.A p.B ≠ 0 := by
  have hc : eval 0 (V*p.A+W*p.B) = 0 := by
    obtain ⟨G,hG⟩ := p.contact
    rw [hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
  rw [eval_add,eval_mul,eval_mul,hv,hw] at hc
  intro h
  have hq : eval 0 (g.mixQ ρ p.A p.B) = 0 := by rw [h,eval_zero]
  have hp : eval 0 (g.mixP ρ p.A p.B) = 0 := by
    unfold Duo.mixQ at hq
    unfold Duo.mixP
    rw [eval_add,eval_mul,eval_mul] at hq ⊢
    linear_combination hc + u*hq
  obtain ⟨hA,hB⟩ := g.mix_independent hx hp hq
  obtain ⟨L,M,hLM⟩ := p.gcd
  have he := congrArg (eval (0:F)) hLM
  rw [eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
  exact zero_ne_one he

end Aster71
end
end

/- AsterPrice71 -/
section
/-! Costs of consecutive rows, shifted columns, and distinct selected Taylor
coefficients. All formulas are integral at both endpoints. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical

variable {x d m a b k e : ℕ}

def ladder (m : ℕ) := ∑ i : Fin m, i.val
def baseWeight (a b : ℕ) := ∑ j : Col a b, index j
def tailWeight (e k : ℕ) := k*e+ladder k
def tariff (d x k e : ℕ) := x*x-d*d+k*e

theorem ladder_eq (m : ℕ) : 2*ladder m + m = m*m := by
  rw [ladder,Fin.sum_univ_eq_sum_range (fun i => i),mul_comm,sum_range_id_mul_two]
  cases m <;> simp only [Nat.succ_sub_one,Nat.zero_sub] <;> ring

theorem base_eq (a b : ℕ) : baseWeight a b = ladder a+ladder b := by
  rw [baseWeight,Fintype.sum_sum_type]
  rfl

theorem sum_lower (s : Finset ℕ) :
    s.card*s.card ≤ 2*(∑ i ∈ s, i)+s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hn : i ∉ s := fun hi => (h _ hi).false
    have hs : s ⊆ range i := fun j hj => mem_range.mpr (h j hj)
    have hc : s.card ≤ i := by simpa using card_le_card hs
    rw [card_insert_of_notMem hn,sum_insert hn]
    nlinarith only [hc,ih]

theorem tail_le (f : Fin k → Fin (e+k)) (hf : Function.Injective f) :
    (∑ i, (f i).val) ≤ tailWeight e k := by
  let g := fun i => e+k-1-(f i).val
  have hg : Function.Injective g := by
    intro i j h
    apply hf
    apply Fin.ext
    unfold g at h
    have := (f i).isLt
    have := (f j).isLt
    omega
  have hlo := sum_lower (univ.image g)
  rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
  have ht : (∑ i, (f i).val)+(∑ i, g i)+k = k*(e+k) := by
    have ht : (∑ i, ((f i).val+g i+1)) = ∑ _ : Fin k, (e+k) := by
      exact sum_congr rfl fun i _ => by unfold g; have := (f i).isLt; omega
    simpa [sum_add_distrib] using ht
  unfold tailWeight
  nlinarith only [hlo,ht,ladder_eq k]

theorem price_identity (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hd : d ≤ x) (e : ℕ) :
    ladder m + tailWeight e k = baseWeight a b + tariff d x k e := by
  rw [base_eq,tailWeight,tariff]
  have hx : x*x-d*d+d*d=x*x := Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
  have ha₂ := congrArg (fun i : ℕ => i*i) ha
  have hm₂ := congrArg (fun i : ℕ => i*i) hm
  have hb' : b*b + 2*d*(x+k) = (x+k)*(x+k)+d*d := by
    rw [←hb]
    ring
  nlinarith only [hx,ha,hb,hm,ha₂,hm₂,hb',ladder_eq a,ladder_eq b,
    ladder_eq m,ladder_eq k]

theorem square_identity (hd : d ≤ x) :
    ladder (x+d+(x-d)) = baseWeight (x+d) (x-d) + (x*x-d*d) := by
  have h := price_identity (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
    (by omega) (by omega) (by omega) hd 0
  simpa [tailWeight,tariff,show ladder 0 = 0 by simp [ladder]] using h

end Aster71
end
end

/- AsterWeight71 -/
section
/-! Weighted costs of Taylor determinants. A nonzero matrix term uses each
column once and therefore recovers every column shift. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ I : Type} [Field E] [Fintype I] [DecidableEq I] {w : σ → ℕ}
  {c s n d x a b r q i j : ℕ}

def Priced (w : σ → ℕ) (c s i j : ℕ) (p : MvPolynomial σ E) : Prop :=
  p ≠ 0 → j ≤ i ∧ WeightCap w ((i-j)*c+s) p

theorem price_det {M : Matrix I I (MvPolynomial σ E)} (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q) :
    WeightCap w (r*c+q) M.det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply (WeightCap.prod (fun i _ => (hc i).2)).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega

structure Budget (w : σ → ℕ) (c s n : ℕ) (V W : Polynomial (MvPolynomial σ E)) : Prop where
  left : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)
  right : ∀ i < n, WeightCap w (i*c+s) (W.coeff i)

variable {V W : Polynomial (MvPolynomial σ E)}

theorem price_shift (h : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)) (hi : i < n) :
    Priced w c s i j ((V*Polynomial.X^j).coeff i) := by
  rw [coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,h _ (by omega)⟩
  exact fun hn => (hn rfl).elim

theorem Budget.row (h : Budget w c s n V W) (hi : i < n) (j : Col a b) :
    Priced w c s i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift h.left hi
  | inr j => exact price_shift h.right hi

theorem Budget.square (h : Budget w c s n V W) (hd : d ≤ x) (hn : 2*x ≤ n) :
    WeightCap w ((x*x-d*d)*c+2*x*s) (Aster71.square V W (x+d) (x-d)).det := by
  refine price_det (fun i => (finSumFinEquiv i).val) index (fun _ => s)
    (fun i j => h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
  · rw [Equiv.sum_comp finSumFinEquiv Fin.val]
    exact le_of_eq ((square_identity hd).trans (add_comm _ _))
  · rw [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      smul_eq_mul,show x+d+(x-d)=2*x by omega]

end Aster71
end
end

/- AsterPanel71 -/
section
/-! Clearing a common denominator in all Taylor coefficients only rescales
the prescribed rows and columns. This holds after every specialization with
a nonzero denominator. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset
open scoped Classical

variable {R E : Type} [CommRing R] [Field E] {m n a b k : ℕ}
  {φ : R →+* E} {D : R} {V W : Polynomial R} {P Q : Polynomial E}

structure Presents (φ : R →+* E) (D : R) (V W : Polynomial R)
    (P Q : Polynomial E) (m : ℕ) : Prop where
  unit : φ D ≠ 0
  left : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i
  right : ∀ i < m, φ (W.coeff i) = (φ D)^i * Q.coeff i

def panel (D : R) (V W : Polynomial R) (a b m : ℕ) :
    Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i j => D^index j * shiftRow V W i j

def weighed (D : R) (V W : Polynomial R) (a b : ℕ) :
    Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i j => D^index j * square V W a b i j

theorem det_weighed :
    (weighed D V W a b).det =
      (∏ j : Col a b, D^index j) * (square V W a b).det :=
  Matrix.det_mul_row _ _

theorem short_shift (h : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i)
    {i : ℕ} (hi : i < m) (j : ℕ) :
    φ (D^j * (V * Polynomial.X^j).coeff i) =
      (φ D)^i * (P * Polynomial.X^j).coeff i := by
  rw [coeff_mul_X_pow', coeff_mul_X_pow',map_mul,map_pow]
  by_cases hh : j ≤ i
  · rw [ite_eq_left hh,ite_eq_left hh,h _ (by omega),← mul_assoc,← pow_add,Nat.add_sub_of_le hh]
  rw [ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]

namespace Presents
variable (h : Presents φ D V W P Q n)

include h in
theorem row {i : ℕ} (hi : i < n) (j : Col a b) :
    φ (D^index j * shiftRow V W i j) = (φ D)^i * shiftRow P Q i j := by
  cases j with
  | inl j => exact short_shift h.left hi j
  | inr j => exact short_shift h.right hi j

include h in
theorem square_det (hn : a+b ≤ n) :
    φ (∏ j : Col a b, D^index j) * φ (square V W a b).det =
      (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) * (square P Q a b).det := by
  rw [← map_mul, ← det_weighed, RingHom.map_det,← det_mul_column]
  congr 1
  ext i j
  exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j

include h in
theorem square_zero (hn : a+b ≤ n) :
    φ (square V W a b).det = 0 ↔ (square P Q a b).det = 0 := by
  have hd₁ : φ (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  have hd₂ : (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  have hc := congrArg (· = 0) (h.square_det hn)
  simpa only [mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc

include h in
theorem stack_det (hn : m ≤ n) (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (N : Matrix (Fin k) (Col a b) R) :
    φ (stackDet e (panel D V W a b m) N) =
      (∏ i : Fin m, (φ D)^i.val) * stackDet e (tableau P Q a b m) (N.map φ) := by
  let v : Fin m ⊕ Fin k → E := Sum.elim (fun i => (φ D)^i.val) (fun _ => 1)
  have hp : (∏ i : Fin m, (φ D)^i.val) = ∏ i, v i := by
    simp [Fintype.prod_sum_type,v]
  rw [hp,stackDet,stackDet, RingHom.map_det, ← det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i => exact h.row (i.isLt.trans_le hn) (e j)
  | inr i =>
    change φ (N i (e j)) = 1 * φ (N i (e j))
    simp

end Presents
end Aster71
end
end

/- AsterLaplace71 -/
section
/-! Row expansion for rectangular completions. Terms with a repeated
selected row vanish. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Matrix Finset
open scoped Classical

variable {R I J U V : Type} [CommRing R] [Fintype I] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq J]

theorem stack_transpose (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) :
    stackDet e M N = ((fromRows M N).submatrix id e).transpose.det :=
  (det_transpose _).symm

theorem stack_sum (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (B : Matrix J V R) (A : Matrix V U R) :
    stackDet e M (B*A) =
      ∑ f : J → V, (∏ i, B i (f i)) * stackDet e M (A.submatrix f id) := by
  simp only [stack_transpose,det_apply',transpose_apply,submatrix_apply,id_eq,
    Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
  simp_rw [prod_univ_sum (fun _ : J => (univ : Finset V)) (fun j v => B j v * A v _),
    Fintype.piFinset_univ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib]
  ring

omit [Fintype V] in
theorem stack_repeat (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (A : Matrix V U R) {f : J → V} (h : ¬Function.Injective f) :
    stackDet e M (A.submatrix f id) = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have hne : (Sum.inr i : I ⊕ J) ≠ Sum.inr j := fun hh => hij (Sum.inr.inj hh)
  unfold stackDet
  apply Matrix.det_zero_of_row_eq hne
  funext l
  simp only [submatrix_apply,id_eq,fromRows_apply_inr,he]

end Aster71
end
end

/- AsterSelect71 -/
section
/-! Exact denominator removal on every selection of distinct extra rows.
No factorization of complementary minors is required. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Matrix Polynomial Finset
open scoped Classical

variable {R : Type} [CommRing R] {m n a b k t : ℕ}

theorem row_high (U V : Polynomial R) (j : Col a b) (i : ℕ) (hi : i < index j) :
    shiftRow U V i j = 0 := by
  cases j with
  | inl j =>
    change (U * Polynomial.X^(j:ℕ)).coeff i = 0
    rw [coeff_mul_X_pow',ite_eq_right (show ¬ j.val ≤ i from not_le.mpr hi)]
  | inr j =>
    change (V * Polynomial.X^(j:ℕ)).coeff i = 0
    rw [coeff_mul_X_pow',ite_eq_right (show ¬ j.val ≤ i from not_le.mpr hi)]

def selected (D : R) (U V : Polynomial R) (a b : ℕ) (f : Fin k → Fin n) :
    Matrix (Fin k) (Col a b) R :=
  Matrix.of fun i j => D^((f i).val-index j)*shiftRow U V (f i) j

theorem selected_entry (D : R) (U V : Polynomial R) (f : Fin k → Fin n)
    (i : Fin k) (j : Col a b) :
    D^index j * selected D U V a b f i j =
      D^(f i).val * tableau U V a b n (f i) j := by
  change D^index j * (D^((f i).val-index j)*shiftRow U V (f i) j) = _ * shiftRow U V (f i) j
  rcases le_or_gt (index j) (f i).val with h|h
  · rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  rw [row_high _ _ _ _ h,mul_zero,mul_zero,mul_zero]

theorem selected_scale (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q U V : Polynomial R) (f : Fin k → Fin n) :
    D^baseWeight a b * stackDet e (tableau P Q a b m) (selected D U V a b f) =
    D^(∑ i, (f i).val) * stackDet e (panel D P Q a b m)
      ((tableau U V a b n).submatrix f id) := by
  let g : Fin m ⊕ Fin k → R := Sum.elim (fun _ => 1) (fun i => D^(f i).val)
  let h : Fin m ⊕ Fin k → R := fun i => D^index (e i)
  have hg : D^(∑ i, (f i).val) = ∏ i, g i := by
    simp [g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
  have hh : D^baseWeight a b = ∏ i,h i := by
    unfold h baseWeight
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp e index]
  rw [hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i =>
    change D^index (e j)*shiftRow P Q i (e j) = 1*(D^index (e j)*shiftRow P Q i (e j))
    rw [one_mul]
  | inr i => exact selected_entry D U V f i (e j)

def cleaned (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q U V : Polynomial R) (B : Matrix (Fin k) (Fin (t+k)) R) : R :=
  ∑ f : Fin k → Fin (t+k), if Function.Injective f then
    (∏ i, B i (f i)) * (D^(tailWeight t k - ∑ i, (f i).val) *
      stackDet e (tableau P Q a b m) (selected D U V a b f)) else 0

theorem cleaned_scale (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q U V : Polynomial R) (B : Matrix (Fin k) (Fin (t+k)) R) :
    D^baseWeight a b * cleaned e D P Q U V B =
      D^tailWeight t k * stackDet e (panel D P Q a b m) (B * tableau U V a b (t+k)) := by
  rw [cleaned,stack_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · rw [mul_left_comm (D^baseWeight a b),mul_left_comm (D^baseWeight a b),selected_scale,
      ← mul_assoc (D^_) (D^_),← pow_add,Nat.sub_add_cancel (tail_le f hf),mul_left_comm]
  rw [stack_repeat _ _ _ hf,mul_zero,mul_zero,mul_zero]

end Aster71
end
end

/- AsterTail71 -/
section
/-! Adjoined Taylor rows and a truncated scalar stream. On a shifted kernel,
a Taylor completion has determinant equal to a power of one evaluation. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset
open scoped Classical

variable {E : Type} [Field E] {m n a b k : ℕ}

def pairColumns (U V : Polynomial E) {a b : ℕ} : Col a b → Polynomial E :=
  Sum.elim (fun j => U * Polynomial.X^(j:ℕ)) (fun j => V * Polynomial.X^(j:ℕ))

def completion (U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E) (a b : ℕ) :
    Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => L i (pairColumns U V j)

def jetRow (c : E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  lcoeff E i ∘ₗ taylor c

def jetBlock (P : Polynomial E) (c : E) (k : ℕ) : Matrix (Fin k) (Fin k) E :=
  Matrix.of fun i j => (taylor c (P * Polynomial.X^(j:ℕ))).coeff i

theorem block_det (P : Polynomial E) (c : E) (k : ℕ) :
    (jetBlock P c k).det = (eval c P)^k := by
  let L := Matrix.of fun i j : Fin k => (taylor c P * Polynomial.X^(j:ℕ)).coeff i
  let U := Matrix.of fun i j : Fin k => (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)).coeff i
  have hL : L.IsLowerTriangular := by
    intro i j h
    change i.val < j.val at h
    rw [show L i j = _ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
  have hU : U.IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,natDegree_X_pow]; exact h)
  have mU (i : Fin k) : U i i = 1 := by
    have h := coeff_taylor_natDegree c (Polynomial.X^(i:ℕ) : Polynomial E)
    rw [natDegree_X_pow,leadingCoeff_X_pow] at h
    exact h
  have mL (i : Fin k) : L i i = eval c P := by
    dsimp only [L,Matrix.of_apply]
    rw [coeff_mul_X_pow',ite_eq_left le_rfl, Nat.sub_self,taylor_coeff_zero]
  have h : jetBlock P c k = L*U := by
    ext i j
    rw [Matrix.mul_apply,jetBlock,Matrix.of_apply,taylor_mul]
    change _ = ∑ r : Fin k, (taylor c P * Polynomial.X^(r:ℕ)).coeff i *
      toFn k (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)) r
    rw [row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
      (by rw [natDegree_taylor,natDegree_X_pow]; exact j.isLt)]
  rw [h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
  simp [mL,mU]

theorem functional_sum (L : Polynomial E →ₗ[E] E) (P : Polynomial E) (v : Fin a → E) :
    ∑ j : Fin a, L (P * Polynomial.X^(j:ℕ)) * v j =
      L (P * Polynomial.ofFn a v) := by
  rw [ofFn_eq_sum_monomial,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]

theorem functional_pair (L : Polynomial E →ₗ[E] E) (U V : Polynomial E)
    (v : Col a b → E) :
    (fun j => L (pairColumns U V j)) ⬝ᵥ v = L (U * leftPoly v + V * rightPoly v) := by
  rw [dotProduct,Fintype.sum_sum_type,map_add]
  exact congrArg₂ (· + ·) (functional_sum L U (v ∘ Sum.inl)) (functional_sum L V (v ∘ Sum.inr))

theorem completion_mul (A B U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) (i j : Fin k) :
    (completion U V L a b * shifts A B a b k) i j =
      L i ((U*A+V*B)*Polynomial.X^(j:ℕ)) := by
  let v := (shifts A B a b k).col j
  have hA : leftPoly v = A*Polynomial.X^(j:ℕ) := by
    change ofFn a (toFn a (A*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  have hB : rightPoly v = B*Polynomial.X^(j:ℕ) := by
    change ofFn b (toFn b (B*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  change (fun j => L i (pairColumns U V j)) ⬝ᵥ v = _
  rw [functional_pair,hA,hB,add_mul,mul_assoc,mul_assoc V]

theorem jet_completion (A B U V : Polynomial E) (c : E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) :
    (completion U V (fun i : Fin k => jetRow c i) a b * shifts A B a b k).det =
      (eval c (U*A+V*B))^k := by
  rw [←block_det]
  congr 1
  ext i j
  exact completion_mul A B U V _ ha hb i j

end Aster71
end
end

/- AsterStream71 -/
section
/-! A single truncated scalar series can be used in all the adjoined rows.
The alternative presentations agree on the shift kernel to every requested
Taylor order. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset
open scoped Classical

variable {E F : Type} [Field E] [Field F] {m n a b k : ℕ}

def trim (n : ℕ) : Polynomial E →ₗ[E] Polynomial E := ofFn n ∘ₗ toFn n

theorem trim_coeff (P : Polynomial E) {i : ℕ} (hi : i<n) :
    (trim n P).coeff i = P.coeff i := by
  rw [trim,LinearMap.comp_apply,ofFn_coeff_eq_val_of_lt _ hi]
  rfl

theorem trim_high (P : Polynomial E) {i : ℕ} (hi : n ≤ i) :
    (trim n P).coeff i = 0 := ofFn_coeff_eq_zero_of_ge _ hi

theorem trim_map (P : Polynomial E) (φ : E →+* F) :
    (trim n P).map φ = trim n (P.map φ) := by
  ext i
  rw [coeff_map]
  by_cases hi : i < n
  · rw [trim_coeff _ hi,trim_coeff _ hi,coeff_map]
  rw [trim_high _ (le_of_not_gt hi),trim_high _ (le_of_not_gt hi),map_zero]

theorem trim_low {P : Polynomial E} (h : P.natDegree < n) :
    trim n P = P := ofFn_comp_toFn_eq_id_of_natDegree_lt h

theorem trim_dvd {P Q : Polynomial E} (h : Polynomial.X^n ∣ P-Q) :
    trim n P = trim n Q := by
  ext i
  by_cases hi : i < n
  · have hh := X_pow_dvd_iff.mp h i hi
    rw [trim_coeff _ hi,trim_coeff _ hi]
    rwa [coeff_sub,sub_eq_zero] at hh
  rw [trim_high _ (le_of_not_gt hi),trim_high _ (le_of_not_gt hi)]

theorem trim_dvd_self (P : Polynomial E) : Polynomial.X^n ∣ P-trim n P := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub,trim_coeff _ hi,sub_self]

def stream (U V : Polynomial E) (c : E) (a b n k : ℕ) :=
  completion U V (fun i : Fin k => jetRow c i ∘ₗ trim n) a b

theorem stream_entry (U V : Polynomial E) (c : E) (i : Fin k) (j : Col a b) :
    stream U V c a b n k i j =
      ∑ l : Fin n, jetRow c i (Polynomial.X^(l:ℕ)) * shiftRow U V l j := by
  change jetRow c i (ofFn n (toFn n (pairColumns U V j))) = _
  rw [ofFn_eq_sum_monomial,map_sum]
  apply sum_congr rfl
  intro l _
  rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  cases j <;> rfl

theorem pairColumns_map (U V : Polynomial E) (φ : E →+* F) (j : Col a b) :
    (pairColumns U V j).map φ = pairColumns (U.map φ) (V.map φ) j := by
  cases j <;> simp [pairColumns]

theorem stream_map (U V : Polynomial E) (c : E) (φ : E →+* F) :
    (stream U V c a b n k).map φ =
      stream (U.map φ) (V.map φ) (φ c) a b n k := by
  ext i j
  change φ ((taylor c (trim n (pairColumns U V j))).coeff i) =
    (taylor (φ c) (trim n (pairColumns (U.map φ) (V.map φ) j))).coeff i
  rw [← coeff_map,map_taylor,trim_map,pairColumns_map]

theorem jet_map (U V : Polynomial E) (c : E) (φ : E →+* F) :
    (completion U V (fun i : Fin k => jetRow c i) a b).map φ =
      completion (U.map φ) (V.map φ) (fun i => jetRow (φ c) i) a b := by
  ext i j
  change φ ((taylor c (pairColumns U V j)).coeff i) =
    (taylor (φ c) (pairColumns (U.map φ) (V.map φ) j)).coeff i
  rw [← coeff_map,map_taylor,pairColumns_map]

theorem stream_det (A B U V G : Polynomial E) (c : E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (hz : G.natDegree+k ≤ n) (he : Polynomial.X^n ∣ U*A+V*B-G) :
    (stream U V c a b n k * shifts A B a b k).det = (eval c G)^k := by
  rw [←block_det]
  congr 1
  ext i j
  rw [stream,completion_mul _ _ _ _ _ ha hb,LinearMap.comp_apply]
  have hd : Polynomial.X^n ∣ (U*A+V*B)*Polynomial.X^(j:ℕ)-G*Polynomial.X^(j:ℕ) := by
    rw [←sub_mul]
    exact dvd_mul_of_dvd_left he _
  rw [trim_dvd hd,trim_low (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega))]
  rfl

end Aster71
end
end

/- AsterCost71 -/
section
/-! The cleaned determinant has a charge of one short block per additional row. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] {w : σ → ℕ} {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {d x k a b m n t c s : ℕ}

def jetMatrix (u : E) (k n : ℕ) : Matrix (Fin k) (Fin n) E :=
  Matrix.of fun i j => jetRow u i (Polynomial.X^(j:ℕ))

theorem shift_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (U V : Polynomial R) (i : ℕ) (j : Col a b) :
    shiftRow (U.map φ) (V.map φ) i j = φ (shiftRow U V i j) := by
  cases j <;> simp [shiftRow,←coeff_map]

theorem stream_matrix (U V : Polynomial E) (u : E) :
    (jetMatrix u k n).map MvPolynomial.C *
      tableau (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b n =
      (stream U V u a b n k).map (MvPolynomial.C (σ := σ)) := by
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.map_apply,stream_entry,map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul,tableau,Matrix.of_apply,shift_map]
  rfl

def witness (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (t : ℕ) (U V : Polynomial E) (u : E) :=
  cleaned e D P Q (U.map MvPolynomial.C) (V.map MvPolynomial.C)
    ((jetMatrix u k (t+k)).map MvPolynomial.C)

theorem witness_scale (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (U V : Polynomial E) (u : E) :
    D^baseWeight a b * witness e D P Q t U V u =
      D^tailWeight t k * stackDet e (panel D P Q a b m)
        ((stream U V u a b (t+k) k).map MvPolynomial.C) := by
  rw [witness,cleaned_scale,stream_matrix]

theorem selected_price (hD : WeightCap w c D) (U V : Polynomial E)
    (f : Fin k → Fin n) (i : Fin k) (j : Col a b) :
    Priced w c 0 (f i) (index j)
      (selected D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f i j) := by
  rw [selected,Matrix.of_apply,shift_map]
  intro h
  refine ⟨?_,(hD.pow _).mul (WeightCap.const _)⟩
  by_contra! hn
  rw [row_high _ _ _ _ hn,map_zero,mul_zero] at h
  contradiction

theorem Budget.selected (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (U V : Polynomial E) (hm : m ≤ n)
    {r : ℕ} (f : Fin k → Fin (t+k))
    (hur : ladder m + (∑ i, (f i).val) ≤ r+baseWeight a b) :
    WeightCap w (r*c+m*s)
      (stackDet e (tableau P Q a b m)
        (Aster71.selected D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f)) := by
  let L : Fin m ⊕ Fin k → ℕ := Sum.elim Fin.val (fun i => (f i).val)
  let J : Fin m ⊕ Fin k → ℕ := Sum.elim (fun _ => s) (fun _ => 0)
  refine price_det L (fun i => index (e i)) J ?_ ?_ ?_
  · rintro (i|i) j
    · exact h.row (i.isLt.trans_le hm) (e j)
    · exact selected_price hD U V f i (e j)
  · rw [Equiv.sum_comp e index,Fintype.sum_sum_type]
    exact hur
  · simp [J,Fintype.sum_sum_type]

theorem Budget.witness (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (U V : Polynomial E) (u : E)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n) :
    WeightCap w (tariff d x k t*c+m*s) (Aster71.witness e D P Q t U V u) := by
  unfold Aster71.witness cleaned
  refine WeightCap.sum fun f _ => ?_
  split_ifs with hf
  · rw [show (∏ i, ((jetMatrix u k (t+k)).map (MvPolynomial.C (σ:=σ))) i (f i)) =
        MvPolynomial.C (∏ i, jetMatrix u k (t+k) i (f i)) by simp [map_prod]]
    refine WeightCap.scal ?_ _
    let l := tailWeight t k-∑ i,(f i).val
    have hl : l + (∑ i,(f i).val) = tailWeight t k := Nat.sub_add_cancel (tail_le f hf)
    have hl' : l ≤ tariff d x k t := by
      let g := fun i => (f i).val
      have hg : Function.Injective g := fun _ _ h => hf (Fin.ext h)
      have hs := sum_lower (univ.image g)
      rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hs
      dsimp only [g] at hs
      unfold tailWeight at hl
      unfold tariff
      have := ladder_eq k
      omega
    have hr : ladder m + (∑ i,(f i).val) ≤ tariff d x k t-l +baseWeight a b := by
      have := price_identity ha hb hm hd t
      omega
    have hp := (hD.pow l).mul (h.selected hD e U V hn f hr)
    exact hp.mono (by rw [←add_assoc,←add_mul,Nat.add_sub_of_le hl'])
  exact WeightCap.zero

end Aster71
end
end

/- AsterDefect71 -/
section
/-! A coefficient factorization handles both the square and the extended
Taylor systems. Extra rows can be left free at the cost of their number. -/

set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical

variable {E σ I J U V : Type} [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
  {d m : ℕ} {a : σ → E}

local notation "R" => MvPolynomial σ E

theorem rank_defect {M : Matrix I I R} (P : U → I → E) (Q : U → I → E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = ∑ l, P l i * Q l j)
    (he : Fintype.card U + m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  let v := (Fintype.equivFin I).symm
  let u := (Fintype.equivFin U).symm
  rw [←det_submatrix_equiv_self v M]
  refine Koala73.Window.defect (fun l i => P (u l) (v i))
    (fun l j => Q (u l) (v j)) (fun i j => ?_) he
  rw [submatrix_apply,h]
  exact (Equiv.sum_comp u (fun l => P l (v i) * Q l (v j))).symm

theorem coefficient_identity (L : Polynomial E →ₗ[E] E) {P : Polynomial E}
    (h : P.natDegree < d) :
    L P = ∑ i : Fin d, L (Polynomial.X^(i:ℕ)) * P.coeff i := by
  conv => lhs; rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]
  rfl

theorem row_defect {M : Matrix I I R} (L : I → Polynomial E →ₗ[E] E) (P : I → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  refine rank_defect (fun (l : Fin d) i => L i (Polynomial.X^(l:ℕ)))
    (fun l j => (P j).coeff l) (fun i j => ?_) (by rwa [Fintype.card_fin])
  rw [h]
  exact coefficient_identity _ (hp _)

theorem stack_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} (N : Matrix J V R)
    (L : I → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    stackDet e M N ∈ thick a m := by
  let A : Fin d ⊕ J → I ⊕ J → E := Sum.elim
    (fun l => Sum.elim (fun i => L i (Polynomial.X^(l:ℕ))) (fun _ => 0))
    (fun l => Sum.elim (fun _ => 0) (fun j => if l=j then 1 else 0))
  let B : Fin d ⊕ J → I ⊕ J → E := Sum.elim (fun l j => (P (e j)).coeff l)
    (fun i j => MvPolynomial.eval a (N i (e j)))
  refine rank_defect A B (fun i j => ?_) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  cases i with
  | inl i =>
    change MvPolynomial.eval a (M i (e j)) = _
    rw [h,Fintype.sum_sum_type]
    simp only [A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
    exact coefficient_identity _ (hp _)
  | inr i =>
    change MvPolynomial.eval a (N i (e j)) = _
    simp [A,B,Fintype.sum_sum_type,ite_mul]

theorem stack_full_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} {N : Matrix J V R}
    (L : I → Polynomial E →ₗ[E] E) (W : J → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hw : ∀ i j, MvPolynomial.eval a (N i j) = W i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I+Fintype.card J) :
    stackDet e M N ∈ thick a m := by
  refine row_defect (Sum.elim L W) (P ∘ e) (fun i j => ?_) (fun j => hp _)
    (by rwa [Fintype.card_sum])
  cases i with
  | inl i => exact h i _
  | inr i => exact hw i _

end Aster71
end
end

/- AsterOrder71 -/
section
/-! Rank defects of the square and rectangular systems, including the full
additional order at a miss. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] {m n a b k d r : ℕ} {s : σ → E}

variable {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)} {P Q H : Polynomial E}

def factorRow (c : E) (H : Polynomial E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  c^i • (lcoeff E i ∘ₗ LinearMap.mulLeft E H)

structure Short (P Q : Polynomial E) (a b d : ℕ) : Prop where
  left : P.natDegree + a ≤ d
  right : Q.natDegree + b ≤ d

theorem Short.bound (h : Short P Q a b d) (j : Col a b) :
    (pairColumns P Q j).natDegree < d := by
  cases j with
  | inl j =>
    change (P*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.left;omega)
  | inr j =>
    change (Q*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.right;omega)

namespace Trace

theorem factors (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    {i : ℕ} (hi : i < n) (j : Col a b) :
    MvPolynomial.eval s (D^index j * shiftRow V W i j) =
      factorRow (MvPolynomial.eval s D) H i (pairColumns P Q j) := by
  rw [h.row hi]
  cases j with
  | inl j =>
    change _ * ((H*P)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(P*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]
  | inr j =>
    change _ * ((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(Q*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]

theorem square_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : a+b ≤ n) (hd : Short P Q a b d) (he : d+r ≤ a+b) :
    (square V W a b).det ∈ thick s r := by
  have hne : MvPolynomial.eval s (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  apply Koala73.Window.cancel hne
  rw [←det_weighed]
  refine row_defect (fun i => factorRow (MvPolynomial.eval s D) H (finSumFinEquiv i))
    (pairColumns P Q) (fun i j => factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
    hd.bound (by simpa using he)

theorem stack_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (N : Matrix (Fin k) (Col a b) (MvPolynomial σ E)) :
    stackDet e (panel D V W a b m) N ∈ thick s r := by
  refine stack_defect e N (fun i => factorRow (MvPolynomial.eval s D) H i)
    (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _) hd.bound ?_
  simpa using he

theorem miss_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m+k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (c : E) :
    stackDet e (panel D V W a b m)
      ((completion P Q (fun i : Fin k => jetRow c i) a b).map MvPolynomial.C) ∈
        thick s r := by
  refine stack_full_defect e (fun i => factorRow (MvPolynomial.eval s D) H i)
    (fun i => jetRow c i) (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _)
    (fun i j => ?_) hd.bound (by simpa using he)
  rw [Matrix.map_apply,MvPolynomial.eval_C]
  rfl

end Trace
end Aster71
end
end

/- AsterCommon71 -/
section
/-! Matching row completions on a prime suffices for a local order bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r : ℕ} {s : σ → E}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

def Near (φ : MvPolynomial σ E →+* F) (s : σ → E) (n : ℕ)
    (P : MvPolynomial σ E) : Prop :=
  P ∈ RingHom.ker φ ⊔ thick s n

theorem Near.cancel {p q : MvPolynomial σ E} (h : Near φ s n (q*p))
    (hu : MvPolynomial.eval s q ≠ 0) : Near φ s n p := by
  induction n with
  | zero =>
    apply Ideal.mem_sup_right
    exact in_thick.mpr fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have h₀ := ih ((sup_le_sup_left (thick_anti s (Nat.le_succ n)) _) h)
    have hv : MvPolynomial.C (MvPolynomial.eval s q)-q ∈ thick s 1 := by
      rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
    obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp h₀
    have h₁ : Near φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)) := by
      rw [←he,add_mul]
      exact Submodule.mem_sup.mpr
        ⟨_,Ideal.mul_mem_right _ _ hu',_,thick_mul hv' hv,rfl⟩
    have h₂ := Ideal.mul_mem_left (RingHom.ker φ ⊔ thick s (n+1))
      (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
    rwa [mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
      map_one,one_mul] at h₂

theorem near_of_equal {p q : MvPolynomial σ E}
    (he : φ p = φ q) (h : q ∈ thick s n) : Near φ s n p := by
  have hh : p-q ∈ RingHom.ker φ := by rw [RingHom.mem_ker,map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩

structure Common (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (D : MvPolynomial σ E)
    (P Q : Polynomial (MvPolynomial σ E)) (A B : Polynomial F) where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  unit : φ D ≠ 0
  capA : A.natDegree+k ≤ a
  capB : B.natDegree+k ≤ b
  c : F
  ne : c ≠ 0
  mul : ∀ N : Matrix (Fin k) (Col a b) E,
    φ (stackDet e (panel D P Q a b m) (N.map MvPolynomial.C)) =
      c * (N.map ρ * shifts A B a b k).det

theorem Primitive.common (p : Primitive V W d x n)
    (hφ : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (h : Presents φ D P Q V W r)
    (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hr : m ≤ r) (hk : 0 < k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    Nonempty (Common φ ρ e D P Q p.A p.B) := by
  obtain ⟨c,hc,H⟩ := p.multiplier hv ha hb hm hp hk e
  let g := ∏ i : Fin m, (φ D)^i.val
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  refine ⟨⟨hφ,h.unit,by have := p.capA;omega,by have := p.capB;omega,
    g*c,mul_ne_zero hg hc,fun N => ?_⟩⟩
  have hmap : (N.map (MvPolynomial.C (σ:=σ))).map φ = N.map ρ :=
    Matrix.ext fun i j => hφ _
  rw [h.stack_det hr,hmap,H,←mul_assoc]

namespace Common
variable (h : Common φ ρ e D P Q A B)

include h in
theorem jet (U V : Polynomial E) (u : E) :
    φ (stackDet e (panel D P Q a b m)
      ((completion U V (fun i : Fin k => jetRow u i) a b).map MvPolynomial.C)) =
      h.c * (eval (ρ u) (U.map ρ*A+V.map ρ*B))^k := by
  rw [h.mul,jet_map,jet_completion _ _ _ _ _ h.capA h.capB]

include h in
theorem value (U V : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G) :
    φ (D^baseWeight a b * witness e D P Q t U V u) =
      (φ D)^tailWeight t k * (h.c * (eval (ρ u) G)^k) := by
  rw [witness_scale,map_mul,map_pow,h.mul,stream_map,
    stream_det _ _ _ _ G _ h.capA h.capB (Nat.add_le_add_right hg _) hv]

include h in
theorem proper (U V : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t) (hne : eval (ρ u) G ≠ 0)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G) :
    φ (witness e D P Q t U V u) ≠ 0 := by
  intro hh
  have he := h.value U V u G hg hv
  rw [map_mul,hh,mul_zero] at he
  exact mul_ne_zero (pow_ne_zero _ h.unit)
    (mul_ne_zero h.ne (pow_ne_zero _ hne)) he.symm

include h in
theorem at_miss (U V L M H : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G)
    (hz : Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn : m ≤ n) (hd : Short L M a b d) (he : d+r ≤ m+k)
    {l : E} (hl : l ≠ 0)
    (ha : eval (ρ u) (L.map ρ*A+M.map ρ*B) = ρ l * eval (ρ u) G) :
    Near φ s r (witness e D P Q t U V u) := by
  apply Near.cancel (q:=MvPolynomial.C (l^k)*D^baseWeight a b) _
    (by rw [map_mul,MvPolynomial.eval_C,map_pow]
        exact mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hz.unit))
  rw [mul_assoc]
  refine near_of_equal ?_ (Ideal.mul_mem_left _ (D^tailWeight t k)
    (Trace.miss_order hz hn hd he e u))
  rw [map_mul,h.coeff,h.value U V u G hg hv,map_mul,map_pow,h.jet,ha,map_pow,mul_pow]
  ring

end Common

theorem witness_at_hit {L M H : Polynomial E} (U V : Polynomial E) (u : E)
    (hz : Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn : m ≤ n) (hd : Short L M a b d) (he : d+r ≤ m) :
    witness e D P Q t U V u ∈ thick s r := by
  apply Koala73.Window.cancel (B:=D^baseWeight a b)
    (by rw [map_pow];exact pow_ne_zero _ hz.unit)
  rw [witness_scale]
  exact Ideal.mul_mem_left _ _ (Trace.stack_order hz hn hd he e _)

end Aster71
end
end

/- AsterTransfer71 -/
section
/-! The short scalar series in the recovered basis can be formed by taking
an arbitrary finite jet of the inverse of the full grid locator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical

variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J] {x w : J → E}
  {s : Finset J} {D n t k : ℕ} {ρ : E →+* F} {A B : Polynomial F}

theorem locator_map (ρ : E →+* F) :
    (locator x s).map ρ = locator (ρ ∘ x) s := by
  rw [locator,locator,Polynomial.map_prod]
  exact prod_congr rfl fun i _ => by rw [Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply]

theorem locator_unit (hx : ∀ i, x i ≠ 0) (n : ℕ) :
    ∃ H : Polynomial E, Polynomial.X^n ∣ H*locator x univ-1 := by
  have h0 : ¬ Polynomial.X ∣ locator x univ := by
    intro h
    obtain ⟨G,hY⟩ := h
    have hn : eval 0 (locator x univ) ≠ 0 := by
      rw [locator,eval_prod]
      exact prod_ne_zero_iff.mpr fun i _ => by rw [eval_sub,eval_X,eval_C,zero_sub];exact neg_ne_zero.mpr (hx _)
    exact hn (by rw [hY,eval_mul,eval_X,zero_mul])
  have h : IsCoprime (Polynomial.X^n) (locator x univ) :=
    ((prime_X.irreducible.isCoprime_or_dvd _).resolve_right h0).pow_left
  obtain ⟨U,H,he⟩ := h
  refine ⟨H,-U,?_⟩
  linear_combination he

namespace Duo

def functional (g : Duo x w s D) (i : J) (P Q : Polynomial E) :=
  C (eval (x i) g.Q)*(P*g.S-Q*g.R) + C (eval (x i) g.S)*(g.P*Q-g.Q*P)

namespace Residual
variable {d : Duo x w univ D} {g : Duo x w s D} (h : d.Residual g ρ A B t)

def scalar (i : J) : Polynomial F :=
  C (ρ (eval (x i) g.Q))*h.L + C (ρ (eval (x i) g.S))*h.M

theorem scalar_cap (i : J) : (h.scalar i).natDegree ≤ t :=
  (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.capL)
    ((natDegree_C_mul_le ..).trans h.capM))

theorem at_site (i : J) :
    eval (ρ (x i)) (d.mixQ ρ A B) =
     ρ (eval (x i) (locator x sᶜ)) * eval (ρ (x i)) (h.scalar i) := by
  rw [h.den,eval_mul,←locator_map,eval_map_apply,scalar,eval_add,eval_add,eval_mul,eval_mul,
    eval_mul,eval_mul,eval_C,eval_C,eval_map_apply,eval_map_apply]
  ring

theorem live {i : J} (hi : i ∈ s) : eval (ρ (x i)) (h.scalar i) ≠ 0 := by
  intro he
  exact h.sites i hi (by rw [h.at_site i,he,mul_zero])

theorem identity (i : J) :
    (g.functional i d.P d.Q).map ρ*A+(g.functional i d.R d.S).map ρ*B =
      (locator x univ).map ρ * h.scalar i := by
  have hg : (locator x univ).map ρ =
      locator (ρ ∘ x) sᶜ * (g.P.map ρ*g.S.map ρ-g.Q.map ρ*g.R.map ρ) := by
    rw [←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_sub,g.det,
      ←locator_map,←Polynomial.map_mul]
    congr 1
    unfold locator
    rw [mul_comm,prod_mul_prod_compl]
  have hp : d.P.map ρ*A+d.R.map ρ*B = _ := h.num
  have hq : d.Q.map ρ*A+d.S.map ρ*B = _ := h.den
  rw [hg,scalar]
  simp only [functional,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C]
  linear_combination
    (C (ρ (eval (x i) g.Q))*g.S.map ρ-C (ρ (eval (x i) g.S))*g.Q.map ρ)*hp +
    (C (ρ (eval (x i) g.S))*g.P.map ρ-C (ρ (eval (x i) g.Q))*g.R.map ρ)*hq

theorem make (hx : ∀ i, x i ≠ 0) (i : J) (n : ℕ) :
    ∃ U V : Polynomial E, Polynomial.X^n ∣ U.map ρ*A+V.map ρ*B-h.scalar i := by
  obtain ⟨H,T,hT⟩ := locator_unit hx n
  refine ⟨H*g.functional i d.P d.Q,H*g.functional i d.R d.S, T.map ρ * h.scalar i,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,mul_assoc,mul_assoc,←mul_add,h.identity,
    ←mul_assoc,←sub_one_mul,←Polynomial.map_mul,←Polynomial.map_one ρ,
    ←Polynomial.map_sub,hT,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,mul_assoc]

end Residual
end Duo
end Aster71
end
end

/- AsterLive71 -/
section
/-! The shifted interpolation basis provides the short column factors,
and the true locator provides a matching minor at every miss. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s 132042}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {j : σ → E} {A B : Polynomial F} {n t y a k m : ℕ}

theorem basic_order {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
    {H L M : Polynomial E} {j : σ → E} {n y d δ : ℕ}
    (h : Presents (MvPolynomial.eval j) D V W (H*L) (H*M) n)
    (hn : 2*y ≤ n) (hd : d ≤ δ) (hy : δ ≤ y)
    (hs : Short L M (y+d) (y-d) (y+δ)) :
    (Aster71.square V W (y+d) (y-d)).det ∈ thick j (y-δ) := by
  exact Trace.square_order h (by omega) hs (by omega)

namespace Family.Basis

def Sample (b : f.Basis) (ι : K →+* E) (u : E) (D : MvPolynomial σ E)
    (V W : Polynomial (MvPolynomial σ E)) (n : ℕ) (z : K) (j : σ → E) : Prop :=
  Presents (MvPolynomial.eval j) D V W
    (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n

theorem Sample.present (h : b.Sample ι u D V W n z j) (l : b.Locator z) :
    Presents (MvPolynomial.eval j) D V W
      (translate ι u (f.hitLoc z)*translate ι u l.M)
      (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n := by
  rw [←translate_mul,←translate_mul,←l.splitL,←l.splitR]
  exact h

theorem Locator.short (l : b.Locator z) (ι : K →+* E) (u : E) (hy : b.d ≤ y) :
    Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18740) := by
  constructor
  · rw [translate_degree]
    have := l.heightM
    omega
  rw [translate_degree,natDegree_neg]
  have := l.heightL
  omega

theorem Sample.square (h : b.Sample ι u D V W n z j) (hz : z ∈ f.labels)
    {δ : ℕ} (hδ : 18740=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    (Aster71.square V W (y+b.d) (y-b.d)).det ∈ thick j (y-δ) := by
  let l : b.Locator z := Classical.choice (b.exists_locator hz)
  have hb : b.d ≤ δ := b.range.trans_eq hδ
  have hd := hb.trans hy
  have hs := l.short ι u hd
  rw [hδ] at hs
  exact basic_order (Sample.present h l) hn hb hy hs

theorem Locator.matched (l : b.Locator z)
    (r : (b.shift ι u).Residual (g.shift ι u) ρ A B t)
    {i : I} (hi : i ∈ s) (hm : i ∈ f.misses z) :
    ∃ c : E, c ≠ 0 ∧
      eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A + (translate ι u (-l.L)).map ρ*B) =
        ρ c * eval (ρ (nodeAt ι u i)) (r.scalar i) := by
  obtain ⟨c,hc,hM,hL⟩ := l.miss_proportional hm
  have hne : eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ) ≠ 0 := by
    intro he
    exact (mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
  refine ⟨ι c * eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
    mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
  rw [map_mul,mul_assoc]
  refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
  change _ = ρ (ι c) * eval (ρ (nodeAt ι u i))
    ((translate ι u b.Q).map ρ*A + (translate ι u b.S).map ρ*B)
  simp only [eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
  ring

end Family.Basis
end Aster71
end
end

/- AsterGeneric71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem moving_first {P Q : Polynomial E} (h : ∀ c, v ≠ ρ c)
    (hp : eval 0 Q = 0 → eval 0 P ≠ 0)
    (hv : eval 0 V = eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)) :
    ¬ Polynomial.X ∣ V := by
  intro hd
  obtain ⟨G,hG⟩ := hd
  rw [hG,eval_mul,eval_X,zero_mul] at hv
  have h₀ (U : Polynomial E) : eval 0 (U.map ρ) = ρ (eval 0 U) := by
    simpa only [map_zero] using eval_map_apply (p:=U) ρ 0
  rw [h₀,h₀] at hv
  by_cases hq : eval 0 Q = 0
  · rw [hq,map_zero,mul_zero,sub_zero] at hv
    exact (map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
  apply h (eval 0 P/eval 0 Q)
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
  exact (sub_eq_zero.mp hv.symm).symm

structure Generic (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (V W : Polynomial F) (v : F) (n : ℕ) : Prop where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  fresh : ∀ i, nodeAt ι u i ≠ 0
  moving : ∀ c, v ≠ ρ c
  presents : Presents φ D P Q V W n
  left : eval 0 V = eval 0 ((b.shift ι u).P.map ρ) - v*eval 0 ((b.shift ι u).Q.map ρ)
  right : eval 0 W = eval 0 ((b.shift ι u).R.map ρ) - v*eval 0 ((b.shift ι u).S.map ρ)

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem liveL : ¬ Polynomial.X ∣ V := by
  refine moving_first h.moving ?_ h.left
  intro hq hp
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hp,hq,zero_mul,zero_mul,sub_zero]

include h in
theorem liveR : ¬ Polynomial.X ∣ W := by
  refine moving_first h.moving ?_ h.right
  intro hs hr
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hs,hr,mul_zero,mul_zero,sub_zero]

end Generic
end Aster71
end
end

/- AsterWitness71 -/
section
/-! A rectangular witness valid simultaneously for all weight assignments
and all samples. -/
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s 132042}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {A B : Polynomial F} {n t y x : ℕ}

def Cost (D : MvPolynomial σ E) (V W : Polynomial (MvPolynomial σ E))
    (n r : ℕ) (P : MvPolynomial σ E) : Prop :=
  ∀ (w : σ → ℕ) (c : ℕ), WeightCap w c D → Budget w c c n V W → WeightCap w (r*c) P

theorem square_cost {d : ℕ} (hd : d ≤ x) (hn : 2*x ≤ n) :
    Cost D V W n (x*x-d*d+2*x) (square V W (x+d) (x-d)).det := by
  intro w c _ h
  rw [add_mul]
  exact h.square hd hn

namespace Family.Basis

/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def saving (b : f.Basis) (z : K) : ℕ :=
  min (18740-b.d) (min 5000 ((f.hits z).card-178353))

def heightDiscount (b : f.Basis) (z : K) := 18740-b.saving z

theorem smallLocator (b : f.Basis) (hz : z ∈ f.labels) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) :
    ∃ l : b.Locator z, Short (translate ι u l.M) (translate ι u (-l.L))
      (y+b.d) (y-b.d) (y+b.heightDiscount z) := by
  have hmass : 178353 ≤ (f.hits z).card := f.mass z hz
  have hmiss : (f.missLoc z).natDegree + (f.hits z).card = 262144 := by
    rw [Family.missLoc, locator_degree, Family.misses, card_compl, IRSProfile.card_index]
    have h : (f.hits z).card ≤ 262144 := by rw [← IRSProfile.card_index]; exact card_le_univ _
    omega
  have hfit : Fit 132042 (215833-b.saving z) (f.g z*f.missLoc z) (f.missLoc z) := by
    have hd := f.degree hz
    unfold saving
    exact ⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
  obtain ⟨L,M,hL,hM,hp,hq⟩ := b.solve P1.node.injective (f.fits_matches z) hfit
  have hL' : Small b.a 215833 L := hL.imp_right (fun h => h.trans (Nat.sub_le ..))
  have hM' : Small b.b 215833 M := hM.imp_right (fun h => h.trans (Nat.sub_le ..))
  let l : b.Locator z := ⟨L,M,hL',hM',hp,hq⟩
  refine ⟨l,?_,?_⟩
  · rw [translate_degree]
    dsimp only [l,heightDiscount]
    have := b.rightSize
    have hr := b.range
    unfold Small at hM
    have hs : b.saving z ≤ 18740-b.d := min_le_left ..
    generalize b.saving z = k at hs hM ⊢
    rcases hM with e|e
    · rw [e,natDegree_zero];omega
    omega
  · rw [translate_degree,natDegree_neg]
    dsimp only [l,heightDiscount]
    have := b.leftSize
    unfold Small at hL
    have hs : b.saving z ≤ 18740-b.d := min_le_left ..
    generalize b.saving z = k at hs hL ⊢
    rcases hL with e|e
    · rw [e,natDegree_zero];omega
    omega

theorem rectangular_witness
    (r : (b.shift ι u).Residual (g.shift ι u) ρ A B t)
    (hnz : ∀ i, nodeAt ι u i ≠ 0)
    (hx : b.d ≤ x) (hxy : x < y) (hy : 18740 ≤ y) (hn : 2*y ≤ n)
    (e : (Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
    (h : Common φ ρ e D V W A B) {i : I} (hi : i ∈ s) :
    ∃ P, φ P ≠ 0 ∧ Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
      ∀ z ∈ f.labels, ∀ j, b.Sample ι u D V W n z j →
        Near φ j (if i ∈ f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P := by
  obtain ⟨L,M,hLM⟩ := r.make hnz i (t+(y-x))
  let v := nodeAt ι u i
  have hd : b.d ≤ y := hx.trans hxy.le
  refine ⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
    ?_,fun z hz j hj => ?_⟩
  · intro w c hD hB
    have hw := hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
      (by omega) (by omega) (by omega) hx (by omega)
    rw [←add_mul] at hw
    have he : tariff b.d x (y-x) t+(x+y) = x*x-b.d*b.d+2*x+(y-x)*(t+1) := by
      rw [tariff,mul_add (y-x) t 1,mul_one]
      omega
    rwa [he] at hw
  obtain ⟨l,ht⟩ := b.smallLocator hz ι u hd
  have hy0 : b.heightDiscount z ≤ y := (Nat.sub_le ..).trans hy
  have hh := hj.present l
  generalize hδ : b.heightDiscount z = δ at ht hy0 ⊢
  split_ifs with hm
  · apply Ideal.mem_sup_right
    by_cases hl : δ ≤ x
    · exact witness_at_hit L M v hh (by omega) ht (by omega)
    rw [show x-δ=0 by omega]
    exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim
  have hm' : i ∈ f.misses z := mem_compl.mpr hm
  obtain ⟨c,hc,hvalue⟩ := l.matched r hi hm'
  exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue

end Family.Basis
end Aster71
end
end

end
end AgMerge_Arc002

section AgMerge_Arc003
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterFeed71 -/
section
/-! Turning a denominator-cleared Taylor stream of the value coordinate into
the two streams of the shifted interpolation problem. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c : ℕ} {w : σ → ℕ}

def defect (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) (P Q : Polynomial E) :=
  ofFn n fun i => D^i.val * MvPolynomial.C (P.coeff i) -
    ∑ j ∈ antidiagonal i.val, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2

theorem defect_cap (hD : WeightCap w c D)
    (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) (P Q : Polynomial E)
    (i : ℕ) (hi : i < n) :
    WeightCap w (i*c+c) ((defect D G n P Q).coeff i) := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi]
  refine (WeightCap.mono ((hD.pow i).mul (WeightCap.const _)) (by omega)).sub ?_
  refine WeightCap.sum fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  have h := ((hD.pow j.1).mul (WeightCap.const (Q.coeff j.1))).mul (hG j.2 (by omega))
  exact h.mono (by rw [add_zero,←add_assoc,←add_mul,he])

theorem defect_eval (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    {A : Polynomial F} (hG : ∀ i < n, φ (G i) = (φ D)^i * A.coeff i)
    (P Q : Polynomial E) (i : ℕ) (hi : i < n) :
    φ ((defect D G n P Q).coeff i) =
      (φ D)^i * (P.map ρ - Q.map ρ*A).coeff i := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
    coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
  apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
  refine sum_congr rfl fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  rw [map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,← he,pow_add]
  ring

namespace Family.Basis

def sourceL (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.P) (translate ι u b.Q)

def sourceR (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.R) (translate ι u b.S)

theorem source_budget (b : f.Basis) (ι : K →+* E) (u : E)
    (hD : WeightCap w c D) (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) :
    Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n) :=
  ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩

theorem source_sample (b : f.Basis) (ι : K →+* E) (u : E) (z : K) {j : σ → E}
    (hD : MvPolynomial.eval j D ≠ 0)
    (hG : ∀ i < n, MvPolynomial.eval j (G i) =
      (MvPolynomial.eval j D)^i * (translate ι u (f.g z)).coeff i) :
    b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j := by
  have H (P Q : Polynomial K) (i : ℕ) (hi : i < n) :
      MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
      (MvPolynomial.eval j D)^i * (translate ι u (P-f.g z*Q)).coeff i := by
    have hh := defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c => MvPolynomial.eval_C c) hG
      (translate ι u P) (translate ι u Q) i hi
    rw [Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
      ←translate_mul,←translate_sub] at hh
    exact hh
  exact ⟨hD,H _ _,H _ _⟩

end Family.Basis
end Aster71
end
end

/- AsterRate71 -/
section
/-! Common integer windows for the scalar and regular graph determinant estimates. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Aster71

structure Rate where
  lo : ℕ
  hi : ℕ
  x : ℕ
  c : ℕ
  surface : ℕ
  graph : ℕ
  alpha : ℕ
  beta : ℕ
  cross : ℕ

namespace Rate

def wt (r : Rate) (d : ℕ) := r.x*r.x + 2*r.x - d*d

def Good (r : Rate) : Prop :=
    r.lo ≤ r.hi ∧ r.hi ≤ 18740 ∧
    31008 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 117300 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18740 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65051 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18740)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18740)+r.lo*r.lo ∧
    65049+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ (r.hi ≤ 13500 ∧ r.cross=178353+(65049+r.hi))) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65049+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18740) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18740) ∧
    (r.c+1)*r.surface+117300 < 7660000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 564400000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18740)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2 ∧ r.surface ≤ 74968 ∧
    79000*r.surface + (r.c+1)*1380 ≤ 6060800000

instance (r : Rate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List Rate → Bool
  | l, [] => decide (18740 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List Rate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18740) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi := by
  induction rs generalizing l with
  | nil =>
    simp [chain] at h
    omega
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl,hr⟩,ht⟩
    by_cases h' : d ≤ r.hi
    · exact ⟨r,hr,hl.symm ▸ h₁,h'⟩
    · exact ih ht (by omega)

private def table : List Rate := [
  ⟨0,2588,37236,100190,74968,75054,24958,75230,245990⟩,
  ⟨2589,3322,37236,101164,74605,74692,24710,76452,246724⟩,
  ⟨3323,3795,37227,101804,74371,74457,24555,77247,247197⟩,
  ⟨3796,4162,37136,102305,74188,74275,24437,77866,247564⟩,
  ⟨4163,4479,37056,102742,74028,74116,24337,78403,247881⟩,
  ⟨4480,4779,36981,103160,73878,73966,24244,78914,248181⟩,
  ⟨4780,5084,36905,103589,73725,73813,24151,79436,248486⟩,
  ⟨5085,5415,36822,104057,73559,73647,24051,80004,248817⟩,
  ⟨5416,5691,36725,104405,73365,73454,23957,80446,249093⟩,
  ⟨5692,5899,36640,104650,73194,73283,23881,80767,249301⟩,
  ⟨5900,6063,36572,104842,73059,73148,23821,81019,249465⟩,
  ⟨6064,6197,36517,105003,72948,73038,23773,81228,249599⟩,
  ⟨6198,6310,36471,105137,72855,72946,23732,81403,249712⟩,
  ⟨6311,6406,36431,105252,72775,72866,23698,81552,249808⟩,
  ⟨6407,6490,36397,105352,72706,72797,23668,81682,249892⟩,
  ⟨6491,6563,36366,105439,72646,72735,23642,81795,249965⟩,
  ⟨6564,6625,36339,105514,72594,72681,23620,81892,250027⟩,
  ⟨6626,6681,36316,105581,72549,72635,23600,81979,250083⟩,
  ⟨6682,6731,36294,105640,72508,72592,23582,82056,250133⟩,
  ⟨6732,6774,36275,105692,72471,72554,23567,82123,250176⟩,
  ⟨6775,6814,36259,105741,72438,72521,23553,82186,250216⟩,
  ⟨6815,6851,36243,105785,72408,72490,23540,82243,250253⟩,
  ⟨6852,6885,36229,105826,72380,72461,23528,82296,250287⟩,
  ⟨6886,6916,36215,105863,72355,72434,23517,82344,250318⟩,
  ⟨6917,6945,36203,105899,72331,72410,23507,82390,250347⟩,
  ⟨6946,6973,36192,105932,72308,72387,23497,82433,250375⟩,
  ⟨6974,6998,36180,105962,72287,72364,23488,82472,250400⟩,
  ⟨6999,7022,36170,105992,72267,72344,23480,82510,250424⟩,
  ⟨7023,7044,36161,106018,72249,72325,23472,82544,250446⟩,
  ⟨7045,7064,36152,106042,72232,72307,23465,82575,250466⟩,
  ⟨7065,7084,36144,106066,72216,72291,23458,82606,250486⟩,
  ⟨7085,7102,36136,106089,72200,72275,23452,82635,250504⟩,
  ⟨7103,7120,36128,106112,72186,72260,23446,82664,250522⟩,
  ⟨7121,7137,36121,106132,72172,72245,23440,82690,250539⟩,
  ⟨7138,7154,36114,106153,72158,72232,23434,82717,250556⟩,
  ⟨7155,7170,36107,106171,72145,72218,23428,82741,250572⟩,
  ⟨7171,7185,36100,106190,72132,72204,23423,82765,250587⟩,
  ⟨7186,7200,36094,106209,72120,72192,23418,82789,250602⟩,
  ⟨7201,7215,36638,106228,72107,72196,23413,82813,250617⟩,
  ⟨7216,7229,36082,106244,72096,72167,23408,82834,250631⟩,
  ⟨7230,7244,36627,106263,72083,72172,23403,82858,250646⟩,
  ⟨7245,7259,36621,106282,72070,72160,23398,82882,250661⟩,
  ⟨7260,7273,36615,106299,72058,72147,23393,82904,250675⟩,
  ⟨7274,7288,36609,106318,72046,72136,23388,82928,250690⟩,
  ⟨7289,7303,36603,106337,72033,72123,23383,82952,250705⟩,
  ⟨7304,7317,36597,106353,72021,72110,23378,82973,250719⟩,
  ⟨7318,7332,36591,106372,72009,72098,23373,82997,250734⟩,
  ⟨7333,7347,36585,106391,71996,72086,23368,83021,250749⟩,
  ⟨7348,7362,36579,106410,71983,72073,23363,83045,250764⟩,
  ⟨7363,7378,36572,106429,71971,72060,23357,83070,250780⟩,
  ⟨7379,7394,36566,106449,71957,72047,23352,83095,250796⟩,
  ⟨7395,7411,36559,106470,71943,72033,23346,83122,250813⟩,
  ⟨7412,7427,36552,106491,71929,72018,23341,83148,250829⟩,
  ⟨7428,7444,36545,106511,71915,72005,23335,83174,250846⟩,
  ⟨7445,7462,36538,106534,71900,71990,23329,83203,250864⟩,
  ⟨7463,7479,36531,106554,71885,71975,23323,83229,250881⟩,
  ⟨7480,7497,36524,106577,71870,71960,23317,83258,250899⟩,
  ⟨7498,7516,36516,106602,71854,71944,23311,83289,250918⟩,
  ⟨7517,7536,36508,106626,71838,71928,23304,83320,250938⟩,
  ⟨7537,7556,36500,106650,71820,71910,23297,83351,250958⟩,
  ⟨7557,7577,36491,106677,71803,71893,23290,83385,250979⟩,
  ⟨7578,7599,36482,106706,71784,71874,23283,83421,251001⟩,
  ⟨7600,7622,36473,106733,71765,71855,23275,83456,251024⟩,
  ⟨7623,7646,36463,106764,71744,71834,23267,83495,251048⟩,
  ⟨7647,7672,36452,106797,71723,71813,23258,83537,251074⟩,
  ⟨7673,7699,36441,106829,71700,71790,23249,83578,251101⟩,
  ⟨7700,7728,36429,106868,71675,71766,23240,83626,251130⟩,
  ⟨7729,7760,36417,106907,71649,71740,23229,83676,251162⟩,
  ⟨7761,7793,36403,106949,71620,71711,23218,83729,251195⟩,
  ⟨7794,7829,36388,106994,71590,71681,23206,83786,251231⟩,
  ⟨7830,7868,36372,107043,71558,71648,23193,83848,251270⟩,
  ⟨7869,7910,36355,107095,71523,71612,23179,83914,251312⟩,
  ⟨7911,7954,36336,107151,71486,71573,23164,83985,251356⟩,
  ⟨7955,8001,36316,107211,71446,71532,23149,84060,251403⟩,
  ⟨8002,8052,36295,107275,71403,71488,23132,84141,251454⟩,
  ⟨8053,8108,36272,107344,71357,71440,23113,84229,251510⟩,
  ⟨8109,8170,36246,107423,71305,71387,23093,84328,251572⟩,
  ⟨8171,8239,36217,107510,71247,71327,23070,84438,251641⟩,
  ⟨8240,8316,36184,107608,71182,71260,23045,84561,251718⟩,
  ⟨8317,8402,36148,107718,71109,71185,23017,84699,251804⟩,
  ⟨8403,8500,36107,107842,71027,71100,22985,84855,251902⟩,
  ⟨8501,8614,36059,107987,70931,71001,22948,85037,252016⟩,
  ⟨8615,8748,36002,108159,70818,70884,22905,85252,252150⟩,
  ⟨8749,8909,35935,108368,70683,70745,22854,85512,252311⟩,
  ⟨8910,9105,35852,108622,70517,70574,22792,85828,252507⟩,
  ⟨9106,9349,35748,108941,70310,70360,22716,86223,252751⟩,
  ⟨9350,9662,35616,109354,70045,70085,22620,86732,253064⟩,
  ⟨9663,10079,35438,109912,69690,69718,22495,87415,253481⟩,
  ⟨10080,10662,35190,110702,69193,69204,22325,88375,254064⟩,
  ⟨10663,11530,34818,111902,68450,68433,22082,89818,254932⟩,
  ⟨11531,12955,34208,113935,67229,67164,21711,92222,256357⟩,
  ⟨12956,14472,32340,117298,64919,64683,21108,96188,262144⟩,
  ⟨14473,15467,31008,117297,61827,64000,20558,96737,262144⟩,
  ⟨15468,16171,31008,117297,59399,64000,20169,97126,262144⟩,
  ⟨16172,16692,31008,117297,57583,64000,19881,97414,262144⟩,
  ⟨16693,17092,31008,117297,56188,64000,19660,97635,262144⟩,
  ⟨17093,17406,31008,117298,55086,64000,19487,97809,262144⟩,
  ⟨17407,17655,31008,117297,54203,64000,19349,97946,262144⟩,
  ⟨17656,17856,31008,117297,53491,64000,19238,98057,262144⟩,
  ⟨17857,18019,31008,117298,52909,64000,19148,98148,262144⟩,
  ⟨18020,18153,31008,117298,52433,64000,19074,98222,262144⟩,
  ⟨18154,18263,31008,117297,52038,64000,19013,98282,262144⟩,
  ⟨18264,18356,31008,117298,51711,64000,18962,98334,262144⟩,
  ⟨18357,18433,31008,117297,51433,64000,18919,98376,262144⟩,
  ⟨18434,18497,31008,117298,51203,64000,18884,98412,262144⟩,
  ⟨18498,18551,31008,117297,51010,64000,18854,98441,262144⟩,
  ⟨18552,18596,31008,117297,50847,64000,18829,98466,262144⟩,
  ⟨18597,18634,31008,117297,50711,64000,18808,98487,262144⟩,
  ⟨18635,18667,31008,117298,50595,64000,18790,98506,262144⟩,
  ⟨18668,18694,31008,117297,50495,64000,18775,98520,262144⟩,
  ⟨18695,18718,31008,117298,50413,64000,18762,98534,262144⟩,
  ⟨18719,18738,31008,117298,50339,64000,18751,98545,262144⟩,
  ⟨18739,18740,31008,117271,50278,64000,18741,98528,262144⟩]

set_option maxHeartbeats 16000000 in
private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18740) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : Rate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18740) : ∃ r : Rate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : Rate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18740 ∧ 31008 ≤ r.x ∧ r.x ≤ 37236 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 117300 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18740 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65051 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem tight : r.c+2 ≤ 117300 := h.good.2.2.2.2.2.1

include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost : r.wt d + 21000000 ≤ (r.x-18740)*(r.surface+1190) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  exact (Nat.add_le_add_right hw _).trans hp.1

include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem pole_product : (r.c+1)*(r.surface+1190) ≤ 89000^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2.1

include h in
theorem ceiling : r.surface ≤ 74968 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2.2.1

include h in
theorem joint_price : 79000*r.surface + (r.c+1)*1380 ≤ 6060800000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h.good
  exact hp.2.2.2

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18740) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18740) ∧
    (r.c+1)*r.surface+117300 < 7660000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 564400000000000 ∧
    (r.x+d+2)*1000000 + r.wt d ≤ 51000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  have hr : r.x + d + 2 ≤ r.x + r.hi + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
  exact ⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
    (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩

include h in
theorem determinant {y : ℕ} (ha : r.alpha ≤ y) (hb : y ≤ r.beta) :
    y*y + 2*y + 10 ≤ r.c*(y-18740) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18740 + r.c*(y-18740) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18740 + r.c*(r.alpha-18740) = r.c*r.alpha := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h6 : y*y + r.alpha*r.beta ≤ y*r.alpha + y*r.beta := by
    have hm := Nat.mul_le_mul_left (r.beta-y) ha
    rw [Nat.sub_mul,Nat.sub_mul] at hm
    have h₁ := Nat.mul_le_mul_right r.alpha hb
    have h₂ := Nat.mul_le_mul_right y hb
    rw [mul_comm r.beta r.alpha] at h₁ hm
    rw [mul_comm r.beta y] at h₂ hm
    omega
  have h7 : r.c*y = y*r.alpha+y*r.beta+2*y := by rw [← he]; ring
  have h8 : r.c*r.alpha = r.alpha*r.alpha + r.alpha*r.beta + 2*r.alpha := by rw [← he]; ring
  omega

end Valid
end Rate
end Aster71
end

/- AsterMiss71 -/
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section

namespace Aster71.Rate

private theorem interpolate_price {m c H h u t μ : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hcm : c ≤ m) (hh : h ≤ H)
    (hμ : h ≤ m*μ) (hprice : (u+H-t)*m ≤ c*H) :
    u+h-t ≤ c*μ := by
  apply le_of_mul_le_mul_right _ hm
  have h1 := mul_le_mul_of_nonneg_left hμ hc
  have h2 := mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
  linarith only [h1,h2,hprice]

namespace Valid

variable {r : Rate} {d : ℕ} (h : r.Valid d)

include h in
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem adjusted_cross {n μ u δ : ℝ}
    (hu : u ≤ 65051+d) (hn : n ≤ 262144) (hμ : 0 ≤ μ) (hle : μ ≤ 1)
    (hδ : 0 ≤ δ) (hfloor : u-2 ≤ n*μ)
    (hbulk : d ≤ 13500 → μ ≤ 1/3 → n*(1-μ) ≤ 178353+4*δ) :
    u-2 ≤ (r.cross:ℝ)*(μ+δ/120000) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩ := h.good
  rcases hcr with hfull | ⟨hsmall,hcross⟩
  · rw [hfull,Nat.cast_ofNat]
    linarith only [hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
  have hc : (r.cross:ℝ) = 178353+(65049+r.hi:ℝ) := by exact_mod_cast hcross
  have hl : (243402:ℝ) ≤ r.cross := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) r.hi]
  have ha : u-2 ≤ 65049+(r.hi:ℝ) := by
    have hd : (d:ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [hu,hd]
  have hx := mul_le_mul_of_nonneg_right hl hδ
  rcases le_or_gt μ (1/3) with hm|hm
  · have hb := hbulk (h.right.trans hsmall) hm
    have h₁ := mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
    have h₂ := mul_le_mul_of_nonneg_right hb hμ
    have h₃ := mul_le_mul_of_nonneg_right ha hμ
    have h₄ := mul_le_mul_of_nonneg_right hm hδ
    have h₅ := congrArg (fun v : ℝ => v*μ) hc
    linarith only [h₁,h₂,h₃,h₄,h₅,hx,hδ]
  · have hh : (r.hi:ℝ) ≤ 13500 := by exact_mod_cast hsmall
    linarith only [ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]

include h in
theorem miss {μ h' : ℝ}
    (hmax : h' ≤ 65051 + d) (hbound : h'-2 ≤ r.cross*μ) :
    (r.alpha : ℝ) + h' - 65049 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65049 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65049 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65049+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65047) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65051+d) (hcross : u-2 ≤ (r.cross:ℝ)*μ)
    (hminor : (r.c : ℝ)*(s-18740+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65050)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18740:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
  rw [Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
  have h1 := mul_le_mul_of_nonneg_left (h.miss hu hcross)
    (sub_nonneg.mpr (hs.trans hA))
  have h2 := congrArg (fun x : ℝ => x*(s-r.alpha)) he'
  linarith only [hminor,hl,h1,h2,hs,hA]

end Valid
end Aster71.Rate
end
end

/- AsterDistribution71 -/
section
/-! Weighted sampling on any set of remaining sites. Choose a site of least
hit mass. Its miss probability satisfies both required one-dimensional bounds. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

structure Distribution (f : Family) where
  support : Finset K
  inside : support ⊆ f.labels
  weight : K → ℝ
  pos : ∀ z ∈ support, 0 ≤ weight z
  total : ∑ z ∈ support, weight z = 1
  atom : ∀ z ∈ support, 262144 * weight z ≤ 5

namespace Distribution

variable {f : Family} (p : Distribution f) {s : Finset I}

def hit (i : I) := ∑ z ∈ p.support, if i ∈ f.hits z then p.weight z else 0

theorem hit_nonneg (i : I) : 0 ≤ p.hit i := by
  apply sum_nonneg
  intro z hz
  exact ite_nonneg (p.pos z hz) le_rfl

theorem hit_le (i : I) : p.hit i ≤ 1 := by
  rw [← p.total]
  apply sum_le_sum
  intro z hz
  split_ifs
  · exact le_rfl
  · exact p.pos z hz

theorem sum_hit (s : Finset I) :
    ∑ i ∈ s, p.hit i =
      ∑ z ∈ p.support, p.weight z * ((s ∩ f.hits z).card : ℝ) := by
  unfold hit
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter, show s.filter (fun i => i ∈ f.hits z) = s ∩ f.hits z by
    ext i; simp, sum_const, nsmul_eq_mul, mul_comm]

theorem except (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ 262144)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 5 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 5 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ 262144 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        have hn := mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α := ℝ) a)
        linarith only [p.atom z hy, hz, hn]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem hit_cap (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3)
    (z : K) (hz : z ∈ p.support) :
    (s ∩ f.hits z).card ≤ 178353 + 4*b.saving z := by
  have hs : ∑ j ∈ s ∩ f.hits z, p.hit j ≤ 132047 := by
    rw [p.sum_hit]
    have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 132042 z
      (by rw [← IRSProfile.card_index]; exact card_le_univ _) (by
        intro y hy hne
        have hd := f.pair_hits (p.inside hz) (p.inside hy) hne.symm
        rw [inter_assoc]
        exact (card_le_card (inter_subset_right (s₁ := s))).trans (hd.trans (by decide)))
    exact hh.trans_eq (by norm_num)
  have hf : ∀ j ∈ s ∩ f.hits z, (2:ℝ)/3 ≤ p.hit j := by
    intro j hj
    exact le_trans (by linarith only [hi]) (hmin j (mem_inter.mp hj).1)
  have hconst := (sum_le_sum hf).trans hs
  rw [sum_const,nsmul_eq_mul] at hconst
  have hu : (s ∩ f.hits z).card ≤ 198150 := by
    exact_mod_cast (show ((s ∩ f.hits z).card:ℝ) ≤ 198150 by linarith only [hconst])
  have ht : (s ∩ f.hits z).card ≤ (f.hits z).card := card_le_card inter_subset_right
  unfold Family.Basis.saving
  omega

def credit (b : f.Basis) := ∑ z ∈ p.support, p.weight z * (b.saving z:ℝ)

theorem bulk (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3) :
    (s.card:ℝ)*(1-(1-p.hit i)) ≤ 178353+4*p.credit b := by
  rw [sub_sub_cancel]
  have h := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,p.sum_hit] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ z ∈ p.support, (p.weight z * 178353 + 4*(p.weight z * (b.saving z:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hc : ((s ∩ f.hits z).card:ℝ) ≤ 178353 + 4*(b.saving z:ℝ) := by
        exact_mod_cast p.hit_cap b hd hmin hi z hz
      exact (mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]; rfl

/-- For the selected set of sites only the excess over the degree bound
can contribute a diagonal error. At most 83791 extra sites remain. -/
theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83791)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83791 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 132042) (hsz : s.card ≤ b.a + 83791) :
    ∑ i ∈ s, p.hit i ≤ (b.a : ℝ)+2 := by
  let v (y : K) := (s ∩ f.hits y).card
  rw [p.sum_hit]
  have singled : ∃ z : K, ∀ y, y ∈ p.support → y ≠ z → b.P ≠ f.g y*b.Q := by
    by_cases he : ∃ z ∈ p.support, b.P = f.g z*b.Q
    · obtain ⟨z,hz,hp⟩ := he
      refine ⟨z,fun y hy hne H => ?_⟩
      have hq : b.Q ≠ 0 := by
        intro h
        apply b.det_ne
        simp [hp,h]
      exact f.distinct (p.inside hy) (p.inside hz) hne
        (mul_right_cancel₀ hq (H.symm.trans hp))
    · exact ⟨0,fun y hy _ hp => he ⟨y,hy,hp⟩⟩
  obtain ⟨z,hz⟩ := singled
  apply p.except_restricted v b.a z
  · exact (card_le_card (inter_subset_left (s₁ := s) (s₂ := f.hits z))).trans hsz
  intro y hy hne
  have ht : v y ≤ (b.P-f.g y*b.Q).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    rw [eval_sub, eval_mul, f.mem_hits.mp hj, b.left i hi, sub_self]
  apply ht.trans
  apply (natDegree_sub_le ..).trans
  refine max_le b.fitL.num ?_
  rcases b.fitL.den with hq|hq
  · simp [hq]
  apply natDegree_mul_le.trans
  have := f.degree (p.inside hy)
  omega

theorem find_site (b : Duo P1.node f.r s 132042) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83791) :
    ∃ i ∈ s, 0 ≤ 1-p.hit i ∧
      (s.card:ℝ)-b.a-2 ≤ s.card*(1-p.hit i) ∧ (∀ j ∈ s, p.hit i ≤ p.hit j) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s p.hit hs
  refine ⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
  · have hx := (sum_le_sum hmin).trans (p.reduced b hsz)
    rw [sum_const,nsmul_eq_mul] at hx
    linarith only [hx]

theorem sum_base (i : I) (x y : ℝ) :
    ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then x else y) =
      x+(y-x)*(1-p.hit i) := by
  calc
    _ = ∑ z ∈ p.support, (p.weight z * y + (x-y)*
        (if i ∈ f.hits z then p.weight z else 0)) := by
      apply sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total]
      unfold hit
      ring

/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem minor_false (b : f.Basis) {r : Rate} (hr : r.Valid b.d)
    (g : Duo P1.node f.r s 132042) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65051 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65051+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83791 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hmin⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65051 + b.d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hn : (s.card : ℝ) ≤ 262144 := by
    exact_mod_cast (show s.card ≤ 262144 by rw [← IRSProfile.card_index]; exact card_le_univ _)
  have hδ : 0 ≤ p.credit b :=
    sum_nonneg (fun z hz => mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
  have hcross := hr.adjusted_cross hu hn hμ
    (by linarith only [p.hit_nonneg i]) hδ hfloor (fun hd => p.bulk b hd hmin)
  apply hr.impossible (s := (x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
  obtain ⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩ := hr.bounds
  have hbx : x₀ ≤ r.beta := hx₂.trans hβ.le
  have hbx' : (x₀:ℝ) ≤ r.beta := by exact_mod_cast hbx
  have hA : (A:ℝ)+g.a+65051 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65050 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  have hupper : (r.beta:ℝ) ≤ 120000 := by
    exact_mod_cast (show r.beta ≤ 120000 by omega)
  have hgap : (r.beta:ℝ)-x₀ ≤ 120000 := by
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) x₀]
  have hgain : (x₀:ℝ)-18740+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
      ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) := by
    calc
      _ ≤ (x₀:ℝ)-18740+(r.beta-x₀)*(1-p.hit i)+p.credit b := by
        linarith only [mul_le_mul_of_nonneg_right hgap hδ]
      _ = (∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then (x₀:ℝ)-18740
          else (r.beta:ℝ)-18740))+p.credit b := by rw [p.sum_base]; ring
      _ ≤ _ := by
        unfold credit
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
        have hbase (w : ℕ) : (w:ℝ)-18740+b.saving z ≤ ((w-b.heightDiscount z:ℕ):ℝ) := by
          have h : w + b.saving z ≤ w-b.heightDiscount z+18740 := by
            unfold Family.Basis.heightDiscount
            have hh : b.saving z ≤ 18740 := (min_le_left ..).trans (Nat.sub_le ..)
            omega
          have h' := (Nat.cast_le (α:=ℝ)).mpr h
          rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
          linarith only [h']
        split_ifs <;> exact hbase _
  have hw := (mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
  push_cast at hw
  rw [Nat.cast_sub hbx] at hw
  linarith only [hw, hA']

end Distribution
end Aster71
end
end

/- AsterMass71 -/
section
/-! One finite truncation witnesses the weighted curve inequalities for all
proper polynomial cuts, with orders bounded by the four-jet windows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Finite σ] {x : σ → E} {n t L l c : ℕ}
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E}

theorem not_linear_bound {F : ℕ → ℕ} {a : ℚ} (h : ¬Cap F 1 a) (L : ℕ) :
    ∃ n : ℕ, ((n:ℚ)+L)*a < F n := by
  by_contra! hn
  apply h
  refine ⟨Polynomial.C a*Polynomial.X+Polynomial.C ((L:ℚ)*a),?_,?_,
    Eventually.of_forall fun i => ?_⟩
  · exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le ..).trans_eq Polynomial.natDegree_X)
      (by rw [Polynomial.natDegree_C];omega)
  · simp
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C, mul_comm a,←add_mul]
  exact hn i

def curveRate (P : Ideal (MvPolynomial σ E)) (l c : ℕ) :=
  ((c:ℚ)*(affineHilbertPolynomial P).leadingCoeff)/l

structure CurveLevel (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (l c L n : ℕ) : Prop where
  prime : P.IsPrime
  dim : Koala73.Geometry.dim P = 1
  inj : Set.InjOn u (T : Set J)
  scale : 0 < l
  high : ((n:ℚ)+L*l)*curveRate P l c < volume P (T.image u) n

namespace CurveLevel

variable (h : CurveLevel P T u l c L n)
def weight (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (n : ℕ) (z : J) :=
  (localSize P (u z) n : ℝ) / volume P (T.image u) n

include h in
theorem positive : 0 < volume P (T.image u) n := by
  have hc : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hl := h.scale
  have he : 0 < (volume P (T.image u) n : ℚ) := lt_of_le_of_lt
    (by unfold curveRate;positivity) h.high
  exact_mod_cast he

include h in
theorem total : ∑ z ∈ T, weight P T u n z = 1 := by
  have hp := h.positive
  unfold weight
  rw [←sum_div,←Nat.cast_sum,volume,sum_image h.inj,div_self]
  rw [volume,sum_image h.inj] at hp
  positivity

include h in
theorem normalized {q : ℕ} {ord : J → ℕ} (hg : g ∉ P)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z*l))
    (ht : ∀ z ∈ T, ord z ≤ L) (hq : g.totalDegree ≤ q) :
    (c:ℝ)*(∑ z ∈ T, weight P T u n z*(ord z:ℝ)) ≤ (q:ℝ) := by
  have hl : 0 < (l:ℚ) := by exact_mod_cast h.scale
  have hp : 0 < (volume P (T.image u) n : ℝ) := by exact_mod_cast h.positive
  have hcut := site_degree h.inj h.prime h.dim hg hv
    (fun z hz => Nat.mul_le_mul_right l (ht z hz)) n
  simp_rw [Nat.cast_mul,←mul_assoc] at hcut
  rw [←sum_mul] at hcut
  have H : (∑ z ∈ T, (localSize P (u z) n : ℚ)*(ord z:ℚ))*c ≤
      (q:ℚ)*volume P (T.image u) n := by
    apply le_of_mul_le_mul_right _ hl
    rw [mul_right_comm _ (c:ℚ) (l:ℚ),mul_assoc (q:ℚ)]
    refine (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg c)).trans ?_
    have hr := h.high
    rw [curveRate,←mul_div_assoc,div_lt_iff₀ hl] at hr
    rw [show ((n:ℚ)+L*l)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff*c =
        g.totalDegree*(((n:ℚ)+L*l)*(c*(affineHilbertPolynomial P).leadingCoeff)) by ring]
    exact mul_le_mul (by exact_mod_cast hq) hr.le
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top).le)) (by positivity)
  unfold weight
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div,mul_comm,div_mul_eq_mul_div,div_le_iff₀ hp]
  exact_mod_cast H

end CurveLevel
end Aster71
end
end

/- AsterRetain71 -/
section
/-! Specialization of the reduction formula with a variable degree shift. -/
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {w : I → K}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {A B : Polynomial F} {n D : ℕ}

theorem Duo.retain (d : Duo (nodeAt ι u) (ι ∘ w) univ D)
    (ha : d.a+A.natDegree ≤ n) (hb : d.b+B.natDegree ≤ n)
    (hq : d.mixQ ρ A B ≠ 0) (hn : n < Fintype.card I+D) :
    ∃ (s : Finset I) (g : Duo P1.node w s D) (t : ℕ),
      s.Nonempty ∧ t+g.a+sᶜ.card=n ∧ Nonempty (d.Residual (g.shift ι u) ρ A B t) := by
  let s := d.retained ρ A B
  have hs : s.Nonempty := d.active (nodeAt_inj ι u) ha hb hq hn
  obtain ⟨g,hg⟩ := Duo.ordered P1.node w s D
  obtain ⟨t,ht,hr⟩ := d.residual (g.shift ι u) ρ A B (nodeAt_inj ι u)
    hg ha hb hq (show s = d.retained ρ A B from rfl)
  exact ⟨s,g,t,hs,ht,hr⟩

end Aster71
end
end

/- AsterProper71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem proper_mix (p : Primitive V W b.d x t) (ht : 0 < t) :
    (b.shift ι u).mixQ ρ p.A p.B ≠ 0 := by
  let d := b.shift ι u
  exact p.mix_nonzero d ρ v h.fresh ht h.left h.right

end Generic
end Aster71
end
end

/- AsterRecover71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem size_bound {k : ℕ} (hk : k=262144) (hx : x ≤ 65051) :
    197093+x < k+132042 := by omega

theorem price_bound {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=197093+x) :
    t+a+65051 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65051) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 132042) (A : ℕ),
      s.Nonempty ∧ A+g.a+65051 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 197093+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 197093+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=197093+x) ha hb hq hn
  exact ⟨s,g,A,hs,price_bound hA,hG⟩

end Generic
end Aster71
end
end

/- AsterCurve71 -/
section
/-! Exclusion of a moving curve once its weighted proper-cut inequality is
available. This uses consecutive singular orders and one common rectangular
minor at the best remaining grid site. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 55000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F} {r : Rate}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

structure Curve (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (n : ℕ) (r : Rate) where
  valid : r.Valid b.d
  enough : 2*r.beta ≤ n
  p : Distribution f
  j : K → σ → E
  samples : ∀ z ∈ p.support, b.Sample ι u D P Q n z (j z)
  cut : ∀ (R : MvPolynomial σ E) (height : ℕ) (order : K → ℕ),
    φ R ≠ 0 → Cost D P Q n height R → (∀ z ∈ p.support, order z ≤ 262144) →
    (∀ z ∈ p.support, Near φ (j z) (order z) R) →
    (r.c:ℝ)*(∑ z ∈ p.support, p.weight z*(order z:ℝ)) ≤ (height:ℝ)

namespace Curve

variable (C : Curve b ι u φ D P Q n r)
  (h : Generic b ι u φ ρ D P Q V W v n)

include C in
theorem singular (h₁ : r.alpha ≤ y) (h₂ : y ≤ r.beta) :
    φ (square P Q (y+b.d) (y-b.d)).det = 0 := by
  by_contra hne
  obtain ⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩ := C.valid.bounds
  have hy : 18740 ≤ y := ha.le.trans h₁
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  generalize hδ : (18740:ℕ) = δ at hd hy
  have hs (z : K) (hz : z ∈ C.p.support) :=
    Family.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
  have hk := C.cut _ _ (fun _ => y-δ) hne (square_cost (hd.trans hy) hn)
    (fun _ _ => by omega) (fun z hz => Ideal.mem_sup_right (hs z hz))
  rw [←hδ,←sum_mul,C.p.total,one_mul] at hk
  have hx : r.c*(y-18740) ≤ y*y-b.d*b.d+2*y := by exact_mod_cast hk
  have hdy := Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
  have he := C.valid.determinant h₁ h₂
  omega

include C h in
theorem primitive : ∃ x, b.d ≤ x ∧ x < r.alpha ∧
    Nonempty (Primitive V W b.d x (r.beta+x)) := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩ := C.valid.bounds
  refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
  intro y h₁ h₂
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  exact (h.presents.square_zero (by omega : y+b.d+(y-b.d) ≤ n)).mp (C.singular h₁ h₂)

include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.Basis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc

end Curve
end Aster71
end
end

/- AsterSlice71 -/
section
/-! A curve cannot carry more than its charged leading coefficient in the
affine embedding by a fixed weighted box of monomials. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t l h c : ℕ}
  {T : Finset K} {S : Ideal (MvPolynomial τ E)} {r : Rate} {j : K → τ → E}

def orderPower {E σ : Type} [Field E] (P : Ideal (MvPolynomial σ E)) (s : σ → E)
    (h : ℕ) := P ⊔ thick s h

theorem orderPower_pow {p : MvPolynomial σ E} {s : σ → E}
    {P : Ideal (MvPolynomial σ E)} (hp : p ∈ orderPower P s h) (l : ℕ) :
    p^l ∈ orderPower P s (h*l) := by
  induction l with
  | zero =>
    apply Ideal.mem_sup_right
    rw [Nat.mul_zero]
    exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim
  | succ l ih =>
    obtain ⟨a,ha,b,hb,h1⟩ := Submodule.mem_sup.mp ih
    obtain ⟨c,hc,d,hd,h2⟩ := Submodule.mem_sup.mp hp
    rw [pow_succ,Nat.mul_succ,←h1,←h2,add_mul,mul_add b]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha))
      (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hc))
        (Ideal.mem_sup_right (thick_mul hb hd)))

structure Chart (φ : MvPolynomial σ E →+* F) (S : Ideal (MvPolynomial τ E))
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E)) (n l : ℕ) where
  coord : σ → MvPolynomial τ E
  kernel : ∀ p, φ p = 0 ↔ aeval coord p ∈ S
  scale : 0 < l
  reduce : ∀ {p h}, Cost D P Q n h p →
    ∃ g : MvPolynomial τ E, g.totalDegree ≤ h ∧ g-(aeval coord p)^l ∈ S

namespace Chart
variable (C : Chart φ S D P Q n l)

def point (y : τ → E) : σ → E := fun i => eval y (C.coord i)

theorem proper {p : MvPolynomial σ E} (hp : φ p ≠ 0)
    (hh : Cost D P Q n h p) (hs : S.IsPrime) :
    ∃ g : MvPolynomial τ E, g ∉ S ∧ g.totalDegree ≤ h ∧
      ∀ y a, Near φ (C.point y) a p → g ∈ S ⊔ thick y (a*l) := by
  obtain ⟨g,hg,he⟩ := C.reduce hh
  refine ⟨g,?_,hg,fun y a hv => ?_⟩
  · intro hn
    have hx : (aeval C.coord p)^l ∈ S := by
      have H := S.sub_mem hn he
      rwa [sub_sub_cancel] at H
    exact hp ((C.kernel _).mpr (hs.mem_of_pow_mem _ hx))
  have ht : aeval C.coord p ∈ orderPower S y a := by
    obtain ⟨a',ha,b',hb,heq⟩ := Submodule.mem_sup.mp hv
    rw [←heq,map_add]
    exact Submodule.mem_sup.mpr
      ⟨_,(C.kernel _).mp ha,_,mapped_thick (fun i => rfl) hb,rfl⟩
  have H := Ideal.add_mem (S ⊔ thick y (a*l)) (Ideal.mem_sup_left he) (orderPower_pow ht l)
  rwa [sub_add_cancel] at H

theorem counted (hl : CurveLevel S T j l c 262144 t) {p : MvPolynomial σ E}
    {ord : K → ℕ} (hp : φ p ≠ 0) (hc : Cost D P Q n h p)
    (ho : ∀ z ∈ T, ord z ≤ 262144)
    (hv : ∀ z ∈ T, Near φ (C.point (j z)) (ord z) p) :
    (c:ℝ)*(∑ z ∈ T, CurveLevel.weight S T j t z*(ord z:ℝ)) ≤ (h:ℝ) := by
  obtain ⟨g,hg,hd,hv'⟩ := C.proper hp hc hl.prime
  exact hl.normalized hg (fun z hz => hv' _ _ (hv z hz)) ho hd

end Chart
end Aster71
end
end

/- AsterAtom71 -/
section
/-! The constant Taylor coefficient supplies an atom bound for every
weighted sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t l h c : ℕ}
  {T : Finset K} {S : Ideal (MvPolynomial τ E)} {r : Rate} {j : K → τ → E}

theorem moving_base {P Q : Polynomial E} (hv : ∀ c, v ≠ ρ c)
    (hq : eval 0 Q ≠ 0)
    (h : eval 0 V = eval 0 (P.map ρ) - v*eval 0 (Q.map ρ)) :
    ∀ c, V.coeff 0 ≠ ρ c := by
  intro c hc
  have h₀ (U : Polynomial E) : eval 0 (U.map ρ) = ρ (eval 0 U) := by
    simpa only [map_zero] using eval_map_apply (p:=U) ρ 0
  rw [h₀,h₀,←coeff_zero_eq_eval_zero V,hc] at h
  apply hv ((eval 0 P-c)/eval 0 Q)
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq),map_sub]
  linear_combination h

namespace Generic
variable (H : Generic b ι u φ ρ D P Q V W v n)

include H in
theorem moving_polynomial (hn : 0 < n) :
    ∃ G, Cost D P Q n 1 G ∧ ∀ c, φ G ≠ ρ c := by
  have hL := H.presents.left 0 hn
  have hR := H.presents.right 0 hn
  rw [pow_zero,one_mul] at hL hR
  let d := b.shift ι u
  by_cases hq : eval 0 d.Q ≠ 0
  · refine ⟨P.coeff 0,fun w c _ hB => ?_,?_⟩
    · simpa only [zero_mul,zero_add,one_mul] using hB.left 0 hn
    rw [hL]
    exact moving_base H.moving hq H.left
  have hs : eval 0 d.S ≠ 0 := by
    intro hs
    apply d.unit_at_zero H.fresh
    rw [not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
  refine ⟨Q.coeff 0,fun w c _ hB => ?_,?_⟩
  · simpa only [zero_mul,zero_add,one_mul] using hB.right 0 hn
  rw [hR]
  exact moving_base H.moving hs H.right

include H in
theorem separator (hn : 0 < n) (x : σ → E) :
    ∃ G, φ G ≠ 0 ∧ Cost D P Q n 1 G ∧ Near φ x 1 G := by
  obtain ⟨G,hG,hc⟩ := H.moving_polynomial hn
  refine ⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB => ?_,?_⟩
  · rw [map_sub,H.coeff,sub_ne_zero]
    exact hc _
  · exact (hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
  apply Ideal.mem_sup_right
  rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]

end Generic

namespace Chart
variable (C : Chart φ S D P Q n l)
  (hl : CurveLevel S T j l r.c 262144 t)
  (H : Generic b ι u φ ρ D P Q V W v n)

include C H hl in
theorem atom (hr : r.Valid b.d) (hn : 0 < n) {z : K} (hz : z ∈ T) :
    262144 * CurveLevel.weight S T j t z ≤ 5 := by
  let ord := fun y : K => if z=y then 1 else (0:ℕ)
  obtain ⟨G,hG,hc,he⟩ := H.separator hn (C.point (j z))
  have hh := C.counted hl (ord:=ord) hG hc
    (fun _ _ => by unfold ord;split_ifs <;> decide) (by
      intro y hy
      unfold ord
      split_ifs with h
      · subst y
        exact he
      apply Ideal.mem_sup_right
      exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim)
  have hh' : (r.c:ℝ)*CurveLevel.weight S T j t z ≤ 1 := by
    simpa [ord,mul_ite,hz] using hh
  have hc : (95000:ℝ) ≤ r.c := by exact_mod_cast hr.bounds.2.2.2.1
  have hp : 0 ≤ CurveLevel.weight S T j t z := by unfold CurveLevel.weight;positivity
  linarith only [hh',mul_le_mul_of_nonneg_right hc hp,hp]

include C H in
theorem curve (hr : r.Valid b.d) (hn : 2*r.beta ≤ n)
    (ht : T ⊆ f.labels) (hu : Set.InjOn j (T : Set K)) (hs : S.IsPrime) (hd : dim S = 1)
    (hj : ∀ z ∈ T, b.Sample ι u D P Q n z (C.point (j z))) :
    Cap (volume S (T.image j)) 1 (curveRate S l r.c) := by
  by_contra heavy
  obtain ⟨m,hm⟩ := not_linear_bound heavy (262144*l)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  have h₀ : CurveLevel S T j l r.c 262144 m := ⟨hs,hd,hu,C.scale,hm⟩
  have hp : 0 < n := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := hr.bounds
    omega
  let p : Distribution f := ⟨T,ht,CurveLevel.weight S T j m,
    fun z _ => by unfold CurveLevel.weight;positivity, h₀.total,
    fun z hz => C.atom h₀ H hr hp hz⟩
  let curve : Curve b ι u φ D P Q n r :=
    ⟨hr,hn,p,fun z => C.point (j z),hj,fun R h order hne hc ho hv =>
      C.counted h₀ hne hc ho hv⟩
  exact curve.impossible H

end Chart
end Aster71
end
end

/- AsterUnwind71 -/
section
/-! A denominator-cleared Taylor stream on a curve gives the affine
Hilbert bound at the shifted interpolation rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}

def unwind (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  ofFn n fun i => φ (G i)/(φ D)^i.val

theorem unwind_coeff (hD : φ D ≠ 0) (G : ℕ → MvPolynomial σ E)
    (i : ℕ) (hi : i < n) :
    φ (G i) = (φ D)^i * (unwind φ D G n).coeff i := by
  rw [unwind,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]

theorem unwind_value (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (hn : 0 < n) :
    eval 0 (unwind φ D G n) = φ (G 0) := by
  rw [←coeff_zero_eq_eval_zero,unwind,ofFn_coeff_eq_val_of_lt _ hn]
  simp

namespace Family.Basis

theorem source_generic (b : f.Basis) (ι : K →+* E) (u : E)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c) (hn : 0 < n) :
    Generic b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
      ((translate ι u b.P).map ρ - (translate ι u b.Q).map ρ * unwind φ D G n)
      ((translate ι u b.R).map ρ - (translate ι u b.S).map ρ * unwind φ D G n)
      (φ (G 0)) n := by
  refine ⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
    defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
  · rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
    rfl
  rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
  rfl

end Family.Basis
end Aster71
end
end

/- AsterLift71 -/
section
/-! The curve estimate for a general monomial embedding. Its ordinary
degree is measured in the embedding coordinates, and its local orders in
the original coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}

structure Embedding (E σ τ : Type) [Field E] where
  tile : MvPolynomial τ E →ₐ[E] MvPolynomial σ E
  slot : σ → τ
  unit : ∀ i, tile (MvPolynomial.X (slot i)) = MvPolynomial.X i

namespace Embedding

variable (B : Embedding E σ τ)

def image (x : σ → E) (i : τ) := eval x (B.tile (MvPolynomial.X i))

def pull (P : Ideal (MvPolynomial σ E)) := Ideal.comap B.tile P

theorem value (x : σ → E) (i : σ) : B.image x (B.slot i) = x i := by
  rw [image,B.unit,eval_X]

theorem image_inj : Function.Injective B.image := by
  intro x y h
  funext i
  exact (B.value x i).symm.trans ((congrFun h (B.slot i)).trans (B.value y i))

theorem eval_image (x : σ → E) (R : MvPolynomial τ E) :
    eval (B.image x) R = eval x (B.tile R) := by
  have he : (aeval (B.image x) : MvPolynomial τ E →ₐ[E] E) =
      (aeval x).comp B.tile := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_eq_eval]
    rfl
  simpa only [aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R

theorem retract (R : MvPolynomial σ E) :
    B.tile (aeval (fun i => MvPolynomial.X (B.slot i)) R) = R := by
  have h : B.tile.comp (aeval fun i => MvPolynomial.X (B.slot i)) =
      AlgHom.id E (MvPolynomial σ E) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
  exact DFunLike.congr_fun h R

theorem surjective : Function.Surjective B.tile := fun R => ⟨_,B.retract R⟩

def lifts (R : MvPolynomial σ E) (r : ℕ) : Prop :=
  ∃ L : MvPolynomial τ E, L.totalDegree ≤ r ∧ B.tile L = R

def Realizes (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E)) (n l : ℕ) : Prop :=
  ∀ {R h}, Cost D P Q n h R → B.lifts (R^l) h

def chart (φ : MvPolynomial σ E →+* F) (hl : 0 < l)
    (h : B.Realizes D P Q n l) : Chart φ (B.pull (RingHom.ker φ)) D P Q n l where
  coord := fun i => MvPolynomial.X (B.slot i)
  kernel := by
    intro R
    change φ R = 0 ↔ φ (B.tile (aeval (fun i => MvPolynomial.X (B.slot i)) R)) = 0
    rw [B.retract]
  scale := hl
  reduce := by
    intro R h' hr
    obtain ⟨L,hL,e⟩ := h hr
    refine ⟨L,hL,?_⟩
    change φ (B.tile (L-(aeval (fun i => MvPolynomial.X (B.slot i)) R)^l)) = 0
    rw [map_sub,map_pow,B.retract,e,sub_self,map_zero]

theorem chart_point (φ : MvPolynomial σ E →+* F) (hl : 0 < l)
    (h : B.Realizes D P Q n l) (x : σ → E) :
    (B.chart φ hl h).point (B.image x) = x := by
  funext i
  change eval (B.image x) (MvPolynomial.X (B.slot i)) = _
  rw [eval_X,B.value]

variable [Finite τ] {r : Rate} {T : Finset K} {j : K → σ → E}

theorem curve (hr : r.Valid b.d) (hn : 2*r.beta ≤ n) (hl : 0 < l)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c)
    (h : B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
    (hd : dim (B.pull (RingHom.ker φ)) = 1)
    (ht : T ⊆ f.labels) (hj : Set.InjOn j (T : Set K))
    (hu : ∀ z ∈ T, eval (j z) D ≠ 0)
    (hG : ∀ z ∈ T, ∀ i < n, eval (j z) (G i) =
      (eval (j z) D)^i * (translate ι u (f.g z)).coeff i) :
    Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
      (curveRate (B.pull (RingHom.ker φ)) l r.c) := by
  have hi : 0 < n := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := hr.bounds
    omega
  have H := b.source_generic ι u hf hφ hD hm hi
  have hp : (B.pull (RingHom.ker φ)).IsPrime :=
    (RingHom.ker_isPrime φ).comap B.tile
  have hji : Set.InjOn (B.image ∘ j) (T : Set K) :=
    fun _ hx _ hy he => hj hx hy (B.image_inj he)
  refine (B.chart φ hl h).curve H hr hn ht hji hp hd (fun z hz => ?_)
  rw [Function.comp_apply,B.chart_point]
  exact b.source_sample ι u z (hu z hz) (hG z hz)

end Embedding
end Aster71
end
end

/- AsterImage71 -/
section
/-! Pullback along an affine monomial embedding preserves dimension and
every truncated local length. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Embedding
open MvPolynomial Finset Koala73.Geometry Module
open scoped Classical

variable {E σ τ : Type} [Field E] (B : Embedding E σ τ)

def factor (P : Ideal (MvPolynomial σ E)) :
    MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P :=
  Ideal.quotientMapₐ P B.tile le_rfl

theorem factor_mk (P : Ideal (MvPolynomial σ E)) (p : MvPolynomial τ E) :
    B.factor P (Ideal.Quotient.mk (B.pull P) p) = Ideal.Quotient.mk P (B.tile p) := rfl

theorem factor_bij (P : Ideal (MvPolynomial σ E)) : Function.Bijective (B.factor P) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
    exact h
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := B.surjective x
  exact ⟨_,B.factor_mk P y⟩

theorem dimension [Finite σ] [Finite τ] (P : Ideal (MvPolynomial σ E)) :
    dim (B.pull P) = dim P :=
  (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
    (RingHom.Finite.of_surjective _ (B.factor_bij P).2) (B.factor_bij P).1).symm

theorem thick_map (x : σ → E) (n : ℕ) :
    thick (B.image x) n ≤ B.pull (thick x n) := by
  have h : (thick (B.image x) 1).map B.tile ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change B.tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←B.eval_image,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [pull,←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono h _

theorem pull_local (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    B.pull P ⊔ thick (B.image x) n = B.pull (P ⊔ thick x n) := by
  refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
    ((B.thick_map x n).trans (Ideal.comap_mono le_sup_right))) ?_
  intro p hp
  change B.tile p ∈ P ⊔ thick x n at hp
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hp
  let q : MvPolynomial τ E := aeval (fun i => MvPolynomial.X (B.slot i)) b
  have hq : q ∈ thick (B.image x) n :=
    mapped_thick (fun i => by rw [eval_X,B.value]) hb
  have hq' : p-q ∈ B.pull P := by
    change B.tile (p-q) ∈ P
    rw [map_sub,←he,show B.tile q = b from B.retract b,add_sub_cancel_right]
    exact ha
  exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩

theorem local_eq (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize (B.pull P) (B.image x) n = localSize P x n := by
  rw [localSize,localSize,B.pull_local]
  exact (LinearEquiv.ofBijective (B.factor (P ⊔ thick x (n+1))).toLinearMap
    (B.factor_bij _)).finrank_eq

theorem volume_eq (P : Ideal (MvPolynomial σ E)) (T : Finset (σ → E)) :
    volume (B.pull P) (T.image B.image) = volume P T := by
  funext n
  rw [volume,volume,sum_image B.image_inj.injOn]
  exact sum_congr rfl fun _ _ => B.local_eq _ _ _

end Aster71.Embedding
end
end

/- AsterHilbert71 -/
section
/-! A single local length is bounded by the ordinary affine Hilbert
function. Consequently lower-dimensional primes can always be dropped
from an upper estimate of the leading coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

theorem around_degree (u : σ → E) (f : MvPolynomial σ E) :
    (around u f).totalDegree ≤ f.totalDegree := by
  letI := Fintype.ofFinite σ
  exact mapped_price (F := fun i => MvPolynomial.C (u i) + MvPolynomial.X i)
    (fun i => (totalDegree_add ..).trans (by simp)) (WeightCap.of_total le_rfl)

theorem local_hilbert (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize P x n ≤ affineHilbertFunction P n := by
  let hP : P ≤ P ⊔ thick x (n+1) := le_sup_left
  let F := (Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
  suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
  intro a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,hg,he⟩ := low_part (around x f) n
  refine ⟨⟨Ideal.Quotient.mk P (around (-x) g),
    mk_mem_quotientDegreeLE ((around_degree _ _).trans hg)⟩,?_⟩
  symm
  change Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ (around (-x) g)
  rw [Ideal.Quotient.eq]
  apply Ideal.mem_sup_right
  change around x (f - around (-x) g) ∈ idealOfVars σ E ^ (n+1)
  rwa [map_sub,around_around]

theorem load_hilbert (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    Cap (load P T u w) (dim P)
      ((∑ z ∈ T, w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff) := by
  have h : Cap (affineHilbertFunction P) (dim P)
      (affineHilbertPolynomial P).leadingCoeff :=
    ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h => h.ge⟩
  refine cap_mono (cap_scale h (∑ z ∈ T, w z)) (fun n => ?_) le_rfl
  rw [load,sum_mul]
  exact sum_le_sum fun z _ => Nat.mul_le_mul_left _ (local_hilbert P (u z) n)

theorem load_lower_dim (hd : dim P < d) :
    Cap (load P T u w) d 0 := cap_raise (load_hilbert ..) hd le_rfl

def coeff (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E)) (d : ℕ) : ℚ :=
  (affineHilbertPolynomial (B.pull P)).coeff d

theorem coeff_nonneg (hd : dim P ≤ d) : 0 ≤ coeff B P d :=
  hp_nonneg _ _ ((B.dimension P).trans_le hd)

theorem coeff_pos (hp : P ≠ ⊤) (hd : dim P = d) : 0 < coeff B P d := by
  have h : B.pull P ≠ ⊤ := by
    intro h
    have ht : (1 : MvPolynomial τ E) ∈ B.pull P := (Ideal.eq_top_iff_one _).mp h
    change B.tile 1 ∈ P at ht
    rw [map_one] at ht
    exact hp ((Ideal.eq_top_iff_one _).mpr ht)
  rw [coeff,← hd,←B.dimension P]
  exact leadingCoeff_affineHilbertPolynomial_pos h

theorem coeff_lower (hd : dim P < d) : coeff B P d = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)

theorem Embedding.pull_span (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P ⊔ Ideal.span {B.tile g}) = B.pull P ⊔ Ideal.span {g} := by
  refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · intro p hp
    change B.tile p ∈ P ⊔ Ideal.span {B.tile g} at hp
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨a,rfl⟩ := B.surjective q
    have h : p-g*a ∈ B.pull P := by
      change B.tile (p-g*a) ∈ P
      rwa [map_sub,map_mul,←he,add_sub_cancel_right]
    exact Submodule.mem_sup.mpr
      ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem Embedding.pull_colon (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P.colon {B.tile g}) = (B.pull P).colon {g} := by
  ext p
  rw [Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
    Submodule.mem_colon_singleton,smul_eq_mul,map_mul]

theorem coeff_step (hd : dim P ≤ d) (g : MvPolynomial σ E) :
    coeff B (P ⊔ Ideal.span {g}) d + coeff B (P.colon {g}) d ≤ coeff B P d := by
  obtain ⟨a,rfl⟩ := B.surjective g
  rw [coeff,coeff,B.pull_span,B.pull_colon]
  exact hp_step _ _ _ ((B.dimension P).trans_le hd)

end Aster71
end
end

/- AsterLength71 -/
section
/-! Length of the image of an arbitrary ideal in a truncated
neighbourhood. The ambient quotient always has finite dimension. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

def slot (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I ⊔ thick x (n+1))).toLinearMap

def jetLength (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  Module.finrank E (slot I J x n)

theorem slot_mem (g : MvPolynomial σ E) (hg : g ∈ J) :
    Ideal.Quotient.mk (I ⊔ thick x (n+1)) g ∈ slot I J x n :=
  Submodule.mem_map.mpr ⟨g,hg,rfl⟩

theorem split_jet (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize I x n = localSize (I ⊔ J) x n + jetLength I J x n := by
  let h : I ⊔ thick x (n+1) ≤ I ⊔ J ⊔ thick x (n+1) :=
    sup_le_sup_right le_sup_left _
  let f := (Ideal.Quotient.factorₐ E h).toLinearMap
  have he : LinearMap.ker f = slot I J x n := by
    ext y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (I ⊔ J ⊔ thick x (n+1)) p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
      exact slot_mem _ hb
    · intro hp
      obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hp
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ p at he
      have hh := Ideal.Quotient.eq.mp he.symm
      exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
  exact hr.symm

theorem jet_le (h : I ≤ A) (hh : A ≤ I ⊔ J) :
    localSize I x n = localSize A x n + jetLength I J x n - jetLength A J x n := by
  have hi : A ⊔ J = I ⊔ J :=
    le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
  have h1 := split_jet I J x n
  have h2 := split_jet A J x n
  rw [hi] at h2
  omega

end Aster71
end
end

end
end AgMerge_Arc003

section HalyardPrelude
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Halyard71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
end Koala73.Geometry.Halyard71
end
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Halyard71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
end Koala73.Geometry.Halyard71
end
end HalyardPrelude

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSlot71 -/
section
/-! Quotient multiplication on the truncated image of an ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

theorem jet_mul (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I (Ideal.span {g} * J) x (n+q) ≤ jetLength I J x n := by
  let L := I ⊔ thick x (n+q+1)
  let B := I ⊔ thick x (n+1)
  let f : (MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L) :=
    Submodule.liftQ B
      ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
        (LinearMap.mulLeft (MvPolynomial σ E) g))
      (by
        intro p hp
        rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
        rw [mul_add]
        refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
          (Ideal.mem_sup_right ?_)
        rw [show n+q+1=q+(n+1) by omega]
        exact thick_mul hg hb)
  let v := (f.restrictScalars E).domRestrict (slot I J x n)
  have he : slot I (Ideal.span {g} * J) x (n+q) ≤ LinearMap.range v := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
    exact ⟨⟨_,slot_mem _ ha⟩,rfl⟩
  exact (Submodule.finrank_mono he).trans v.finrank_range_le

theorem jet_step (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I J x (n+q) ≤
    jetLength (I ⊔ Ideal.span {g} * J) J x (n+q) + jetLength I J x n := by
  have he : I ⊔ Ideal.span {g} * J ⊔ J = I ⊔ J := by
    rw [sup_assoc,sup_eq_right.mpr (show Ideal.span {g} * J ≤ J from Ideal.mul_le_right)]
  have h1 := split_jet I J x (n+q)
  have h2 := split_jet I (Ideal.span {g} * J) x (n+q)
  have h3 := split_jet (I ⊔ Ideal.span {g} * J) J x (n+q)
  rw [he] at h3
  have h4 := jet_mul I J hg n
  omega

end Aster71
end
end

/- AsterPrime71 -/
section
/-! Prime splitting for weighted local length estimates. The degree used
here is the degree of the image under an arbitrary affine embedding. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

def RateCap (B : Embedding E σ τ) (I : Ideal (MvPolynomial σ E))
    (T : Finset J) (u : J → σ → E) (w : J → ℕ) (d : ℕ) (b : ℚ) :=
  ∀ P : Ideal (MvPolynomial σ E), I ≤ P → P.IsPrime → dim P = d →
    Cap (load P T u w) d (b*coeff B P d)

theorem RateCap.restrict (h : RateCap B I T u w d b) (hi : I ≤ P) :
    RateCap B P T u w d b :=
  fun Q hq => h Q (hi.trans hq)

omit [Finite σ] in
theorem split_not_prime (hp : ¬ P.IsPrime) (ht : P ≠ ⊤) :
    ∃ g, P < P ⊔ Ideal.span {g} ∧ P < P.colon {g} := by
  have he : ∃ f g, f*g ∈ P ∧ f ∉ P ∧ g ∉ P := by
    by_contra! h
    exact hp ⟨ht,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := he
  refine ⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
  · exact fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg))

theorem RateCap.all (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d) (hI : dim I ≤ d) :
    Cap (load I T u w) d (b*coeff B I d) := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal (MvPolynomial σ E))) with
  | h I ih =>
    rcases hI.eq_or_lt with hI|hI
    · by_cases hp : I.IsPrime
      · exact h _ le_rfl hp hI
      have ht : I ≠ ⊤ := by
        rintro rfl
        simp [dim] at hI
        omega
      obtain ⟨g,ha,hc⟩ := split_not_prime hp ht
      have h₁ := ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
      have h₂ := ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
      refine Cap.plus (load_subadd g) h₁ h₂ ?_
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (coeff_step hI.le g) hb
    rw [coeff_lower hI,mul_zero]
    exact load_lower_dim hI

theorem RateCap.bound (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d)
    (hP : I ≤ P) (hp : dim P ≤ d) (hc : b*coeff B P d ≤ c) :
    Cap (load P T u w) d c :=
  cap_mono ((h.restrict hP).all hb hd hp) (fun _ => le_rfl) hc

theorem cut_drop (hp : P.IsPrime) (hg : g ∉ P) :
    dim (P ⊔ Ideal.span {g}) ≤ dim P - 1 :=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1

theorem coeff_principal (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : B.lifts g l) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ l*(d:ℚ)*coeff B P d := by
  obtain ⟨a,ha,rfl⟩ := h
  have hp' : (B.pull P).IsPrime := Ideal.comap_isPrime _ _
  have hg' : a ∉ B.pull P := hg
  have hd' : dim (B.pull P) = d := (B.dimension P).trans hd
  have hc := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hp' hg' le_rfl).2
  change (affineHilbertPolynomial (B.pull P)).natDegree = d at hd'
  rw [hd',Polynomial.leadingCoeff,hd'] at hc
  rw [coeff,B.pull_span]
  refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (coeff_nonneg hd.le))
  exact_mod_cast ha

end Aster71
end
end

/- AsterParameters71 -/
section
/-! A list of local parameters multiplies the denominator of the
leading coefficient by its length factorial and the product of orders. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

def cutList : List (MvPolynomial σ E) → Ideal (MvPolynomial σ E)
  | [] => ⊥
  | g::L => Ideal.span {g} ⊔ cutList L

theorem jet_parameters (hq : 0 < q) (L : List (MvPolynomial σ E))
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (I ⊔ cutList L * J) J x) 0 a) :
    Cap (jetLength I J x) L.length
      (a / (q^L.length * (Nat.factorial L.length:ℚ))) := by
  induction L generalizing I with
  | nil =>
    simpa [cutList] using h
  | cons g L ih =>
    rw [cutList,Ideal.sup_mul,←sup_assoc] at h
    have hh := ih (fun f hf => hg f (List.mem_cons_of_mem _ hf)) h
    rw [List.length_cons]
    apply accumulate (jet_step I J (hg g (by simp))) _ hq (Nat.succ_pos _)
      (c := a / (q^L.length * (Nat.factorial L.length:ℚ)))
    · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      have hp : (q:ℚ) ≠ 0 := by positivity
      have hL : (L.length+1:ℕ) ≠ 0 := Nat.succ_ne_zero _
      have hL' : ((L.length+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast hL
      have hv : (Nat.factorial L.length:ℚ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
    · exact hh

theorem jet_parameters_full (hp : P.IsPrime) (hd : dim P = d) (hJ : ¬ J ≤ P) (hd' : 0 < d)
    (hq : 0 < q) (L : List (MvPolynomial σ E)) (hl : L.length = d)
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (P ⊔ cutList L * J) J x) 0 a) :
    Cap (localSize P x) d (a / (q^d * (Nat.factorial d:ℚ))) := by
  obtain ⟨g,hgJ,hgP⟩ := Set.not_subset.mp hJ
  have h' : dim (P ⊔ J) < d := by
    have ht : P ⊔ Ideal.span {g} ≤ P ⊔ J :=
      sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
    have hc : dim (P ⊔ J) ≤ dim P - 1 :=
      (natDegree_affineHilbertPolynomial_le_of_le ht).trans (cut_drop hp hgP)
    omega
  have hi := jet_parameters hq L hg h
  rw [hl] at hi
  refine Cap.plus (c:=0) (F:=localSize (P ⊔ J) x) (G:=jetLength P J x)
    (fun n => (split_jet P J x n).le) ?_ hi (by simp)
  refine cap_raise (c := (affineHilbertPolynomial (P ⊔ J)).leadingCoeff) ?_ h' (le_refl 0)
  refine ⟨affineHilbertPolynomial (P ⊔ J),le_rfl,le_rfl,?_⟩
  filter_upwards [eventually_eval_affineHilbertPolynomial (P ⊔ J)] with n hn
  rw [hn]
  exact_mod_cast local_hilbert (P ⊔ J) x n

end Aster71
end
end

/- AsterSpot71 -/
section
/-! Simultaneous separation by a finite-dimensional space of forms. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

def lands (P J : Ideal (MvPolynomial σ E)) (x : σ → E) (t : ℕ) :=
  P ⊔ thick x t * J

def spot (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  (Ideal.Quotient.mkₐ E (lands P J x t)).toLinearMap.domRestrict V

def spotRank (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  Module.finrank E (LinearMap.range (spot P J V x t))

structure Separates (P J : Ideal (MvPolynomial σ E))
    (V : Submodule E (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E) (t : ℕ) : Prop where
  included : V ≤ J.restrictScalars E
  split : ∀ z ∈ T,∀ p ∈ J,∃ v ∈ V,p-v ∈ lands P J (u z) t ∧
    ∀ y ∈ T,y ≠ z → v ∈ lands P J (u y) t

variable [FiniteDimensional E V]
theorem Separates.total (h : Separates P J V T u t) :
    (∑ z ∈ T, spotRank P J V (u z) t) ≤ Module.finrank E V := by
  let f (z : T) := spot P J V (u z) t
  let F := LinearMap.pi fun z => (f z).rangeRestrict
  have hs : Function.Surjective F := by
    intro a
    have he (z : T) : ∃ v : V, (f z).rangeRestrict v = a z ∧
        ∀ y : T,y ≠ z → (f y).rangeRestrict v = 0 := by
      obtain ⟨p,hp'⟩ := (a z).property
      have hp : (f z).rangeRestrict p = a z := Subtype.ext hp'
      obtain ⟨v,hv,hz,hy⟩ := h.split z z.property p (h.included p.property)
      refine ⟨⟨v,hv⟩,?_,?_⟩
      · rw [←hp]
        exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
      · intro y hn
        exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
          (hy y y.property (fun hh => hn (Subtype.ext hh))))
    choose v hv hw using he
    refine ⟨∑ z : T,v z,?_⟩
    funext z
    change (f z).rangeRestrict _ = _
    rw [map_sum,sum_eq_single z]
    · exact hv _
    · exact fun y _ hn => hw _ _ (Ne.symm hn)
    · simp
  let _ : ∀ z : T, Module.Free E (LinearMap.range (f z)) := fun z => inferInstance
  let _ : ∀ z : T, Module.Finite E (LinearMap.range (f z)) := fun z => inferInstance
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype] at hh
  rw [←sum_coe_sort]
  exact hh

theorem Separates.one (h : Separates P J V T u t) {z : ι} (hz : z ∈ T)
    (hi : lands P J (u z) t ≤ I ⊔ thick (u z) (n+1)) :
    jetLength I J (u z) n ≤ spotRank P J V (u z) t := by
  let A := spot P J V (u z) t
  let B := (Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
  have he : slot I J (u z) n ≤ LinearMap.range B := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨v,hv,he,_⟩ := h.split z hz p hp
    exact ⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
  exact (Submodule.finrank_mono he).trans B.finrank_range_le

end Aster71
end
end

/- AsterSpotCost71 -/
section
/-! A local parameter estimate for simultaneous point conditions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

def Sourced (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d q t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E), L.length = d ∧
    (∀ g ∈ L,g ∈ thick x q) ∧ ∀ n, thick x t ≤ P ⊔ cutList L ⊔ thick x (n+1)

theorem cap_load {a : ι → ℚ} (h : ∀ z ∈ T,Cap (localSize P (u z)) d (a z)) :
    Cap (load P T u (fun _ => 1)) d (∑ z ∈ T,a z) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,by simp,?_⟩
    simp [load]
  | @insert z T hz ih =>
    rw [sum_insert hz]
    exact Cap.plus (fun n => by simp [load,hz]) (h z (mem_insert_self ..))
      (ih fun y hy => h y (mem_insert_of_mem hy)) le_rfl

variable [FiniteDimensional E V]

theorem Separates.cost (h : Separates P J V T u t)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d) (hJ : ¬ J ≤ P) (hq : 0 < q)
    (hs : ∀ z ∈ T,Sourced P (u z) d q t) :
    Cap (load P T u (fun _ => 1)) d
      (Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ))) := by
  let c (z : ι) := (spotRank P J V (u z) t:ℚ) / (q^d * (Nat.factorial d:ℚ))
  have hb : (∑ z ∈ T,c z) ≤
      Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ)) := by
    unfold c
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h.total
  refine cap_mono (cap_load ?_) (fun _ => le_rfl) hb
  intro z hz
  obtain ⟨L,hl,hg,he⟩ := hs z hz
  apply jet_parameters_full hp hd hJ hd' hq L hl hg
  refine ⟨Polynomial.C (spotRank P J V (u z) t:ℚ),by simp,by simp,?_⟩
  filter_upwards with n
  rw [Polynomial.eval_C]
  apply Nat.cast_le.mpr
  apply h.one hz
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  have hh := Ideal.mul_mono (he n) (le_refl J)
  rw [Ideal.sup_mul,Ideal.sup_mul] at hh
  exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)

end Aster71
end
end

/- AsterReduced71 -/
section
/-! Reduction of powers of a point ideal by a list of linear forms. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

theorem cutList_power {L : List (MvPolynomial σ E)} (h : 0 < L.length) (q : ℕ) :
    cutList L ^ (L.length*q) ≤ cutList (L.map (fun g => g^q)) := by
  induction L with
  | nil => simp at h
  | cons g L ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul,add_comm,cutList,cutList]
    by_cases h' : L.length = 0
    · have hL := List.length_eq_zero_iff.mp h'
      subst L
      simp [cutList,Ideal.span_singleton_pow]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
    rw [Ideal.span_singleton_pow]

theorem reduced_once (hA : A ≤ D) (h : D^(t+1) ≤ P ⊔ A*D^t ⊔ D^(t+2)) (i : ℕ) :
    D^(t+i) ≤ P ⊔ A^i ⊔ D^(t+i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : D^(t+i.succ) = D^(t+1) * D^i := by rw [←pow_add];congr 1;omega
    rw [he]
    have hh := Ideal.mul_mono h (le_refl (D^i))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) ?_)
    · have hu := Ideal.mul_mono (le_refl A) ih
      rw [Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
      refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
        (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
      exact (Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
        rw [←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
    · rw [show t+2+i=t+i.succ+1 by omega];exact le_sup_right

theorem thicken_lift (h : D^t ≤ A ⊔ D^(t+1)) (i : ℕ) : D^t ≤ A ⊔ D^i := by
  by_cases hi : i ≤ t
  · exact (Ideal.pow_le_pow_right hi).trans le_sup_right
  suffices ∀ j, D^t ≤ A ⊔ D^(t+j) from by simpa [Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Ideal.mul_mono h (le_refl (D^j))
    rw [Ideal.sup_mul,←pow_add,←pow_add] at hh
    refine ih.trans (sup_le le_sup_left (hh.trans ?_))
    rw [show t+1+j=t+j.succ by omega]
    exact sup_le_sup Ideal.mul_le_left le_rfl

end Aster71
end
end

/- AsterReducedBy71 -/
section
/-! The parameter property used for a point of a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

def ReducedBy (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E),L.length = d ∧ cutList L ≤ thick x 1 ∧
    (thick x 1)^(t+1) ≤ P ⊔ cutList L * (thick x 1)^t ⊔ (thick x 1)^(t+2)

theorem cutList_sub {L : List (MvPolynomial σ E)} (h : cutList L ≤ A)
    {g : MvPolynomial σ E} (hg : g ∈ L) : g ∈ A := by
  induction L with
  | nil => simp at hg
  | cons g' L ih =>
    rw [cutList,sup_le_iff] at h
    rcases List.mem_cons.mp hg with he|hh
    · subst g'
      exact h.1 (Ideal.mem_span_singleton_self _)
    · exact ih h.2 hh

theorem ReducedBy.sourced (h : ReducedBy P x d t) (hd : 0 < d)
    (q : ℕ) {m : ℕ} (hm : t+d*q ≤ m) : Sourced P x d q m := by
  obtain ⟨L,rfl,hl,hred⟩ := h
  refine ⟨L.map (fun g => g^q),List.length_map _,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact thick_pow x q (Ideal.pow_mem_pow (cutList_sub hl hf) _)
  intro n
  have hh := reduced_once hl hred (L.length*q)
  rw [thick_eq_pow x m,thick_eq_pow x (n+1)]
  exact (Ideal.pow_le_pow_right hm).trans ((thicken_lift hh (n+1)).trans
    (sup_le_sup (sup_le_sup le_rfl (cutList_power hd q)) le_rfl))

end Aster71
end
end

/- AsterSmaller71 -/
section
/-! The rank price depends only on the image in the fraction field.
Polynomial lifts of products can have many unnecessary relations. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {F : Type} [AddCommGroup F] [Module E F] {U : Submodule E F}
  [FiniteDimensional E U] {π : MvPolynomial σ E →ₗ[E] F}

theorem Separates.smaller (h : Separates P J V T u t)
    (hπ : LinearMap.ker π ≤ P.restrictScalars E)
    (hv : ∀ p ∈ V,π p ∈ U) :
    ∃ W : Submodule E (MvPolynomial σ E), FiniteDimensional E W ∧
      Module.finrank E W ≤ Module.finrank E U ∧ Separates P J W T u t := by
  let f := π.domRestrict V
  let hU : LinearMap.range f ≤ U := by
    rintro _ ⟨p,rfl⟩
    exact hv p p.property
  let _ := Submodule.finiteDimensional_of_le hU
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let w := V.subtype.comp g
  refine ⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
    (Submodule.finrank_mono hU),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h.included (g p).property
  intro z hz p hp
  obtain ⟨v,hv,hz',hy⟩ := h.split z hz p hp
  let y := f.rangeRestrict ⟨v,hv⟩
  have hw : v-w y ∈ P := by
    apply hπ
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    have he : f.rangeRestrict (g y) = y := DFunLike.congr_fun hg y
    exact congrArg Subtype.val he.symm
  refine ⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
  · have hh := Ideal.add_mem (lands P J (u z) t) hz' (Ideal.mem_sup_left hw)
    rwa [sub_add_sub_cancel] at hh
  · intro z' hz' hn
    have hh := Ideal.sub_mem (lands P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
    rwa [sub_sub_cancel] at hh

end Aster71
end
end

/- AsterDensity71 -/
section
/-! Local density consequence of degree-bounded separation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

def Covered (P : Ideal (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E)
    (F : ℕ → ℕ) : Prop :=
  ∃ l : ℕ,∀ t n : ℕ,7*t+l ≤ n →
    ∃ (J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E)),
      ¬ J ≤ P ∧ FiniteDimensional E V ∧ Module.finrank E V ≤ F n ∧ Separates P J V T u t

theorem Covered.mass {F : ℕ → ℕ} (h : Covered P T u F)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d)
    (hs : ∀ z ∈ T,∃ t,ReducedBy P (u z) d t)
    (hF : Cap F d a) (hb : a*((7*d+1:ℕ):ℚ)^d < b*(d.factorial:ℚ)) :
    Cap (load P T u (fun _ => 1)) d b := by
  obtain ⟨l,hl⟩ := h
  let r := 7*d+1
  let c : ℚ := b*(d.factorial:ℚ)/(r:ℚ)^d
  have hr : 0 < r := Nat.succ_pos _
  have hc : a < c := (lt_div_iff₀ (by positivity : 0 < (r:ℚ)^d)).mpr hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hF.strict hc)
  choose! m hm using hs
  let L := T.sup m
  let q := 7*L+l+N+1
  have hq : 0 < q := Nat.succ_pos _
  have hq' : N ≤ r*q := (show N ≤ q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
  have hq'' : 7*(L+d*q)+l ≤ r*q := by
    unfold r
    rw [add_mul,one_mul,mul_add,mul_assoc]
    unfold q
    omega
  obtain ⟨J,V,hJ,hV,hw,hsep⟩ := hl _ _ hq''
  have hrank := (hsep.cost hp hd hd' hJ hq (fun z hz =>
    (hm z hz).sourced hd' q (Nat.add_le_add_right (le_sup hz) _)))
  refine cap_mono hrank (fun _ => le_rfl) ?_
  rw [div_le_iff₀ (by positivity : 0 < (q:ℚ)^d * d.factorial)]
  refine (show (Module.finrank E V:ℚ) ≤ F (r*q) by exact_mod_cast hw).trans
    ((hN _ hq').le.trans (le_of_eq ?_))
  rw [Nat.cast_mul,mul_pow]
  unfold c
  have hR : (r:ℚ)^d ≠ 0 := by positivity
  field_simp

end Aster71
end
end

/- AsterDelta71 -/
section
/-! Differentiation on the coefficient field lifted to multivariate
polynomials with arbitrary polynomial velocities. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] (d : Derivation ℤ E E)
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}

def cdiff (P : MvPolynomial σ E) : MvPolynomial σ E :=
  ∑ i ∈ P.support, monomial i (d (P.coeff i))

theorem cdiff_coeff (P : MvPolynomial σ E) (i : σ →₀ ℕ) :
    (cdiff d P).coeff i = d (P.coeff i) := by
  rw [cdiff,coeff_sum]
  by_cases h : i ∈ P.support
  · simp [coeff_monomial,h]
  have hh := not_not.mp (mt (mem_support_iff.mpr) h)
  simp [coeff_monomial,h,hh]

def coeffMap : MvPolynomial σ E →+ MvPolynomial σ E where
  toFun := cdiff d
  map_zero' := by ext;simp [cdiff_coeff]
  map_add' p q := by
    ext i
    change (cdiff d (p+q)).coeff i = (cdiff d p).coeff i+(cdiff d q).coeff i
    rw [cdiff_coeff,cdiff_coeff,cdiff_coeff]
    exact map_add d (p.coeff i) (q.coeff i)

def shift : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E) :=
  Derivation.mk' (coeffMap d).toIntLinearMap (by
    intro P Q
    change cdiff d (P*Q) = P*cdiff d Q + Q*cdiff d P
    ext i
    change (cdiff d (P*Q)).coeff i = (P*cdiff d Q).coeff i + (Q*cdiff d P).coeff i
    rw [cdiff_coeff,coeff_mul,coeff_mul,mul_comm Q,coeff_mul,map_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      rw [d.leibniz,smul_eq_mul,smul_eq_mul,cdiff_coeff,cdiff_coeff,mul_comm (d _)])

theorem shift_coeff (P : MvPolynomial σ E) (i : σ →₀ ℕ) :
    (shift d P).coeff i = d (P.coeff i) := cdiff_coeff d P i

theorem shift_C (c : E) : shift d (C c : MvPolynomial σ E) = C (d c) := by
  ext i
  rw [shift_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem shift_X (i : σ) : shift d (MvPolynomial.X i) = 0 := by
  ext j
  rw [shift_coeff, coeff_X]
  split_ifs <;> simp

theorem shift_cap (h : WeightCap w n P) : WeightCap w n (shift d P) := by
  refine h.via fun i hi => ?_
  rw [mem_support_iff,shift_coeff] at hi
  exact mem_support_iff.mpr (fun hh => hi (by rw [hh,map_zero]))

variable [Fintype σ] (D : MvPolynomial σ E) (v : σ → MvPolynomial σ E)

def dr : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E) :=
  D • shift d + ∑ i, v i • (pderiv i).restrictScalars ℤ

theorem dr_apply (P : MvPolynomial σ E) :
    dr d D v P = D*shift d P + ∑ i, v i * pderiv i P := by
  simp [dr,smul_eq_mul]

theorem dr_C (c : E) : dr d D v (C c) = D*C (d c) := by
  simp [dr_apply,shift_C]

theorem dr_X (i : σ) : dr d D v (MvPolynomial.X i) = v i := by
  simp [dr_apply,shift_X,pderiv_X,Pi.single_apply,mul_ite]

theorem dr_cap (hD : WeightCap w c D) (hv : ∀ i, WeightCap w (w i+c) (v i))
    (h : WeightCap w n P) : WeightCap w (n+c) (dr d D v P) := by
  rw [dr_apply,mul_comm D]
  refine ((shift_cap d h).mul hD).add (WeightCap.sum fun i _ => ?_)
  rw [mul_comm]
  exact h.pd_mul i (hv i)

theorem dr_eval (x : σ → E) (hx : ∀ i, eval x (v i) = eval x D*d (x i))
    (P : MvPolynomial σ E) :
    eval x (dr d D v P) = eval x D*d (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [dr_C,eval_mul,eval_C,eval_C]
  | add p q hp hq => rw [map_add,eval_add,eval_add,map_add,hp,hq,mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dr_X,eval_add,eval_mul,eval_mul,eval_X,
      hp,eval_mul,eval_X,hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring

end Aster71
end
end

/- AsterTaylor71 -/
section
/-! The derivative on the coefficient field differentiates the translated
polynomial stream in the center variable. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Koala73.Protocol
open scoped Classical
variable {E : Type} [Field E] {d : Derivation ℤ E E} {ι : K →+* E} {u : E}

theorem translate_add (ι : K →+* E) (u : E) (p q : Polynomial K) :
    translate ι u (p+q) = translate ι u p + translate ι u q := by
  rw [translate,Polynomial.map_add,map_add];rfl

theorem translate_const (ι : K →+* E) (u : E) (a : K) :
    translate ι u (C a) = C (ι a) := by rw [translate,Polynomial.map_C,taylor_C]

theorem translate_variable (ι : K →+* E) (u : E) :
    translate ι u Polynomial.X = Polynomial.X+C u := by
  rw [translate,Polynomial.map_X,taylor_X]

theorem mono_next {A : Type} [Field A] (a : A) (n : ℕ) :
    monomial (n+1) a = monomial n a * Polynomial.X := by
  rw [←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]

theorem translated_derivative (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (p : Polynomial K) (i : ℕ) :
    d ((translate ι u p).coeff i) =
      (i+1:E)*(translate ι u p).coeff (i+1) := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q hp hq =>
    rw [translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    induction n generalizing i with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,translate_const]
      cases i <;> simp [hd]
    | succ n ih =>
      rw [mono_next,
        translate_mul,translate_variable,mul_add,coeff_add,coeff_add,coeff_mul_C,
        coeff_mul_C,coeff_mul_X]
      cases i with
      | zero =>
        rw [coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
        simp;ring
      | succ i =>
        rw [coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
        push_cast
        ring

theorem advance (d : Derivation ℤ E E) (a z y : E) (i : ℕ)
    (hi : (i+1:E) ≠ 0) (hd : d z = (i+1:E)*y) :
    (i+1:E)⁻¹ * (a*d (a^i*z) - (i:E)*(d a)*(a^i*z)) = a^(i+1)*y := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
  apply mul_left_cancel₀ hi
  rw [←mul_assoc,mul_inv_cancel₀ hi,one_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ]
    ring

end Aster71
end
end

/- AsterBox71 -/
section
/-! Monomial embeddings for two weights with integral decomposition. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {n a b c l : ℕ}

def inside (S T : σ → ℕ) (a b n : ℕ) (x : σ →₀ ℕ) :=
  Finsupp.weight S x ≤ a*n ∧ Finsupp.weight T x ≤ b*n

structure Box (σ : Type) where
  S : σ → ℕ
  T : σ → ℕ
  a : ℕ
  b : ℕ
  positive : ∀ i, 1 ≤ S i
  first : ∀ i, S i ≤ a
  second : ∀ i, T i ≤ b
  split : ∀ {n x}, inside S T a b (n+1) x →
    ∃ u v, x=u+v ∧ inside S T a b n u ∧ inside S T a b 1 v

namespace Box
variable (p : Box σ)

def mem (n : ℕ) := inside p.S p.T p.a p.b n

abbrev Exps (n : ℕ) := {x : σ →₀ ℕ // p.mem n x}

theorem degree {x : σ →₀ ℕ} (hx : p.mem n x) : x.degree ≤ p.a*n := by
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ hx.1
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (p.positive i)

instance (p : Box σ) (n : ℕ) : Fintype (p.Exps n) := by
  let f : p.Exps n → ↥(Finsupp.degreeLEFinset σ (p.a*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
  exact Fintype.ofInjective f (fun _ _ h => Subtype.ext (congrArg (fun y => (y.1 : σ →₀ ℕ)) h))

def single (i : σ) : p.Exps 1 :=
  ⟨Finsupp.single i 1,by
    rw [mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
    exact ⟨p.first _,p.second _⟩⟩

def chart (E : Type) [Field E] : Embedding E σ (p.Exps 1) where
  tile := aeval (fun a => monomial a.val 1)
  slot := p.single
  unit := by
    intro i
    rw [aeval_X]
    rfl

theorem tile_var (i : p.Exps 1) : (p.chart E).tile (MvPolynomial.X i) = monomial i.val 1 :=
  by simp [chart]

theorem tile_monomial {x : σ →₀ ℕ} (hx : p.mem n x) (c : E) :
    (p.chart E).lifts (monomial x c) n := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
    subst x
    exact ⟨C c,by simp,by rw [monomial_zero'];exact (p.chart E).tile.commutes _⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := p.split hx
    obtain ⟨Q,hQ,e⟩ := ih hu
    refine ⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
      (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
    rw [map_mul,p.tile_var,e,monomial_mul_monomial,mul_one]

theorem lift {R : MvPolynomial σ E} (hS : WeightCap p.S (p.a*n) R)
    (hT : WeightCap p.T (p.b*n) R) :
    (p.chart E).lifts R n := by
  choose Q hQ e using fun x : ↥R.support => p.tile_monomial (n:=n) (x:=x.val)
    ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
  refine ⟨∑ x, Q x,totalDegree_finsetSum_le fun i _ => hQ i,?_⟩
  rw [map_sum]
  simp_rw [e]
  exact (sum_attach R.support (fun x => monomial x (R.coeff x))).trans (as_sum R).symm

theorem power {R : MvPolynomial σ E} (hS : WeightCap p.S (n*a) R)
    (hT : WeightCap p.T (n*b) R) (ha : l*a ≤ p.a) (hb : l*b ≤ p.b) :
    (p.chart E).lifts (R^l) n := by
  exact p.lift ((hS.pow l).mono (by rw [mul_left_comm, mul_comm n];exact Nat.mul_le_mul_right _ ha))
    ((hT.pow l).mono (by rw [mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))

theorem realizes {f : Family} (B : f.Basis) (ι : Koala73.Protocol.K →+* E)
    (u : E) {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
    (ha : l*a ≤ p.a) (hb : l*b ≤ p.b)
    (h₁ : WeightCap p.S a D) (h₂ : WeightCap p.T b D)
    (h₃ : ∀ i < n, WeightCap p.S (i*a+a) (G i))
    (h₄ : ∀ i < n, WeightCap p.T (i*b+b) (G i)) :
    (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l := by
  intro R h hR
  exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
    (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb

end Box
end Aster71
end
end

/- AsterPortion71 -/
section
/-! Packing derivative indices 1,2,3 into bins of capacity divisible by six.
For a graph coordinate with the entire undoubled cost, use doubled bins. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Koala73.Geometry.Halyard71
open scoped Classical

variable {a b c d u v n s t : ℕ}

theorem apportion (h : b+2*c+3*d ≤ 6*(u+v)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6*v ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*u := by
  induction v generalizing b c d with
  | zero => exact ⟨0,0,0,by omega⟩
  | succ v ih =>
    obtain ⟨r,s,t,hr,hs,ht,h₁,h₂⟩ := portion (n:=u+v) (b:=b) (c:=c) (d:=d) h
    obtain ⟨r',s',t',hr',hs',ht',h₁',h₂'⟩ := ih h₂
    exact ⟨r+r',s+s',t+t',by omega⟩

theorem scalar_bin (hs : 6*v ≤ s)
    (h : a+b+c+d ≤ s*(n+1)) (h' : b+2*c+3*d ≤ 6*v*(n+1)) :
    ∃ q r u t : ℕ, q ≤ a ∧ r ≤ b ∧ u ≤ c ∧ t ≤ d ∧
      q+r+u+t ≤ s ∧ r+2*u+3*t ≤ 6*v ∧
      a-q+(b-r)+(c-u)+(d-t) ≤ s*n ∧
      b-r+2*(c-u)+3*(d-t) ≤ 6*v*n := by
  rw [Nat.mul_succ] at h
  rw [mul_assoc,Nat.mul_succ] at h'
  obtain ⟨r,u,t,hr,hu,ht,h₁,h₂⟩ := apportion h'
  rw [←mul_assoc] at h₂
  have hv := Nat.mul_le_mul_right n hs
  exact ⟨min a (s-r-u-t),r,u,t,by omega⟩

theorem graph_bin (hs : v ≤ s)
    (h : a+b+c+s*d ≤ 2*s*(n+1)) (h' : b+2*c+v*d ≤ 2*v*(n+1)) :
    ∃ q r u t : ℕ, q ≤ a ∧ r ≤ b ∧ u ≤ c ∧ t ≤ d ∧
      q+r+u+s*t ≤ 2*s ∧ r+2*u+v*t ≤ 2*v ∧
      a-q+(b-r)+(c-u)+s*(d-t) ≤ 2*s*n ∧
      b-r+2*(c-u)+v*(d-t) ≤ 2*v*n := by
  rw [Nat.mul_succ] at h h'
  by_cases hd : 2 ≤ d
  · refine ⟨0,0,0,2,?_⟩
    have h₁ : s*(d-2)+2*s = s*d := by
      rw [mul_comm 2,←mul_add,Nat.sub_add_cancel hd]
    have h₂ : v*(d-2)+2*v = v*d := by
      rw [mul_comm 2,←mul_add,Nat.sub_add_cancel hd]
    rw [mul_comm s 2,mul_comm v 2]
    omega
  by_cases hn : n = 0
  · subst n
    exact ⟨a,b,c,d,by simpa using (And.intro h h')⟩
  have hr : 2*v*n + s*d ≤ 2*s*n + v*d := by
    have h₁ := Nat.mul_le_mul_left (s-v) (show d ≤ 2*n by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at h₁
    have h₂ : v*d ≤ s*d := Nat.mul_le_mul_right _ hs
    have h₃ : v*(2*n) ≤ s*(2*n) := Nat.mul_le_mul_right _ hs
    rw [mul_left_comm s 2,mul_left_comm v 2] at h₁ h₃
    rw [mul_assoc,mul_assoc]
    omega
  have hvd : v*d ≤ 2*v*n := by
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsd : s*d ≤ 2*s*n := by
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  let u := min c v
  let r := min b (2*v-2*u)
  refine ⟨min a (2*s-r-u),r,u,0,?_⟩
  simp only [mul_zero,Nat.sub_zero]
  unfold r u
  omega

end Aster71
end
end

/- AsterTile71 -/
section
/-! The common four-coordinate exponent charts, including the graph
coordinate whose weights are one full undoubled unit. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry.Halyard71
open scoped Classical

variable {u v s t n : ℕ} {x : Vec}

def four (u : ℕ) : J → ℕ := ![1,1,1,u]
def three (v : ℕ) : J → ℕ := ![0,1,2,v]

theorem four_fee (u : ℕ) (x : Vec) :
    Finsupp.weight (four u) x = x 0+x 1+x 2+u*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,four,smul_eq_mul]
  ring

theorem three_fee (v : ℕ) (x : Vec) :
    Finsupp.weight (three v) x = x 1+2*x 2+v*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,three,smul_eq_mul]
  ring

def can_pack (s t u v : ℕ) : Prop :=
  ∀ {a b c d n : ℕ}, a+b+c+u*d ≤ s*(n+1) → b+2*c+v*d ≤ t*(n+1) →
    ∃ q r j k : ℕ, q ≤ a ∧ r ≤ b ∧ j ≤ c ∧ k ≤ d ∧
      q+r+j+u*k ≤ s ∧ r+2*j+v*k ≤ t ∧
      a-q+(b-r)+(c-j)+u*(d-k) ≤ s*n ∧
      b-r+2*(c-j)+v*(d-k) ≤ t*n

theorem split_fee (h : can_pack s t u v)
    (hx : inside (four u) (three v) s t (n+1) x) :
    ∃ y z, x=y+z ∧ inside (four u) (three v) s t n y ∧
      inside (four u) (three v) s t 1 z := by
  rw [inside,four_fee,three_fee] at hx
  obtain ⟨q,r,j,k,hq,hr,hj,hk,h₁,h₂,h₃,h₄⟩ := h hx.1 hx.2
  refine ⟨vec (x 0-q) (x 1-r) (x 2-j) (x 3-k),vec q r j k,?_,?_,?_⟩
  · ext i
    fin_cases i
    · exact (Nat.sub_add_cancel hq).symm
    · exact (Nat.sub_add_cancel hr).symm
    · exact (Nat.sub_add_cancel hj).symm
    · exact (Nat.sub_add_cancel hk).symm
  · rw [inside,four_fee,three_fee]
    exact ⟨h₃,h₄⟩
  rw [inside,four_fee,three_fee,mul_one,mul_one]
  exact ⟨h₁,h₂⟩

def jetBox (s t u v : ℕ) (h : can_pack s t u v)
    (hu : 0 < u) (hs : u ≤ s) (hv : v ≤ t) (ht : 2 ≤ t) : Box J where
  S := four u
  T := three v
  a := s
  b := t
  positive := by intro i;fin_cases i <;> simp [four] <;> omega
  first := by intro i;fin_cases i <;> simp [four] <;> omega
  second := by intro i;fin_cases i <;> simp [three] <;> omega
  split := split_fee h

def scalarBox (s v : ℕ) (hv : 0 < v) (hs : 6*v ≤ s) :=
  jetBox s (6*v) 1 3 (by
    intro a b c d n h h'
    simp only [one_mul] at h ⊢
    exact scalar_bin hs h h') (by decide) (by omega) (by omega) (by omega)

def graphBox (s v : ℕ) (hv : 0 < v) (hs : v ≤ s) :=
  jetBox (2*s) (2*v) s v (fun h h' => graph_bin hs h h')
    (by omega) (by omega) (by omega) (by omega)

end Aster71
end
end

/- AsterBound71 -/
section
/-! Weighted curve bound for any ambient number of variables. The hypotheses
use only the Taylor recurrence at regular polynomial samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] [Fintype σ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n a c l : ℕ} {r : Rate}
  {T : Finset K} {j : K → σ → E} {B : Box σ}

structure OnCurve (f : Family) (ι : K →+* E) (u : E) (j : K → σ → E)
    (T : Finset K) (B : Box σ) (l n : ℕ)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) : Prop where
  scale : 0 < l
  fresh : ∀ i, nodeAt ι u i ≠ 0
  inside : T ⊆ f.labels
  inj : Set.InjOn j (T : Set K)
  unit : ∀ z ∈ T, eval (j z) D ≠ 0
  motion : ∀ z ∈ T, ∀ i < n, eval (j z) (G i) =
      (eval (j z) D)^i * (translate ι u (f.g z)).coeff i
  first : ∃ a, l*a ≤ B.a ∧ WeightCap B.S a D ∧
    ∀ i < n, WeightCap B.S (i*a+a) (G i)
  second : ∃ c, l*c ≤ B.b ∧ WeightCap B.T c D ∧
    ∀ i < n, WeightCap B.T (i*c+c) (G i)

def leading (B : Box σ) (P : Ideal (MvPolynomial σ E)) :=
  (affineHilbertPolynomial ((B.chart E).pull P)).leadingCoeff

attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.cap (h : OnCurve f ι u j T B l n D G)
    (hr : r.Valid b.d) (hn : 2*r.beta ≤ n)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c)
    (hd : dim (RingHom.ker φ) = 1) :
    Cap (volume (RingHom.ker φ) (T.image j)) 1
      (((r.c:ℚ)*leading B (RingHom.ker φ))/l) := by
  obtain ⟨a,ha,h₁,h₃⟩ := h.first
  obtain ⟨c,hc,h₂,h₄⟩ := h.second
  have H : (B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l :=
    B.realizes b ι u ha hc h₁ h₂ h₃ h₄
  have he := (B.chart E).curve hr hn h.scale h.fresh hφ hD hm H
    (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
  rw [←Finset.image_image,(B.chart E).volume_eq] at he
  exact he

end Aster71
end
end

/- AsterMotion71 -/
section
/-! Denominator-cleared Taylor recurrence from a polynomial vector field. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {d : Derivation ℤ E E}
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}

structure Motion (E σ : Type) [Field E] where
  D : MvPolynomial σ E
  R : MvPolynomial σ E
  v : σ → MvPolynomial σ E
  value : σ

namespace Motion
variable (m : Motion E σ)

def step (d : Derivation ℤ E E) (i : ℕ) (P : MvPolynomial σ E) :=
  C (i+1:E)⁻¹ * (dr d m.D m.v P - C (i:E)*(m.R*P))

def flow (d : Derivation ℤ E E) : ℕ → MvPolynomial σ E
  | 0 => MvPolynomial.X m.value
  | i+1 => m.step d i (flow d i)

structure Small (m : Motion E σ) (w : σ → ℕ) (c : ℕ) : Prop where
  denom : WeightCap w c m.D
  rate : WeightCap w c m.R
  velocity : ∀ i, WeightCap w (w i+c) (m.v i)
  start : w m.value ≤ c

theorem Small.flow {m : Motion E σ} (h : m.Small w c) (d : Derivation ℤ E E) (i : ℕ) :
    WeightCap w (i*c+c) (m.flow d i) := by
  induction i with
  | zero =>
    rw [Motion.flow,zero_mul,zero_add]
    exact (WeightCap.var _).mono h.start
  | succ i ih =>
    rw [Motion.flow,step,Nat.succ_mul]
    apply WeightCap.scal
    refine (dr_cap d _ _ h.denom h.velocity ih).sub ?_
    rw [mul_comm m.R]
    exact (ih.mul h.rate).scal _

structure Regular (m : Motion E σ) (d : Derivation ℤ E E) (x : σ → E) : Prop where
  unit : eval x m.D ≠ 0
  rate : eval x m.R = d (eval x m.D)
  velocity : ∀ i, eval x (m.v i) = eval x m.D*d (x i)

theorem Regular.run {m : Motion E σ} {x : σ → E} (h : m.Regular d x)
    (q : ℕ → E) (h0 : x m.value = q 0)
    (hq : ∀ i, d (q i) = (i+1:E)*q (i+1))
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (i : ℕ) (hi : i < n) :
    eval x (m.flow d i) = (eval x m.D)^i * q i := by
  induction i with
  | zero => rw [flow,eval_X,h0,pow_zero,one_mul]
  | succ i ih =>
    rw [flow,step,eval_mul,eval_C,eval_sub,dr_eval _ _ _ _ h.velocity,eval_mul,eval_C,
      eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
    exact advance d _ _ _ i (hc i hi) (hq i)

variable {f : Family} {ι : K →+* E} {u : E} {j : K → σ → E}
  {T : Finset K} {B : Box σ} {a l : ℕ}

theorem sample_stream (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (z : K) (hz : z ∈ T) (i : ℕ) (hi : i < n) :
    eval (j z) (m.flow d i) =
      (eval (j z) m.D)^i * (translate ι u (f.g z)).coeff i :=
  (h z hz).run (fun i => (translate ι u (f.g z)).coeff i)
    (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi

theorem onCurve (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (ht : T ⊆ f.labels)
    (hj : Set.InjOn j (T : Set K)) (hl : 0 < l)
    (h₁ : m.Small B.S a) (h₂ : m.Small B.T c)
    (ha : l*a ≤ B.a) (hb : l*c ≤ B.b) :
    OnCurve f ι u j T B l n m.D (m.flow d) :=
  ⟨hl,hf,ht,hj,fun z hz => (h z hz).unit,m.sample_stream h h₀ hd hu hc,
    ⟨a,ha,h₁.denom,fun i _ => h₁.flow d i⟩,
    ⟨c,hb,h₂.denom,fun i _ => h₂.flow d i⟩⟩

end Motion
end Aster71
end
end

/- AsterImplicit71 -/
section
/-! On a hypersurface Q with nonzero derivative in one chosen coordinate,
implicit differentiation realizes its Taylor trajectory at weight growth
twice the weight of the partial plus the shift speed. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {w : σ → ℕ} {n t c : ℕ}
  {Q : MvPolynomial σ E} {x : σ → E} {i : σ}

namespace Implicit
variable (d : Derivation ℤ E E) (nextJet : σ → MvPolynomial σ E)
  (Q : MvPolynomial σ E) (i : σ)

def W (j : σ) :=
  pderiv i Q * nextJet j - if j = i then dr d 1 nextJet Q else 0

def delta := dr d (pderiv i Q) (W d nextJet Q i)

def motion (head : σ) : Motion E σ where
  D := pderiv i Q * pderiv i Q
  R := delta d nextJet Q i (pderiv i Q) + delta d nextJet Q i (pderiv i Q)
  v := fun j => pderiv i Q * W d nextJet Q i j
  value := head

theorem delta_formula (P : MvPolynomial σ E) :
    delta d nextJet Q i P = pderiv i Q * dr d 1 nextJet P - dr d 1 nextJet Q * pderiv i P := by
  rw [delta,dr_apply,dr_apply d 1 nextJet P,one_mul,mul_add,mul_sum]
  simp only [W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring

theorem delta_Q : delta d nextJet Q i Q = 0 := by
  rw [delta_formula,mul_comm,sub_self]

theorem weight_W (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (j : σ) :
    WeightCap w (w j+(n-w i+t)) (W d nextJet Q i j) := by
  apply WeightCap.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
  split
  · subst j
    exact (dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
  exact WeightCap.zero

theorem weight_delta (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) {P : MvPolynomial σ E} (hP : WeightCap w c P) :
    WeightCap w (c+(n-w i+t)) (delta d nextJet Q i P) :=
  dr_cap d _ _ ((hQ.pd i).mono (by omega)) (weight_W d nextJet Q i hY hQ) hP

theorem small (head : σ) (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (hh : w head ≤ c) (hc : 2*(n-w i)+t ≤ c) :
    (motion d nextJet Q i head).Small w c := by
  have h := hQ.pd i
  have hk := (weight_delta d nextJet Q i hY hQ h).mono (show _ ≤ c by omega)
  exact ⟨(h.mul h).mono (by omega),hk.add hk,fun j =>
    (h.mul (weight_W d nextJet Q i hY hQ j)).mono (by omega),hh⟩

theorem correction (x : σ → E) (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) :
    eval x (dr d 1 nextJet Q) = (eval x (nextJet i)-d (x i))*eval x (pderiv i Q) := by
  let V : σ → MvPolynomial σ E :=
    fun j => nextJet j - if j=i then C (eval x (nextJet i)-d (x i)) else 0
  have hh (j : σ) : eval x (V j) = eval x (1: MvPolynomial σ E)*d (x j) := by
    by_cases e : j=i
    · simp [V,e]
    simp [V,e,hY j e]
  have h := dr_eval d _ _ x hh Q
  rw [hQ,map_zero,mul_zero,dr_apply] at h
  simp only [V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
  rw [dr_apply]
  rw [←add_sub_assoc,map_sub,eval_mul,eval_C] at h
  exact sub_eq_zero.mp h

theorem regular (head : σ) (x : σ → E)
    (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) (hu : eval x (pderiv i Q) ≠ 0) :
    (motion d nextJet Q i head).Regular d x := by
  have hW (j : σ) : eval x (W d nextJet Q i j) = eval x (pderiv i Q)*d (x j) := by
    by_cases e : j=i
    · subst j
      rw [W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
      ring
    rw [W,if_neg e,sub_zero,eval_mul,hY j e]
  refine ⟨?_,?_,?_⟩
  · simpa only [motion,eval_mul] using mul_ne_zero hu hu
  · simp only [motion,delta,eval_add,dr_eval d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro j
  simp only [motion,eval_mul,hW,mul_assoc]

end Implicit
end Aster71
end
end

/- AsterTrim71 -/
section
/-! A velocity for an implicit equation involving only the lower jets.
Unused coordinates are set to zero internally, and never enter any
coefficient of the Taylor trajectory. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n t c : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i j : Coord}

def active (Q : MvPolynomial Coord E) (i : Coord) : Prop :=
  ∀ j ∈ Q.vars, j ≤ i

def mask (i j : Coord) := if j ≤ i then 0 else 1

def freeze (i : Coord) (x : Coord → E) (j : Coord) := if j ≤ i then x j else 0

def after (i j : Coord) : MvPolynomial Coord E :=
  if h : j < i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0

theorem kept_iff : WeightCap (mask i) 0 Q ↔ active Q i := by
  constructor
  · intro h j hj
    obtain ⟨a,ha,hj⟩ := coord_term hj
    obtain ⟨u,rfl⟩ := lower_term hj
    have hh := h _ ha
    rw [map_add,Finsupp.weight_single,one_smul,mask] at hh
    split at hh <;> omega
  intro h a ha
  rw [Finsupp.weight_eq_sum]
  have he (j : Coord) : a j • mask i j = 0 := by
    by_cases hj : a j = 0
    · simp [hj]
    have h' := h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
    simp [mask,h']
  exact (sum_eq_zero fun j _ => he j).le

theorem kept_value (h : WeightCap (mask i) 0 Q) (x : Coord → E) :
    eval (freeze i x) Q = eval x Q := by
  apply hom_congr_vars _ _ rfl
  · ext a;simp
  intro j hj _
  rw [eval_X,eval_X,freeze,ite_eq_left (kept_iff.mp h j hj)]

theorem active_pd (h : active Q i) : active (pderiv j Q) i :=
  kept_iff.mp ((kept_iff.mpr h).pd j |>.mono (by omega))

theorem mask_after (i j : Coord) : WeightCap (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact WeightCap.zero

theorem small_mask (h : active Q i) :
    (Implicit.motion d (after i) Q i 0).Small (mask i) 0 :=
  Implicit.small _ _ _ _ _ (mask_after i) (kept_iff.mpr h) (by simp [mask]) (by simp)

theorem flow_value (h : active Q i) (d : Derivation ℤ E E) (x : Coord → E) (n : ℕ) :
    eval (freeze i x) ((Implicit.motion d (after i) Q i 0).flow d n) =
    eval x ((Implicit.motion d (after i) Q i 0).flow d n) :=
  kept_value (by simpa using (small_mask (d:=d) h).flow d n) x

def Aligned (d : Derivation ℤ E E) (x : Coord → E) (i : Coord) : Prop :=
  ∀ j : Coord, ∀ h : j < i, d (x j) = x ⟨j.val+1,by omega⟩

theorem Aligned.sub (h : Aligned d x i) (hj : j ≤ i) : Aligned d x j :=
  fun _ h' => h _ (h'.trans_le hj)

theorem Aligned.trimmed (h : Aligned d x i) (j : Coord) (hj : j ≠ i) :
    eval (freeze i x) (after i j) = d (freeze i x j) := by
  unfold after
  split
  · rename_i hj'
    rw [eval_X,freeze,freeze,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj'),
      ite_eq_left hj'.le,h _ hj']
  rw [map_zero,freeze,ite_eq_right (by omega),map_zero]

theorem Aligned.regular (ha : Aligned d x i) (h : active Q i)
    (hQ : eval x Q = 0) (hA : eval x (pderiv i Q) ≠ 0) :
    (Implicit.motion d (after i) Q i 0).Regular d (freeze i x) :=
  Implicit.regular d _ _ _ _ _ ha.trimmed
    ((kept_value (kept_iff.mpr h) _).trans hQ)
    (by rwa [kept_value (kept_iff.mpr (active_pd h))])

end Aster71
end
end

/- AsterPower71 -/
section
/-! Powers remove all rounding from the ratio of the two monomial
weights. The colon calculation is in the original coordinate ring. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

omit [Finite σ] in
theorem colon_span_power (hp : P.IsPrime) (hg : g ∉ P) (n : ℕ) :
    (P ⊔ Ideal.span {g^(n+1)}).colon {g} = P ⊔ Ideal.span {g^n} := by
  ext f
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have h : (f-g^n*a)*g ∈ P := by
      rw [sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
      exact hu
    exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
      _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [add_mul]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
    (Ideal.mem_span_singleton.mpr ⟨a,by rw [pow_succ,mul_right_comm]⟩)

omit [Finite σ] in
theorem span_sup_power (P : Ideal (MvPolynomial σ E)) (g : MvPolynomial σ E) (n : ℕ) :
    P ⊔ Ideal.span {g^(n+1)} ⊔ Ideal.span {g} = P ⊔ Ideal.span {g} := by
  rw [sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]

theorem coeff_power (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P) (n : ℕ) :
    n*coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ coeff B (P ⊔ Ideal.span {g^n}) (d-1) := by
  have he (m : ℕ) : dim (P ⊔ Ideal.span {g^m}) ≤ d-1 :=
    (cut_drop hp (fun h => hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw [hd])
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact coeff_nonneg (he _)
  | succ n ih =>
    have h := coeff_step (B:=B) (he (n+1)) g
    rw [colon_span_power hp hg,span_sup_power] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add_right ih _).trans h

def Allowed (B : Embedding E σ τ) (g : MvPolynomial σ E) (c : ℚ) :=
  ∃ n l : ℕ, 0 < n ∧ B.lifts (g^n) l ∧ (l:ℚ) ≤ n*c

theorem coeff_allowed (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : Allowed B g c) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ c*d*coeff B P d := by
  obtain ⟨n,l,hn,hl,h⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℚ) by positivity)
  have hk := coeff_principal hp hd (g:=g^n) (fun h => hg (hp.mem_of_pow_mem _ h)) hl
  rw [←mul_assoc,←mul_assoc]
  exact (coeff_power hp hd hg n).trans (hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (coeff_nonneg hd.le)))

theorem RateCap.cut (h : RateCap B I T u w (d-1) b) (hb : 0 ≤ b) (hd : 1 < d)
    (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) (hl : Allowed B g c)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) :
    Cap (load P T u (fun z => w z * v z)) d (b*c*coeff B P d) := by
  refine load_cut hv (by omega) (h.bound hb (by omega)
    (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw [he])) le_rfl) ?_
  exact (mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)

end Aster71
end
end

/- AsterIncident71 -/
section
/-! Restriction to incident points, and a single point estimate that
does not assume any unramifiedness of the sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

def incident (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E) :=
  T.filter fun z => u z ∈ zeroLocus E P

omit [Finite σ] in
theorem mem_incident {z : J} :
    z ∈ incident P T u ↔ z ∈ T ∧ u z ∈ zeroLocus E P := mem_filter

omit [Finite σ] in
theorem incident_sub : incident P T u ⊆ T := filter_subset _ _

omit [Finite σ] in
theorem incident_eval {z : J} (h : z ∈ incident P T u) (hg : g ∈ P) :
    eval (u z) g = 0 := by
  rw [←aeval_eq_eval]
  exact (mem_incident.mp h).2 g hg

omit [Finite σ] in
theorem load_incident (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    load P (incident P T u) u w = load P T u w := by
  funext n
  apply sum_subset incident_sub
  intro z hz h
  rw [localSize_off _ _ n (fun h' => h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]

omit [Finite σ] in
theorem load_sub (S : Finset J) (h : S ⊆ T) :
    ∀ n, load P S u w n ≤ load P T u w n := fun _ => sum_le_sum_of_subset h

theorem RateCap.sub (h : RateCap B I T u w d b) {S : Finset J} (hs : S ⊆ T) :
    RateCap B I S u w d b := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl

theorem RateCap.mono (h : RateCap B I T u w d b) (hb : b ≤ c) :
    RateCap B I T u w d c := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))

theorem load_upper (hd : dim P = d) (hb : (∑ z ∈ T, w z:ℕ) ≤ b) :
    Cap (load P T u w) d (b*coeff B P d) := by
  have h := load_hilbert (B.pull P) T (B.image ∘ u) w
  have h' : (affineHilbertPolynomial (B.pull P)).natDegree = d :=
    (B.dimension P).trans hd
  rw [B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
  refine cap_mono h (fun n => ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
  rw [load,load]
  simp only [Function.comp_apply,B.local_eq,le_refl]

theorem load_unit (hd : dim P = d) (hb : (T.card:ℚ) ≤ b) :
    Cap (load P T u (fun _ => 1)) d (b*coeff B P d) :=
  load_upper hd (by simpa using hb)

omit [Finite σ] in
theorem prime_map (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial σ E →+* F), P = RingHom.ker φ := by
  let _ := hp
  let R := MvPolynomial σ E ⧸ P
  let F := FractionRing R
  let ρ := algebraMap R F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
  ext g
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
    Ideal.Quotient.eq_zero_iff_mem]

end Aster71
end
end

end
