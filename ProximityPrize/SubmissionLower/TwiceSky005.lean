-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky004
import Mathlib.Algebra.Polynomial.Basis
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasHorner71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Polynomial Finset
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def RegularFrom (A B : Submodule K L) (g : L) (i j : ℕ) : Prop :=
  ∀ t ≥ j, ∀ x ∈ cell A B (i,t+1), g*x ∈ cell A B (i,t+1) → x ∈ cell A B (i,t)
variable {A B : Submodule K L} {i j : ℕ} {x g : L}
theorem cell_step (hx : x ∈ cell A B (i,j)) (hg : g ∈ B) :
    g*x ∈ cell A B (i,j+1) := by
  have h : g ∈ cell A B (0,1) := by simpa [cell] using hg
  simpa [Nat.add_comm] using cell_mul h hx
theorem cell_up (h : (1:L) ∈ B) (i : ℕ) :
    Monotone fun j => cell A B (i,j) := by
  apply monotone_nat_of_le_succ
  intro j x hx
  simpa only [one_mul] using cell_step hx h
theorem RegularFrom.down (r : RegularFrom A B g i j) (h : (1:L) ∈ B)
    (hx : ∃ k, x ∈ cell A B (i,k)) (hp : g*x ∈ cell A B (i,j+1)) :
    x ∈ cell A B (i,j) := by
  obtain ⟨k,hk⟩ := hx
  induction k with
  | zero => exact cell_up h i (Nat.zero_le _) hk
  | succ k ih =>
    by_cases hj : j ≤ k
    · exact ih (r k hj x hk (cell_up h i (Nat.succ_le_succ hj) hp))
    · exact cell_up h i (show k+1 ≤ j by omega) hk
def polySum (g : L) (f : ℕ → L) (n : ℕ) : L := ∑ a ∈ range (n+1), g^a * f a
theorem polySum_succ (g : L) (f : ℕ → L) (n : ℕ) :
    polySum g f (n+1) = f 0 + g * polySum g (fun a => f (a+1)) n := by
  rw [polySum,polySum,sum_range_succ', Finset.mul_sum]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc,add_comm]
theorem sum_cell (h : (1:L) ∈ B) (hg : g ∈ B)
    {f : ℕ → L} (hf : ∀ a, f a ∈ cell A B (i,j)) (n : ℕ) :
    polySum g f n ∈ cell A B (i,j+n) := by
  induction n generalizing f with
  | zero => simpa [polySum] using hf 0
  | succ n ih =>
    rw [polySum_succ, ← Nat.add_assoc]
    apply Submodule.add_mem
    · exact cell_up h i (by omega) (hf 0)
    · exact cell_step (ih (fun a => hf (a+1))) hg
theorem RegularFrom.last (r : RegularFrom A B g i j)
    (h : (1:L) ∈ B) (hg : g ∈ B)
    {f : ℕ → L} (hf : ∀ a, f a ∈ cell A B (i,j+1))
    (n : ℕ) (hs : polySum g f n ∈ cell A B (i,j)) :
    f n ∈ cell A B (i,j) := by
  induction n generalizing f with
  | zero => simpa [polySum] using hs
  | succ n ih =>
    refine ih (fun a => hf (a+1)) (r.down h ⟨_,sum_cell h hg (fun a => hf (a+1)) n⟩ ?_)
    rw [polySum_succ] at hs
    simpa only [add_sub_cancel_left] using (cell A B (i,j+1)).sub_mem
      (cell_up h i (Nat.le_succ j) hs) (hf 0)
end Atlas71
end
end

/- AtlasFree71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Polynomial Finset Module
open scoped IntermediateField.algebraAdjoinAdjoin
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
variable {A B W : Submodule K L} {i j : ℕ} {g : L}
theorem expand_sum (s : Finset ι) (p : ι → K[X]) (v : ι → L) (n : ℕ)
    (h : ∀ u ∈ s, (p u).natDegree ≤ n) :
    ∑ u ∈ s, aeval g (p u) * v u =
      polySum g (fun a => ∑ u ∈ s, (p u).coeff a • v u) n := by
  unfold polySum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (n+1))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [aeval_eq_sum_range' (show (p u).natDegree < n+1 by specialize h u hu; omega),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mul_assoc,mul_smul_comm]
theorem RegularFrom.independent (r : RegularFrom A B g i j)
    (h : (1:L) ∈ B) (hg : g ∈ B)
    (hs : W ≤ cell A B (i,j+1)) (hd : Disjoint (cell A B (i,j)) W)
    {v : ι → L} (hv : ∀ u, v u ∈ W) (hl : LinearIndependent K v) :
    LinearIndependent (IntermediateField.adjoin K {g}) v := by
  classical
  apply LinearIndependent.localization _ (nonZeroDivisors (Algebra.adjoin K {g}))
  rw [linearIndependent_iff']
  intro s f sum0 u hu
  have rep (a : ι) : ∃ p : K[X], aeval g p = (f a : L) := by
    change (f a : L) ∈ (aeval (R:=K) g).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (f a).property
  choose p hp using rep
  by_contra he
  let t := s.filter fun a => p a ≠ 0
  have hmem : u ∈ t := by
    refine mem_filter.mpr ⟨hu,fun h0 => he (Subtype.ext ?_)⟩
    rw [← hp, h0, map_zero]
    rfl
  obtain ⟨w,hw,maxw⟩ := t.exists_max_image (fun a => (p a).natDegree) ⟨u,hmem⟩
  let n := (p w).natDegree
  have hle (a) (ha : a ∈ s) : (p a).natDegree ≤ n := by
    by_cases hz : p a = 0
    · simp [hz]
    exact maxw a (mem_filter.mpr ⟨ha,hz⟩)
  let c := fun a => ∑ k ∈ s, (p k).coeff a • v k
  have hc (a) : c a ∈ W := W.sum_mem fun k _ => W.smul_mem _ (hv k)
  have eq : polySum g c n = 0 := by
    unfold c
    rw [← expand_sum _ _ _ _ hle]
    simp only [hp]
    exact sum0
  have h0 : c n ∈ cell A B (i,j) := r.last h hg (fun a => hs (hc a)) n
    (by rw [eq]; exact Submodule.zero_mem _)
  have hz : c n = 0 := (Submodule.disjoint_def.mp hd) _ h0 (hc n)
  have hw0 := linearIndependent_iff'.mp hl s (fun k => (p k).coeff n) hz w (mem_filter.mp hw).1
  exact (mem_filter.mp hw).2 (leadingCoeff_eq_zero.mp hw0)
theorem trans_powers (h : Transcendental K g) :
    LinearIndependent K (fun n : ℕ => g^n) := by
  let ev : Polynomial K →ₗ[K] L := (aeval g).toLinearMap
  have inj : Function.Injective ev := transcendental_iff_injective.mp h
  have hl := (basisMonomials K).linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr inj)
  simpa [Function.comp_def, monomial_one_right_eq_X_pow, ev] using hl
theorem stable_quotient {V D : Submodule K L} [Module.Finite K V]
    (h : Transcendental K g) (hs : ∀ x ∈ D, g*x ∈ D)
    (hv : ∀ x ∈ V, g*x ∈ V ⊔ D)
    (hd : ∀ a ∈ IntermediateField.adjoin K {g}, ∀ x ∈ D, a*x ∈ D) :
    V ≤ D := by
  classical
  intro x hx
  by_contra hn
  have rep (n : ℕ) : ∃ y ∈ V, g^n * x - y ∈ D := by
    induction n with
    | zero => exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ih
      obtain ⟨z,hz,d,hd',eq⟩ := Submodule.mem_sup.mp (hv y hy)
      refine ⟨z,hz,?_⟩
      have ht := D.add_mem (hs _ he) hd'
      rwa [mul_sub,← eq, ← mul_assoc, ← pow_succ',sub_add_eq_sub_sub,
        sub_add_cancel] at ht
  choose y hy hr using rep
  have hl : LinearIndependent K y := by
    rw [linearIndependent_iff']
    intro s c h0 u hu
    let a := ∑ n ∈ s, c n • g^n
    have ha : a ∈ IntermediateField.adjoin K {g} := by
      apply IntermediateField.sum_mem
      intro n _
      rw [Algebra.smul_def]
      exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
        (pow_mem (show g ∈ IntermediateField.adjoin K {g} from IntermediateField.subset_adjoin K _ (Set.mem_singleton g)) n)
    have hm : ∑ n ∈ s, c n • (g^n * x - y n) ∈ D :=
      D.sum_mem fun n _ => D.smul_mem _ (hr n)
    simp only [smul_sub,sum_sub_distrib,h0,sub_zero,← smul_mul_assoc,← sum_mul] at hm
    have hz : a = 0 := by
      by_contra ha0
      have h' := hd _ (IntermediateField.inv_mem _ ha) (a*x) hm
      rw [← mul_assoc,inv_mul_cancel₀ ha0,one_mul] at h'
      exact hn h'
    exact linearIndependent_iff'.mp (trans_powers h) s c hz _ hu
  exact Infinite.not_finite (hl.codRestrict V hy).finite
theorem difference {g : L} (r : RegularFrom A B g i j)
    (ht : Transcendental K g) (h : (1:L) ∈ B) (hg : g ∈ B)
    [Module.Finite K (cell A B (i,j))] [Module.Finite K (cell A B (i,j+1))] :
    finrank (IntermediateField.adjoin K {g})
        (Submodule.span (IntermediateField.adjoin K {g}) (cell A B (i,j+1) : Set L)) +
      finrank K (cell A B (i,j)) = finrank K (cell A B (i,j+1)) := by
  let E := IntermediateField.adjoin K {g}
  let V := cell A B (i,j)
  let T := cell A B (i,j+1)
  have sub : V ≤ T := cell_up h i (Nat.le_succ j)
  obtain ⟨C,dis,eq⟩ := IsModularLattice.exists_disjoint_and_sup_eq sub
  have sub' : C ≤ T := le_sup_right.trans eq.le
  let D := Submodule.span E (C : Set L)
  have hc : C ≤ D.restrictScalars K := fun _ hx => Submodule.subset_span hx
  have hd : ∀ a ∈ E, ∀ x ∈ D.restrictScalars K, a*x ∈ D.restrictScalars K :=
    fun a ha _ hx => D.smul_mem (⟨a,ha⟩ : E) hx
  have hv : V ≤ D.restrictScalars K := by
    apply stable_quotient ht (hd g (IntermediateField.subset_adjoin _ _ (by simp))) _ hd
    intro x hx
    have h' : g*x ∈ V ⊔ C := eq.symm ▸ cell_step hx hg
    exact (sup_le_sup_left hc V) h'
  have eqD : Submodule.span E (T : Set L) = D := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      exact show T ≤ D.restrictScalars K from eq.ge.trans (sup_le hv hc)
    · exact Submodule.span_mono sub'
  have dim : finrank E D = finrank K C := by
    apply Submodule.finrank_span_eq_finrank_of_linearIndepOn
    intro s hs hl
    exact r.independent h hg sub' dis (fun a : s => hs a.property) hl
  have : Module.Finite K C := Submodule.finiteDimensional_of_le sub'
  have hj := Submodule.finrank_sup_add_finrank_inf_eq V C
  rw [eq, dis.eq_bot,finrank_bot] at hj
  change finrank E (Submodule.span E (T : Set L)) + finrank K V = finrank K T
  rw [eqD,dim]
  omega
end Atlas71
end
end

/- AtlasPivot71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Polynomial Finset Module
open scoped IntermediateField.algebraAdjoinAdjoin
attribute [local instance] Polynomial.algebra
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
variable {g : L}
theorem polynomial_smul (p : K[X]) (f : L[X]) :
    p • f = p.map (algebraMap K L) * f := rfl
theorem independent_C {v : ι → L} (hl : LinearIndependent K v) :
    LinearIndependent K[X] (fun i => C (v i)) := by
  rw [linearIndependent_iff']
  intro s p h i hi
  ext n
  have hc := congrArg (fun f : L[X] => f.coeff n) h
  simp only [finsetSum_coeff,polynomial_smul, coeff_mul_C,coeff_map, coeff_zero,
    ← Algebra.smul_def] at hc
  rw [coeff_zero]
  exact linearIndependent_iff'.mp hl s (fun i => (p i).coeff n) hc i hi
theorem dependent_eval {f : ι → L[X]} {T : Set ι}
    (hd : ¬LinearIndepOn (IntermediateField.adjoin K {g}) (fun i => (f i).eval g) T) :
    ∃ (s : Finset ι) (p : ι → K[X]) (u : ι), u ∈ s ∧ u ∈ T ∧ p u ≠ 0 ∧
      (∑ i ∈ s, p i • f i).eval g = 0 := by
  classical
  have hn : ¬LinearIndepOn (Algebra.adjoin K {g}) (fun i => (f i).eval g) T :=
    fun h => hd (LinearIndependent.localization _ (nonZeroDivisors (Algebra.adjoin K {g})) h)
  rw [linearIndepOn_iff'] at hn
  push Not at hn
  obtain ⟨s,c,hs,h0,u,hu,hn⟩ := hn
  have rep (a : ι) : ∃ p : K[X], aeval g p = (c a : L) := by
    change (c a : L) ∈ (aeval (R:=K) g).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (c a).property
  choose p hp using rep
  refine ⟨s,p,u,hu,hs hu,fun h => hn (Subtype.ext ?_),?_⟩
  · rw [← hp,h,map_zero]; rfl
  · simp only [eval_finsetSum,polynomial_smul,eval_mul,eval_map_algebraMap,hp]
    exact h0
theorem update_independent {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] {f : ι → M} (hl : LinearIndependent R f)
    (s : Finset ι) (p : ι → R) (u : ι) (hu : u ∈ s) (hp : p u ≠ 0) :
    LinearIndependent R (Function.update f u (∑ i ∈ s, p i • f i)) := by
  classical
  let l : ι →₀ R := Finsupp.onFinset s (fun i => if i ∈ s then p i else 0)
    (by intro i hi; by_contra h; simp [h] at hi)
  refine hl.update u _ ⟨1,one_mem _,l,?_,?_⟩
  · simpa [l,mem_nonZeroDivisors_iff,hu] using hp
  · have hs : l ∈ Finsupp.supported R R (s : Set ι) := by
      intro i hi
      by_contra hn
      have := Finsupp.mem_support_iff.mp hi
      simp [l,show i ∉ s from hn] at this
    rw [one_smul,Finsupp.linearCombination_apply_of_mem_supported _ hs]
    apply Finset.sum_congr rfl
    intro i hi
    simp [l,hi]
def live [Fintype ι] (g : L) (f : ι → L[X]) : Finset ι := by
  classical
  exact univ.filter fun i => (f i).eval g ≠ 0
theorem mem_live [Fintype ι] (g : L) (f : ι → L[X]) (i : ι) :
    i ∈ live g f ↔ (f i).eval g ≠ 0 := by
  classical
  simp [live]
theorem reduce [Fintype ι] (g : L) (W : Submodule K[X] L[X])
    {f : ι → L[X]} (hf : ∀ i, f i ∈ W) (hl : LinearIndependent K[X] f) :
    ∃ p : ι → L[X], (∀ i, p i ∈ W) ∧ LinearIndependent K[X] p ∧
      LinearIndepOn (IntermediateField.adjoin K {g}) (fun i => (p i).eval g)
        (live g p : Set ι) := by
  classical
  let P := fun n : ℕ => ∃ p : ι → L[X], (∀ i, p i ∈ W) ∧ LinearIndependent K[X] p ∧
      (live g p).card = n
  have ex : ∃ n, P n := ⟨_,f,hf,hl,rfl⟩
  obtain ⟨p,hp,ind,hc⟩ := Nat.find_spec ex
  refine ⟨p,hp,ind,?_⟩
  by_contra hn
  obtain ⟨s,c,u,hu,hu',hn,h0⟩ := dependent_eval hn
  let q := Function.update p u (∑ i ∈ s, c i • p i)
  have hq : ∀ i, q i ∈ W := by
    intro i
    by_cases he : i = u
    · subst i
      rw [show q u = _ from Function.update_self _ _ _]
      exact W.sum_mem fun i _ => W.smul_mem _ (hp i)
    · simpa [q,he] using hp i
  have hi : LinearIndependent K[X] q := update_independent ind s c u hu hn
  have ss : live g q ⊂ live g p := by
    have hnu : u ∉ live g q := by simp [mem_live,q,h0]
    refine ⟨?_,fun h => hnu (h hu')⟩
    intro i hi
    have he : i ≠ u := by rintro rfl; contradiction
    simpa [mem_live,q,he] using hi
  have small := Finset.card_lt_card ss
  rw [hc] at small
  exact Nat.find_min ex small ⟨q,hq,hi,rfl⟩
end Atlas71
end
end

/- AtlasSpan71 -/
section
set_option maxHeartbeats 1250000
namespace Atlas71
open Module Submodule
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem scale_rank (W : Submodule K L) {c : L} (hc : c ≠ 0) :
    finrank K (W.map (LinearMap.mulLeft K c)) = finrank K W := by
  have hi : Function.Injective (LinearMap.mulLeft K c) := fun _ _ h => mul_left_cancel₀ hc h
  exact (Submodule.equivMapOfInjective _ hi _).symm.finrank_eq
def ConstantBound (K L : Type*) [Field K] [Field L] [Algebra K L] (e : ℕ) : Prop :=
  ∀ (T : Submodule K L), Module.Finite K T →
    (∀ x ∈ T, IsIntegral K x) → finrank K T ≤ e
theorem product_bound {e : ℕ} (hc : ConstantBound K L e)
    (U V «Z» : Submodule K L) [Module.Finite K U] [Module.Finite K V] [Module.Finite K «Z»]
    (hu : U ≠ ⊥) (hv : V ≠ ⊥) (prod : ∀ x ∈ U, ∀ y ∈ V, x*y ∈ «Z») :
    finrank K U + finrank K V ≤ finrank K «Z» + e := by
  classical
  obtain ⟨v,hvV,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  by_cases st : ∀ x ∈ U, ∀ y ∈ V, (v⁻¹ * y) * x ∈ U
  · have bound : finrank K V ≤ e := by
      rw [← scale_rank V (inv_ne_zero hv0)]
      apply hc _ (by infer_instance)
      rintro _ ⟨y,hy,rfl⟩
      exact isIntegral_of_smul_mem_submodule U hu
        (Module.Finite.iff_fg.mp inferInstance) _ (fun x hx => st x hx y hy)
    have sub : U.map (LinearMap.mulLeft K v) ≤ «Z» := by
      rintro _ ⟨x,hx,rfl⟩
      change v*x ∈ «Z»
      rw [mul_comm]
      exact prod x hx v hvV
    have le := Submodule.finrank_mono sub
    rw [scale_rank U hv0] at le
    exact Nat.add_le_add le bound
  push Not at st
  obtain ⟨x,hx,y,hy,hn⟩ := st
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  let c := x*v⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hv0)
  let W := V.map (LinearMap.mulLeft K c)
  have hw : x ∈ W := ⟨v,hvV,by
    change x*v⁻¹*v=x
    rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]⟩
  have strict : U ⊓ W < W := by
    refine lt_iff_le_not_ge.mpr ⟨inf_le_right, ?_⟩
    intro h
    have hm : c*y ∈ W := ⟨y,hy,rfl⟩
    apply hn
    rw [mul_comm _ x, ← mul_assoc]
    exact (h hm).1
  have hu' : U ⊔ W ≠ ⊥ := by
    intro h
    exact hu (le_antisymm (le_sup_left.trans h.le) bot_le)
  have hv' : U ⊓ W ≠ ⊥ := by
    intro h
    have hmem : x ∈ U ⊓ W := ⟨hx,hw⟩
    rw [h] at hmem
    exact hx0 hmem
  have prod' : ∀ u ∈ U ⊔ W, ∀ z ∈ U ⊓ W, u*z ∈ «Z».map (LinearMap.mulLeft K c) := by
    rintro u hu z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨d,hd,hdb⟩ := hb
    obtain ⟨f,hf,hfz⟩ := hz.2
    change c*d = b at hdb
    change c*f = z at hfz
    refine ⟨a*f+z*d,«Z».add_mem (prod a ha f hf) (prod z hz.1 d hd),?_⟩
    change c*(a*f+z*d) = (a+b)*z
    rw [← hdb, ← hfz]
    ring
  have ih := product_bound hc (U ⊔ W) (U ⊓ W) («Z».map (LinearMap.mulLeft K c)) hu' hv' prod'
  rw [Submodule.finrank_sup_add_finrank_inf_eq, scale_rank «Z» hc0] at ih
  change finrank K U + finrank K (V.map (LinearMap.mulLeft K c)) ≤ _ at ih
  rwa [scale_rank V hc0] at ih
termination_by finrank K V
decreasing_by
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  exact lt.trans_eq (scale_rank V hc0)
end Atlas71
end

/- AtlasConstants71 -/
section
set_option maxHeartbeats 1250000
namespace Atlas71
open Module Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem pow_independent {x : L} (hx : Transcendental K x) (m : ℕ) :
    LinearIndependent (integralClosure K L) (fun i : Fin m => x ^ (i : ℕ)) := by
  let S := integralClosure K L
  let ev : Polynomial S →ₗ[S] L := (aeval x).toLinearMap
  have inj : Function.Injective ev := transcendental_iff_injective.mp hx.integralClosure
  have h := (basisMonomials S).linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr inj)
  have h' := h.comp (fun i : Fin m => (i : ℕ)) Fin.val_injective
  simpa [Function.comp_def, monomial_one_right_eq_X_pow, ev, S] using h'
theorem constants_rank {x : L} (hx : Transcendental K x)
    (T «Z» : Submodule K L) [Module.Finite K T] [Module.Finite K «Z»]
    (integral : ∀ t ∈ T, IsIntegral K t) (m : ℕ)
    (hZ : ∀ i < m, ∀ t ∈ T, t*x^i ∈ «Z») :
    m * finrank K T ≤ finrank K «Z» := by
  let f : (Fin m → T) →ₗ[K] L :=
    { toFun := fun g => ∑ i, (g i : L) * x ^ (i : ℕ)
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum] }
  have sub (g : Fin m → T) : f g ∈ «Z» := by
    change (∑ i, (g i : L) * x ^ (i : ℕ)) ∈ «Z»
    exact «Z».sum_mem (fun i _ => hZ _ i.isLt _ (g i).property)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro g hg
    let u : Fin m → integralClosure K L :=
      fun i => ⟨(g i : L), integral _ (g i).property⟩
    have h0 := Fintype.linearIndependent_iff.mp (pow_independent hx m) u hg
    funext i
    apply Subtype.ext
    exact congrArg (fun z : integralClosure K L => (z : L)) (h0 i)
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := f.codRestrict «Z» sub) (by
      intro g g' h
      exact inj (congrArg Subtype.val h))
  simpa [Module.finrank_pi_fintype] using h
theorem constantBound_of_growth {x : L} (hx : Transcendental K x) {e : ℕ}
    (growth : ∀ T : Submodule K L, Module.Finite K T → ∃ b : ℕ,
      ∀ m : ℕ, ∃ «Z» : Submodule K L, Module.Finite K «Z» ∧ finrank K «Z» ≤ e*m+b ∧
        ∀ i < m, ∀ t ∈ T, t*x^i ∈ «Z») :
    ConstantBound K L e := by
  intro T ft hi
  obtain ⟨b,H⟩ := growth T ft
  obtain ⟨«Z»,fz,hz,pr⟩ := H (b+1)
  have h := (constants_rank hx T «Z» hi _ pr).trans hz
  by_contra! hh
  nlinarith [Nat.mul_le_mul_left (b+1) hh]
end Atlas71
end

/- AtlasSurface71 -/
section
set_option maxHeartbeats 1250000
namespace Atlas71
open Module Finset
theorem drop_square (u t y d : ℕ) (h : d ≤ u - y) :
    2 * t * d + (u + t - (y+t))^2 ≤ (u+t-y)^2 := by
  rw [Nat.add_sub_add_right]
  by_cases hy : y ≤ u
  · rw [show u+t-y = u-y+t by omega]
    nlinarith [Nat.mul_le_mul_left (2*t) h]
  · rw [Nat.sub_eq_zero_of_le (by omega)] at h ⊢
    simp [show d = 0 by omega]
theorem layer_square (u t n : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < n, f i ≤ u - i*t) :
    2 * t * (∑ i ∈ range n, f i) + (u + t - n*t)^2 ≤ (u+t)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hp := drop_square u t (n*t) (f n) (h _ (Nat.lt_succ_self n))
    rw [sum_range_succ, mul_add, Nat.succ_mul n]
    omega
theorem leading_compare (r s t b c k : ℕ)
    (h : ∀ m ≥ k, r*m^2*t ≤ (m*s+b)^2 + t*c*(m+1)) : r*t ≤ s^2 := by
  let u := 2*s*b + t*c
  let v := b^2 + t*c
  let m := k + u + v + 1
  have hm : k ≤ m := by unfold m; omega
  have ht : u*m + v < m^2 := by
    have hm1 : 1 ≤ m := by unfold m; omega
    have h1 : (u+v+1)*m ≤ m*m := Nat.mul_le_mul_right _ (by unfold m; omega)
    nlinarith [Nat.mul_le_mul_left v hm1]
  by_contra! hrt
  have h2 : (s^2+1)*m^2 ≤ (r*t)*m^2 :=
    Nat.mul_le_mul_right _ hrt
  unfold u v at ht
  nlinarith [h m hm]
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def LayerTest (U : Submodule K L) (p q : ℕ) : Prop :=
  ∃ V «Z» : Submodule K L, Module.Finite K V ∧ Module.Finite K «Z» ∧ V ≠ ⊥ ∧
    (∀ x ∈ U, ∀ y ∈ V, x*y ∈ «Z») ∧
    finrank K «Z» + q ≤ finrank K V + p
theorem layer_bound {e p q : ℕ} (hc : ConstantBound K L e)
    (U : Submodule K L) [Module.Finite K U] (ht : LayerTest U p q) :
    finrank K U ≤ p+e-q := by
  by_cases h : U = ⊥
  · rw [h, finrank_bot]; exact Nat.zero_le _
  obtain ⟨V,«Z»,hv,hz,hv',prod,delta⟩ := ht
  have h' := product_bound hc U V «Z» h hv' prod
  omega
theorem surface_index {r s t e b m₀ : ℕ} (hc : ConstantBound K L e)
    (hs : ∀ m ≥ m₀, ∃ (n : ℕ) (U : ℕ → Submodule K L),
      (∀ i < n, Module.Finite K (U i)) ∧
      (∀ i < n, U i ≠ ⊥ → LayerTest (U i) (m*s) (i*t)) ∧
      r*m^2 ≤ 2*(∑ i ∈ range n, finrank K (U i)) + b*(m+1)) :
    r*t ≤ s^2 := by
  apply leading_compare r s t (e+t) b m₀
  intro m hm
  obtain ⟨n,U,finite,test,h⟩ := hs m hm
  have aux : ∀ i < n, finrank K (U i) ≤ m*s+e - i*t := by
    intro i hi
    by_cases h0 : U i = ⊥
    · rw [h0, finrank_bot]; exact Nat.zero_le _
    have := finite i hi
    exact layer_bound hc _ (test i hi h0)
  have hb := layer_square (m*s+e) t n (fun i => finrank K (U i)) aux
  rw [Nat.add_assoc (m*s) e t] at hb
  have hm' := Nat.mul_le_mul_right t h
  nlinarith
end Atlas71
end

/- AtlasOrders71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Polynomial Finset Module
attribute [local instance] Polynomial.algebra
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
def line (W : Submodule K L) : Submodule K[X] L[X] where
  carrier := {p | ∀ n, p.coeff n ∈ W}
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]
    exact W.add_mem (hp n) (hq n)
  zero_mem' := by simp
  smul_mem' := by
    intro p q hq n
    rw [polynomial_smul,coeff_mul]
    apply Submodule.sum_mem
    intro a _
    rw [coeff_map,← Algebra.smul_def]
    exact W.smul_mem _ (hq _)
def orders (W : Submodule K L) (g : L) (i : ℕ) : Submodule K[X] L[X] :=
  (line W).comap (LinearMap.mulLeft K[X] ((Polynomial.X - C g)^i))
def leading (W : Submodule K L) (g : L) (i : ℕ) :
    Submodule (IntermediateField.adjoin K {g}) L :=
  Submodule.span _ (eval g '' (orders W g i : Set L[X]))
variable {W : Submodule K L} {i : ℕ} {g : L} {p : L[X]}
theorem eval_leading (hp : p ∈ orders W g i) : p.eval g ∈ leading W g i :=
  Submodule.subset_span ⟨p,hp,rfl⟩
theorem C_in_orders {x : L} (hx : x ∈ W) (g : L) : C x ∈ orders W g 0 := by
  change (Polynomial.X-C g)^0*C x ∈ line W
  rw [pow_zero,one_mul]
  intro n
  rw [coeff_C]
  split <;> simp [hx]
theorem mem_orders_succ : p ∈ orders W g (i+1) ↔ (Polynomial.X-C g)*p ∈ orders W g i := by
  change (Polynomial.X-C g)^(i+1)*p ∈ line W ↔ (Polynomial.X-C g)^i*((Polynomial.X-C g)*p) ∈ line W
  rw [pow_succ,mul_assoc]
theorem order_finite {n : ℕ} (h : ∀ i ≥ n, leading W g i = ⊥)
    (hi : n ≤ i) (hp : p ∈ orders W g i) : p = 0 := by
  by_contra hn
  obtain ⟨q,eq,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hn g
  have hx : q ∈ orders W g (i+rootMultiplicity g p) := by
    change (Polynomial.X-C g)^(i+rootMultiplicity g p)*q ∈ line W
    rw [pow_add,mul_assoc,← eq]
    exact hp
  have he := eval_leading hx
  rw [h _ (by omega),Submodule.mem_bot] at he
  exact hq (dvd_iff_isRoot.mpr he)
theorem order_step [Fintype ι] {f : ι → L[X]} (hf : ∀ a, f a ∈ orders W g i)
    (hl : LinearIndependent K[X] f)
    [Module.Finite (IntermediateField.adjoin K {g}) (leading W g i)] :
    ∃ (s : Finset ι) (q : s → L[X]),
      (∀ a, q a ∈ orders W g (i+1)) ∧ LinearIndependent K[X] q ∧
      Fintype.card ι ≤ finrank (IntermediateField.adjoin K {g}) (leading W g i) + s.card := by
  classical
  obtain ⟨p,hp,hind,hres⟩ := reduce g _ hf hl
  let T := live g p
  let s := Tᶜ
  have hz (a : s) : (Polynomial.X-C g) ∣ p a := by
    apply dvd_iff_isRoot.mpr
    have h0 : a.val ∉ live g p := mem_compl.mp a.property
    rw [mem_live,not_not] at h0
    exact h0
  choose q hq using hz
  refine ⟨s,q,?_,?_,?_⟩
  · intro a
    rw [mem_orders_succ,← hq]
    exact hp _
  · apply LinearIndependent.of_comp (LinearMap.mulLeft K[X] (Polynomial.X-C g))
    have heq : LinearMap.mulLeft K[X] (Polynomial.X-C g) ∘ q = p ∘ (fun a : s => a.val) := by
      funext a
      exact (hq a).symm
    rw [heq]
    exact hind.comp _ Subtype.val_injective
  · have hli := hres.linearIndependent.codRestrict (leading W g i)
      (fun a => eval_leading (hp _))
    have hm := hli.fintype_card_le_finrank
    change Fintype.card ↥T ≤ _ at hm
    rw [Fintype.card_coe] at hm
    unfold s
    rw [card_compl]
    exact (show Fintype.card ι ≤ T.card + (Fintype.card ι - T.card) by omega).trans (Nat.add_le_add_right hm _)
theorem sum_orders (g : L) {W : Submodule K L} [Module.Finite K W] (n : ℕ)
    (finite : ∀ i, Module.Finite (IntermediateField.adjoin K {g}) (leading W g i))
    (stop : ∀ i ≥ n, leading W g i = ⊥) :
    finrank K W ≤ ∑ i ∈ range n, finrank (IntermediateField.adjoin K {g}) (leading W g i) := by
  classical
  let R := fun j => finrank (IntermediateField.adjoin K {g}) (leading W g j)
  have aux (k : ℕ) : ∀ i : ℕ, i + k = n → ∀ {α : Type} [Fintype α] {f : α → L[X]},
      (∀ a, f a ∈ orders W g i) → LinearIndependent K[X] f →
      (∑ j ∈ range i, R j) + Fintype.card α ≤ ∑ j ∈ range n, R j := by
    induction k with
    | zero =>
      intro i hi α _ f hf hl
      have empty : IsEmpty α := ⟨fun a => hl.ne_zero a (order_finite stop (by omega) (hf a))⟩
      simp [show i = n by omega]
    | succ k ih =>
      intro i hi α _ f hf hl
      have := finite i
      obtain ⟨s,q,hq,li,le⟩ := order_step hf hl
      have step := ih (i+1) (by omega) hq li
      rw [sum_range_succ,Fintype.card_coe] at step
      change Fintype.card α ≤ R i + s.card at le
      omega
  let b := Module.finBasis K W
  have hl : LinearIndependent K (fun a => (b a : L)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  have first := aux n 0 (by simp) (fun a => C_in_orders (b a).property g) (independent_C hl)
  simpa [R] using first
end Atlas71
end
end

/- AtlasDivision71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Polynomial Finset Module
attribute [local instance] Polynomial.algebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {A B W : Submodule K L} {g : L} {i j : ℕ} {p : L[X]}
theorem coeff_closure (P : L → Prop) (h0 : P 0)
    (h : ∀ a b, a-b ∈ W → P b → P a) (hg : ∀ b, P b → P (g*b))
    (hp : (Polynomial.X-C g)*p ∈ line W) (n : ℕ) : P (p.coeff n) := by
  have step (k : ℕ) : P (p.coeff (k+1)) → P (p.coeff k) := by
    intro hk
    have ht := hp (k+1)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at ht
    exact h _ _ ht (hg _ hk)
  suffices ∀ m k, p.natDegree < k+m → P (p.coeff k) from this (p.natDegree+1) n (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact h0
  | succ m ih =>
    intro k hk
    exact step k (ih _ (by omega))
theorem RegularFrom.divide (r : RegularFrom A B g i j) (h : (1:L) ∈ B) (hg : g ∈ B)
    (hp : (Polynomial.X-C g)*p ∈ line (cell A B (i,j+1))) :
    p ∈ line (cell A B (i,j)) := by
  have ex (n : ℕ) : ∃ k, p.coeff n ∈ cell A B (i,k) := by
    refine coeff_closure (fun x => ∃ k, x ∈ cell A B (i,k))
      ⟨0,Submodule.zero_mem _⟩ ?_ ?_ hp n
    · rintro a b ha ⟨k,hb⟩
      refine ⟨max (j+1) k,?_⟩
      rw [← sub_add_cancel a b]
      exact Submodule.add_mem _ (cell_up h i (le_max_left _ _) ha)
        (cell_up h i (le_max_right _ _) hb)
    · rintro b ⟨k,hb⟩
      exact ⟨k+1,cell_step hb hg⟩
  intro n
  induction n with
  | zero =>
    apply r.down h (ex 0)
    have ht := hp 0
    rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub] at ht
    simpa only [neg_neg] using (cell A B (i,j+1)).neg_mem ht
  | succ n ih =>
    apply r.down h (ex _)
    have ht := hp (n+1)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at ht
    simpa only [sub_sub_cancel] using (cell A B (i,j+1)).sub_mem
      (cell_up h i (Nat.le_succ j) ih) ht
theorem RegularFrom.divide_pow (r : RegularFrom A B g i j) (h : (1:L) ∈ B) (hg : g ∈ B)
    (n : ℕ) (hp : (Polynomial.X-C g)^n*p ∈ line (cell A B (i,j+n))) :
    p ∈ line (cell A B (i,j)) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc] at hp
    have r' : RegularFrom A B g i (j+n) :=
      fun t ht => r t (by omega)
    exact ih (r'.divide h hg hp)
def «over» (E : Type*) [Field E] [Algebra E L] (V : Submodule K L) : Submodule E L :=
  Submodule.span E (V : Set L)
theorem eval_over (g : L) (hp : p ∈ line W) :
    p.eval g ∈ «over» (IntermediateField.adjoin K {g}) W := by
  rw [eval_eq_sum_range]
  apply Submodule.sum_mem
  intro i _
  rw [mul_comm]
  have hi : g^i ∈ IntermediateField.adjoin K {g} :=
    pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton g)) _
  exact Submodule.smul_mem («over» (IntermediateField.adjoin K {g}) W)
    (⟨_,hi⟩ : IntermediateField.adjoin K {g}) (Submodule.subset_span (hp i))
theorem leading_product (h : (1:L) ∈ B) (hg : g ∈ B)
    (m a b n : ℕ) (r : RegularFrom A B g (m+a) b) :
    leading (cell A B (m,0)) g n * «over» (IntermediateField.adjoin K {g})
      (cell A B (a,b+n)) ≤ «over» (IntermediateField.adjoin K {g}) (cell A B (m+a,b)) := by
  unfold leading «over»
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨p,hp,rfl⟩,y,hy,rfl⟩
  change p.eval g * y ∈ _
  rw [← eval_C (x:=g) (a:=y), ← eval_mul]
  apply eval_over
  apply r.divide_pow h hg n
  rw [← mul_assoc]
  intro k
  rw [coeff_mul_C]
  change (Polynomial.X-C g)^n*p ∈ line (cell A B (m,0)) at hp
  have hy' : y ∈ cell A B (a,b+n) := hy
  have hc := cell_mul (hp k) hy'
  rwa [show ((m,0):Grade) + (a,b+n) = (m+a,b+n) by simp] at hc
end Atlas71
end
end

/- AtlasCells71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def Hilb (A B : Submodule K L) (i j : ℕ) := finrank K (cell A B (i,j))
instance finiteCell (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] (d : Grade) :
    Module.Finite K (cell A B d) := Module.Finite.iff_fg.mpr
  (((Submodule.FG.of_finite (N:=A)).pow d.1).mul ((Submodule.FG.of_finite (N:=B)).pow d.2))
variable (E : Type*) [Field E] [Algebra E L] [Algebra K E] [IsScalarTower K E L]
omit [Algebra K E] [IsScalarTower K E L] in
theorem over_mem {V : Submodule K L} {x : L} (h : x ∈ V) : x ∈ «over» E V :=
  Submodule.subset_span h
instance finiteOver (V : Submodule K L) [Module.Finite K V] :
    Module.Finite E («over» E V) := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=V))
  unfold «over»
  rw [← eq, Submodule.span_span_of_tower]
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
theorem over_mul (A B : Submodule K L) : «over» E (A*B) = «over» E A * «over» E B := by
  unfold «over»
  conv_rhs => rw [Submodule.span_mul_span,← Submodule.span_span_of_tower K E,
    ← Submodule.span_mul_span, Submodule.span_eq,Submodule.span_eq]
theorem over_pow (A : Submodule K L) (n : ℕ) : «over» E (A^n) = «over» E A ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    unfold «over»
    rw [Submodule.one_eq_span, Submodule.span_span_of_tower,Submodule.one_eq_span]
  | succ n ih => rw [pow_succ,pow_succ,over_mul,ih]
theorem over_cell (A B : Submodule K L) (d : Grade) :
    «over» E (cell A B d) = cell («over» E A) («over» E B) d := by
  rw [cell,cell,over_mul,over_pow,over_pow]
variable {A B : Submodule K L}
theorem cell_one (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (i j : ℕ) :
    (1:L) ∈ cell A B (i,j) := by
  simpa [cell] using Submodule.mul_mem_mul (Submodule.pow_mem_pow _ ha i) (Submodule.pow_mem_pow _ hb j)
theorem hilb_swap (A B : Submodule K L) (i j : ℕ) : Hilb A B i j = Hilb B A j i := by
  exact congrArg (fun M : Submodule K L => finrank K M) (mul_comm (A^i) (B^j))
structure SectionAt (A B : Submodule K L) (g : L) (t : ℕ) : Prop where
  mem : g ∈ B
  trans : Transcendental K g
  regular : ∀ i, RegularFrom A B g i t
theorem SectionAt.step [Module.Finite K A] [Module.Finite K B] {g : L} {t : ℕ}
    (s : SectionAt A B g t) (hb : (1:L) ∈ B)
    (i j : ℕ) (hj : t ≤ j) :
    Hilb («over» (IntermediateField.adjoin K {g}) A) («over» (IntermediateField.adjoin K {g}) B)
        i (j+1) + Hilb A B i j = Hilb A B i (j+1) := by
  have r : RegularFrom A B g i j := fun k hk => s.regular i k (hj.trans hk)
  unfold Hilb
  rw [← over_cell]
  exact difference r s.trans hb s.mem
theorem has_section [Infinite K] (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B]
    (ht : ∃ x ∈ B, Transcendental K x) {ι : Type*} [Finite ι]
    (U : ι → Submodule K B) (hu : ∀ i, U i ≠ ⊤) :
    ∃ g : B, (∀ i, g ∉ U i) ∧ ∃ t, SectionAt A B g.val t := by
  let D := ((integralClosure K L).toSubmodule).comap B.subtype
  have hn : D ≠ ⊤ := by
    obtain ⟨x,hx,hh⟩ := ht
    intro he
    have : (⟨x,hx⟩ : B) ∈ D := by simp [he]
    exact hh (IsIntegral.isAlgebraic (show IsIntegral K x from this))
  obtain ⟨g,hg,t,hc⟩ := choose_section A B (Sum.elim U (fun _ : Unit => D))
    (by rintro (i|_); exact hu i; exact hn)
  exact ⟨g,fun i => hg (.inl i),t,g.property,
    fun h => hg (.inr ()) h.isIntegral,hc⟩
end Atlas71
end
end

/- AtlasIndex71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module Finset
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def Curve (A B : Submodule K L) (s t : ℕ) : Prop :=
  ∃ k : ℕ, ∀ a b : ℕ, k ≤ a → k ≤ b → ∀ m n : ℕ,
    Hilb A B (m+a) b + n*t = Hilb A B a (b+n) + m*s
def Quadratic (A B : Submodule K L) (r : ℕ) : Prop :=
  ∃ b m₀ : ℕ, ∀ m ≥ m₀, r*m^2 ≤ 2*Hilb A B m 0 + b*(m+1)
variable {A B : Submodule K L} [Module.Finite K A] [Module.Finite K B]
variable {g : L} {t₀ : ℕ}
theorem layer_data (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (sec : SectionAt A B g t₀) {s t : ℕ}
    (hc : Curve («over» (IntermediateField.adjoin K {g}) A)
      («over» (IntermediateField.adjoin K {g}) B) s t) (m n : ℕ) :
    Module.Finite (IntermediateField.adjoin K {g}) (leading (cell A B (m,0)) g n) ∧
    LayerTest (leading (cell A B (m,0)) g n) (m*s) (n*t) := by
  let E := IntermediateField.adjoin K {g}
  obtain ⟨k,test⟩ := hc
  let b := k + t₀
  let V := «over» E (cell A B (k,b+n))
  let «Z» := «over» E (cell A B (m+k,b))
  let U := leading (cell A B (m,0)) g n
  have h1 : (1:L) ∈ V := over_mem E (cell_one ha hb _ _)
  have hz : U * V ≤ «Z» := leading_product hb sec.mem m k b n
    (fun j hj => sec.regular _ _ (by unfold b at hj; omega))
  have hu : U ≤ «Z» := by
    intro x hx
    simpa only [mul_one] using hz (Submodule.mul_mem_mul hx h1)
  refine ⟨Submodule.finiteDimensional_of_le hu,V,«Z»,inferInstance,inferInstance,?_,?_,?_⟩
  · intro he
    rw [he,Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · exact fun _ hx _ hy => hz (Submodule.mul_mem_mul hx hy)
  · unfold V «Z»
    rw [over_cell,over_cell]
    exact (test k b le_rfl (Nat.le_add_right _ _) m n).le
theorem affine_index (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (sec : SectionAt A B g t₀) {r s t e : ℕ}
    (cc : ConstantBound (IntermediateField.adjoin K {g}) L e)
    (lower : Quadratic A B r)
    (curve : Curve («over» (IntermediateField.adjoin K {g}) A)
      («over» (IntermediateField.adjoin K {g}) B) s t) : r*t ≤ s^2 := by
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨b,k,h⟩ := lower
  apply surface_index (b:=b) (m₀:=k) cc
  intro m hm
  let D := cell A B (m,0)
  let N := m*s+e+1
  have data := layer_data ha hb sec curve m
  have stop (i : ℕ) (hi : N ≤ i) : leading D g i = ⊥ := by
    have ft := (data i).1
    have h1 := layer_bound cc _ (data i).2
    have h2 : i ≤ i*t := by simpa using Nat.mul_le_mul_left i (show 1 ≤ t by omega)
    have h0 : finrank (IntermediateField.adjoin K {g}) (leading D g i) = 0 := by
      unfold D
      unfold N at hi
      omega
    exact Submodule.finrank_eq_zero.mp h0
  have sum := sum_orders g (W:=D) N (fun i => (data i).1) stop
  refine ⟨N,leading D g,fun i _ => (data i).1,fun i _ _ => (data i).2,?_⟩
  exact (h m hm).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ sum) _)
end Atlas71
end
end

/- AtlasCover71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def Cover (A : Submodule K L) : Prop :=
  ∀ s : Set L, s.Finite → ∃ n : ℕ, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ s, c*x ∈ A^n
def Rk (A : Submodule K L) (m : ℕ) := finrank K (A^m : Submodule K L)
variable {A B : Submodule K L}
theorem hilb_zero_left (A B : Submodule K L) (j : ℕ) : Hilb A B 0 j = Rk B j := by
  have he : cell A B (0,j) = B^j := by simp [cell]
  exact congrArg (fun M : Submodule K L => finrank K M) he
theorem hilb_zero_right (A B : Submodule K L) (i : ℕ) : Hilb A B i 0 = Rk A i := by
  rw [hilb_swap,hilb_zero_left]
theorem pow_inc (h : (1:L) ∈ A) : Monotone (fun j : ℕ => A^j) := by
  apply monotone_nat_of_le_succ
  intro j x hx
  rw [pow_succ]
  simpa using Submodule.mul_mem_mul hx h
theorem finite_pow (A : Submodule K L) [Module.Finite K A] (n : ℕ) :
    Module.Finite K (A^n : Submodule K L) :=
  Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).pow n)
theorem rk_inc [Module.Finite K A] (h : (1:L) ∈ A) : Monotone (Rk A) := by
  intro i j hij
  have := finite_pow A j
  exact Submodule.finrank_mono (pow_inc h hij)
theorem Cover.extend (h : Cover A) (E : Type*) [Field E] [Algebra E L] [Algebra K E]
    [IsScalarTower K E L] : Cover («over» E A) := by
  intro s hs
  obtain ⟨n,c,hc,hh⟩ := h s hs
  refine ⟨n,c,hc,fun x hx => ?_⟩
  rw [← over_pow]
  exact over_mem _ (hh x hx)
theorem Cover.clear (h : Cover A) (B : Submodule K L) [Module.Finite K B] :
    ∃ n : ℕ, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ B, c*x ∈ A^n := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=B))
  obtain ⟨n,c,hc,hh⟩ := h s hs
  refine ⟨n,c,hc,?_⟩
  have hle : B ≤ (A^n : Submodule K L).comap (LinearMap.mulLeft K c) := by
    rw [← eq]
    exact Submodule.span_le.mpr (fun x hx => hh x hx)
  exact fun _ hx => hle hx
theorem Cover.dominates [Module.Finite K A] (ha : (1:L) ∈ A) (h : Cover A)
    (B : Submodule K L) [Module.Finite K B] :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, Rk B m ≤ Rk A (n*m) := by
  obtain ⟨k,c,hc,hcB⟩ := h.clear B
  let n := k+1
  refine ⟨n, Nat.succ_pos _, ?_⟩
  intro m
  have le : (B^m : Submodule K L).map (LinearMap.mulLeft K (c^m)) ≤ A^(n*m) := by
    rintro _ ⟨x,hx,rfl⟩
    change c^m*x ∈ A^(n*m)
    rw [pow_mul]
    refine Submodule.pow_induction_on_left' B
      (C:=fun j y _ => c^j*y ∈ (A^n)^j) ?_ ?_ ?_ hx
    · intro r
      simp
    · intro x y i _ _ h1 h2
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2
    · intro x h1 i y _ h2
      rw [pow_succ' c i,pow_succ' (A^n) i,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (pow_inc ha (Nat.le_succ k) (hcB x h1)) h2
  have := finite_pow A (n*m)
  have bound := Submodule.finrank_mono le
  rw [scale_rank _ (pow_ne_zero _ hc)] at bound
  exact bound
theorem cover_from_ratios (h : ∀ x : L, ∃ n : ℕ, ∃ c : L, c ≠ 0 ∧ c ∈ A^n ∧ c*x ∈ A^n) :
    Cover A := by
  have aux (s : Set L) (hs : s.Finite) :
      ∃ n : ℕ, ∃ c : L, c ≠ 0 ∧ c ∈ A^n ∧ ∀ x ∈ s, c*x ∈ A^n := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨0,1,one_ne_zero,by simp,by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨m,b,hb,hb',hb''⟩ := h a
      obtain ⟨n,c,hc,hc0,hc'⟩ := ih
      refine ⟨m+n,b*c,mul_ne_zero hb hc,?_,?_⟩
      · rw [pow_add]
        exact Submodule.mul_mem_mul hb' hc0
      intro x hx
      rw [pow_add]
      rcases Set.mem_insert_iff.mp hx with rfl|hh
      · rw [mul_right_comm]
        exact Submodule.mul_mem_mul hb'' hc0
      · rw [mul_assoc]
        exact Submodule.mul_mem_mul hb' (hc' _ hh)
  intro s hs
  obtain ⟨n,c,hc,_,he⟩ := aux s hs
  exact ⟨n,c,hc,he⟩
end Atlas71
end
end

/- AtlasPivots71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module Finset MvPolynomial
variable {σ ι K : Type*} [Field K] (ord : MonomialOrder σ)
theorem distinct_leaders (f : ι → MvPolynomial σ K) (hne : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i => ord.degree (f i)) :
    LinearIndependent K f := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s c hz a ha
  by_contra h
  let T := s.filter fun i => c i ≠ 0
  have hex : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,h⟩⟩
  obtain ⟨b,hb,hmax⟩ := T.exists_max_image (fun i => ord.toSyn (ord.degree (f i))) hex
  have h1 := congrArg (fun p : MvPolynomial σ K => p.coeff (ord.degree (f b))) hz
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul,AddMonoidAlgebra.coeff_zero] at h1
  rw [sum_eq_single_of_mem b (mem_filter.mp hb).1] at h1
  · exact mul_ne_zero (mem_filter.mp hb).2
      (ord.coeff_degree_ne_zero_iff.mpr (hne b)) h1
  intro i hi hne'
  by_cases h0 : c i = 0
  · simp [h0]
  have hlt := (hmax i (mem_filter.mpr ⟨hi,h0⟩)).lt_of_ne
    (fun he => hne' (hinj (ord.toSyn.injective he)))
  rw [ord.coeff_eq_zero_of_lt hlt,mul_zero]
def pivots (V : Submodule K (MvPolynomial σ K)) : Set (σ →₀ ℕ) :=
  {e | ∃ f ∈ V, f ≠ 0 ∧ ord.degree f = e}
theorem pivot_card (V : Submodule K (MvPolynomial σ K)) [Module.Finite K V] :
    ∃ (T : Finset (σ →₀ ℕ)) (p : T → MvPolynomial σ K),
      finrank K V ≤ T.card ∧ ∀ e, p e ∈ V ∧ p e ≠ 0 ∧ ord.degree (p e) = e.val := by
  classical
  let S := pivots ord V
  choose f hf hn he using fun e : S => show ∃ p ∈ V, p ≠ 0 ∧ ord.degree p = e.val from e.property
  have li : LinearIndependent K f := distinct_leaders ord f hn (by
    intro a b h
    simp only [he] at h
    exact Subtype.ext h)
  have hfin : Finite S := (li.codRestrict V hf).finite
  let T := (Set.toFinite S).toFinset
  let r : V →ₗ[K] (↥T → K) :=
    { toFun := fun p e => p.val.coeff e.val
      map_add' := by intro p q; funext e; simp
      map_smul' := by intro c p; funext e; simp }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply Subtype.ext
    by_contra hn'
    have hs : ord.degree p.val ∈ T := ((Set.toFinite S).mem_toFinset).mpr ⟨p.val,p.property,hn',rfl⟩
    exact ord.coeff_degree_ne_zero_iff.mpr hn' (congrFun hp ⟨_,hs⟩)
  refine ⟨T,fun e => f ⟨e.val,((Set.toFinite S).mem_toFinset).mp e.property⟩,?_,?_⟩
  · simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hr
  · exact fun _ => ⟨hf _,hn _,he _⟩
end Atlas71
end
end

/- AtlasPadding71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module Finset MvPolynomial
variable {σ K L : Type*} [Field K] [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {W : Submodule K L}
variable {c : L} [Fintype σ]
def Padded (φ : MvPolynomial σ K →ₐ[K] L) (W : Submodule K L)
    (c : L) (f : MvPolynomial σ K) : Prop :=
  ∀ e : σ →₀ ℕ, (∀ i, e i ≤ 1) → c * φ (f * monomial e 1) ∈ W
theorem Padded.pow {f : MvPolynomial σ K} (pad : Padded φ W c f)
    (q : ℕ) {e : σ →₀ ℕ} (he : ∀ i, e i ≤ q) :
    c^q * φ (f^q * monomial e 1) ∈ W^q := by
  classical
  induction q generalizing e with
  | zero =>
    have he' : e = 0 := by ext i; exact Nat.eq_zero_of_le_zero (he i)
    simp [he',MvPolynomial.monomial_zero']
  | succ q ih =>
    let a := Finsupp.equivFunOnFinite.symm (fun i => min (e i) 1)
    let b := Finsupp.equivFunOnFinite.symm (fun i => e i - 1)
    have ha : ∀ i, a i ≤ 1 := fun _ => min_le_right _ _
    have hb : ∀ i, b i ≤ q := by
      intro i
      change e i - 1 ≤ _
      specialize he i
      omega
    have eq : e = a + b := by
      ext i
      change e i = min (e i) 1 + (e i - 1)
      omega
    have hm : (monomial e 1 : MvPolynomial σ K) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial,one_mul,eq]
    rw [hm,pow_succ' c,pow_succ' f,pow_succ' W,mul_mul_mul_comm f (f^q),map_mul,
      mul_mul_mul_comm c (c^q)]
    exact Submodule.mul_mem_mul (pad a ha) (ih hb)
def residue {q : ℕ} (a : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val
theorem scaled_injective {q : ℕ} {u v : σ →₀ ℕ} {a b : σ → Fin q}
    (h : q • u + residue a = q • v + residue b) : u = v ∧ a = b := by
  have aux (i : σ) : u i = v i ∧ (a i).val = (b i).val := by
    have hh := DFunLike.congr_fun h i
    change q * u i + (a i).val = q * v i + (b i).val at hh
    have hi := (a i).isLt
    have hj := (b i).isLt
    rcases lt_trichotomy (u i) (v i) with h'|h'|h'
    · have hm := Nat.mul_le_mul_left q (show u i + 1 ≤ v i from h')
      rw [Nat.mul_succ] at hm
      omega
    · rw [h'] at hh; omega
    · have hm := Nat.mul_le_mul_left q (show v i + 1 ≤ u i from h')
      rw [Nat.mul_succ] at hm
      omega
  exact ⟨Finsupp.ext fun i => (aux i).1,funext fun i => Fin.ext (aux i).2⟩
theorem rank_padding (ord : MonomialOrder σ) (hφ : Function.Injective φ) (hc : c ≠ 0)
    (V : Submodule K (MvPolynomial σ K)) [Module.Finite K V] [Module.Finite K W]
    (hp : ∀ f ∈ V, Padded φ W c f) (q : ℕ) :
    finrank K V * q ^ Fintype.card σ ≤ Rk W q := by
  classical
  obtain ⟨T,p,card,lead⟩ := pivot_card ord V
  let f : ↥T × (σ → Fin q) → MvPolynomial σ K :=
    fun a => (p a.1)^q * monomial (residue a.2) 1
  have mn (a : σ → Fin q) : (monomial (residue a) 1 : MvPolynomial σ K) ≠ 0 := by
    simp
  have hn (a) : f a ≠ 0 := mul_ne_zero (pow_ne_zero _ (lead _).2.1) (mn _)
  have he (a) : ord.degree (f a) = q • a.1.val + residue a.2 := by
    rw [show f a = _ from rfl,ord.degree_mul (pow_ne_zero _ (lead _).2.1) (mn _),
      ord.degree_pow,(lead _).2.2,ord.degree_monomial]
    simp
  have hi : Function.Injective fun a => ord.degree (f a) := by
    intro a b hab
    simp only [he] at hab
    obtain ⟨h1,h2⟩ := scaled_injective hab
    exact Prod.ext (Subtype.ext h1) h2
  let F : MvPolynomial σ K →ₗ[K] L := (LinearMap.mulLeft K (c^q)).comp φ.toLinearMap
  have hinj : Function.Injective F := fun _ _ h => hφ (mul_left_cancel₀ (pow_ne_zero _ hc) h)
  have li := (distinct_leaders ord f hn hi).map' F (LinearMap.ker_eq_bot.mpr hinj)
  have mem : ∀ a, (F ∘ f) a ∈ W^q :=
    fun a => (hp _ (lead a.1).1).pow q (e:=residue a.2) (fun i => (a.2 i).isLt.le)
  have := finite_pow W q
  have hle := (li.codRestrict (W^q) mem).fintype_card_le_finrank
  apply (Nat.mul_le_mul_right _ card).trans
  simpa [Fintype.card_fun,Rk] using hle
end Atlas71
end
end

/- AtlasGrowth71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
def Upper (f : ℕ → ℕ) (d : ℕ) := ∃ k C : ℕ, ∀ m ≥ k, f m ≤ C*m^d
def Growth (f : ℕ → ℕ) (d : ℕ) := Upper f d ∧ ∀ j, d = j+1 → ¬Upper f j
variable {f g : ℕ → ℕ} {d : ℕ}
theorem Upper.rescale (h : Upper f d) {a : ℕ} (ha : 0 < a)
    (le : ∀ n : ℕ, g n ≤ f (a*n)) : Upper g d := by
  obtain ⟨k,C,h⟩ := h
  refine ⟨k,C*a^d,fun m hm => ?_⟩
  have hi : k ≤ a*m := hm.trans (by simpa using Nat.mul_le_mul_right m ha)
  have h' := (le m).trans (h _ hi)
  rwa [mul_pow,← mul_assoc] at h'
theorem Upper.raise (h : Upper f 0) (d : ℕ) : Upper f d := by
  obtain ⟨k,C,h⟩ := h
  refine ⟨k+1,C,?_⟩
  intro m hm
  apply (h m (by omega)).trans
  exact Nat.mul_le_mul_left C (by simpa using Nat.pow_le_pow_left (show 1 ≤ m by omega) d)
theorem diff_bounds (hg : Monotone g) (t : ℕ)
    (hd : ∀ k ≥ t, g (k+1) + f k = f (k+1)) (m : ℕ) (hm : t ≤ m) (n : ℕ) :
    n*g m + f m ≤ f (m+n) ∧ f (m+n) ≤ n*g (m+n) + f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := hd (m+n) (by omega)
    have h1 := hg (show m ≤ m+n+1 by omega)
    have h2 := Nat.mul_le_mul_left n (hg (show m+n ≤ m+n+1 by omega))
    rw [← add_assoc m n 1,Nat.succ_mul,Nat.succ_mul]
    omega
theorem Growth.drop (h : Growth f (d+1)) (hg : Monotone g) (t : ℕ)
    (hd : ∀ k ≥ t, g (k+1) + f k = f (k+1)) : Growth g d := by
  obtain ⟨⟨k,C,hf⟩,low⟩ := h
  constructor
  · refine ⟨k+t+1,C*2^(d+1),?_⟩
    intro m hm
    have le := (diff_bounds hg t hd m (by omega) m).1
    have ub := hf (m+m) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    apply (Nat.le_add_right _ _).trans (le.trans (ub.trans ?_))
    rw [← two_mul m,mul_pow,pow_succ m]
    exact le_of_eq (by ring)
  · rintro j rfl ⟨l,b,hb⟩
    apply low (j+1) rfl
    refine ⟨l+t+1,b+f t,?_⟩
    intro m hm
    have hm' := (diff_bounds hg t hd t le_rfl (m-t)).2
    rw [Nat.add_sub_of_le (by omega)] at hm'
    have ub := Nat.mul_le_mul (Nat.sub_le m t) (hb m (by omega))
    have h1 : 1 ≤ m^(j+1) := by simpa using Nat.pow_le_pow_left (show 1 ≤ m by omega) (j+1)
    have h2 := Nat.mul_le_mul_left (f t) h1
    rw [add_mul,pow_succ' m]
    rw [pow_succ' m] at h2
    nlinarith only [hm',ub,h2]
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L} [Module.Finite K A] [Module.Finite K B]
theorem Growth.transport (h : Growth (Rk A) d) (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (ca : Cover A) (cb : Cover B) : Growth (Rk B) d := by
  obtain ⟨n,hn,h1⟩ := ca.dominates ha B
  obtain ⟨m,hm,h2⟩ := cb.dominates hb A
  exact ⟨h.1.rescale hn h1, fun j he h' => h.2 j he (h'.rescale hm h2)⟩
theorem Growth.section (h : Growth (Rk B) (d+1)) (hb : (1:L) ∈ B)
    {z : L} {t : ℕ} (sec : SectionAt A B z t) :
    Growth (Rk («over» (IntermediateField.adjoin K {z}) B)) d := by
  apply h.drop (rk_inc (over_mem _ hb)) t
  intro k hk
  simpa only [hilb_zero_left] using sec.step hb 0 k hk
theorem Growth.transcendent (h : Growth (Rk A) (d+1)) : ∃ x ∈ A, Transcendental K x := by
  classical
  by_contra hn
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
  have hi : ∀ x ∈ s, IsIntegral K x := by
    intro x hx
    have h' : x ∈ A := eq ▸ Submodule.subset_span hx
    exact IsAlgebraic.isIntegral (by by_contra h0; exact hn ⟨x,h',h0⟩)
  let T := Algebra.adjoin K s
  have : Module.Finite K T := Algebra.finite_adjoin_of_finite_of_isIntegral hs hi
  have ht : A ≤ T.toSubmodule := eq.ge.trans (Submodule.span_le.mpr Algebra.subset_adjoin)
  apply h.2 d rfl
  apply Upper.raise
  refine ⟨0,finrank K T,?_⟩
  intro m _
  have le : A^m ≤ T.toSubmodule := by
    intro x hx
    exact Submodule.pow_induction_on_left A (C:=fun x => x ∈ T) (T.algebraMap_mem)
      (fun _ _ => T.add_mem) (fun _ h1 _ => T.mul_mem (ht h1)) hx
  rw [pow_zero,mul_one]
  exact Submodule.finrank_mono le
end Atlas71
end
end

/- AtlasEndpoints71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L} [Module.Finite K A] [Module.Finite K B]
theorem Growth.constants (h : Growth (Rk A) 1) (ha : (1:L) ∈ A) (ca : Cover A) :
    ∃ e, ConstantBound K L e := by
  obtain ⟨x,hx,tx⟩ := h.transcendent
  obtain ⟨k,C,hk⟩ := h.1
  refine ⟨C,constantBound_of_growth tx ?_⟩
  intro T hf
  obtain ⟨n,c,hc,le⟩ := ca.clear T
  refine ⟨C*(n+k),?_⟩
  intro m
  let «Z» := A^(m+(n+k))
  have : Module.Finite K «Z» := finite_pow A _
  refine ⟨«Z».map (LinearMap.mulLeft K c⁻¹),inferInstance,?_,?_⟩
  · rw [scale_rank _ (inv_ne_zero hc),← mul_add]
    change Rk A (m+(n+k)) ≤ _
    simpa only [pow_one] using hk (m+(n+k)) (by omega)
  · intro i hi t ht
    refine ⟨c*t*x^i,?_,?_⟩
    · apply pow_inc ha (show n+i ≤ m+(n+k) by omega)
      change c*t*x^i ∈ A^(n+i)
      rw [pow_add]
      exact Submodule.mul_mem_mul (le t ht) (A.pow_mem_pow hx i)
    · change c⁻¹ * (c*t*x^i) = t*x^i
      rw [← mul_assoc,inv_mul_cancel_left₀ hc]
theorem Cover.finrank_le (h : Cover A) (V : Submodule K L) [Module.Finite K V] :
    ∃ m, finrank K V ≤ Rk A m := by
  obtain ⟨m,c,hc,le⟩ := h.clear V
  have := finite_pow A m
  have h' : V.map (LinearMap.mulLeft K c) ≤ A^m := by
    rintro _ ⟨x,hx,rfl⟩
    exact le x hx
  have hm := Submodule.finrank_mono h'
  rw [scale_rank _ hc] at hm
  exact ⟨m,hm⟩
theorem hilb_mono (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) {i j u v : ℕ}
    (hi : i ≤ u) (hj : j ≤ v) : Hilb A B i j ≤ Hilb A B u v := by
  apply Submodule.finrank_mono
  apply Submodule.mul_le.mpr
  intro x hx y hy
  exact Submodule.mul_mem_mul (pow_inc ha hi hx) (pow_inc hb hj hy)
theorem rk_one (ha : (1:L) ∈ A) (n : ℕ) : 1 ≤ Rk A n := by
  have : Module.Finite K (A^n : Submodule K L) := finite_pow A n
  have hh : (1:L) ∈ A^n := by simpa using A.pow_mem_pow ha n
  apply Nat.one_le_iff_ne_zero.mpr
  intro h0
  have hz : A^n = ⊥ := Submodule.finrank_eq_zero.mp h0
  rw [hz,Submodule.mem_bot] at hh
  exact one_ne_zero hh
theorem constant_cells (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A)
    (cb : Cover B) (h : Growth (Rk A) 0) :
    ∃ r k : ℕ, 0 < r ∧ ∀ i j : ℕ, k ≤ i+j → Hilb A B i j = r := by
  classical
  obtain ⟨l,C,hl⟩ := h.1
  have ub (m : ℕ) : Rk A m ≤ C := by
    simpa using (rk_inc ha (Nat.le_add_right m l)).trans (hl (m+l) (by omega))
  let S := Set.range (Rk A)
  have fs : S.Finite := (Set.finite_Iic C).subset (by rintro _ ⟨m,rfl⟩; exact ub m)
  obtain ⟨r,⟨m,hm⟩,maxr⟩ := fs.exists_maximal (Set.range_nonempty _)
  have := finite_pow A m
  obtain ⟨n,hn⟩ := cb.finrank_le (A^m)
  refine ⟨r,m+n,hm ▸ rk_one ha m,?_⟩
  intro i j hij
  apply le_antisymm
  · obtain ⟨p,hp⟩ := ca.finrank_le (cell A B (i,j))
    apply hp.trans
    exact le_of_not_gt fun h' => h'.not_ge (maxr ⟨p,rfl⟩ h'.le)
  · rw [← hm]
    by_cases hi : m ≤ i
    · rw [← hilb_zero_right A B]
      exact hilb_mono ha hb hi (Nat.zero_le _)
    · apply hn.trans
      rw [← hilb_zero_left A B]
      exact hilb_mono ha hb (Nat.zero_le _) (by omega)
end Atlas71
end
end
end Twice
