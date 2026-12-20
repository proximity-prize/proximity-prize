import ProximityPrize.SubmissionLower.FarOdeDet
import ProximityPrize.SubmissionLower.FarOdeKernel

/-! Two evaluation equations together with one first-order constraint. -/

set_option Elab.async false
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem root_count {ι : Type} (s : Finset ι) {v : ι → F}
    (inj : Set.InjOn v s) {P : F[X]} (nz : P ≠ 0)
    (zero : ∀ a ∈ s, P.eval (v a) = 0) : s.card ≤ P.natDegree := by
  classical
  rw [← card_image_of_injOn inj]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (show x ∈ s.image v from hx)
  exact (mem_roots nz).mpr (zero a ha)

variable (j : F[X] →ₐ[F] E) (A B C₀ : E[X])
def equation (z : F) (P : F[X]) (c : F) : E :=
  A.eval (algebraMap F E z) * j P.derivative +
  B.eval (algebraMap F E z) * j P + C₀.eval (algebraMap F E z) * algebraMap F E c

def system (d : ℕ) (x u y v z : F) :
    (degreeLT F (d+1) × F) →ₗ[F] E × F × F where
  toFun a := (equation j A B C₀ z a.1 a.2,
    (a.1 : F[X]).eval x - a.2 * u, (a.1 : F[X]).eval y - a.2 * v)
  map_add' := by
    rintro ⟨P,c⟩ ⟨Q,t⟩
    apply Prod.ext
    · simp [equation]; ring
    · apply Prod.ext <;> simp <;> ring
  map_smul' := by
    rintro α ⟨P,c⟩
    apply Prod.ext
    · have h : j (C α) = algebraMap F E α := j.commutes α
      simp [equation, Algebra.smul_def, h]; ring
    · apply Prod.ext <;> simp <;> ring

theorem pair_price {D : ℕ} (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D)
    (hC : C₀.natDegree ≤ D) (d : ℕ) (x u y v z₀ : F)
    (trivial : ∀ P : F[X], P.natDegree ≤ d → ∀ c : F, equation j A B C₀ z₀ P c = 0 →
      P.eval x = c * u → P.eval y = c * v → P = 0 ∧ c = 0)
    {ι : Type} (T : Finset ι) (label : ι → F) (inj : Set.InjOn label T)
    (sol : ∀ a ∈ T, ∃ P : F[X], P.natDegree ≤ d ∧ equation j A B C₀ (label a) P 1 = 0 ∧
      P.eval x = u ∧ P.eval y = v) : T.card ≤ (d+2)*D := by
  classical
  let : Module.Finite F (degreeLT F (d+1)) := Module.Finite.equiv (degreeLTEquiv F (d+1)).symm
  let L := system j A B C₀ d x u y v
  have h₀ : (L z₀).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨P,c⟩ h
    change (equation j A B C₀ z₀ P c, (P : F[X]).eval x - c*u, (P : F[X]).eval y - c*v) = (0,0,0) at h
    rw [Prod.mk.injEq,Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at h
    have pd : (P : F[X]).natDegree ≤ d := by
      by_cases p : (P : F[X]) = 0
      · simp [p]
      · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt p).mpr (mem_degreeLT.mp P.property))
    obtain ⟨a,b⟩ := trivial P pd c h.1 h.2.1 h.2.2
    exact Prod.ext (Subtype.ext a) b
  have poly (f : E × F × F →ₗ[F] F) (a : degreeLT F (d+1) × F) :
      ∃ R : F[X], R.natDegree ≤ D ∧ ∀ z, R.eval z = f (L z a) := by
    let P : F[X] := a.1
    let Q := C (j P.derivative) * A + C (j P) * B + C (algebraMap F E a.2) * C₀
    have bound : Q.natDegree ≤ D := natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hA)
        ((natDegree_C_mul_le _ _).trans hB)) ((natDegree_C_mul_le _ _).trans hC)
    have val (z : F) : Q.eval (algebraMap F E z) = equation j A B C₀ z P a.2 := by
      simp only [Q,equation,eval_add,eval_mul,eval_C]; ring
    obtain ⟨R,r,e⟩ := polynomial_entry (f ∘ₗ LinearMap.inl F E (F × F)) Q D bound
    refine ⟨R + C (f (0, P.eval x - a.2*u, P.eval y - a.2*v)),
      natDegree_add_le_of_degree_le r (by simp), ?_⟩
    intro z
    rw [eval_add, eval_C, e, val, LinearMap.comp_apply, LinearMap.inl_apply, ← map_add]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
    rfl
  obtain ⟨R,nz,deg,zero⟩ := exceptional_polynomial L D poly z₀ h₀
  have size : finrank F (degreeLT F (d+1) × F) = d+2 := by
    rw [finrank_prod, (degreeLTEquiv F (d+1)).finrank_eq, finrank_self, finrank_pi, Fintype.card_fin]
  rw [size] at deg
  refine (root_count T inj nz ?_).trans deg
  intro a ha
  obtain ⟨P,pd,e,m,n⟩ := sol a ha
  have cut : P ∈ degreeLT F (d+1) :=
    mem_degreeLT.mpr ((natDegree_le_iff_degree_le.mp pd).trans_lt (by exact_mod_cast Nat.lt_succ_self d))
  refine zero (label a) ⟨(⟨P,cut⟩,1),fun h=>one_ne_zero (congrArg Prod.snd h),?_⟩
  change (equation j A B C₀ (label a) P 1, P.eval x - 1*u, P.eval y - 1*v) = (0,0,0)
  simp [e,m,n]

end Lower6960.ShortOde
