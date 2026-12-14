import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Slice80
import ProximityPrize.SubmissionLower.Room80

namespace Koala6980.Filtration
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
open Finset Module
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Koala6971.Order2
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
def Good (B J U : ℕ) (P : Jet2) := ∀ e ∈ P.support,
  grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ (P.coeff e).totalDegree ≤ U

theorem Good.zero {B J U : ℕ} {P : Jet2} (h : Good B J U P) (j : J < p) :
    ∀ e ∈ P.support, e 2 < p := by
  intro e m
  have hh := (h e m).2.1; unfold jetOrder2 at hh;omega

theorem Good.cut {B J U : ℕ} {P : Jet2} (h : Good B J U P) :
    jetDegree (cut P) ≤ B ∧ (cut P).natDegree ≤ J ∧ seedDegree (cut P) ≤ U := by
  refine ⟨(jetDegree_le ..).mpr ?_,Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_,(seedDegree_le ..).mpr ?_⟩
  · intro j i ne
    rw [cut_coeff] at ne
    have he := (h _ (MvPolynomial.mem_support_iff.mpr ne)).1
    simp [grade2] at he;omega
  · intro j hj
    apply Polynomial.ext;intro i
    rw [cut_coeff,Polynomial.coeff_zero]
    by_contra ne
    have he := (h _ (MvPolynomial.mem_support_iff.mpr ne)).2.1
    simp [jetOrder2] at he;omega
  · intro j i
    rw [cut_coeff]
    by_cases e : P.coeff (pos i j 0) = 0
    · simp [e]
    exact (h _ (MvPolynomial.mem_support_iff.mpr e)).2.2

def d2 : Jet2 →ₗ[FX] Jet2 := ((MvPolynomial.pderiv (R:=Seeds) (2:Fin 3)).toLinearMap).restrictScalars FX

theorem Good.down {B J U : ℕ} {P : Jet2} (h : Good B J U P) :
    Good (B-1) (J-2) U (d2 P) := by
  intro e m
  let u := e + Finsupp.single (2:Fin 3) 1
  have he : (d2 P).coeff e = ((e 2 + 1 : ℕ) : FX) • P.coeff u := by
    change (MvPolynomial.pderiv 2 P).coeff e = _
    rw [MvPolynomial.coeff_pderiv,Algebra.smul_def,map_natCast,Nat.cast_add,Nat.cast_one,mul_comm]
  have v : u ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro eq
    rw [eq,smul_zero] at he;exact MvPolynomial.mem_support_iff.mp m he
  obtain ⟨hb,hj,hu⟩ := h u v
  simp [u,grade2,jetOrder2] at hb hj
  refine ⟨by unfold grade2;omega,by unfold jetOrder2;omega,?_⟩
  rw [he]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans hu

def dim (U a s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, B, J, k => room B J U a s k +
    if 2 ≤ J then dim U a s n (B-1) (J-2) (k-1) else 0

theorem total {G : Jet} (pr : Prime G) (gd : G.natDegree = 1) (jac : jacDet G ≠ 0)
    {a s : ℕ} (ga : a ≤ jetDegree G) (gs : s ≤ seedDegree G) (U n : ℕ)
    {B J k : ℕ} (jp : J < p) (kn : k ≤ p) (jn : J < 2*n)
    (V : Submodule FX Jet2)
    (h : ∀ P ∈ V, Good B J U P ∧ Van G k P) :
    finrank FX V ≤ dim U a s n B J k := by
  classical
  induction n generalizing B J k V with
  | zero => omega
  | succ n ih =>
    by_cases ff : Module.Finite FX V
    · let L := d2.comp V.subtype
      let T := project.comp (V.subtype.comp L.ker.subtype)
      have sm (x : ↥L.ker) : ∀ e ∈ x.val.val.support, e 2 = 0 :=
        no_two (LinearMap.mem_ker.mp x.property) ((h _ x.val.property).1.zero jp)
      have inj : Function.Injective T := by
        apply LinearMap.ker_eq_bot.mp
        refine le_antisymm ?_ bot_le
        intro x hx
        exact Subtype.ext (Subtype.ext (cut_inj (sm x) (LinearMap.mem_ker.mp hx)))
      have top : finrank FX L.ker ≤ room B J U a s k := by
        rw [← LinearMap.finrank_range_of_inj inj]
        apply room_bound pr.ne_zero gd ga gs
        rintro _ ⟨x,rfl⟩ _
        obtain ⟨c,v⟩ := h _ x.val.property
        exact ⟨cut_div pr gd jac kn (sm x) v,c.cut⟩
      rw [← LinearMap.finrank_range_add_finrank_ker L,add_comm,dim]
      apply Nat.add_le_add top
      split
      · apply ih (by omega) (by omega) (by omega)
        rintro _ ⟨x,rfl⟩
        obtain ⟨c,v⟩ := h _ x.property
        refine ⟨c.down,?_⟩
        cases k with
        | zero => intro r q le;omega
        | succ i => exact (step jac v).2
      · have zz : L.range = ⊥ := by
          refine le_antisymm ?_ bot_le
          rintro _ ⟨x,rfl⟩
          rw [Submodule.mem_bot]
          apply MvPolynomial.ext;intro e
          change (MvPolynomial.pderiv 2 x.val).coeff e = _
          rw [MvPolynomial.coeff_pderiv,MvPolynomial.coeff_zero]
          by_contra ne
          have hh := ((h _ x.property).1 _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul ne))).2.1
          simp [jetOrder2] at hh;omega
        rw [zz,finrank_bot]
    · rw [finrank_of_not_finite ff]; exact Nat.zero_le _
end
end Koala6980.Filtration
