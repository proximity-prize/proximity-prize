import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
import ProximityPrize.SubmissionBinaryLower.ExceptionalFibres
import Mathlib.LinearAlgebra.Prod

-- Source unit P64FoundSupp.lean
section UnitOfP64FoundSupp
set_option Elab.async false

/-!
# Shared foundations: trivariates supported on a finite exponent set

Trivariates are `Polynomial (Polynomial (Polynomial F))` (outer `V`, middle `U`, inner `Z`, the
coordinates of `P64LineOrder.lineShift`). Exponent triples are `(a, b, l)` for `U^a V^b Z^l`.

* `c3 f a b l`, `mono3 a b l`, `coeff_mono3`.
* `supp T`: the `F`-subspace of trivariates supported on `T`; `finrank_supp`: its dimension is
  `T.card`. `comb3 T` / `extr3 T` are the coefficient maps, `comb3_extr3` and `mem_supp_iff_eq`.
* `WtLE α β γ k f`: every monomial of `f` has `α a + β b + γ l ≤ k`; `WtLE.mul` adds the bounds
  (any weights: `V`-degree, `(V, Z)`-degree, twisted weights).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Found

open Polynomial Module

section Coeff

variable {F : Type*} [CommSemiring F]

/-- Coefficient of `U^a V^b Z^l`. -/
noncomputable def c3 (f : Polynomial (Polynomial (Polynomial F))) (a b l : ℕ) : F :=
  ((f.coeff b).coeff a).coeff l

/-- The monomial `U^a V^b Z^l`. -/
noncomputable def mono3 (a b l : ℕ) : Polynomial (Polynomial (Polynomial F)) :=
  monomial b (monomial a (monomial l 1))

lemma c3_mono3 (a b l a' b' l' : ℕ) :
    c3 (mono3 (F := F) a b l) a' b' l' = if a = a' ∧ b = b' ∧ l = l' then 1 else 0 := by
  unfold c3 mono3
  rw [coeff_monomial, Finsupp.single_apply]
  by_cases hb : b = b'
  · rw [if_pos hb, coeff_monomial, Finsupp.single_apply]
    by_cases ha : a = a'
    · rw [if_pos ha, coeff_monomial, Finsupp.single_apply]
      by_cases hl : l = l'
      · simp [ha, hb, hl]
      · simp [hl]
    · simp [ha]
  · simp [hb]

lemma c3_add (f g : Polynomial (Polynomial (Polynomial F))) (a b l : ℕ) :
    c3 (f + g) a b l = c3 f a b l + c3 g a b l := by simp [c3]

lemma c3_zero (a b l : ℕ) : c3 (0 : Polynomial (Polynomial (Polynomial F))) a b l = 0 := by
  simp [c3]

lemma c3_smul (c : F) (f : Polynomial (Polynomial (Polynomial F))) (a b l : ℕ) :
    c3 (c • f) a b l = c * c3 f a b l := by simp [c3, Polynomial.coeff_smul]

lemma c3_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial (Polynomial F)))
    (a b l : ℕ) : c3 (∑ i ∈ s, f i) a b l = ∑ i ∈ s, c3 (f i) a b l := by
  simp [c3, finsetSum_coeff]

lemma ext_c3 {f g : Polynomial (Polynomial (Polynomial F))} (h : ∀ a b l, c3 f a b l = c3 g a b l) :
    f = g := by
  ext b a l
  exact h a b l

lemma c3_mul (f g : Polynomial (Polynomial (Polynomial F))) (a b l : ℕ) :
    c3 (f * g) a b l = ∑ bb ∈ Finset.HasAntidiagonal.antidiagonal b,
      ∑ aa ∈ Finset.HasAntidiagonal.antidiagonal a, ∑ ll ∈ Finset.HasAntidiagonal.antidiagonal l, c3 f aa.1 bb.1 ll.1 * c3 g aa.2 bb.2 ll.2 := by
  simp only [c3, coeff_mul, finsetSum_coeff]

end Coeff

section Weight

variable {F : Type*} [CommSemiring F]

/-- Every monomial `U^a V^b Z^l` of `f` has weight `α a + β b + γ l ≤ k`. -/
def WtLE (α β γ k : ℕ) (f : Polynomial (Polynomial (Polynomial F))) : Prop :=
  ∀ a b l, c3 f a b l ≠ 0 → α * a + β * b + γ * l ≤ k

theorem WtLE.mul {α β γ k k' : ℕ} {f g : Polynomial (Polynomial (Polynomial F))}
    (hf : WtLE α β γ k f) (hg : WtLE α β γ k' g) : WtLE α β γ (k + k') (f * g) := by
  intro a b l hne
  by_contra hlt
  apply hne
  rw [c3_mul]
  refine Finset.sum_eq_zero fun bb hbb => Finset.sum_eq_zero fun aa haa =>
    Finset.sum_eq_zero fun ll hll => ?_
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hbb haa hll
  by_cases h1 : c3 f aa.1 bb.1 ll.1 = 0
  · rw [h1, zero_mul]
  by_cases h2 : c3 g aa.2 bb.2 ll.2 = 0
  · rw [h2, mul_zero]
  exfalso
  have e1 := hf _ _ _ h1
  have e2 := hg _ _ _ h2
  apply hlt
  rw [← hbb, ← haa, ← hll]
  nlinarith

lemma WtLE.mono {α β γ k k' : ℕ} {f : Polynomial (Polynomial (Polynomial F))}
    (hf : WtLE α β γ k f) (hk : k ≤ k') : WtLE α β γ k' f :=
  fun a b l h => (hf a b l h).trans hk

end Weight

section Supp

variable {F : Type*} [Field F]

/-- Trivariates supported on `T`. -/
def supp (T : Finset (ℕ × ℕ × ℕ)) : Submodule F (Polynomial (Polynomial (Polynomial F))) where
  carrier := {f | ∀ a b l, (a, b, l) ∉ T → c3 f a b l = 0}
  add_mem' hf hg a b l h := by rw [c3_add, hf a b l h, hg a b l h, add_zero]
  zero_mem' a b l _ := c3_zero a b l
  smul_mem' c f hf a b l h := by rw [c3_smul, hf a b l h, mul_zero]

/-- Instance search no longer finds this on Lean 4.36 Mathlib, though it typechecks. -/
@[instance_reducible] noncomputable instance (T : Finset (ℕ × ℕ × ℕ)) :
    AddCommGroup (supp (F := F) T) :=
  @Submodule.addCommGroup F (Polynomial (Polynomial (Polynomial F))) _ _ _ (supp T)


lemma supp_mono {T T' : Finset (ℕ × ℕ × ℕ)} (h : T ⊆ T') : supp (F := F) T ≤ supp T' :=
  fun _ hf a b l hn => hf a b l (fun hm => hn (h hm))

/-- Combination of monomials indexed by `T`. -/
noncomputable def comb3 (T : Finset (ℕ × ℕ × ℕ)) :
    (T → F) →ₗ[F] Polynomial (Polynomial (Polynomial F)) :=
  Fintype.linearCombination F (fun q : T => mono3 (F := F) q.1.1 q.1.2.1 q.1.2.2)

/-- Coefficient extraction on `T`. -/
noncomputable def extr3 (T : Finset (ℕ × ℕ × ℕ)) :
    Polynomial (Polynomial (Polynomial F)) →ₗ[F] (T → F) where
  toFun f q := c3 f q.1.1 q.1.2.1 q.1.2.2
  map_add' f g := by ext q; simp [c3_add]
  map_smul' c f := by ext q; simp [c3_smul]

lemma c3_comb3 (T : Finset (ℕ × ℕ × ℕ)) (c : T → F) (a b l : ℕ) :
    c3 (comb3 T c) a b l = if h : (a, b, l) ∈ T then c ⟨(a, b, l), h⟩ else 0 := by
  rw [comb3, Fintype.linearCombination_apply, c3_sum]
  simp only [c3_smul, c3_mono3]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(a, b, l), h⟩]
    · simp
    · intro q hq
      have : ¬(q.1.1 = a ∧ q.1.2.1 = b ∧ q.1.2.2 = l) := by
        rintro ⟨h1, h2, h3⟩
        apply hq
        ext <;> simp [h1, h2, h3]
      simp [this]
  · refine Finset.sum_eq_zero fun q _ => ?_
    have : ¬(q.1.1 = a ∧ q.1.2.1 = b ∧ q.1.2.2 = l) := by
      rintro ⟨h1, h2, h3⟩
      apply h
      have : q.1 = (a, b, l) := by ext <;> simp [h1, h2, h3]
      exact this ▸ q.2
    simp [this]

lemma comb3_mem_supp (T : Finset (ℕ × ℕ × ℕ)) (c : T → F) : comb3 T c ∈ supp T := by
  intro a b l h
  rw [c3_comb3, dif_neg h]

lemma comb3_extr3 {T : Finset (ℕ × ℕ × ℕ)} {f : Polynomial (Polynomial (Polynomial F))}
    (hf : f ∈ supp T) : comb3 T (extr3 T f) = f := by
  refine ext_c3 fun a b l => ?_
  rw [c3_comb3]
  split_ifs with h
  · rfl
  · exact (hf a b l h).symm

lemma extr3_comb3 (T : Finset (ℕ × ℕ × ℕ)) (c : T → F) : extr3 T (comb3 T c) = c := by
  ext q
  change c3 (comb3 T c) q.1.1 q.1.2.1 q.1.2.2 = c q
  rw [c3_comb3, dif_pos q.2]

lemma comb3_injective (T : Finset (ℕ × ℕ × ℕ)) : Function.Injective (comb3 (F := F) T) :=
  Function.LeftInverse.injective (extr3_comb3 T)

lemma range_comb3 (T : Finset (ℕ × ℕ × ℕ)) : LinearMap.range (comb3 (F := F) T) = supp T := by
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    exact comb3_mem_supp T c
  · intro hf
    exact ⟨_, comb3_extr3 hf⟩

theorem finrank_supp (T : Finset (ℕ × ℕ × ℕ)) : finrank F (supp (F := F) T) = T.card := by
  rw [← range_comb3, LinearMap.finrank_range_of_inj (comb3_injective T),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

instance (T : Finset (ℕ × ℕ × ℕ)) : Module.Finite F (supp (F := F) T) := by
  rw [← range_comb3]
  infer_instance

end Supp

end P64Found
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64FoundSupp

-- Source unit ExceptionalSupport.lean
section UnitOfExceptionalSupport
set_option Elab.async false

-- merged module ExceptionalSystem
section Merged_ExceptionalSystem
set_option Elab.async false

/-! The actual linear recursion of quotient tests at an exceptional fibre.
The auxiliary at step i is a trivariate polynomial supported on a finite box. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
open Polynomial P64Found B6402ExceptionalFibres
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K]
abbrev Fibre (K : Type*) [Field K] := Polynomial (Polynomial (Polynomial K))
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

def box (r w z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (r+1) ×ˢ (Finset.range (w+1) ×ˢ Finset.range (z+1))

def testBox (s J T H i : ℕ) := box (s+3*i) (J+5*i) (T+i*H)
def auxBox (s J T H d i : ℕ) := box (s+3*i) (J+5*i-d) (T+i*H-H)

theorem card_box (r w z : ℕ) : (box r w z).card=(r+1)*((w+1)*(z+1)) := by
  simp [box]

abbrev Aux (K : Type*) (b : ℕ) (B : ℕ → Finset (ℕ×ℕ×ℕ)) :=
  (i : Fin b) → (B i.val → K)

variable {U : Type*} [AddCommGroup U] [Module K U]

noncomputable def divMap : (Fibre K)[X] →ₗ[K] (Fibre K)[X] where
  toFun p := p.divX
  map_add' _ _ := divX_add
  map_smul' c p := by apply Polynomial.ext; intro n; simp only [coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]

noncomputable def constMap : Fibre K →ₗ[K] (Fibre K)[X] where
  toFun p := C p
  map_add' _ _ := map_add _ _ _
  map_smul' c p := by exact (Polynomial.smul_C c p).symm

noncomputable def constantTerm : (Fibre K)[X] →ₗ[K] Fibre K where
  toFun p := p.coeff 0
  map_add' _ _ := coeff_add _ _ _
  map_smul' _ _ := Polynomial.coeff_smul _ _ _

noncomputable def layer (F : (Fibre K)[X]) (a : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) : ℕ → U →ₗ[K] (Fibre K)[X]
  | 0 => g
  | i+1 => divMap.comp
      (((LinearMap.mulLeft K (C a)).comp (layer F a g Q i)) -
       ((LinearMap.mulLeft K F).comp (constMap.comp (Q i))))

noncomputable def errorTerm (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (i : ℕ) : U →ₗ[K] Fibre K :=
  constantTerm.comp (layer F a g Q i) - (LinearMap.mulLeft K L).comp (Q i)

noncomputable def equations (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) : U →ₗ[K] ((i : Fin b) → rows i.val → K) :=
  LinearMap.pi fun i => (extr3 (rows i.val)).comp (errorTerm F a L g Q i.val)

theorem kernel_error (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) (u : U)
    (cover : ∀ i< b, errorTerm F a L g Q i u ∈ supp (rows i))
    (zero : equations F a L g Q b rows u=0) (i : ℕ) (hi : i< b) :
    ((layer F a g Q i) u).coeff 0 = L*(Q i u) := by
  have h : extr3 (rows i) (errorTerm F a L g Q i u)=0 := congrFun zero ⟨i,hi⟩
  have e := comb3_extr3 (cover i hi)
  rw [h,map_zero] at e
  exact sub_eq_zero.mp e.symm

theorem kernel_remainder (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) (u : U)
    (cover : ∀ i< b, errorTerm F a L g Q i u ∈ supp (rows i))
    (zero : equations F a L g Q b rows u=0) :
    remainderConditions F a L b (g u) := by
  have go (n i : ℕ) (bound : i+n≤ b) : remainderConditions F a L n (layer F a g Q i u) := by
    induction n generalizing i with
    | zero => trivial
    | succ n ih =>
      refine ⟨Q i u,kernel_error F a L g Q b rows u cover zero i (by omega),?_⟩
      exact ih (i+1) (by omega)
  exact go b 0 (by omega)

theorem zero_quotients (F : (Fibre K)[X]) (a L : Fibre K) (hn : L≠0)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) (u : U)
    (cover : ∀ i< b, errorTerm F a L g Q i u ∈ supp (rows i))
    (zero : equations F a L g Q b rows u=0) (hg : g u=0) :
    ∀ i< b, Q i u=0 := by
  have go (i : ℕ) (hi : i≤ b) : layer F a g Q i u=0 := by
    induction i with
    | zero => exact hg
    | succ i ih =>
      have hprev := ih (by omega)
      have hq := kernel_error F a L g Q b rows u cover zero i (by omega)
      rw [hprev,coeff_zero] at hq
      have hq' := (mul_eq_zero.mp hq.symm).resolve_left hn
      change (C a * (layer F a g Q i u)-F*C (Q i u)).divX=0
      simp [hprev,hq']
  intro i hi
  have hq := kernel_error F a L g Q b rows u cover zero i hi
  rw [go i hi.le,coeff_zero] at hq
  exact (mul_eq_zero.mp hq.symm).resolve_left hn

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem

end Merged_ExceptionalSystem

-- merged module ExceptionalSupport
section Merged_ExceptionalSupport
set_option Elab.async false

/-! The finite rectangular support for the exceptional-fibre recursion,
including all positive t-slices that feed the next constant term. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
open Polynomial P64Found B6402ExceptionalSystem
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

structure Bounds (p : Fibre K) (r w z : ℕ) : Prop where
  slope : WtLE 1 0 0 r p
  ordinate : WtLE 0 1 0 w p
  seed : WtLE 0 0 1 z p

theorem in_box (p : Fibre K) (r w z : ℕ) : p∈supp (box r w z) ↔ Bounds p r w z := by
  constructor
  · intro h
    have limits (a b l : ℕ) (hn : c3 p a b l≠0) : a≤ r ∧ b≤ w ∧ l≤ z := by
      have hp : (a,b,l)∈box r w z := by
        by_contra ha
        exact hn (h a b l ha)
      simpa [box] using hp
    exact ⟨fun a b l h => by simpa using (limits a b l h).1,
      fun a b l h => by simpa using (limits a b l h).2.1,
      fun a b l h => by simpa using (limits a b l h).2.2⟩
  · intro h a b l ha
    by_contra hn
    apply ha
    have a1 := h.slope a b l hn
    have a2 := h.ordinate a b l hn
    have a3 := h.seed a b l hn
    simpa [box] using (show a≤ r ∧ b≤ w ∧ l≤ z by simp at a1 a2 a3; exact ⟨a1,a2,a3⟩)

theorem Bounds.mul {p q : Fibre K} {r w z r' w' z' : ℕ} (h : Bounds p r w z)
    (h' : Bounds q r' w' z') : Bounds (p*q) (r+r') (w+w') (z+z') :=
  ⟨h.slope.mul h'.slope,h.ordinate.mul h'.ordinate,h.seed.mul h'.seed⟩

theorem Bounds.mono {p : Fibre K} {r w z r' w' z' : ℕ} (h : Bounds p r w z)
    (hr : r≤ r') (hw : w≤ w') (hz : z≤ z') : Bounds p r' w' z' :=
  ⟨h.slope.mono hr,h.ordinate.mono hw,h.seed.mono hz⟩

theorem Bounds.sub {p q : Fibre K} {r w z : ℕ} (h : Bounds p r w z) (h' : Bounds q r w z) :
    Bounds (p-q) r w z := by
  apply (in_box _ _ _ _).mp
  intro a b l ho
  have hp := (in_box _ _ _ _).mpr h a b l ho
  have hq := (in_box _ _ _ _).mpr h' a b l ho
  change ((p.coeff b).coeff a).coeff l=0 at hp
  change ((q.coeff b).coeff a).coeff l=0 at hq
  simp only [c3,coeff_sub,hp,hq,sub_self]

variable {U : Type*} [AddCommGroup U] [Module K U]

theorem covered (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (u : U)
    (mR J T H d b : ℕ) (hT : H≤ T) (hd : d≤ J)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g u).coeff j) (mR+3*j) J T)
    (hQ : ∀ i< b, Bounds (Q i u) (mR+3*i) (J+5*i-d) (T+i*H-H)) :
    ∀ i< b, errorTerm F a L g Q i u ∈ supp (testBox mR J T H i) := by
  have step (i : ℕ) (hi : i≤ b) (j : ℕ) :
      Bounds ((layer F a g Q i u).coeff j) (mR+3*(i+j)) (J+5*i) (T+i*H) := by
    induction i generalizing j with
    | zero => simpa [layer] using hG j
    | succ i ih =>
      have ha' := ha.mul (ih (by omega) (j+1))
      have hf' := (hF j).mul (hQ i (by omega))
      change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
      rw [coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
      apply (ha'.mono (by omega) (by omega) (by rw [Nat.succ_mul]; omega)).sub
      apply hf'.mono (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
  intro i hi
  apply (in_box _ _ _ _).mpr
  have one := step i hi.le 0
  have two := hL.mul (hQ i hi)
  change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
  apply (one.mono (by omega) le_rfl le_rfl).sub
  exact two.mono (by omega) (by omega) (by omega)

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport

end Merged_ExceptionalSupport
end UnitOfExceptionalSupport
