import ProximityPrize.SubmissionLower.Jet4_SymbolicPower
import ProximityPrize.SubmissionLower.RingHomShortcuts
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import ArkLib.ToMathlib.MvPolynomial.SupportWeight
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shape and quotient estimates used by Part41 and Join03. All extracts
are from the lower submission at 26c6d07, in the original namespaces. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

-- Contact83Low48BentSupport and Low48BentCycleCap
namespace Contact83Low48BentLattice
open K1_13 (Shape)
abbrev Cap := Shape × ℕ
def Chamber (a : Cap) : Prop := a.1.j ≤ a.1.b ∧ 3 * a.1.t ≤ a.1.j ∧ 2 * a.2 ≤ a.1.t
end Contact83Low48BentLattice

namespace Contact83Low48BentSupport
open Contact83Low48BentLattice
open K1_13 (Shape)
noncomputable section

def graph (p : Shape) : Cap := (⟨max p.b (p.j + 1), p.j + 1, p.t + 1⟩, 1)

def lifted (p : Shape) (k : ℕ) : Cap :=
  (⟨1 + k * (p.b - 1), 4 + k * (p.j - 2), 2 + k * p.t⟩, min (1 + k) ((2 + k * p.t) / 2))
theorem graph_chamber {p : Shape} (ht : 1 ≤ p.t) (hj : 3 * p.t + 3 ≤ p.j) :
    Chamber (graph p) := by
  simp only [Chamber, graph]
  exact ⟨le_max_right _ _, by omega, by omega⟩

theorem lifted_chamber {p : Shape} (hb : p.j ≤ p.b) (hj : 3 * p.t + 3 ≤ p.j)
    {k : ℕ} (hk : 3 ≤ k) : Chamber (lifted p k) := by
  have hkB := Nat.mul_le_mul_left k (show p.j ≤ p.b from hb)
  have hkJ := Nat.mul_le_mul_left k (show 3 * p.t + 3 ≤ p.j from hj)
  rw [Nat.mul_add, ← Nat.mul_left_comm 3] at hkJ
  simp only [Chamber, lifted, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm k 2]
  have hmin : min (1 + k) ((2 + k * p.t) / 2) ≤ (2 + k * p.t) / 2 := min_le_right _ _
  omega
end
end Contact83Low48BentSupport

namespace Contact83Low48Price
noncomputable section
open K1_13 (Shape)
abbrev BentCap := Shape × ℕ
def bentIntegral (B J T H : ℤ) : ℤ :=
  -576 * H ^ 5 + 160 * T ^ 2 * H ^ 3 - 480 * T ^ 3 * H ^ 2 + 540 * T ^ 4 * H
  + 960 * J * H ^ 4 - 320 * J * T * H ^ 3 + 960 * J * T ^ 2 * H ^ 2 - 1200 * J * T ^ 3 * H
  - 480 * J ^ 2 * H ^ 3 - 480 * J ^ 2 * T * H ^ 2 + 840 * J ^ 2 * T ^ 2 * H
  + 240 * J ^ 3 * H ^ 2 - 240 * J ^ 3 * T * H - 960 * B * H ^ 4 + 640 * B * T * H ^ 3
  - 1440 * B * T ^ 2 * H ^ 2 + 1440 * B * T ^ 3 * H + 640 * B * J * H ^ 3
  + 960 * B * J * T * H ^ 2 - 1440 * B * J * T ^ 2 * H - 480 * B * J ^ 2 * H ^ 2
  + 480 * B * J ^ 2 * T * H

def addBent (p q : BentCap) : BentCap := (p.1.plus q.1, p.2 + q.2)

def ambientMix (caps : List BentCap) : ℕ :=
  (caps.sublists.foldl (fun acc boxes =>
    let s := boxes.foldl addBent (⟨0,0,0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) *
      bentIntegral s.1.b s.1.j s.1.t s.2) 0).toNat
end
end Contact83Low48Price

-- Jet4_Subcase2bCore
namespace Koala6978.Jet4.Subcase2bCore

noncomputable section

/-! ## Section 1: Finite-Field & Infinite-Field Subspace Covering Avoidance -/

section SubspaceAvoidance

open MvPolynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
/-- **Infinite-field subspace covering avoidance:**
Over an infinite field `k`, a `k`-vector space `V` cannot be covered by any finite family
of proper `k`-subspaces. -/
theorem exists_notMem_biUnion_proper_submodules_infinite {k V ι : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V]
    (S : Finset ι) (U : ι → Submodule k V) (hprop : ∀ i ∈ S, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ S, v ∉ U i := by
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : ↥S => U i.val) (fun i => hprop i.val i.property)
  exact ⟨v, fun i hi => hv ⟨i, hi⟩⟩
/-- Exact weighted-degree additivity `(a * b).weightedTotalDegree w = a.weightedTotalDegree w + b.weightedTotalDegree w`
over any field `k` for nonzero polynomials `a, b`. -/
theorem weightedTotalDegree_mul_eq {n : ℕ} {k : Type*} [Field k] (w : Fin n → ℕ)
    {a b : MvPolynomial (Fin n) k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).weightedTotalDegree w = a.weightedTotalDegree w + b.weightedTotalDegree w := by
  classical
  apply le_antisymm (MvPolynomial.weightedTotalDegree_mul_le w a b)
  let key : (Fin n →₀ ℕ) → ℕ ×ₗ Lex (Fin n →₀ ℕ) := fun m => toLex (Finsupp.weight w m, toLex m)
  have hkey_inj : Function.Injective key := fun m₁ m₂ h => by
    have h2 := congrArg (fun x => (ofLex x).2) h
    exact toLex.injective h2
  have hkey_add : ∀ m₁ m₂ : Fin n →₀ ℕ, key (m₁ + m₂) =
      toLex ((ofLex (key m₁)).1 + (ofLex (key m₂)).1, (ofLex (key m₁)).2 + (ofLex (key m₂)).2) := by
    intro m₁ m₂
    simp only [key, map_add]
    rfl
  have hmax : ∀ {S : Finset (Fin n →₀ ℕ)}, S.Nonempty →
      ∃ m ∈ S, ∀ u ∈ S, key u ≤ key m := fun {S} hS => by
    obtain ⟨m, hm, hge⟩ := Finset.exists_max_image S key hS
    exact ⟨m, hm, hge⟩
  obtain ⟨ma, hma, hma_max⟩ := hmax (MvPolynomial.support_nonempty.mpr ha)
  obtain ⟨mb, hmb, hmb_max⟩ := hmax (MvPolynomial.support_nonempty.mpr hb)
  have hwa : Finsupp.weight w ma = a.weightedTotalDegree w := by
    apply le_antisymm
    · exact Finset.le_sup (f := fun m => Finsupp.weight w m) hma
    · exact Finset.sup_le fun u hu => by
        have hle := hma_max u hu
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Prod.Lex.lt_iff] at hlt
          rcases hlt with h1 | ⟨h1, _⟩
          · exact h1.le
          · exact h1.le
        · exact (congrArg (fun x => (ofLex x).1) heq).le
  have hwb : Finsupp.weight w mb = b.weightedTotalDegree w := by
    apply le_antisymm
    · exact Finset.le_sup (f := fun m => Finsupp.weight w m) hmb
    · exact Finset.sup_le fun u hu => by
        have hle := hmb_max u hu
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Prod.Lex.lt_iff] at hlt
          rcases hlt with h1 | ⟨h1, _⟩
          · exact h1.le
          · exact h1.le
        · exact (congrArg (fun x => (ofLex x).1) heq).le
  have hunique : ∀ u ∈ a.support, ∀ v ∈ b.support, u + v = ma + mb → u = ma ∧ v = mb := by
    intro u hu v hv huv
    have h1 := hma_max u hu
    have h2 := hmb_max v hv
    have hlt_imp : ∀ {x y : ℕ ×ₗ Lex (Fin n →₀ ℕ)}, x ≤ y → x ≠ y → x < y :=
      fun hle hne => lt_of_le_of_ne hle hne
    have hadd_lt_left : ∀ {x₁ y₁ x₂ y₂ : ℕ ×ₗ Lex (Fin n →₀ ℕ)},
        x₁ < y₁ → x₂ ≤ y₂ →
        toLex ((ofLex x₁).1 + (ofLex x₂).1, (ofLex x₁).2 + (ofLex x₂).2) <
        toLex ((ofLex y₁).1 + (ofLex y₂).1, (ofLex y₁).2 + (ofLex y₂).2) := by
      intro x₁ y₁ x₂ y₂ hlt₁ hle₂
      rw [Prod.Lex.lt_iff] at hlt₁ ⊢
      simp only [ofLex_toLex]
      rcases lt_or_eq_of_le hle₂ with hlt₂ | rfl
      · rw [Prod.Lex.lt_iff] at hlt₂
        rcases hlt₁ with h1 | ⟨h1, h1'⟩ <;> rcases hlt₂ with h2 | ⟨h2, h2'⟩
        · exact Or.inl (Nat.add_lt_add h1 h2)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, add_lt_add h1' h2'⟩
      · rcases hlt₁ with h1 | ⟨h1, h1'⟩
        · exact Or.inl (Nat.add_lt_add_right h1 _)
        · exact Or.inr ⟨by omega, add_lt_add_of_lt_of_le h1' le_rfl⟩
    have hu_eq : u = ma := by
      by_contra hne
      have hlt := hadd_lt_left (hlt_imp h1 (fun he => hne (hkey_inj he))) h2
      rw [← hkey_add, ← hkey_add, huv] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hu_eq, add_left_cancel (hu_eq ▸ huv)⟩
  have hcoeff : (a * b).coeff (ma + mb) = a.coeff ma * b.coeff mb := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (ma, mb)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 ∈ a.support
      · by_cases h2 : x.2 ∈ b.support
        · obtain ⟨rfl, rfl⟩ := hunique x.1 h1 x.2 h2 hx
          exact (hne rfl).elim
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)
  have hmem : ma + mb ∈ (a * b).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hma) (MvPolynomial.mem_support_iff.mp hmb)
  have hle : Finsupp.weight w (ma + mb) ≤ (a * b).weightedTotalDegree w :=
    Finset.le_sup (f := fun m => Finsupp.weight w m) hmem
  rwa [map_add, hwa, hwb] at hle

/-- Exact total-degree additivity over any field `k`. -/
theorem totalDegree_mul_eq {n : ℕ} {k : Type*} [Field k]
    {a b : MvPolynomial (Fin n) k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  have h := weightedTotalDegree_mul_eq (1 : Fin n → ℕ) ha hb
  simpa only [MvPolynomial.weightedTotalDegree_one] using h

/-- Every irreducible polynomial in `MvPolynomial (Fin n) k` has `totalDegree ≥ 1`. -/
theorem one_le_totalDegree_of_irreducible {n : ℕ} {k : Type*} [Field k]
    {p : MvPolynomial (Fin n) k} (hp : Irreducible p) : 1 ≤ p.totalDegree := by
  by_contra h
  have h0 : p.totalDegree = 0 := by omega
  have hC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc : p.coeff 0 ≠ 0 := fun hz => hp.ne_zero (by rw [hC, hz, map_zero])
  exact hp.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
/-- Coprimality criterion in a UFD: if no irreducible factor of `f₁` divides `f₂`, then
`IsRelPrime f₁ f₂`. -/
theorem isRelPrime_of_forall_normalizedFactors_not_dvd {n : ℕ} {k : Type*} [Field k]
    [NormalizationMonoid (MvPolynomial (Fin n) k)]
    {f₁ f₂ : MvPolynomial (Fin n) k} (hf₁ : f₁ ≠ 0)
    (hndvd : ∀ p ∈ normalizedFactors f₁, ¬ p ∣ f₂) :
    IsRelPrime f₁ f₂ := by
  intro d hd₁ hd₂
  by_contra hnu
  have hd0 : d ≠ 0 := fun hz => hf₁ (zero_dvd_iff.mp (hz ▸ hd₁))
  obtain ⟨p, hp_irr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
  obtain ⟨q, hq_mem, hqp⟩ := exists_mem_normalizedFactors_of_dvd hf₁ hp_irr (hpd.trans hd₁)
  exact hndvd q hq_mem (hqp.symm.dvd.trans (hpd.trans hd₂))
end SubspaceAvoidance

/-! ## Section 2: Sub-Box Grassmann + UFD GCD Splitting Lemma -/

section SubBoxGrassmannGCD

open MvPolynomial Finset
open scoped BigOperators

/-- 3-component shape `(totalDegree, indexDegree, degreeOf 3)` of a 4-variable polynomial. -/
def shape4 {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) : K1_13.Shape :=
  ⟨f.totalDegree, f.weightedTotalDegree (fun i : Fin 4 => i.val), f.degreeOf 3⟩

theorem shape4_b_eq {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    (shape4 f).b = f.weightedTotalDegree (1 : Fin 4 → ℕ) :=
  (MvPolynomial.weightedTotalDegree_one f).symm

theorem shape4_j_eq {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    (shape4 f).j = f.weightedTotalDegree (fun i : Fin 4 => i.val) := rfl

theorem shape4_t_eq {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    (shape4 f).t = f.weightedTotalDegree (Pi.single (3 : Fin 4) 1) :=
  (MvPolynomial.weightedTotalDegree_piSingle (3 : Fin 4) f).symm

/-- Exact additivity of `shape4` under multiplication of nonzero polynomials over any field `k`. -/
theorem shape4_mul_eq {k : Type*} [Field k] {a b : MvPolynomial (Fin 4) k}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (shape4 (a * b)).b = (shape4 a).b + (shape4 b).b ∧
    (shape4 (a * b)).j = (shape4 a).j + (shape4 b).j ∧
    (shape4 (a * b)).t = (shape4 a).t + (shape4 b).t := by
  refine ⟨totalDegree_mul_eq ha hb, weightedTotalDegree_mul_eq (fun i : Fin 4 => i.val) ha hb, ?_⟩
  rw [shape4_t_eq, shape4_t_eq, shape4_t_eq]
  exact weightedTotalDegree_mul_eq (Pi.single (3 : Fin 4) 1) ha hb

/-- Monomial support of the 4-variable box `Box₄(B, J, T)`. -/
def Box4Support (B J T : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m.sum (fun _ c => c) ≤ B ∧ m.sum (fun i c => i.val * c) ≤ J ∧ m 3 ≤ T}

/-- Submodule of `MvPolynomial (Fin 4) k` supported in `Box₄(B, J, T)`. -/
def Box4Submodule (k : Type*) [Field k] (B J T : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (Box4Support B J T)

theorem mem_box4Submodule_iff {k : Type*} [Field k] {B J T : ℕ} {f : MvPolynomial (Fin 4) k} :
    f ∈ Box4Submodule k B J T ↔
      (shape4 f).b ≤ B ∧ (shape4 f).j ≤ J ∧ (shape4 f).t ≤ T := by
  rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, Box4Support, shape4, MvPolynomial.totalDegree,
    MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => (h m hm).2.2⟩
    · simpa only [Finsupp.degree] using (h m hm).1
    · simpa only [Finsupp.weight_apply, smul_eq_mul, mul_comm] using (h m hm).2.1
  · rintro ⟨hb, hj, ht⟩ m hm
    refine ⟨?_, ?_, ht m hm⟩
    · simpa only [Finsupp.degree] using hb m hm
    · simpa only [Finsupp.weight_apply, smul_eq_mul, mul_comm] using hj m hm
/-- Quotient subspace `W / h := { q | h * q ∈ W }`. -/
def quotientSubmodule {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k) :
    Submodule k (MvPolynomial (Fin n) k) where
  carrier := {q | h * q ∈ W}
  add_mem' {a b} ha hb := by
    change h * (a + b) ∈ W
    rw [mul_add]
    exact W.add_mem ha hb
  zero_mem' := by
    change h * 0 ∈ W
    rw [mul_zero]
    exact W.zero_mem
  smul_mem' c {a} ha := by
    change h * (c • a) ∈ W
    rw [mul_smul_comm]
    exact W.smul_mem c ha

/-- Linear equivalence `quotientSubmodule W h ≃ₗ[k] W` when `h ≠ 0` divides every `f ∈ W`. -/
def quotientSubmoduleEquiv {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) {h : MvPolynomial (Fin n) k}
    (hh : h ≠ 0) (hdvd : ∀ f ∈ W, h ∣ f) :
    quotientSubmodule W h ≃ₗ[k] W :=
  LinearEquiv.ofBijective
    ({ toFun := fun q => ⟨h * q.val, q.property⟩
       map_add' := fun a b => Subtype.ext (mul_add h a.val b.val)
       map_smul' := fun c a => Subtype.ext (mul_smul_comm c h a.val) } :
       quotientSubmodule W h →ₗ[k] W)
    ⟨fun a b hab => Subtype.ext (mul_left_cancel₀ hh (congrArg Subtype.val hab)),
     fun ⟨f, hf⟩ => by
       obtain ⟨q, hq⟩ := hdvd f hf
       exact ⟨⟨q, by change h * q ∈ W; rw [← hq]; exact hf⟩, Subtype.ext hq.symm⟩⟩

theorem finrank_quotientSubmodule {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) {h : MvPolynomial (Fin n) k}
    (hh : h ≠ 0) (hdvd : ∀ f ∈ W, h ∣ f) :
    Module.finrank k (quotientSubmodule W h) = Module.finrank k W :=
  (quotientSubmoduleEquiv W hh hdvd).finrank_eq
/-- Downward box-shifting for `Box4Submodule`: dividing out a common divisor `h` shifts
`Box₄(b₂, j₂, t₂)` down to `Box₄(b₂ - b(h), j₂ - j(h), t₂ - t(h))`. -/
theorem quotientSubmodule_le_box4_sub {k : Type*} [Field k] {b₂ j₂ t₂ : ℕ}
    {W₂ : Submodule k (MvPolynomial (Fin 4) k)} (hW₂ : W₂ ≤ Box4Submodule k b₂ j₂ t₂)
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0) :
    quotientSubmodule W₂ h ≤
      Box4Submodule k (b₂ - (shape4 h).b) (j₂ - (shape4 h).j) (t₂ - (shape4 h).t) := by
  intro q hq
  rw [mem_box4Submodule_iff]
  by_cases hq0 : q = 0
  · subst hq0
    simp [shape4, MvPolynomial.weightedTotalDegree]
  · have hm := mem_box4Submodule_iff.mp (hW₂ hq)
    have hadd := shape4_mul_eq hh hq0
    omega
end SubBoxGrassmannGCD
/-- Local symbolic power membership `f ∈ P^{(r)}` (order `≥ r` in `Localization.AtPrime P`). -/
def MemSymbolicPower {n : ℕ} {k : Type*} [Field k]
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] (r : ℕ) (f : MvPolynomial (Fin n) k) : Prop :=
  algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) f ∈
    IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ r
/-! ## Section 5: Direct 5D `B_A(g₀; p, q)` Bilinear Form Wrapper -/

section BentBilinearForm

open K1_13 (Shape InBox)

/-- Graph cap of `g₀` (`Contact83Low48BentSupport.graph g₀`). -/
def bentGraph77 (g₀ : Shape) : Contact83Low48Price.BentCap := Contact83Low48BentSupport.graph g₀

/-- `k`-step lifted cap of `g₀` (`Contact83Low48BentSupport.lifted g₀ k`). -/
def bentLift77 (k : ℕ) (g₀ : Shape) : Contact83Low48Price.BentCap := Contact83Low48BentSupport.lifted g₀ k

/-- Direct 5D `B_A(g₀; p, q)` mixed-volume wrapper over `Contact83Low48Price.ambientMix` at
`L = K1_13.taylorLength = 133,672`. -/
def B_A (g₀ p q : Shape) : ℕ :=
  Contact83Low48Price.ambientMix
    [(p, 0), (q, 0), bentGraph77 g₀,
     bentLift77 (K1_13.taylorLength - 4) g₀,
     bentLift77 (K1_13.taylorLength - 3) g₀]

/-- Signed integer version of `Contact83Low48Price.ambientMix` on a 5-tuple of caps. -/
def ambientMixZ (c0 c1 c2 c3 c4 : Contact83Low48Price.BentCap) : ℤ :=
  ([c0, c1, c2, c3, c4].sublists.foldl (fun acc boxes =>
    let s := boxes.foldl Contact83Low48Price.addBent (⟨0, 0, 0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) *
      Contact83Low48Price.bentIntegral s.1.b s.1.j s.1.t s.2) 0)

theorem ambientMix_eq_toNat (c0 c1 c2 c3 c4 : Contact83Low48Price.BentCap) :
    Contact83Low48Price.ambientMix [c0, c1, c2, c3, c4] = (ambientMixZ c0 c1 c2 c3 c4).toNat := rfl

private def dStep (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h

private theorem dStep_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStep b1 j1 t1 h1 (dStep b2 j2 t2 h2 f) = dStep b2 j2 t2 h2 (dStep b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStep
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring

private theorem ambientMixZ_eq_d5 (c0 c1 c2 c3 c4 : Contact83Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStep c0.1.b c0.1.j c0.1.t c0.2
        (dStep c1.1.b c1.1.j c1.1.t c1.2
          (dStep c2.1.b c2.1.j c2.1.t c2.2
            (dStep c3.1.b c3.1.j c3.1.t c3.2
              (dStep c4.1.b c4.1.j c4.1.t c4.2 Contact83Low48Price.bentIntegral)))) 0 0 0 0 := by
  unfold ambientMixZ
  have hsub : [c0, c1, c2, c3, c4].sublists =
      [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2],
       [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
       [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4],
       [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4],
       [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := rfl
  rw [hsub]
  rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
  rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
  rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
  rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
  rcases c4 with ⟨⟨b4, j4, t4⟩, h4⟩
  simp only [List.foldl, List.length, Contact83Low48Price.addBent, K1_13.Shape.plus, dStep,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring

/-- **Unconditional symmetry of `B_A`:** `B_A g₀ p q = B_A g₀ q p`. -/
theorem B_A_symm (g₀ p q : Shape) : B_A g₀ p q = B_A g₀ q p := by
  unfold B_A
  rw [ambientMix_eq_toNat, ambientMix_eq_toNat, ambientMixZ_eq_d5, ambientMixZ_eq_d5]
  rw [dStep_comm (p.b : ℤ) p.j p.t (0 : ℕ) (q.b : ℤ) q.j q.t (0 : ℕ)]

/-- Exact symmetric trilinear polarization `pol3 f (u₂,v₂,w₂,h₂) (u₃,v₃,w₃,h₃) (u₄,v₄,w₄,h₄)`
for 3-factor monomials in Chamber coordinates `(u, v, w, h) = (B - J, J - 3T, T - 2H, H)`. -/
private def s3 (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ) : ℤ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2

private theorem s3_nonneg {a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ}
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) :
    0 ≤ s3 a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
  unfold s3; positivity

/-- Chamber-coordinate bilinear form for `ambientMixZ (p, 0) (q, 0) c₂ c₃ c₄` with
`uᵢ = bᵢ - jᵢ`, `vᵢ = jᵢ - 3 tᵢ`, `wᵢ = tᵢ - 2 hᵢ`, `hᵢ = cᵢ.2`. -/
private def chamberMixZ (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3 u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3 u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

/-- Exact polynomial identity equating `ambientMixZ (p, 0) (q, 0) c₂ c₃ c₄` with the manifestly
Chamber-positive bilinear form `chamberMixZ`. -/
private theorem ambientMixZ_eq_chamberMixZ (p q : Shape) (c2 c3 c4 : Contact83Low48Price.BentCap) :
    ambientMixZ (p, 0) (q, 0) c2 c3 c4 =
      chamberMixZ p.b p.j p.t q.b q.j q.t
        (c2.1.b - c2.1.j) (c2.1.j - 3 * c2.1.t) (c2.1.t - 2 * c2.2) c2.2
        (c3.1.b - c3.1.j) (c3.1.j - 3 * c3.1.t) (c3.1.t - 2 * c3.2) c3.2
        (c4.1.b - c4.1.j) (c4.1.j - 3 * c4.1.t) (c4.1.t - 2 * c4.2) c4.2 := by
  rw [ambientMixZ_eq_d5]
  -- Eliminate all 32 `bentIntegral` evaluations via `dStep` on each monomial of `bentIntegral`
  -- Factor `dStep` directly on `(p, 0), (q, 0), c2, c3, c4` by generalizing the 18 integer coordinates!
  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStep pb pj pt 0
        (dStep qb qj qt 0
          (dStep b2 j2 t2 h2
            (dStep b3 j3 t3 h3
              (dStep b4 j4 t4 h4 Contact83Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZ pb pj pt qb qj qt
        (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2
        (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3
        (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
    -- Compute `dStep pb pj pt 0 (dStep qb qj qt 0 bentIntegral)` explicitly as (deg-3 part) + (deg-≤ 2 remainder),
    -- then apply `dStep` for `c2, c3, c4` (which annihilates the deg-≤ 2 remainder!).
    let ch : ℤ := 2160 * pt * qt ^ 3 - 3600 * pt * qj * qt ^ 2 + 1680 * pt * qj ^ 2 * qt -
      240 * pt * qj ^ 3 + 4320 * pt * qb * qt ^ 2 - 2880 * pt * qb * qj * qt +
      480 * pt * qb * qj ^ 2 + 3240 * pt ^ 2 * qt ^ 2 - 3600 * pt ^ 2 * qj * qt +
      840 * pt ^ 2 * qj ^ 2 + 4320 * pt ^ 2 * qb * qt - 1440 * pt ^ 2 * qb * qj +
      2160 * pt ^ 3 * qt - 1200 * pt ^ 3 * qj + 1440 * pt ^ 3 * qb - 1200 * pj * qt ^ 3 +
      1680 * pj * qj * qt ^ 2 - 720 * pj * qj ^ 2 * qt - 1440 * pj * qb * qt ^ 2 +
      960 * pj * qb * qj * qt - 3600 * pj * pt * qt ^ 2 + 3360 * pj * pt * qj * qt -
      720 * pj * pt * qj ^ 2 - 2880 * pj * pt * qb * qt + 960 * pj * pt * qb * qj -
      3600 * pj * pt ^ 2 * qt + 1680 * pj * pt ^ 2 * qj - 1440 * pj * pt ^ 2 * qb +
      840 * pj ^ 2 * qt ^ 2 - 720 * pj ^ 2 * qj * qt + 480 * pj ^ 2 * qb * qt +
      1680 * pj ^ 2 * pt * qt - 720 * pj ^ 2 * pt * qj + 480 * pj ^ 2 * pt * qb -
      240 * pj ^ 3 * qt + 1440 * pb * qt ^ 3 - 1440 * pb * qj * qt ^ 2 +
      480 * pb * qj ^ 2 * qt + 4320 * pb * pt * qt ^ 2 - 2880 * pb * pt * qj * qt +
      480 * pb * pt * qj ^ 2 + 4320 * pb * pt ^ 2 * qt - 1440 * pb * pt ^ 2 * qj -
      1440 * pb * pj * qt ^ 2 + 960 * pb * pj * qj * qt - 2880 * pb * pj * pt * qt +
      960 * pb * pj * pt * qj + 480 * pb * pj ^ 2 * qt
    let chh : ℤ := -1440 * pt * qt ^ 2 + 1920 * pt * qj * qt - 480 * pt * qj ^ 2 -
      2880 * pt * qb * qt + 960 * pt * qb * qj - 1440 * pt ^ 2 * qt + 960 * pt ^ 2 * qj -
      1440 * pt ^ 2 * qb + 960 * pj * qt ^ 2 - 960 * pj * qj * qt + 720 * pj * qj ^ 2 +
      960 * pj * qb * qt - 960 * pj * qb * qj + 1920 * pj * pt * qt - 960 * pj * pt * qj +
      960 * pj * pt * qb - 480 * pj ^ 2 * qt + 720 * pj ^ 2 * qj - 480 * pj ^ 2 * qb -
      1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 480 * pb * qj ^ 2 - 2880 * pb * pt * qt +
      960 * pb * pt * qj + 960 * pb * pj * qt - 960 * pb * pj * qj
    let cth : ℤ := 6480 * pt * qt ^ 2 - 7200 * pt * qj * qt + 1680 * pt * qj ^ 2 +
      8640 * pt * qb * qt - 2880 * pt * qb * qj + 6480 * pt ^ 2 * qt - 3600 * pt ^ 2 * qj +
      4320 * pt ^ 2 * qb - 3600 * pj * qt ^ 2 + 3360 * pj * qj * qt - 720 * pj * qj ^ 2 -
      2880 * pj * qb * qt + 960 * pj * qb * qj - 7200 * pj * pt * qt + 3360 * pj * pt * qj -
      2880 * pj * pt * qb + 1680 * pj ^ 2 * qt - 720 * pj ^ 2 * qj + 480 * pj ^ 2 * qb +
      4320 * pb * qt ^ 2 - 2880 * pb * qj * qt + 480 * pb * qj ^ 2 + 8640 * pb * pt * qt -
      2880 * pb * pt * qj - 2880 * pb * pj * qt + 960 * pb * pj * qj
    let cjh : ℤ := -3600 * pt * qt ^ 2 + 3360 * pt * qj * qt - 720 * pt * qj ^ 2 -
      2880 * pt * qb * qt + 960 * pt * qb * qj - 3600 * pt ^ 2 * qt + 1680 * pt ^ 2 * qj -
      1440 * pt ^ 2 * qb + 1680 * pj * qt ^ 2 - 1440 * pj * qj * qt + 960 * pj * qb * qt +
      3360 * pj * pt * qt - 1440 * pj * pt * qj + 960 * pj * pt * qb - 720 * pj ^ 2 * qt -
      1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 2880 * pb * pt * qt + 960 * pb * pt * qj +
      960 * pb * pj * qt
    let cbh : ℤ := 4320 * pt * qt ^ 2 - 2880 * pt * qj * qt + 480 * pt * qj ^ 2 +
      4320 * pt ^ 2 * qt - 1440 * pt ^ 2 * qj - 1440 * pj * qt ^ 2 + 960 * pj * qj * qt -
      2880 * pj * pt * qt + 960 * pj * pt * qj + 480 * pj ^ 2 * qt
    have h2step : ∀ (b j t h : ℤ),
        dStep pb pj pt 0 (dStep qb qj qt 0 Contact83Low48Price.bentIntegral) b j t h =
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        (ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h) := by
      intro b j t h
      unfold dStep Contact83Low48Price.bentIntegral
      dsimp only [ch, chh, cth, cjh, cbh]
      ring
    -- Commute `(qb,qj,qt,0)` inside `(c2, c3, c4)` first, then `(pb,pj,pt,0)` inside `(c2, c3, c4)`:
    rw [dStep_comm qb qj qt 0 b2 j2 t2 h2, dStep_comm qb qj qt 0 b3 j3 t3 h3,
      dStep_comm qb qj qt 0 b4 j4 t4 h4,
      dStep_comm pb pj pt 0 b2 j2 t2 h2, dStep_comm pb pj pt 0 b3 j3 t3 h3,
      dStep_comm pb pj pt 0 b4 j4 t4 h4]
    have hfun : dStep pb pj pt 0 (dStep qb qj qt 0 Contact83Low48Price.bentIntegral) = fun b j t h =>
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        (ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h) := funext fun b =>
      funext fun j => funext fun t => funext fun h => h2step b j t h
    rw [hfun]
    -- Apply 3-fold `dStep` linearly to the 5 degree-3 basis polynomials + annihilate the deg-≤ 2 remainder!
    have hd3_add (f₁ f₂ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h => f₁ b j t h + f₂ b j t h))) 0 0 0 0 =
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₁)) 0 0 0 0 +
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₂)) 0 0 0 0 := by
      simp only [dStep]; ring
    have hd3_mul (c : ℤ) (f₁ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h => c * f₁ b j t h))) 0 0 0 0 =
        c * dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₁)) 0 0 0 0 := by
      simp only [dStep]; ring
    have hd3_rem :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4
          (fun b j t h => ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h))) 0 0 0 0 = 0 := by
      simp only [dStep]; ring
    rw [hd3_add, hd3_add, hd3_add, hd3_add, hd3_add, hd3_rem, add_zero,
      hd3_mul, hd3_mul, hd3_mul, hd3_mul, hd3_mul]
    have hp1 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h))) 0 0 0 0 =
      15360 * (h2 * h3 * h4) +
      7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
        (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 := by
      simp only [dStep, s3]; ring
    have hp2 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h +
          480 * j ^ 2 * h))) 0 0 0 0 =
      3840 * (h2 * h3 * h4) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) := by
      simp only [dStep]; ring
    have hp3 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        -960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h -
          960 * b * h ^ 2 + 960 * b * t * h))) 0 0 0 0 =
      (21120 * (h2 * h3 * h4) +
        10560 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        3360 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        960 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        480 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
        1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
        960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) -
      (15360 * (h2 * h3 * h4) +
        7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) := by
      simp only [dStep, s3]; ring
    have hp4 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        -320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h -
          720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h))) 0 0 0 0 =
      21120 * (h2 * h3 * h4) +
      3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      1920 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
      480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
      1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
      960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4 := by
      simp only [dStep, s3]; ring
    have hp5 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h +
          1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h))) 0 0 0 0 =
      2 * (3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) -
      3 * ((3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) +
        (21120 * (h2 * h3 * h4) +
          3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
          7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
          1920 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
          480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
            (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
          1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
          960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4)) := by
      simp only [dStep, s3]; ring
    rw [hp1, hp2, hp3, hp4, hp5]
    unfold chamberMixZ
    ring
  simpa only [Nat.cast_zero] using hgen p.b p.j p.t q.b q.j q.t
    c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2
/-- Monotonicity of `ambientMixZ` in its first shape `p` whenever `q, c2, c3, c4` are Chamber. -/
theorem ambientMixZ_mono_left {p p' q : Shape} {c2 c3 c4 : Contact83Low48Price.BentCap}
    (hp : InBox p p')
    (hq : Contact83Low48BentLattice.Chamber (q, 0))
    (h2 : Contact83Low48BentLattice.Chamber c2)
    (h3 : Contact83Low48BentLattice.Chamber c3)
    (h4 : Contact83Low48BentLattice.Chamber c4) :
    ambientMixZ (p, 0) (q, 0) c2 c3 c4 ≤ ambientMixZ (p', 0) (q, 0) c2 c3 c4 := by
  rw [ambientMixZ_eq_chamberMixZ, ambientMixZ_eq_chamberMixZ]
  unfold chamberMixZ
  have huq : (0 : ℤ) ≤ (q.b : ℤ) - q.j := by have := hq.1; dsimp only at this; omega
  have hvq : (0 : ℤ) ≤ (q.j : ℤ) - 3 * q.t := by have := hq.2.1; dsimp only at this; omega
  have hu2 : (0 : ℤ) ≤ (c2.1.b : ℤ) - c2.1.j := by have := h2.1; omega
  have hv2 : (0 : ℤ) ≤ (c2.1.j : ℤ) - 3 * c2.1.t := by have := h2.2.1; omega
  have hw2 : (0 : ℤ) ≤ (c2.1.t : ℤ) - 2 * c2.2 := by have := h2.2.2; omega
  have hu3 : (0 : ℤ) ≤ (c3.1.b : ℤ) - c3.1.j := by have := h3.1; omega
  have hv3 : (0 : ℤ) ≤ (c3.1.j : ℤ) - 3 * c3.1.t := by have := h3.2.1; omega
  have hw3 : (0 : ℤ) ≤ (c3.1.t : ℤ) - 2 * c3.2 := by have := h3.2.2; omega
  have hu4 : (0 : ℤ) ≤ (c4.1.b : ℤ) - c4.1.j := by have := h4.1; omega
  have hv4 : (0 : ℤ) ≤ (c4.1.j : ℤ) - 3 * c4.1.t := by have := h4.2.1; omega
  have hw4 : (0 : ℤ) ≤ (c4.1.t : ℤ) - 2 * c4.2 := by have := h4.2.2; omega
  have hh2 : (0 : ℤ) ≤ c2.2 := Int.natCast_nonneg _
  have hh3 : (0 : ℤ) ≤ c3.2 := Int.natCast_nonneg _
  have hh4 : (0 : ℤ) ≤ c4.2 := Int.natCast_nonneg _
  have hs1 := s3_nonneg hv2 hv3 hv4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs2 := s3_nonneg hu2 hu3 hu4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs3 := s3_nonneg hu2 hu3 hu4 hv2 hv3 hv4 hh2 hh3 hh4
  have hpb : (p.b : ℤ) ≤ p'.b := Int.ofNat_le.mpr hp.1
  have hpj : (p.j : ℤ) ≤ p'.j := Int.ofNat_le.mpr hp.2.1
  have hpt : (p.t : ℤ) ≤ p'.t := Int.ofNat_le.mpr hp.2.2
  have hqb : (0 : ℤ) ≤ q.b := Int.natCast_nonneg _
  have hqj : (0 : ℤ) ≤ q.j := Int.natCast_nonneg _
  have hqt : (0 : ℤ) ≤ q.t := Int.natCast_nonneg _
  dsimp only
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_right hpb (by positivity)
    · exact mul_le_mul_of_nonneg_right hpj (by positivity)
  · exact mul_le_mul_of_nonneg_right hpt (by positivity)

/-- **Left monotonicity of `B_A`:** if `g₀` satisfies the bent Chamber conditions
(`g₀.j ≤ g₀.b`, `1 ≤ g₀.t`, `3 * g₀.t + 3 ≤ g₀.j`), `q` is Chamber (`q.j ≤ q.b ∧ 3 * q.t ≤ q.j`),
and `InBox p p'`, then `B_A g₀ p q ≤ B_A g₀ p' q`. -/
theorem B_A_mono_left {g₀ p p' q : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) (hp : InBox p p') :
    B_A g₀ p q ≤ B_A g₀ p' q := by
  unfold B_A
  rw [ambientMix_eq_toNat, ambientMix_eq_toNat]
  have hqC : Contact83Low48BentLattice.Chamber (q, 0) := ⟨hq.1, hq.2, Nat.zero_le _⟩
  have h2 : Contact83Low48BentLattice.Chamber (bentGraph77 g₀) := Contact83Low48BentSupport.graph_chamber ht hj
  have h3 : Contact83Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 4) g₀) :=
    Contact83Low48BentSupport.lifted_chamber hb hj (by decide)
  have h4 : Contact83Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 3) g₀) :=
    Contact83Low48BentSupport.lifted_chamber hb hj (by decide)
  exact Int.toNat_le_toNat (ambientMixZ_mono_left hp hqC h2 h3 h4)

/-- **Right monotonicity of `B_A`:** if `g₀` satisfies the bent Chamber conditions, `p` is Chamber,
and `InBox q q'`, then `B_A g₀ p q ≤ B_A g₀ p q'`. -/
theorem B_A_mono_right {g₀ p q q' : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (hq : InBox q q') :
    B_A g₀ p q ≤ B_A g₀ p q' := by
  rw [B_A_symm g₀ p q, B_A_symm g₀ p q']
  exact B_A_mono_left hb ht hj hp hq
theorem ambientMixZ_nonneg {p q : Shape} {c2 c3 c4 : Contact83Low48Price.BentCap}
    (hq : Contact83Low48BentLattice.Chamber (q, 0))
    (h2 : Contact83Low48BentLattice.Chamber c2)
    (h3 : Contact83Low48BentLattice.Chamber c3)
    (h4 : Contact83Low48BentLattice.Chamber c4) :
    0 ≤ ambientMixZ (p, 0) (q, 0) c2 c3 c4 := by
  rw [ambientMixZ_eq_chamberMixZ]
  unfold chamberMixZ
  have huq : (0 : ℤ) ≤ (q.b : ℤ) - q.j := by have := hq.1; dsimp only at this; omega
  have hvq : (0 : ℤ) ≤ (q.j : ℤ) - 3 * q.t := by have := hq.2.1; dsimp only at this; omega
  have hu2 : (0 : ℤ) ≤ (c2.1.b : ℤ) - c2.1.j := by have := h2.1; omega
  have hv2 : (0 : ℤ) ≤ (c2.1.j : ℤ) - 3 * c2.1.t := by have := h2.2.1; omega
  have hw2 : (0 : ℤ) ≤ (c2.1.t : ℤ) - 2 * c2.2 := by have := h2.2.2; omega
  have hu3 : (0 : ℤ) ≤ (c3.1.b : ℤ) - c3.1.j := by have := h3.1; omega
  have hv3 : (0 : ℤ) ≤ (c3.1.j : ℤ) - 3 * c3.1.t := by have := h3.2.1; omega
  have hw3 : (0 : ℤ) ≤ (c3.1.t : ℤ) - 2 * c3.2 := by have := h3.2.2; omega
  have hu4 : (0 : ℤ) ≤ (c4.1.b : ℤ) - c4.1.j := by have := h4.1; omega
  have hv4 : (0 : ℤ) ≤ (c4.1.j : ℤ) - 3 * c4.1.t := by have := h4.2.1; omega
  have hw4 : (0 : ℤ) ≤ (c4.1.t : ℤ) - 2 * c4.2 := by have := h4.2.2; omega
  have hh2 : (0 : ℤ) ≤ c2.2 := Int.natCast_nonneg _
  have hh3 : (0 : ℤ) ≤ c3.2 := Int.natCast_nonneg _
  have hh4 : (0 : ℤ) ≤ c4.2 := Int.natCast_nonneg _
  have hs1 := s3_nonneg hv2 hv3 hv4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs2 := s3_nonneg hu2 hu3 hu4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs3 := s3_nonneg hu2 hu3 hu4 hv2 hv3 hv4 hh2 hh3 hh4
  positivity

theorem B_A_add_left {g₀ p₁ p₂ q : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) :
    B_A g₀ (p₁.plus p₂) q = B_A g₀ p₁ q + B_A g₀ p₂ q := by
  unfold B_A
  rw [ambientMix_eq_toNat, ambientMix_eq_toNat, ambientMix_eq_toNat]
  have hqC : Contact83Low48BentLattice.Chamber (q, 0) := ⟨hq.1, hq.2, Nat.zero_le _⟩
  have h2 : Contact83Low48BentLattice.Chamber (bentGraph77 g₀) := Contact83Low48BentSupport.graph_chamber ht hj
  have h3 : Contact83Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 4) g₀) :=
    Contact83Low48BentSupport.lifted_chamber hb hj (by decide)
  have h4 : Contact83Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 3) g₀) :=
    Contact83Low48BentSupport.lifted_chamber hb hj (by decide)
  have hn1 := ambientMixZ_nonneg (p := p₁) hqC h2 h3 h4
  have hn2 := ambientMixZ_nonneg (p := p₂) hqC h2 h3 h4
  have haddZ :
      ambientMixZ (p₁.plus p₂, 0) (q, 0) (bentGraph77 g₀)
        (bentLift77 (K1_13.taylorLength - 4) g₀) (bentLift77 (K1_13.taylorLength - 3) g₀) =
      ambientMixZ (p₁, 0) (q, 0) (bentGraph77 g₀)
        (bentLift77 (K1_13.taylorLength - 4) g₀) (bentLift77 (K1_13.taylorLength - 3) g₀) +
      ambientMixZ (p₂, 0) (q, 0) (bentGraph77 g₀)
        (bentLift77 (K1_13.taylorLength - 4) g₀) (bentLift77 (K1_13.taylorLength - 3) g₀) := by
    rw [ambientMixZ_eq_chamberMixZ, ambientMixZ_eq_chamberMixZ, ambientMixZ_eq_chamberMixZ]
    simp only [K1_13.Shape.plus, Nat.cast_add, chamberMixZ]
    ring
  rw [haddZ]
  omega

end BentBilinearForm

end

end Koala6978.Jet4.Subcase2bCore

-- Jet4_Subcase2bSound
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Subcase2bSound

noncomputable section

open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore (shape4)
section BasicAlgebra

variable {k : Type*} [Field k]

private theorem finsupp_sum_eq_four (m : Fin 4 →₀ ℕ) :
    (m.sum fun _ c => c) = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
private theorem finsupp_weight_old_eq (m : Fin 4 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 4 => i.val) m = m 1 + 2 * m 2 + 3 * m 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
theorem shape4_j_le_two_b_add_t (f : MvPolynomial (Fin 4) k) :
    (shape4 f).j ≤ 2 * (shape4 f).b + (shape4 f).t := by
  simp only [shape4, MvPolynomial.weightedTotalDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hb : (m.sum fun _ e => e) ≤ f.support.sup (fun s => s.sum fun _ e => e) :=
    Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hm
  have ht : m 3 ≤ f.support.sup (fun e : Fin 4 →₀ ℕ => e 3) :=
    Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 3) hm
  rw [finsupp_sum_eq_four] at hb
  rw [finsupp_weight_old_eq]
  omega
private theorem nat_mul_finset_sup {α : Type*} (c : ℕ) (s : Finset α) (f : α → ℕ) :
    c * s.sup f = s.sup (fun x => c * f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← Nat.mul_max_mul_left, ih]

theorem shape4_three_t_le_j (f : MvPolynomial (Fin 4) k) : 3 * (shape4 f).t ≤ (shape4 f).j := by
  simp only [shape4, MvPolynomial.degreeOf_eq_sup, MvPolynomial.weightedTotalDegree]
  rw [nat_mul_finset_sup]
  refine Finset.sup_le fun m hm => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun m : Fin 4 →₀ ℕ => Finsupp.weight (fun i : Fin 4 => i.val) m) hm)
  rw [finsupp_weight_old_eq]; omega

theorem shape4_zero : shape4 (0 : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
  simp [shape4, MvPolynomial.weightedTotalDegree]

theorem shape4_C (c : k) : shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
  have hb : (shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)).b = 0 := by
    simp [shape4, MvPolynomial.totalDegree_C]
  have hj : (shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)).j = 0 := by
    simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
    have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst hm0; simp
  have ht : (shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)).t = 0 := by
    simp [shape4, MvPolynomial.degreeOf_C]
  cases h : shape4 (MvPolynomial.C c : MvPolynomial (Fin 4) k)
  simp only [h] at hb hj ht; subst hb; subst hj; subst ht; rfl

theorem shape4_eq_zero_of_isUnit {u : MvPolynomial (Fin 4) k} (hu : IsUnit u) :
    shape4 u = ⟨0, 0, 0⟩ := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq hu0 hv0
  have h1 : shape4 (1 : MvPolynomial (Fin 4) k) = ⟨0, 0, 0⟩ := by
    simpa using shape4_C (1 : k)
  rw [hv, h1] at hmul
  cases h : shape4 u
  simp only [h] at hmul
  congr 1 <;> omega

end BasicAlgebra
end
end Koala6978.Jet4.Subcase2bSound

#print axioms Koala6978.Jet4.Subcase2bCore.shape4_mul_eq
#print axioms Koala6978.Jet4.Subcase2bCore.finrank_quotientSubmodule
#print axioms Koala6978.Jet4.Subcase2bCore.quotientSubmodule_le_box4_sub
#print axioms Koala6978.Jet4.Subcase2bCore.B_A_mono_right
#print axioms Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t

#print axioms Koala6978.Jet4.Subcase2bCore.B_A_add_left

#print axioms Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j
#print axioms Koala6978.Jet4.Subcase2bSound.shape4_C
#print axioms Koala6978.Jet4.Subcase2bSound.shape4_eq_zero_of_isUnit
