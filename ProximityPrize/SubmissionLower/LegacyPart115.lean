import ProximityPrize.SubmissionLower.LegacyPart114
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast042
section Merged_Numeric2Aux
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem ProximityPrize.Benchmark
open Sol1.OneCount (A16 R16 scalarCode squaredCode flatten flatten_injective flatten_rows_mem flatten_agreement_le)
open Sol1.FiniteRowProjection
open scoped NNReal
theorem scalar_word_count {A cap} (hlist : ScalarList A cap) (w : Node → K) (P : Finset (Node → K))
    (hP : ∀ f ∈ P, f ∈ scalarCode ∧ A ≤ agreementCard f w) : P.card ≤ cap := by
  classical
  have : NeZero (k : ℕ) := ⟨by decide⟩
  choose poly hdegree heval using fun f : P ↦
    ReedSolomon.mem_code_iff_eval_of_ne_zero.mp (hP f.val f.property).1
  have hinj : Function.Injective poly := by
    intro f g hfg
    apply Subtype.ext
    funext i
    calc
      f.val i = (poly f).eval (IRSProfile.domain i) := (heval f i).symm
      _ = (poly g).eval (IRSProfile.domain i) := by rw [hfg]
      _ = g.val i := heval g i
  let polys : Finset (Polynomial K) := Finset.univ.image poly
  have hpolyscard : polys.card = P.card := by
    dsimp [polys]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hpolys : (polys : Set (Polynomial K)) ⊆
      close A w := by
    intro q hq
    obtain ⟨f,_hf,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨?_, ?_⟩
    · have hd : (poly f).natDegree < k := hdegree f
      exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hd)
    · refine (hP f.val f.property).2.trans (Finset.card_le_card ?_)
      intro i hi
      apply (ReedSolomon.mem_polynomialAgreementSet node w (poly f) i).mpr
      have hfw : f.val i = w i := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
      exact (heval f i).trans hfw
  obtain ⟨hfinite,hbound⟩ := hlist w
  have hcount := (Set.ncard_le_ncard hpolys hfinite).trans hbound
  have hcount' : polys.card ≤ cap := by simpa only [Set.ncard_coe_finset] using hcount
  rwa [hpolyscard] at hcount'
theorem squared_word_count {A cap} (hlist : ScalarList A cap)
    (hroom : (cap+1)^2 ≤ Fintype.card K) (w : Node → A16) (P : Finset (Node → A16))
    (hP : ∀ f ∈ P, f ∈ squaredCode ∧ A ≤ agreementCard f w) : P.card ≤ cap := by
  classical
  let flattened := P.image flatten
  have hflat : ∀ f ∈ flattened,
      (∀ r : R16, (fun i ↦ f i r) ∈ scalarCode) ∧
        A ≤ agreementCard f (flatten w) := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hcode,hagree⟩ := hP g hg
    exact ⟨flatten_rows_mem g hcode,hagree.trans (flatten_agreement_le g w)⟩
  have hcount := finset_vector_list_card_le scalarCode A cap hroom
    (scalar_word_count hlist) (flatten w) flattened hflat
  have hcard : flattened.card = P.card := Finset.card_image_of_injective P flatten_injective
  rwa [hcard] at hcount
theorem squared_lambda_le {A cap} (hlist : ScalarList A cap)
    (hroom : (cap+1)^2 ≤ Fintype.card K) (radius : ℝ)
    (hcut : ∀ f w : Node → A16, (δᵣ(w,f) : ℝ) ≤ radius → A ≤ agreementCard f w) :
    Code.Lambda (squaredCode : Set (Node → A16)) radius ≤ (cap : ℕ∞) := by
  classical
  apply Code.Lambda_le_iff_forall_encard_le.mpr
  intro w
  have hfinite : (Code.closeCodewordsRel (squaredCode : Set (Node → A16)) w radius).Finite :=
    Set.toFinite _
  have hcard : hfinite.toFinset.card ≤ cap := by
    apply squared_word_count hlist hroom w hfinite.toFinset
    intro f hf
    obtain ⟨hcode,hclose⟩ := Code.mem_closeCodewordsRel_iff.mp (hfinite.mem_toFinset.mp hf)
    exact ⟨hcode,hcut f w hclose⟩
  calc
    (Code.closeCodewordsRel (squaredCode : Set (Node → A16)) w radius).encard =
        (hfinite.toFinset.card : ℕ∞) := hfinite.encard_eq_coe_toFinset_card
    _ ≤ (cap : ℕ∞) := by exact_mod_cast hcard
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P1
noncomputable section
open Polynomial Matrix CoreDefinitions Code FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators NNReal
export P0 (K I Words node p k twist amplitudeDegree)
structure BadMarkAt (A : ℕ) (u : Words) (γ : K) where
  support : Finset I
  decoder : (Polynomial K)
  agreement : A ≤ support.card
  degree : decoder.degree < k
  hits : ∀ i ∈ support, decoder.eval (node i) = u 0 i + γ * u 1 i
  nonjoint : ¬ (ExtendsOn node (u 0) k support ∧ ExtendsOn node (u 1) k support)
structure ModelAt (maxHeight : ℕ) (u : Words) (deleted : Finset I) where
  shift : K
  pencil₀ : (Polynomial K)
  pencil₁ : (Polynomial K)
  pencil₀_degree : pencil₀.degree < k
  pencil₁_degree : pencil₁.degree < k
  E : (Polynomial K)
  factor : (Polynomial K)
  Q : (Polynomial K)
  A₀ : (Polynomial K)
  A₁ : (Polynomial K)
  word : I → K
  word_fixed : ∀ i, twist (word i) = word i
  word_deleted : ∀ i ∈ deleted, word i = 0
  E_monic : E.Monic
  E_nodes : ∀ i, E.eval (node i) ≠ 0
  factor_nodes : ∀ i ∉ deleted, factor.eval (node i) ≠ 0
  coprime_factor : IsCoprime E factor
  offset_proper : Q.degree < E.degree
  offset_reduced : IsCoprime Q E
  adjacent_coprime : IsCoprime E (E.map twist)
  amplitudes_primitive : IsCoprime A₀ A₁
  first_amplitude_unit : IsCoprime A₀ E
  height_bound : E.natDegree + amplitudeDegree A₀ A₁ ≤ maxHeight
  first_word : ∀ i ∉ deleted,
    E.eval (node i) * (u 0 i + shift * u 1 i - pencil₀.eval (node i)) =
      factor.eval (node i) * A₀.eval (node i) * word i
  second_word : ∀ i ∉ deleted,
    E.eval (node i) * (u 1 i - pencil₁.eval (node i)) =
      Q.eval (node i) + factor.eval (node i) * A₁.eval (node i) * word i
def ModelAt.overhead {h u deleted} (M : ModelAt h u deleted) : ℤ :=
  (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁
def ModelAt.label {h u deleted} (M : ModelAt h u deleted) (γ : K) : K :=
  γ - M.shift
def ModelAt.amplitude {h u deleted} (M : ModelAt h u deleted) (γ : K) : (Polynomial K) :=
  M.A₀ + Polynomial.C (M.label γ) * M.A₁
def ModelAt.decoder {h u deleted} (M : ModelAt h u deleted) {A : ℕ} {γ : K}
    (B : BadMarkAt A u γ) : (Polynomial K) :=
  B.decoder - M.pencil₀ - Polynomial.C (M.label γ) * M.pencil₁
structure MarkAt {A h : ℕ} {u deleted} (M : ModelAt h u deleted) (γ : K) (S : (Polynomial K)) where
  bad : BadMarkAt A u γ
  avoids_deleted : Disjoint bad.support deleted
  scalar_fixed : S.map twist = S
  scalar_degree : S = 0 ∨ (S.natDegree : ℤ) ≤ (k : ℤ) - 1 + M.overhead
  scalar_hits : ∀ i ∈ bad.support, S.eval (node i) = M.word i
  pole_unit : IsCoprime (M.amplitude γ) M.E
  identity : M.E * M.decoder bad - Polynomial.C (M.label γ) * M.Q =
    M.factor * M.amplitude γ * S
structure FamilyAt (A : ℕ) {h : ℕ} {u deleted} (M : ModelAt h u deleted) (Γ : Finset K) where
  scalar : K → (Polynomial K)
  mark : ∀ γ ∈ Γ, MarkAt (A := A) M γ (scalar γ)
  distinct : Set.InjOn scalar (Γ : Set K)
end
end P1
end
end Merged_Numeric2Aux
section Merged_Pack_K1_14_3Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace K1_14_3
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators Classical
def c7 : Prop :=
  ∀ qs : Finset Surface, qs.Nonempty → (∀ q ∈ qs, Parent q) →
    ∃ f : Equation, ProjectedProduct qs f
end
end K1_14_3
end
end Merged_Pack_K1_14_3Split
section Merged_Fast035
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace K1_14_3_4
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 Polynomial
open scoped BigOperators
def graphCutter (g : ClearedEquation) : Jet :=
  C (liftEquation (clearedDx g)) +
    (Polynomial.X (R := Equation)) * C (liftEquation g.derivative)
end
end K1_14_3_4
end
end Merged_Fast035
end Merged_Fast042
section Merged_Pack_K1_14_3_2_7Proof
section Merged_Pack_K1_14_2_1Arithmetic
set_option autoImplicit true
section
namespace K1_14_2_1
open K1 K1_14 K1_14_2 Finset
theorem twice_sum_linear (a b : ℤ) (n : ℕ) :
    2 * (∑ j ∈ range n, (a + b * (j : ℤ))) =
      n * (2 * a + b * ((n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring
end K1_14_2_1
end
end Merged_Pack_K1_14_2_1Arithmetic
section Merged_Pack_K1_14_2_1Split
set_option autoImplicit true
section
set_option maxSynthPendingDepth 8
namespace K1_14_2_1
noncomputable section
open K1 K1_14 K1_14_2 Polynomial Finset
def c1 : Prop :=
  ∀ (G P R : Jet) (U e : ℕ),
    Irreducible G → 0 < G.natDegree → UsesSeed G →
    P ≠ 0 → G ∣ P → U < p →
    (∀ j i, ((P.coeff j).coeff i).totalDegree ≤ U) →
    (∀ (i : Fin 2) (r : ℕ), r < e → G ∣ seedHasse i r R) →
    G ^ e ∣ R
end
end K1_14_2_1
end
end Merged_Pack_K1_14_2_1Split
end Merged_Pack_K1_14_3_2_7Proof
end
