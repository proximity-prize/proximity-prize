import ProximityPrize.SubmissionLower.PortFoundation
import Mathlib.Algebra.MvPolynomial.Coeff
import ProximityPrize.SubmissionLower.Fast029
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.NormTrace
set_option Elab.async false

-- merged module Fast042
section Merged_Fast042

set_option Elab.async false

-- merged module Numeric2Aux
section Merged_Numeric2Aux
set_option Elab.async false
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem ProximityPrize.Benchmark
open Sol1.OneCount (A16 R16 scalarCode squaredCode flatten flatten_injective
  flatten_rows_mem flatten_agreement_le)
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
export P0 (K I Words node p blockLength k Frac Bivar TypeAtMostOne coefficientBlocks
  extendSeed IsCommonGCD atSlope seed liftX twist amplitudeDegree sixNorm columnRank
  threeU threeV sameDirection relationOn)
structure Rung where
  agreement : ℕ
  numerator : ℕ
  denominator : ℕ
  lowEnd : ℕ
  mcaBound : ℕ
  listBound : ℕ
abbrev target : Rung := ⟨179944,336691697,1073741824,2369,0x3aca17061ce8c43,8491707658716571⟩
abbrev agreement := target.agreement
abbrev radiusNumerator := target.numerator
abbrev radiusDenominator := target.denominator
abbrev t : ℕ := blockLength - agreement
abbrev L : ℕ := agreement - k
abbrev heightCap : ℕ := t + 1 - L - 2
def queryRadius : ℝ≥0 := claimedRadius radiusNumerator radiusDenominator
def radius : ℝ := queryRadius
def BadFamily (u : Words) (Γ : Finset K) : Prop :=
  ∀ γ ∈ Γ, IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius
structure BadMarkAt (A : ℕ) (u : Words) (γ : K) where
  support : Finset I
  decoder : (Polynomial K)
  agreement : A ≤ support.card
  degree : decoder.degree < k
  hits : ∀ i ∈ support, decoder.eval (node i) = u 0 i + γ * u 1 i
  nonjoint : ¬ (ExtendsOn node (u 0) k support ∧ ExtendsOn node (u 1) k support)
abbrev BadMark := BadMarkAt agreement
def ordinary (u : Words) := hankel node (u 0) (u 1) L t
def twoBlock (u : Words) := stacked p node (u 0) (u 1) L t
def stackRank (u : Words) := GenericLayer.genericRank (twoBlock u)
def nullity (u : Words) := GenericLayer.genericNullity (twoBlock u)
def Normal (u : Words) (γ : K) : Prop :=
  ((twoBlock u).map (evalRingHom γ)).rank = stackRank u
structure TwoActive (u : Words) where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a ≤ b
  active : b ≤ t
  inactive : t < c
  top : c ≤ k
  degreeSum : a + b + c = 2 * k + 2
  nullitySum : nullity u + a + b = 2 * (t + 1)
  level : Strata.HasLevelHilbertFunction
    (fun s j => algebraMap (Polynomial K) Frac (Principal.parameterSyndromes p node (u 0) (u 1) s j))
    k a b c
def TwoActive.height {u : Words} (T : TwoActive u) := (k + 1) - T.c
abbrev Relation {u : Words} (T : TwoActive u) :=
  Strata.PolynomialRelationCertificate p node (u 0) (u 1) k T.height
def leftU {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (0, j))
def leftV {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (1, j))
def fixedNodes {u : Words} {T : TwoActive u} (R : Relation T) : Finset I := by
  classical
  exact Finset.univ.filter fun i =>
    (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0
structure Reduction (u : Words) (T : TwoActive u) (R : Relation T) where
  U : Bivar
  V : Bivar
  output : Bivar
  height : ℕ
  height_eq : height + (fixedNodes R).card = T.height
  max_degree : max U.natDegree V.natDegree = height
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  coprime : IsCoprime (extendSeed U) (extendSeed V)
  U_factor : leftU R = liftX (locator node (fixedNodes R)) * U
  V_factor : leftV R = liftX (locator node (fixedNodes R)) * V
  output_factor : R.output = liftX (locator node (fixedNodes R)) * output
  output_degree : output.degree < (k + height : ℕ)
  deleted_error : ∀ γ, Normal u γ → ∀ M : BadMark u γ, ∀ i ∈ fixedNodes R,
    M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i
structure RankThree (u : Words) (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) where
  rank_eq : columnRank D.U D.V = 3
  α : Fin 2 → (Polynomial K)
  β : Fin 2 → (Polynomial K)
  a : (Polynomial K)
  b : (Polynomial K)
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  α_primitive : IsCoprime (α 0) (α 1)
  β_primitive : IsCoprime (β 0) (β 1)
  first_degree : a.natDegree + amplitudeDegree (β 0) (β 1) ≤ D.height
  second_degree : b.natDegree + amplitudeDegree (α 0) (α 1) ≤ D.height
  same_direction : sameDirection D.U D.V (threeU a β) (threeV b α)
  output : Bivar
  output_degree : output.degree < (k + D.height : ℕ)
  nodes : relationOn u (fixedNodes R) (threeU a β) (threeV b α) output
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
abbrev AnchorModel := ModelAt heightCap
abbrev AnchoredFamily {u deleted} (M : AnchorModel u deleted) := FamilyAt agreement M
abbrev AnchorModel.overhead {u deleted} (M : AnchorModel u deleted) := ModelAt.overhead M
abbrev AnchorModel.label {u deleted} (M : AnchorModel u deleted) := ModelAt.label M
abbrev AnchorModel.amplitude {u deleted} (M : AnchorModel u deleted) := ModelAt.amplitude M
abbrev AnchorModel.decoder {u deleted} (M : AnchorModel u deleted) {γ : K} (B : BadMark u γ) :=
  ModelAt.decoder M B
structure HighRow where
  lo : ℕ
  hi : ℕ
  prefixFee : ℕ
  retained : ℕ
inductive HighBand where
  | h2370
  | h2390
  | h2410
  | h2420
  | h2440
  | h2460
  | h2480
  | h2500
  | h2520
  | h2530
  | h2540
  | h2550
  | h2560
  | h2570
  | h2585
  | h2590
  | h2600
  | h2601
  | h2611
  | h2621
  | h2640
  | h2670
  | h2700
  | h2750
  | h2800
  | h2900
  | h2950
  | h2980
  | h3000
  | h3050
  | h3100
  | h3200
  | h3400
  | h3555
  | h4000
  | h4800
  | h7773
  | h8000
  | h14500
  | h21473
  | h24000
  | h28323
  | h32433
end
end P1
end
section
namespace CJ1
inductive Bank where
  | leftLow | rightLow | leftHigh | rightHigh
  deriving DecidableEq
def Bank.onRows : Bank → Bool
  | .leftLow | .leftHigh => true
  | .rightLow | .rightHigh => false
structure Block where
  bank : Bank
  cap : Nat
  free : List (Nat × Nat)
  vectors : List (List (List Nat))
def Block.coeff (z : Block) (j i k : Nat) : Nat := (((z.vectors[j]?).getD [])[i]?.getD [])[k]?.getD 0
end CJ1
end
section
namespace CJ1
def total {α : Type*} [AddMonoid α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | n + 1 => total f n + f n
def fastChoose (n k : ℕ) := n.descFactorial k / k.factorial
def entryZ (r c : CJ0.Jet) : ℤ :=
  if c.b ≤ r.b ∧ c.c ≤ r.c ∧ r.a + (r.b-c.b) + (r.c-c.c) = c.a then
    (-1 : ℤ)^(r.c-c.c) * (fastChoose c.a r.a : ℤ) * (fastChoose (c.a-r.a) (r.b-c.b) : ℤ)
  else 0
end CJ1
end
section
namespace CJ1
open scoped BigOperators
open CJ0 (Jet blockRows blockCols blockMatrix )
theorem total_eq_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Finset.sum_range_succ, ih]
theorem right_witness {F ρ κ : Type*} [Field F] [Fintype ρ] [Fintype κ]
    (M : Matrix ρ κ F) {d : ℕ} (V : Matrix κ (Fin d) F) (free : Fin d → κ)
    (hMV : M * V = 0) (hid : V.submatrix free id = 1) :
    M.rank + d ≤ Fintype.card κ := by
  have h := V.rank_submatrix_le free id
  rw [hid, Matrix.rank_one, Fintype.card_fin] at h
  exact (Nat.add_le_add_left h _).trans (Matrix.rank_add_rank_le_card_of_mul_eq_zero hMV)
end CJ1
end
section
namespace CJ6
def source : CJ0.Source := ⟨52, 71, 20, 9, CJ0.fullBox 71 20 9⟩
end CJ6
end
section
namespace CJ6
open CJ1 (Block total entryZ)
def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 72
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 20)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (21 - (u+b)) / 2
def colHi (q b : ℕ) := min 10 (min (q-b+1) ((20-b)/2+1))
def colLen (q u b : ℕ) := colHi q b - colLo u b
abbrev Row (q u : ℕ) := (h : Fin (q+1)) × Fin (rowLen q u h)
abbrev Col (q u : ℕ) := (b : Fin (min q 20 + 1)) × Fin (colLen q u b)
def rowAt (q u h i : ℕ) : CJ0.Jet :=
  let d := rowLo q u h + i
  ⟨q - (h+d), d, h⟩
def rowJet (q u : ℕ) (r : Row q u) : CJ0.Jet := rowAt q u r.1 r.2
def colAt (q u b i : ℕ) : CJ0.Jet :=
  let c := colLo u b + i
  ⟨c, b, q - (b+c)⟩
def colJet (q u : ℕ) (s : Col q u) : CJ0.Jet := colAt q u s.1 s.2
def packet (q u : ℕ) : Matrix (Row q u) (Col q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJet q u r) (colJet q u s)
def rows (q u : ℕ) := total (rowLen q u) (q+1)
def cols (q u : ℕ) := total (colLen q u) (min q 20 + 1)
def nominal (q u : ℕ) := min (rows q u) (cols q u)
def outer (onRows : Bool) (q : ℕ) := if onRows then q+1 else min q 20+1
def fiber (onRows : Bool) (q u : ℕ) := if onRows then rowLen q u else colLen q u
abbrev Axis (onRows : Bool) (q u : ℕ) :=
  (i : Fin (outer onRows q)) × Fin (fiber onRows q u i)
def orientedEntry (onRows : Bool) (q u i k b t : ℕ) : ℤ :=
  if onRows then entryZ (rowAt q u b t) (colAt q u i k)
  else entryZ (rowAt q u i k) (colAt q u b t)
def dot (q u : ℕ) (z : Block) (j i k : ℕ) : ℤ :=
  total (fun b => total (fun t =>
    let w := z.coeff j b t
    if w = 0 then 0 else orientedEntry z.bank.onRows q u i k b t * (w : ℤ))
    (fiber z.bank.onRows q u b)) (outer z.bank.onRows q)
def Dots (q u : ℕ) (z : Block) : Prop :=
  ∀ j < z.free.length, ∀ i < outer (!z.bank.onRows) q,
    ∀ k < fiber (!z.bank.onRows) q u i, dot q u z j i k % (CJ0.p : ℤ) = 0
def VectorDots (q u : ℕ) (z : Block) (j : ℕ) : Prop :=
  ∀ i < outer (!z.bank.onRows) q,
    ∀ k < fiber (!z.bank.onRows) q u i, dot q u z j i k % (CJ0.p : ℤ) = 0
abbrev Cell := ℕ × ℕ × ℕ
def boundIn (q u d : ℕ) : List Cell → ℕ
  | [] => d
  | (a,b,r)::xs => if q = a ∧ u = b then r else boundIn q u d xs
def rows0 : List Cell := [(35,17,109),(38,14,104)]
def rows1 : List Cell := [(36,16,108),(37,15,106),(38,15,99)]
def rows2 : List Cell := [(39,13,101),(39,14,98),(40,12,98),(40,13,96)]
def rows3 : List Cell := [(41,11,94),(41,12,94),(41,13,89),(42,11,91),(42,12,88)]
def rows4 : List Cell := [(43,10,88),(43,11,86),(44,10,84),(44,11,80)]
def rows5 : List Cell := [(45,9,81),(45,10,79),(46,9,77),(47,8,75),(47,9,71),(48,8,70)]
def rows6 : List Cell := [(49,7,68),(50,7,63),(51,6,61),(53,5,53),(54,5,48),(55,4,45),(56,4,40)]
def rows7 : List Cell := [(57,3,36),(57,4,35),(58,3,32),(59,2,27),(59,3,28),(60,2,24),(60,3,24),(61,1,18),(61,2,21)]
def rows8 : List Cell := [(62,1,16),(62,2,18),(63,0,9),(63,1,14),(63,2,15),(64,0,8),(64,1,12),(65,0,7),(65,1,10),(66,0,6),(66,1,8),(67,0,5),(68,0,4),(69,0,3)]
def cells (q : ℕ) :=
  if q < 35 then [] else
  if q ≤ 38 then rows0 ++ rows1 else
  if q ≤ 40 then rows2 else
  if q ≤ 42 then rows3 else
  if q ≤ 44 then rows4 else
  if q ≤ 48 then rows5 else
  if q ≤ 56 then rows6 else
  if q ≤ 61 then rows7 else
  rows8
def allowance (q u : ℕ) := boundIn q u (nominal q u) (cells q)
def grade (q : ℕ) := CJ1.total (allowance q) (72-q)
end CJ6
end
section
namespace K1_13_2_3_2
open K1_13_2 Finset
open scoped BigOperators
private theorem twice_half (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  have h : (2 : ℤ) ∣ x * (x - 1) := by
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · exact dvd_mul_of_dvd_left (by omega : (2 : ℤ) ∣ x) _
    · exact dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ x - 1) _
  rw [mul_comm, Int.ediv_mul_cancel h]
def denPolynomial (q r : ℤ) : ℤ :=
  2 + r * (r + 1) + q * (44 + 14 * r + r * (r - 1)) +
    (57 + 6 * r) * (q * (q - 1)) + 12 * q * (q - 1) * (q - 2)
theorem twice_den (u : ℤ) (h : 0 ≤ u) :
    2 * denominator u = denPolynomial (u / 6) (u % 6) := by
  let q := u / 6
  let r := u % 6
  simp only [denominator, not_lt.mpr h, ite_false, denPolynomial]
  change 2 * (1 + r * (r + 1) / 2 + q * (22 + 7 * r + r * (r - 1) / 2) +
    (57 + 6 * r) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)) = _
  have hr := twice_half (r + 1)
  rw [show (r + 1) * (r + 1 - 1) = r * (r + 1) by ring] at hr
  change _ = denPolynomial q r
  unfold denPolynomial
  linear_combination hr + q * twice_half r + (57 + 6 * r) * twice_half q
def denPrefixPolynomial (q r : ℤ) : ℤ :=
  984 * q + 3084 * q * (q - 1) + 1728 * q * (q - 1) * (q - 2) +
    216 * q * (q - 1) * (q - 2) * (q - 3) + (24 * r + 4 * (r - 1) * r * (r + 1)) +
    q * (528 * r + 84 * (r - 1) * r + 4 * (r - 2) * (r - 1) * r) +
    (684 * r + 36 * (r - 1) * r) * q * (q - 1) + 144 * r * q * (q - 1) * (q - 2)
def denPrefix (n : ℤ) : ℤ := denPrefixPolynomial (n / 6) (n % 6)
private theorem denPrefix_step (n : ℤ) (hn : 0 ≤ n) :
    denPrefix (n + 1) = denPrefix n + 24 * denominator n := by
  have hden := twice_den n hn
  have hq : (n + 1) / 6 = n / 6 + (n % 6 + 1) / 6 := by omega
  have hr : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
  have hlo : 0 ≤ n % 6 := by omega
  have hhi : n % 6 < 6 := by omega
  rw [denPrefix, denPrefix, hq, hr]
  generalize n % 6 = r at hden hlo hhi ⊢
  interval_cases r <;> norm_num [denPrefixPolynomial, denPolynomial] at hden ⊢ <;>
    linear_combination (norm := ring_nf) -12 * hden
private theorem denPrefix_eq (n : ℕ) :
    24 * (∑ u ∈ range n, denominator (u : ℤ)) = denPrefix n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ, denPrefix_step _ (by omega)]
private theorem sum_shift (f : ℤ → ℤ) (hz : ∀ x < 0, f x = 0) (n a : ℕ) :
    (∑ u ∈ range n, f ((u : ℤ) - a)) = ∑ u ∈ range (n - a), f (u : ℤ) := by
  have hzero (b : ℕ) (hb : b ≤ a) : (∑ u ∈ range b, f ((u : ℤ) - a)) = 0 := by
    exact sum_eq_zero fun u hu => hz _ (by have := mem_range.mp hu; omega)
  by_cases h : a ≤ n
  · conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add]
    rw [hzero a le_rfl, zero_add]
    apply sum_congr rfl
    intro u _
    congr 1
    push_cast
    ring
  · rw [hzero n (by omega), show n - a = 0 by omega, sum_range_zero]
theorem sum_shift_cumulative (d n a : ℕ) :
    (∑ u ∈ range n, cumulative (d : ℤ) ((u : ℤ) - a)) =
      ∑ u ∈ range (n - a), cumulative (d : ℤ) (u : ℤ) :=
  sum_shift _ (fun x hx => by simp [cumulative, hx]) n a
def cumulativePrefix (d n : ℕ) : ℤ :=
  denPrefix n - denPrefix (n - (d + 1) : ℕ) - denPrefix (n - (d + 2) : ℕ) -
    denPrefix (n - (d + 3) : ℕ) + denPrefix (n - (2 * d + 3) : ℕ) +
    denPrefix (n - (2 * d + 4) : ℕ) + denPrefix (n - (2 * d + 5) : ℕ) -
    denPrefix (n - (3 * d + 6) : ℕ)
private theorem cumulative_expand (d u : ℕ) (hu : u ≤ 3 * d) :
    cumulative (d : ℤ) (u : ℤ) =
      denominator u - denominator ((u : ℤ) - (d + 1 : ℕ)) -
        denominator ((u : ℤ) - (d + 2 : ℕ)) - denominator ((u : ℤ) - (d + 3 : ℕ)) +
        denominator ((u : ℤ) - (2 * d + 3 : ℕ)) + denominator ((u : ℤ) - (2 * d + 4 : ℕ)) +
        denominator ((u : ℤ) - (2 * d + 5 : ℕ)) - denominator ((u : ℤ) - (3 * d + 6 : ℕ)) := by
  have hd : ¬ (d : ℤ) < 0 := by omega
  have hu₀ : ¬ (u : ℤ) < 0 := by omega
  simp [cumulative, hd, hu₀, min_eq_left (show (u : ℤ) ≤ 3 * (d : ℤ) by omega)]
  ring_nf
theorem prefix_eq (d n : ℕ) (hn : n ≤ 3 * d + 1) :
    24 * (∑ u ∈ range n, cumulative (d : ℤ) (u : ℤ)) = cumulativePrefix d n := by
  have hs (a : ℕ) : 24 * (∑ u ∈ range n, denominator ((u : ℤ) - a)) =
      denPrefix (n - a : ℕ) := by
    rw [sum_shift _ (fun x hx => by simp [denominator, hx]), denPrefix_eq]
  rw [sum_congr rfl (fun u hu => cumulative_expand d u (by have := mem_range.mp hu; omega))]
  simp only [cumulativePrefix, sum_sub_distrib, sum_add_distrib, mul_sub, mul_add, hs, denPrefix_eq]
end K1_13_2_3_2
end

end Merged_Numeric2Aux

-- merged module Pack_K1_14_3Split
section Merged_Pack_K1_14_3Split
set_option Elab.async false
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

-- merged module Fast035
section Merged_Fast035
set_option Elab.async false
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
structure ThresholdPair (i : Fin 4) (P Q : Jet) (r : ℕ) where
  left : Jet
  right : Jet
  proper : ProperPair left right
  left_caps : RowCaps left (cheapShape i)
  right_caps : RowCaps right (layeredShape i)
  heavy : Finset Equation
  factors : ∀ f ∈ heavy, Irreducible f ∧ 0 < f.natDegree ∧ f.natDegree < p ∧
    C f ∣ P ∧ C f ∣ Q
  seed_budget : (∑ f ∈ heavy, (ordinarySeedDegree f : ℚ)) ≤ (cheapShape i).U / (r : ℚ)
  y_budget : (∑ f ∈ heavy, (f.natDegree : ℚ)) ≤ (cheapShape i).B / (r : ℚ)
  residual_order : ∀ q : Surface, Parent q →
    OrderAt q P (reserve i + 1) → OrderAt q Q (reserve i + 1) →
    (∀ f ∈ heavy, C f ∉ q.asIdeal) →
    OrderAt q left (reserve i + 2 - r) ∧ OrderAt q right (reserve i + 2 - r)
end
end K1_14_3_4
end

end Merged_Fast035

-- merged module Fast042
section Merged_Fast042
set_option Elab.async false
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace K1_14_3_2
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
open scoped BigOperators Classical
def c1 : Prop :=
  ∀ P Q : Jet, P ≠ 0 → Q ≠ 0 →
    RowCaps P (cheapShape 0) → RowCaps Q (layeredShape 0) →
    NoMovingCommon P Q → Nonempty (PreparedPair P Q)
end
end K1_14_3_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
namespace K1_14_3_2_7
noncomputable section
open K1_14 K1_14_3
open scoped nonZeroDivisors
variable {B A : Type} [CommRing B] [CommRing A]
abbrev denominators (f : B →+* A) : Submonoid A :=
  (nonZeroDivisors B).map f.toMonoidHom
abbrev Localized (f : B →+* A) := Localization (M := A) (denominators f)
private def localBase (f : B →+* A) : FractionRing B →+* Localized f :=
  IsLocalization.lift (M := nonZeroDivisors B)
    (g := (algebraMap A (Localized f)).comp f)
    (fun b => IsLocalization.map_units (M := denominators f) (Localized f)
      ⟨f b, b, b.property, rfl⟩)
instance (f : B →+* A) : Algebra (FractionRing B) (Localized f) :=
  (localBase f).toAlgebra
@[simp] theorem local_base (f : B →+* A) (b : B) :
    algebraMap (FractionRing B) (Localized f) (algebraMap B (FractionRing B) b) =
      algebraMap A (Localized f) (f b) :=
  IsLocalization.lift_eq _ _
abbrev localizedPrime (f : B →+* A) (I : Ideal A) : Ideal (Localized f) :=
  I.map (algebraMap A (Localized f))
def GenericFibre (f : B →+* A) (I : Ideal A) := Localized f ⧸ localizedPrime f I
instance (f : B →+* A) (I : Ideal A) : CommRing (GenericFibre f I) :=
  inferInstanceAs (CommRing (Localized f ⧸ localizedPrime f I))
instance (f : B →+* A) (I : Ideal A) : Algebra (FractionRing B) (GenericFibre f I) :=
  inferInstanceAs (Algebra (FractionRing B) (Localized f ⧸ localizedPrime f I))
def toFibre (f : B →+* A) (I : Ideal A) : A →+* GenericFibre f I :=
  (Ideal.Quotient.mk _).comp (algebraMap A (Localized f))
@[simp] theorem fibre_base (f : B →+* A) (I : Ideal A) (b : B) :
    algebraMap (FractionRing B) (GenericFibre f I) (algebraMap B (FractionRing B) b) =
      toFibre f I (f b) := by
  change Ideal.Quotient.mk _ (algebraMap (FractionRing B) (Localized f)
    (algebraMap B (FractionRing B) b)) = _
  rw [local_base]
  rfl
variable [IsDomain B]
end
end K1_14_3_2_7
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 4000000
namespace K1_14_3_2_7
noncomputable section
open K1_14 K1_14_3 Polynomial
open scoped TensorProduct nonZeroDivisors
abbrev Four (R : Type) [CommRing R] := Polynomial (Polynomial (MvPolynomial (Fin 2) R))
def scalar {R : Type} [CommRing R] : R →+* Four R := C.comp (C.comp MvPolynomial.C)
def seedVar {R : Type} [CommRing R] (i : Fin 2) : Four R := C (C (MvPolynomial.X i))
def yVar {R : Type} [CommRing R] : Four R :=
  Polynomial.C (R := (Polynomial (MvPolynomial (Fin 2) R))) (Polynomial.X (R := MvPolynomial (Fin 2) R))
def vVar {R : Type} [CommRing R] : Four R :=
  Polynomial.X (R := (Polynomial (MvPolynomial (Fin 2) R)))
def evaluate {R T : Type} [CommRing R] [CommRing T] (a : R →+* T)
    (t : Fin 2 → T) (y v : T) : Four R →+* T :=
  eval₂RingHom (eval₂RingHom (MvPolynomial.eval₂Hom a t) y) v
@[simp] theorem evaluate_scalar {R T : Type} [CommRing R] [CommRing T]
    (a : R →+* T) (t : Fin 2 → T) (y v : T) (c : R) :
    evaluate a t y v (scalar c) = a c := by simp [evaluate, scalar]
@[simp] theorem evaluate_seed {R T : Type} [CommRing R] [CommRing T]
    (a : R →+* T) (t : Fin 2 → T) (y v : T) (i : Fin 2) :
    evaluate a t y v (seedVar i) = t i := by simp [evaluate, seedVar]
@[simp] theorem evaluate_y {R T : Type} [CommRing R] [CommRing T]
    (a : R →+* T) (t : Fin 2 → T) (y v : T) :
    evaluate a t y v yVar = y := by simp [evaluate, yVar]
@[simp] theorem evaluate_v {R T : Type} [CommRing R] [CommRing T]
    (a : R →+* T) (t : Fin 2 → T) (y v : T) :
    evaluate a t y v vVar = v := by simp [evaluate, vVar]
def extendScalars {R G : Type} [CommRing R] [CommRing G] (k : R →+* G) :
    Four R →+* Four G :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (MvPolynomial.map k))
@[simp] theorem extend_scalar {R G : Type} [CommRing R] [CommRing G] (k : R →+* G) (c : R) :
    extendScalars k (scalar c) = scalar (k c) := by simp [extendScalars, scalar]
@[simp] theorem extend_seed {R G : Type} [CommRing R] [CommRing G] (k : R →+* G) (i : Fin 2) :
    extendScalars k (seedVar i) = seedVar i := by simp [extendScalars, seedVar]
@[simp] theorem extend_y {R G : Type} [CommRing R] [CommRing G] (k : R →+* G) :
    extendScalars k yVar = yVar := by simp [extendScalars, yVar]
@[simp] theorem extend_v {R G : Type} [CommRing R] [CommRing G] (k : R →+* G) :
    extendScalars k vVar = vVar := by simp [extendScalars, vVar]
structure Projection (R G B : Type) [CommRing R] [Field G] [CommRing B] where
  intoJet : B →+* Four R
  intoSection : B →+* G
  injective : Function.Injective intoSection
  baseScalar : R →+* B
  baseVar : Fin 2 → B
  ext : ∀ {T : Type} [CommRing T] {f g : B →+* T},
    (∀ a, f (baseScalar a) = g (baseScalar a)) →
    (∀ i, f (baseVar i) = g (baseVar i)) → f = g
  scalar_jet : ∀ a, intoJet (baseScalar a) = scalar a
  coeffMap : R →+* G
  scalar_section : ∀ a, intoSection (baseScalar a) = coeffMap a
  cutSet : Set (Four G)
  cuts : cutSet = Set.range
    (fun i => extendScalars coeffMap (intoJet (baseVar i)) - scalar (intoSection (baseVar i)))
variable {R G B : Type} [CommRing R] [Field G] [CommRing B]
end
end K1_14_3_2_7
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_3_2_5
noncomputable section
open K1_14 K1_14_3 Polynomial
def sectionParameter (i : Fin 4) : SectionField :=
  algebraMap (MvPolynomial (Fin 4) FX) SectionField (MvPolynomial.X i)
def seedLine : SectionSeeds :=
  MvPolynomial.X 0 + MvPolynomial.C (sectionParameter 0) * MvPolynomial.X 1 -
    MvPolynomial.C (sectionParameter 2)
end
end K1_14_3_2_5
end
section
set_option autoImplicit false
namespace K1_14_3_2_3
noncomputable section
open K1 K1_14 K1_14_3
abbrev Plane := MvPolynomial (Fin 2) SectionField
def parameter (i : Fin 4) : SectionField :=
  algebraMap (MvPolynomial (Fin 4) FX) SectionField (MvPolynomial.X i)
def seedCoordinates : Slice → Fin 2 → Plane
  | .seed => ![MvPolynomial.C (parameter 2), MvPolynomial.C (parameter 3)]
  | .ordinate | .mixed =>
    ![MvPolynomial.C (parameter 2) - MvPolynomial.C (parameter 0) * MvPolynomial.X 0,
      MvPolynomial.X 0]
  | .jets => MvPolynomial.X
def ordinateCoordinate : Slice → Plane
  | .seed => MvPolynomial.X 0
  | .ordinate => MvPolynomial.C (parameter 3)
  | .mixed => MvPolynomial.C (parameter 3) - MvPolynomial.C (parameter 1) * MvPolynomial.X 1
  | .jets => MvPolynomial.C (parameter 2)
def derivativeCoordinate : Slice → Plane
  | .jets => MvPolynomial.C (parameter 3)
  | _ => MvPolynomial.X 1
def sliceMap (s : Slice) : SectionJet →ₐ[SectionField] Plane :=
  Polynomial.aevalTower
    (Polynomial.aevalTower (MvPolynomial.aeval (seedCoordinates s)) (ordinateCoordinate s))
    (derivativeCoordinate s)
end
end K1_14_3_2_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1500000
namespace K1_14_3_2_3
noncomputable section
open K1_14_3 Polynomial
private abbrev t (i : Fin 2) : SectionJet := C (C (MvPolynomial.X i))
private abbrev y : SectionJet := C (Polynomial.X (R := SectionSeeds))
private abbrev v : SectionJet := Polynomial.X (R := Polynomial SectionSeeds)
private def free : Slice → Fin 2 → SectionJet
  | .seed => ![y, v]
  | .ordinate | .mixed => ![t 1, v]
  | .jets => ![t 0, t 1]
private abbrev CutQuotient (s : Slice) := SectionJet ⧸ Ideal.span (sectionEquations s)
private def cutMk (s : Slice) : SectionJet →ₐ[SectionField] CutQuotient s :=
  Ideal.Quotient.mkₐ _ _
private def restore (s : Slice) : Plane →ₐ[SectionField] CutQuotient s :=
  MvPolynomial.aeval (cutMk s ∘ free s)
@[simp] private theorem slice_t (s : Slice) (i : Fin 2) :
    sliceMap s (t i) = seedCoordinates s i := by
  simp [sliceMap]
@[simp] private theorem slice_y (s : Slice) :
    sliceMap s y = ordinateCoordinate s := by simp [sliceMap]
@[simp] private theorem slice_v (s : Slice) :
    sliceMap s v = derivativeCoordinate s := by simp [sliceMap]
@[simp] private theorem slice_scalar (s : Slice) (i : Fin 4) :
    sliceMap s (sectionScalar i) = MvPolynomial.C (parameter i) :=
  (sliceMap s).commutes (parameter i)
@[simp] private theorem restore_const (s : Slice) (i : Fin 4) :
    restore s (MvPolynomial.C (parameter i)) = cutMk s (sectionScalar i) :=
  (restore s).commutes (parameter i)
@[simp] private theorem restore_X (s : Slice) (i : Fin 2) :
    restore s (MvPolynomial.X i) = cutMk s (free s i) := by simp [restore]
end
end K1_14_3_2_3
end

end Merged_Fast042

end Merged_Fast042

-- merged module Pack_K1_14_3_2_7Proof
section Merged_Pack_K1_14_3_2_7Proof

set_option Elab.async false

-- merged module Numeric6Defs
section Merged_Numeric6Defs
set_option Elab.async false
set_option autoImplicit true
section
namespace CJ6
open scoped BigOperators
open CJ0 (Jet blockRows blockCols blockMatrix)
open CJ1 (total total_eq_sum)
private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c,d,h⟩ : Jet) ∈ blockRows 52 q ((u : ℤ)-20)) :
    h < q+1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q-(h+d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega
private theorem col_bounds (q u c b a : ℕ)
    (hs : (⟨c,b,a⟩ : Jet) ∈ blockCols source q ((u : ℤ)-20)) :
    b < min q 20 + 1 ∧ colLo u b ≤ c ∧ c < colHi q b ∧ q-(b+c) = a := by
  change (⟨c,b,a⟩ : Jet) ∈ (CJ0.fullBox 71 20 9).filter _ at hs
  rw [Finset.mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at hs
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hs
  unfold colLo colHi
  omega
private def rowIndex (q u : ℕ) :
    ↥(blockRows 52 q ((u : ℤ)-20)) → Row q u
  | ⟨⟨c,d,h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h,H.1⟩, ⟨d-rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_,hlo,hhi,_⟩ := H
      omega⟩⟩
private def colIndex (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ)-20)) → Col q u
  | ⟨⟨c,b,a⟩, hs⟩ =>
    let H := col_bounds q u c b a hs
    ⟨⟨b,H.1⟩, ⟨c-colLo u b, by
      change c - colLo u b < colHi q b - colLo u b
      obtain ⟨_,hlo,hhi,_⟩ := H
      omega⟩⟩
private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 52 q ((u : ℤ)-20))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c,d,h⟩,hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q-(h+(rowLo q u h+(d-rowLo q u h))),rowLo q u h+(d-rowLo q u h),h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]
private theorem colJet_index (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ)-20))) :
    colJet q u (colIndex q u s) = s.val := by
  rcases s with ⟨⟨c,b,a⟩,hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds q u c b a hs
  change (⟨colLo u b+(c-colLo u b),b,q-(b+(colLo u b+(c-colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]
theorem block_rank_le (q u : ℕ) :
    (blockMatrix source q ((u : ℤ)-20)).rank ≤ (packet q u).rank := by
  have he : blockMatrix source q ((u : ℤ)-20) =
      (packet q u).submatrix (rowIndex q u) (colIndex q u) := by
    ext r s
    change CJ0.blockEntry r.val s.val =
      CJ0.blockEntry (rowJet q u (rowIndex q u r)) (colJet q u (colIndex q u s))
    exact congrArg₂ CJ0.blockEntry (rowJet_index q u r).symm (colJet_index q u s).symm
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _
theorem card_row (q u : ℕ) : Fintype.card (Row q u) = rows q u := by
  simp only [Row, Fintype.card_sigma, Fintype.card_fin, rows, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
theorem card_col (q u : ℕ) : Fintype.card (Col q u) = cols q u := by
  simp only [Col, Fintype.card_sigma, Fintype.card_fin, cols, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
end CJ6
end
section
namespace CJ6.Packed
open Polynomial
open scoped Polynomial
theorem digit_eval (F : (Polynomial ℕ)) (B n : ℕ) (h : F.eval 1 < B) :
    F.eval B / B^n % B = F.coeff n := by
  have decomp (P : (Polynomial ℕ)) (x : ℕ) : P.eval x = P.coeff 0 + x * P.divX.eval x := by
    simpa [add_comm] using (congrArg (eval x) (X_mul_divX_add P)).symm
  induction n generalizing F with
  | zero =>
    have hh := decomp F 1
    simp only [one_mul] at hh
    have hh' : F.coeff 0 < B := by omega
    simp [decomp F B, Nat.mod_eq_of_lt hh']
  | succ n ih =>
    have hh := decomp F 1
    simp only [one_mul] at hh
    have h₀ : F.coeff 0 < B := by omega
    have hd : F.divX.eval 1 < B := by omega
    have hb : 0 < B := by omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, decomp F B, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt h₀, zero_add, ih _ hd, coeff_divX]
def signWeight (c w : ℕ) : ℕ :=
  if c % 2 = 0 then w else (CJ0.p - 1) * w
private theorem signWeight_cast (c w : ℕ) :
    (signWeight c w : ZMod CJ0.p) = (-1)^c * (w : ZMod CJ0.p) := by
  have hp : ((CJ0.p-1 : ℕ) : ZMod CJ0.p) = -1 := by
    rw [Nat.cast_sub (by decide : 1 ≤ CJ0.p), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have parity : (-1 : ZMod CJ0.p)^c = (-1)^(c%2) := by
    conv_lhs => rw [← Nat.mod_add_div c 2, pow_add, pow_mul]
    simp
  rw [parity]
  by_cases h : c % 2 = 0
  · simp [signWeight, h]
  · have h' : c % 2 = 1 := by omega
    rw [signWeight, if_neg h, Nat.cast_mul, hp, h', pow_one]
def shift (left : Bool) (q b : ℕ) : ℕ := if left then q-b else b
def slice (left : Bool) (outA inA : ℕ) : ℕ × ℕ :=
  if left then (outA,inA) else (inA,outA)
noncomputable def piece (left : Bool) (outA inA pos w : ℕ) : (Polynomial ℕ) :=
  let (a,h) := slice left outA inA
  C (CJ1.fastChoose a h * w) * (1+(Polynomial.X : Polynomial ℕ))^(a-h) * (Polynomial.X : Polynomial ℕ)^pos
def factor (left : Bool) (x outA inA : ℕ) : ℕ :=
  let (a,h) := slice left outA inA
  CJ1.fastChoose a h * (1+x)^(a-h)
theorem eval_piece (left : Bool) (outA inA pos w x : ℕ) :
    (piece left outA inA pos w).eval x = factor left x outA inA * (w * x^pos) := by
  cases left <;> simp [piece, slice, factor] <;> ring
private theorem fastChoose_eq (n k : ℕ) : CJ1.fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm
theorem coeff_entry (left : Bool) (q : ℕ) (o v : CJ0.Jet) (w : ℕ)
    (ho : o.q = q) (hv : v.q = q) :
    (((piece left o.a v.a (shift left q v.b) (signWeight v.c w)).coeff
        (shift left q o.b) : ℕ) : ZMod CJ0.p) =
      (-1)^(o.c) * (((if left then CJ1.entryZ v o else CJ1.entryZ o v : ℤ) : ZMod CJ0.p)) * w := by
  have aux (r c : CJ0.Jet) (hr : r.q = q) (hc : c.q = q) :
      (if c.b ≤ r.b then c.a.choose r.a * (c.a-r.a).choose (r.b-c.b) else 0) =
      (if c.b ≤ r.b ∧ c.c ≤ r.c ∧ r.a + (r.b-c.b) + (r.c-c.c) = c.a then
        c.a.choose r.a * (c.a-r.a).choose (r.b-c.b) else 0) := by
    unfold CJ0.Jet.q at hr hc
    split_ifs with hb hcond
    · rfl
    · by_cases ha : c.a < r.a
      · simp [Nat.choose_eq_zero_of_lt ha]
      · have hbad : c.a-r.a < r.b-c.b := by omega
        simp [Nat.choose_eq_zero_of_lt hbad]
    · omega
    · rfl
  have sign (r c : ℕ) (hc : c ≤ r) :
      (-1 : ZMod CJ0.p)^r * (-1)^(r-c) = (-1)^c := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hc, pow_add]
    have h : (-1 : ZMod CJ0.p)^(r-c) * (-1)^(r-c) = 1 := by
      rw [← mul_pow]; simp
    calc
      _ = ((-1 : ZMod CJ0.p)^(r-c) * (-1)^(r-c)) * (-1)^c := by ring
      _ = _ := by rw [h, one_mul]
  have sign' (r c : ℕ) (hc : c ≤ r) :
      (-1 : ZMod CJ0.p)^c * (-1)^(r-c) = (-1)^r := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  have scalar (r c : CJ0.Jet) (hr : r.q = q) (hc : c.q = q) (s t : ℕ)
      (hs : c.c ≤ r.c → (-1 : ZMod CJ0.p)^s * (-1)^(r.c-c.c) = (-1)^t) :
      ((if c.b ≤ r.b then c.a.choose r.a * signWeight t w * (c.a-r.a).choose (r.b-c.b)
          else 0 : ℕ) : ZMod CJ0.p) = (-1)^s * (CJ1.entryZ r c : ZMod CJ0.p) * w := by
    have pull : (if c.b ≤ r.b then c.a.choose r.a * signWeight t w * (c.a-r.a).choose (r.b-c.b)
          else 0) = (if c.b ≤ r.b then c.a.choose r.a * (c.a-r.a).choose (r.b-c.b)
          else 0) * signWeight t w := by split <;> ring
    rw [pull, aux r c hr hc, CJ1.entryZ]
    split_ifs with hg
    · simp only [Nat.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, signWeight_cast, fastChoose_eq, ← hs hg.2.1]
      ring
    · simp
  have hob : o.b ≤ q := by unfold CJ0.Jet.q at ho; omega
  have hvb : v.b ≤ q := by unfold CJ0.Jet.q at hv; omega
  cases left <;> simp only [piece, slice, shift, Bool.false_eq_true,
    ite_false, ite_true, coeff_mul_X_pow', coeff_C_mul, coeff_one_add_X_pow, Nat.cast_id, fastChoose_eq]
  · exact scalar o v ho hv o.c v.c (sign o.c v.c)
  · simp only [show (q-v.b ≤ q-o.b) ↔ o.b ≤ v.b by omega,
      show q-o.b-(q-v.b) = v.b-o.b by omega]
    exact scalar v o hv ho o.c v.c (sign' v.c o.c)
end CJ6.Packed
end
section
namespace CJ6.Packed
open Polynomial
abbrev Input := CJ0.Jet × ℕ
abbrev Bucket := ℕ × ℕ × ℕ
abbrev Band := ℕ × List ℕ
def radix : ℕ := 2^192
def insert (a s v : ℕ) : List Bucket → List Bucket
  | [] => [(a,s,v)]
  | (k,t,w)::bs => if a = k then (k,s+t,v+w)::bs else (k,t,w)::insert a s v bs
def pack (left : Bool) (q : ℕ) : List Input → List Bucket
  | [] => []
  | (j,w)::xs =>
    let v := signWeight j.c w
    insert j.a v (v * radix^(shift left q j.b)) (pack left q xs)
def value (big : Bool) (f : ℕ → ℕ) : List Bucket → ℕ
  | [] => 0
  | (a,s,v)::bs => f a * (if big then v else s) + value big f bs
private theorem value_insert (big : Bool) (f : ℕ → ℕ) (a s v : ℕ) (bs : List Bucket) :
    value big f (insert a s v bs) = f a * (if big then v else s) + value big f bs := by
  induction bs with
  | nil => simp [insert, value]
  | cons b bs ih =>
    obtain ⟨k,t,w⟩ := b
    by_cases h : a = k <;> cases big <;> simp [insert, value, h, ih, Nat.mul_add] <;> omega
noncomputable def poly (left : Bool) (q outA : ℕ) : List Input → Polynomial ℕ
  | [] => 0
  | (j,w)::xs => piece left outA j.a (shift left q j.b) (signWeight j.c w) + poly left q outA xs
theorem value_pack (big left : Bool) (q a : ℕ) (xs : List Input) :
    value big (factor left (if big then radix else 1) a) (pack left q xs) =
      (poly left q a xs).eval (if big then radix else 1) := by
  induction xs with
  | nil => simp [poly, pack, value]
  | cons v xs ih =>
    obtain ⟨j,w⟩ := v
    simp only [pack, poly, value_insert, eval_add, ih, eval_piece]
    cases big <;> simp
def checkBand (left : Bool) (bs : List Bucket) (band : Band) : Bool :=
  let a := band.1
  let s := value false (factor left 1 a) bs
  let v := value true (factor left radix a) bs
  decide (s < radix) && band.2.all (fun t => v / radix^t % radix % CJ0.p == 0)
theorem band_sound {left : Bool} {q : ℕ} {xs : List Input} {bands : List Band}
    (h : bands.all (checkBand left (pack left q xs)) = true)
    {a t : ℕ} (hm : ∃ b ∈ bands, b.1 = a ∧ t ∈ b.2) :
    (poly left q a xs).coeff t % CJ0.p = 0 := by
  obtain ⟨⟨a',ts⟩, hb, rfl, ht⟩ := hm
  have hb' := List.all_eq_true.mp h _ hb
  simp only [checkBand, Bool.and_eq_true, decide_eq_true_eq] at hb'
  have h₁ := value_pack false left q a' xs
  have h₂ := value_pack true left q a' xs
  simp only [Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  obtain ⟨hsize, hd⟩ := hb'
  have ht' := List.all_eq_true.mp hd _ ht
  simp only [beq_iff_eq] at ht'
  rw [h₁] at hsize
  rwa [h₂, digit_eval _ _ _ hsize] at ht'
def covers (left : Bool) (q : ℕ) (bands : List Band) (j : CJ0.Jet) : Bool :=
  j.q == q && bands.any (fun b => b.1 == j.a && b.2.contains (shift left q j.b))
def axisList {α : Type} (n : ℕ) (len : ℕ → ℕ) (f : ℕ → ℕ → α) : List α :=
  (List.range n).flatMap (fun i => (List.range (len i)).map (f i))
theorem mem_axis {α : Type} {n : ℕ} {len : ℕ → ℕ} {f : ℕ → ℕ → α}
    {i k : ℕ} (hi : i < n) (hk : k < len i) : f i k ∈ axisList n len f := by
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
theorem sum_axis {α M : Type} [AddCommMonoid M] (g : α → M)
    (n : ℕ) (len : ℕ → ℕ) (f : ℕ → ℕ → α) :
    ((axisList n len f).map g).sum =
      CJ1.total (fun i => CJ1.total (fun k => g (f i k)) (len i)) n := by
  have inner (i m : ℕ) : (((List.range m).map (f i)).map g).sum =
      CJ1.total (fun k => g (f i k)) m := by
    induction m with
    | zero => rfl
    | succ m ih => simpa only [List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, CJ1.total] using (congrArg (· + g (f i m)) ih)
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [axisList, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.sum_append, inner, CJ1.total]
    exact congrArg (· + _) ih
def intTerm (left : Bool) (o : CJ0.Jet) (vw : Input) : ℤ :=
  (if left then CJ1.entryZ vw.1 o else CJ1.entryZ o vw.1) * (vw.2 : ℤ)
theorem coeff_sum (left : Bool) (q : ℕ) (o : CJ0.Jet) (xs : List Input) (ho : o.q = q)
    (hx : ∀ v ∈ xs, v.1.q = q) :
    (((poly left q o.a xs).coeff (shift left q o.b) : ℕ) : ZMod CJ0.p) =
      (-1)^o.c * (((xs.map (intTerm left o)).sum : ℤ) : ZMod CJ0.p) := by
  induction xs with
  | nil => simp [poly]
  | cons v xs ih =>
    obtain ⟨j,w⟩ := v
    rw [poly, coeff_add, Nat.cast_add, coeff_entry left q o j w ho (hx (j,w) (by simp)),
      ih (fun v hv => hx v (by simp [hv]))]
    simp only [List.map_cons, List.sum_cons, Int.cast_add, intTerm, Int.cast_mul,
      Int.cast_natCast, mul_add, mul_assoc]
theorem int_sum_zero {left : Bool} {q : ℕ} {o : CJ0.Jet} {xs : List Input} {bands : List Band}
    (hi : xs.all (fun v => v.1.q == q) = true)
    (hc : covers left q bands o = true)
    (hb : bands.all (checkBand left (pack left q xs)) = true) :
    (xs.map (intTerm left o)).sum % (CJ0.p : ℤ) = 0 := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem] at hc
  have hz := band_sound hb hc.2
  have hcast : (((poly left q o.a xs).coeff (shift left q o.b) : ℕ) : ZMod CJ0.p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
  rw [coeff_sum left q o xs hc.1 (fun v hv => beq_iff_eq.mp (List.all_eq_true.mp hi v hv))] at hcast
  have hu : IsUnit ((-1 : ZMod CJ0.p)^o.c) := (isUnit_one.neg).pow _
  have hzero := hu.mul_right_eq_zero.mp hcast
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
end CJ6.Packed
end
section
namespace CJ6
open CJ1 (Block total total_eq_sum fastChoose entryZ right_witness)
open scoped BigOperators
local instance : Fact (Nat.Prime CJ0.p) := ⟨KoalaBear.is_prime⟩
def Guard (q u : ℕ) (z : Block) : Prop :=
  total (fiber z.bank.onRows q u) (outer z.bank.onRows q) ≤ z.cap + z.free.length ∧
  (∀ j : Fin z.free.length,
    z.free[j].1 < outer z.bank.onRows q ∧
    z.free[j].2 < fiber z.bank.onRows q u z.free[j].1) ∧
  ∀ j k : Fin z.free.length, z.coeff k z.free[j].1 z.free[j].2 = if j = k then 1 else 0
instance (q u : ℕ) (z : Block) : Decidable (Guard q u z) := by
  unfold Guard
  infer_instance
private theorem entryZ_cast (r c : CJ0.Jet) : (entryZ r c : ZMod CJ0.p) = CJ0.blockEntry r c := by
  unfold entryZ CJ0.blockEntry
  split <;> simp [fastChoose, ← Nat.choose_eq_descFactorial_div_factorial, *]
private def oriented (side : Bool) (q u : ℕ) :
    Matrix (Axis (!side) q u) (Axis side q u) (ZMod CJ0.p) :=
  fun r c => (orientedEntry side q u r.1 r.2 c.1 c.2 : ZMod CJ0.p)
private theorem oriented_rank (side : Bool) (q u : ℕ) :
    (oriented side q u).rank = (packet q u).rank := by
  cases side
  · have he : oriented false q u = packet q u := by
      ext r c
      exact entryZ_cast _ _
    rw [he]
    rfl
  · have he : oriented true q u = (packet q u).transpose := by
      ext r c
      exact entryZ_cast _ _
    rw [he]
    exact Matrix.rank_transpose _
private def vectors (q u : ℕ) (z : Block) :
    Matrix (Axis z.bank.onRows q u) (Fin z.free.length) (ZMod CJ0.p) :=
  fun c j => (z.coeff j c.1 c.2 : ZMod CJ0.p)
private theorem sum_axis {α : Type*} [AddCommMonoid α] (side : Bool) (q u : ℕ) (f : ℕ → ℕ → α) :
    (∑ x : Axis side q u, f x.1 x.2) =
      total (fun i => total (f i) (fiber side q u i)) (outer side q) := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, total_eq_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [total_eq_sum, ← Fin.sum_univ_eq_sum_range]
private theorem mul_eq_dot (q u : ℕ) (z : Block) (r : Axis (!z.bank.onRows) q u)
    (j : Fin z.free.length) :
    (oriented z.bank.onRows q u * vectors q u z) r j = (dot q u z j r.1 r.2 : ZMod CJ0.p) := by
  rw [Matrix.mul_apply, dot, ← sum_axis, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (orientedEntry z.bank.onRows q u r.1 r.2 c.1 c.2 : ZMod CJ0.p) * (z.coeff j c.1 c.2 : ZMod CJ0.p) = _
  by_cases hh : z.coeff j c.1 c.2 = 0 <;> simp [hh]
theorem rank_of_dots {q u : ℕ} {z : Block} (hg : Guard q u z) (hd : Dots q u z) :
    (packet q u).rank ≤ z.cap := by
  obtain ⟨hsize, hfree, hid⟩ := hg
  let f (j : Fin z.free.length) : Axis z.bank.onRows q u :=
    ⟨⟨z.free[j].1,(hfree j).1⟩, ⟨z.free[j].2,(hfree j).2⟩⟩
  have hm : oriented z.bank.onRows q u * vectors q u z = 0 := by
    ext r j
    rw [mul_eq_dot, Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (hd j j.isLt r.1 r.1.isLt r.2 r.2.isLt)
  have hi : (vectors q u z).submatrix f id = 1 := by
    ext j k
    change (z.coeff k z.free[j].1 z.free[j].2 : ZMod CJ0.p) = _
    rw [hid]
    by_cases h : j = k <;> simp [Matrix.one_apply, h]
  have hr := right_witness (oriented z.bank.onRows q u) (vectors q u z) f hm hi
  have hc (side : Bool) :
      Fintype.card (Axis side q u) = total (fiber side q u) (outer side q) := by
    cases side
    · exact card_col q u
    · exact card_row q u
  rw [hc, oriented_rank] at hr
  exact Nat.le_of_add_le_add_right (hr.trans hsize)
end CJ6
end
section
namespace CJ6.Fast
open CJ6 (rowAt colAt outer fiber dot VectorDots orientedEntry)
open CJ1 (Block total)
open CJ6.Packed
def point (row : Bool) (q u i k : ℕ) : CJ0.Jet := if row then rowAt q u i k else colAt q u i k
def inputs (q u : ℕ) (z : Block) (j : ℕ) : List Input :=
  axisList (outer z.bank.onRows q) (fiber z.bank.onRows q u)
    (fun i k => (point z.bank.onRows q u i k, z.coeff j i k))
def outputs (q u : ℕ) (z : Block) : List CJ0.Jet :=
  axisList (outer (!z.bank.onRows) q) (fiber (!z.bank.onRows) q u) (point (!z.bank.onRows) q u)
private theorem dot_eq (q u : ℕ) (z : Block) (j i k : ℕ) :
    dot q u z j i k = ((inputs q u z j).map (intTerm z.bank.onRows (point (!z.bank.onRows) q u i k))).sum := by
  rw [inputs, CJ6.Packed.sum_axis, dot]
  congr 1
  funext b
  congr 1
  funext t
  by_cases h : z.coeff j b t = 0
  · simp [h, intTerm]
  · cases hs : z.bank.onRows <;> simp [h, intTerm, point, orientedEntry]
theorem vector {q u : ℕ} {z : Block} {j : ℕ} (bands : List Band) (bs : List Bucket)
    (hi : (inputs q u z j).all (fun v => v.1.q == q) = true)
    (hc : (outputs q u z).all (covers z.bank.onRows q bands) = true)
    (hp : pack z.bank.onRows q (inputs q u z j) = bs)
    (hb : bands.all (checkBand z.bank.onRows bs) = true) : VectorDots q u z j := by
  intro i hᵢ k hₖ
  rw [dot_eq]
  subst bs
  apply int_sum_zero hi _ hb
  apply List.all_eq_true.mp hc
  exact mem_axis hᵢ hₖ
end CJ6.Fast
end
section
namespace CJ6.Fast
structure Lane where
  a : ℕ
  pos : ℕ
  n : ℕ
  width : ℕ
  digits : ℕ
private def expand (w : ℕ) : ℕ → Bool → ℕ → ℕ × ℕ
  | 0, _, _ => (0,0)
  | n+1, odd, x =>
    let v := x % 2^w
    let v := if odd then (CJ0.p-1)*v else v
    let t := expand w n (!odd) (x >>> w)
    (v+t.1, v+(t.2 <<< 192))
def bucket (left : Bool) (q : ℕ) (l : Lane) : CJ6.Packed.Bucket :=
  let c := if left then l.pos-l.a else q-l.a-l.pos
  let t := expand l.width l.n (c%2 == 1) l.digits
  (l.a, t.1, t.2 <<< (192*l.pos))
def buckets (left : Bool) (q : ℕ) (ls : List Lane) := ls.map (bucket left q)
def good (left : Bool) (q : ℕ) (ls : List Lane) (bs : List CJ6.Packed.Band) : Prop :=
  bs.all (CJ6.Packed.checkBand left (buckets left q ls)) = true
end CJ6.Fast
end
section
namespace CJ6
theorem belowZero {P : ℕ → Prop} : ∀ i < 0, P i := by omega
theorem belowSucc {P : ℕ → Prop} {n : ℕ} (h : ∀ i < n, P i) (hlast : P n) :
    ∀ i < n+1, P i := by
  intro i hi
  by_cases he : i = n
  · simpa only [he] using hlast
  · exact h i (by omega)
end CJ6
end
section
namespace CJ6
open CJ1 (total)
private def triangle (n : ℕ) := n*(n-1)/2
private theorem triangle_succ (n : ℕ) : triangle (n+1) = n + triangle n := by
  simp only [triangle, ← Nat.choose_two_right, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
private def ramp (s a b n : ℕ) :=
  let t := (b-a+s-1)/s
  let d := n-t
  d*(a+s*t-b) + s*triangle d
private theorem ramp_eq (s a b n : ℕ) (hs : s=1 ∨ s=2) :
    total (fun i => a+s*i-b) n = ramp s a b n := by
  let t := (b-a+s-1)/s
  have ht₀ : b ≤ a+s*t := by dsimp [t]; rcases hs with rfl|rfl <;> omega
  have ht₁ (i : ℕ) (hi : i < t) : a+s*i ≤ b := by
    dsimp [t] at hi
    rcases hs with rfl|rfl <;> omega
  change _ = (n-t)*(a+s*t-b) + s*triangle (n-t)
  induction n with
  | zero => simp [total, triangle]
  | succ n ih =>
    rw [total, ih]
    by_cases hn : n < t
    · have h₀ : n-t = 0 := by omega
      have h₁ : n+1-t = 0 := by omega
      simp [h₀, h₁, Nat.sub_eq_zero_of_le (ht₁ n hn)]
    · have hd : n+1-t = (n-t)+1 := by omega
      have hv : a+s*n-b = (a+s*t-b) + s*(n-t) := by
        rcases hs with rfl|rfl <;> omega
      rw [hd, triangle_succ, Nat.add_mul, one_mul, Nat.mul_add, hv]
      omega
private def quickRows (q u : ℕ) :=
  let a := u+2*q+1
  let n := q+1
  ramp 1 a 20 n + ramp 2 a (72+n) n - (ramp 2 a (20+n) n + ramp 1 a 72 n)
private theorem quickRows_eq (q u : ℕ) : rows q u = quickRows q u := by
  let a := u+2*q+1
  let n := q+1
  have summation (j : ℕ) (hj : j ≤ n) :
      total (rowLen q u) j + total (fun h => a+2*h-(20+n)) j +
        total (fun h => a+1*h-72) j =
      total (fun h => a+1*h-20) j + total (fun h => a+2*h-(72+n)) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hi := ih (by omega)
      have cell : rowLen q u j + (a+2*j-(20+n)) + (a+1*j-72) =
          (a+1*j-20) + (a+2*j-(72+n)) := by
        dsimp [rowLen, rowHi, rowLo, a, n] at *
        omega
      simp only [total] at ⊢
      omega
  have eq := summation n (Nat.le_refl _)
  rw [ramp_eq 2 _ _ _ (Or.inr rfl), ramp_eq 1 _ _ _ (Or.inl rfl),
      ramp_eq 1 _ _ _ (Or.inl rfl), ramp_eq 2 _ _ _ (Or.inr rfl)] at eq
  change total (rowLen q u) n = ramp 1 a 20 n + ramp 2 a (72+n) n - (ramp 2 a (20+n) n + ramp 1 a 72 n)
  omega
private theorem cols_large (q u : ℕ) (hq : 20 ≤ q) : cols q u = cols 20 (min u 20) := by
  unfold cols
  rw [min_eq_right hq]
  congr 1
  funext b
  unfold colLen colHi colLo
  omega
private def colTable (u : ℕ) : ℕ := (0x78777674726f6c68645f5a544e47403830271e140a >>> (8*u)) % 256
private theorem colTable_eq : ∀ u < 21, cols 20 u = colTable u :=
  (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowSucc (belowZero (P := fun u => cols 20 u = colTable u)) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)
private def quickCols (q u : ℕ) := if q < 20 then cols q u else colTable (min u 20)
private theorem quickCols_eq (q u : ℕ) : cols q u = quickCols q u := by
  unfold quickCols
  split
  · rfl
  · exact (cols_large _ _ (by omega)).trans (colTable_eq _ (by omega))
private def quickGrade (q : ℕ) := total (fun u =>
  boundIn q u (min (quickRows q u) (quickCols q u)) (cells q)) (72-q)
private theorem grade_eq_quick (q : ℕ) : grade q = quickGrade q := by
  unfold grade quickGrade allowance nominal
  simp only [quickRows_eq, quickCols_eq]
private theorem step {n s x y : ℕ} (hs : total grade n = s)
    (hx : quickGrade n = x) (hy : s + x = y) : total grade (n+1) = y := by
  rw [total, hs, grade_eq_quick, hx, hy]
local notation "row!" p "," v => step p (x := v) rfl rfl
end CJ6
end
section
namespace CJ6
open CJ6.Fast
set_option maxRecDepth 4096
local notation "v!" side "," q "," b "," l "," h => CJ6.Fast.vector b (buckets side q l) rfl rfl rfl h
end CJ6
end
section
namespace K1_13_2_3_6
open K1_13_2 K1_13_2_3
open scoped BigOperators
end K1_13_2_3_6
end

end Merged_Numeric6Defs

-- merged module Numeric6AuxCert
section Merged_Numeric6AuxCert
set_option Elab.async false
set_option autoImplicit true
section
namespace CJ6_1
open CJ6.Fast
set_option maxRecDepth 4096
local notation "v!" side "," q "," b "," l "," h => CJ6.Fast.vector b (buckets side q l) rfl rfl rfl h
end CJ6_1
end
section
namespace K1_13_2_3_6
open K1_13_2 K1_13_2_3
open scoped BigOperators
def sumFrom (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumFrom f j n + f (j + n)
end K1_13_2_3_6
end

end Merged_Numeric6AuxCert

-- merged module Pack_K1_14_2_1Arithmetic
section Merged_Pack_K1_14_2_1Arithmetic
set_option Elab.async false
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
private def nodeRow (k d : ℕ) : ℕ :=
  let n := min k ((d + 1) / 2)
  n * (d + 1 - n)
private def nodeCost (s : Shape) : ℕ :=
  triangle s.U * 262144 *
    ∑ q ∈ range (s.B + 1), nodeRow (min q s.J + 1) (s.m + min q s.J - q)
private def poleSlope (s : Shape) : ℕ :=
  2 * (s.U + 1) * ∑ q ∈ range (s.B + 1), (min q s.J + 1) * ((s.B + s.J - q) * (s.B - q))
private def widthBase (s : Shape) : ℤ :=
  ∑ q ∈ range (s.B + 1), (((min q s.J : ℕ) : ℤ) + 1) *
    (2 * ((s.m : ℤ) * 180265 - (q : ℤ) * 131071) + min q s.J)
private def widthSlope (s : Shape) (r mode : ℕ) : ℤ :=
  ∑ q ∈ range (s.B + 1), (((min q s.J : ℕ) : ℤ) + 1) *
    (2 * ((q : ℤ) - 2 * r) - 2 * mode * min q s.J)
private theorem width_cast (h r : ℕ) (s : Shape) (q j : ℕ)
    (hh : h ≤ 131071) (hq : q ≤ s.B)
    (hw : s.B * (131071 - h) < cutoffCount h r s) :
    (rawWidth h r s q j : ℤ) =
      (s.m : ℤ) * 180265 - 2 * (h : ℤ) * r + j - (q : ℤ) * (131071 - h) := by
  have hq' := (Nat.mul_le_mul_right (131071 - h) hq).trans hw.le
  have hbuf : 2 * h * r ≤ s.m * 180265 := by unfold cutoffCount at hw; omega
  unfold rawWidth cutoffCount at *
  rw [Nat.cast_sub (by omega : q * (131071 - h) ≤ s.m * 180265 - 2 * h * r + j)]
  push_cast [Nat.cast_sub hh, Nat.cast_sub hbuf]
  rfl
theorem volume_eq (h r mode : ℕ) (s : Shape) (hh : h ≤ 131071)
    (hw : s.B * (131071 - h) < cutoffCount h r s) :
    2 * ((rawVolume h r s : ℤ) - mode * (movingCeiling h s : ℤ)) =
      (triangle s.U : ℤ) * (widthBase s + h * widthSlope s r mode) := by
  calc
    _ = (triangle s.U : ℤ) * ∑ q ∈ range (s.B + 1),2 *
          ∑ j ∈ range (min q s.J + 1), ((rawWidth h r s q j : ℤ) - mode * (2 * h * j)) := by
      unfold rawVolume movingCeiling shapeSum
      push_cast [Nat.cast_sum]
      simp only [sum_sub_distrib, ← mul_sum, mul_sub]
      ring
    _ = (triangle s.U : ℤ) * (widthBase s + h * widthSlope s r mode) := by
      unfold widthBase widthSlope
      congr 1
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro q hqr
      have hq : q ≤ s.B := Nat.le_of_lt_succ (mem_range.mp hqr)
      simp_rw [width_cast h r s q _ hh hq hw]
      let a : ℤ := (s.m : ℤ) * 180265 - 2 * (h : ℤ) * r - (q : ℤ) * (131071 - h)
      let b : ℤ := 1 - 2 * (h : ℤ) * mode
      have hrow : ∀ j : ℕ,
          (s.m : ℤ) * 180265 - 2 * (h : ℤ) * r + j - (q : ℤ) * (131071 - h) -
            mode * (2 * (h : ℤ) * j) = a + b * j := by
        intro j
        dsimp [a, b]
        ring
      simp_rw [hrow]
      rw [twice_sum_linear]
      push_cast
      dsimp [a, b]
      ring
def worstBase (s : Shape) : ℤ := (s.m : ℤ) * 180265 - (s.B : ℤ) * 131071
def worstSlope (s : Shape) (r : ℕ) : ℤ := (s.B : ℤ) - 2 * r
def surplusBase (s : Shape) : ℤ := (triangle s.U : ℤ) * widthBase s - 2 * nodeCost s
def surplusSlope (s : Shape) (r mode : ℕ) : ℤ :=
  (triangle s.U : ℤ) * widthSlope s r mode - 2 * poleSlope s
private def Certificate (s : Shape) (r mode : ℕ) : Prop :=
  0 < worstBase s + 2601 * worstSlope s r ∧
  0 < worstBase s + 3554 * worstSlope s r ∧
  0 < surplusBase s + 2601 * surplusSlope s r mode ∧
  0 < surplusBase s + 3554 * surplusSlope s r mode
private def GoodStage (s : Stage) : Prop :=
  Certificate s.cheap s.reserve 0 ∧ Certificate s.layered s.reserve 1 ∧ s.cheap.U < p
private instance (s : Stage) : Decidable (GoodStage s) := by
  unfold GoodStage Certificate
  infer_instance
section
set_option maxHeartbeats 0
set_option maxRecDepth 16000
end
end K1_14_2_1
end

end Merged_Pack_K1_14_2_1Arithmetic

-- merged module Pack_K1_14_2_1Split
section Merged_Pack_K1_14_2_1Split
set_option Elab.async false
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

-- merged module Pack_K1_14_3_2_7Proof
section Merged_Pack_K1_14_3_2_7Proof
set_option Elab.async false
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 300000
namespace K1_14_3_2_7
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 Polynomial
end
end K1_14_3_2_7
end

end Merged_Pack_K1_14_3_2_7Proof

end Merged_Pack_K1_14_3_2_7Proof
