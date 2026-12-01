import ProximityPrize.SubmissionLower.FrontBranch3
import ProximityPrize.SubmissionLower.R6960Front6960Rank2
import ProximityPrize.SubmissionLower.R6960Low6960SurfaceLinearFour
import ProximityPrize.SubmissionLower.Low48BentSupport
import ProximityPrize.SubmissionLower.Final50SurfaceLinearFive
import ProximityPrize.SubmissionLower.R6960Low6960GeometryCut
import ProximityPrize.SubmissionLower.Low48BentCyclePrice
import ProximityPrize.SubmissionLower.R6960Low6960ActiveCyclePrice
import ProximityPrize.SubmissionLower.R6960Low6960ActiveCycleBound
import ProximityPrize.SubmissionLower.AnchorNinth82190
import ProximityPrize.SubmissionLower.R6960Low6960Retained
import ProximityPrize.SubmissionLower.Final50Price
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.Low48BentCycle
import ProximityPrize.SubmissionLower.Low48BentCycleCap
import Mathlib.Algebra.MvPolynomial.Coeff
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryFamily
import Mathlib.RingTheory.Localization.Integer
import ProximityPrize.SubmissionLower.Shared50ShapeRankBase
import ProximityPrize.SubmissionLower.ListProofA
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.R6960MarkedEvaluationLedger
import ProximityPrize.SubmissionLower.R6960Front6960Rank4
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.R6960RetainedCompressionPureNodes
import ProximityPrize.SubmissionLower.R6960RetainedCompressionDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import ProximityPrize.SubmissionLower.R6960ChartIntegrality
import Mathlib.LinearAlgebra.Basis.SMul

section ZMerged_R6960Front6960Rank3
set_option Elab.async false
set_option autoImplicit true
section
namespace Front6960_3
noncomputable section
open Front6960 Polynomial
open P1_3 (Bank cutDegree)
def leftCoeff {u T R D} (B : RankThree u T R D) (l : Fin 2) : (Polynomial K) :=
  B.a * (B.β l).map twist
def rightCoeff {u T R D} (B : RankThree u T R D) (j : Fin 2) : (Polynomial K) :=
  -(B.b * B.α j)
abbrev sourceCutoff : ℕ := 4 * agreement - 1
def quotientSurplus (bank : Bank) (n h : ℕ) : Prop :=
  n * (K1_10.jetDim 4 bank.first bank.second -
      K1_10.jetDim 3 (bank.first - 1) (bank.second - 1)) <
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second -
      K1_10.sourceDim (sourceCutoff - (k - 1) - h) 4
        (bank.first - 1) (bank.second - 1)
def incidenceRatio : ℚ :=
  (((blockLength - (k - 1)) * cutDegree : ℕ) : ℚ) / ((agreement - (k - 1) : ℕ) : ℚ)
def regularPrice : ℕ := ⌈((210 : ℕ) : ℚ) * incidenceRatio ^ 2⌉₊
end
end Front6960_3
end
section
namespace Front6960_3
noncomputable section
open Front6960 Polynomial ProximityPrize.Benchmark FrobeniusLocator
open P1_3 (Adjugate Plane)
open P0_6 (amp_le primitive_lift contraction_degree)
theorem adjugate_of_plane {u : Words} {T : TwoActive u} {R : Relation T} {D : Reduction u T R}
    (B : RankThree u T R D) (hnp : Nonparallel B)
    (W : Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (hroom : k + 3 * D.height + (fixedNodes R).card ≤ blockLength) :
    Nonempty (Adjugate u (fixedNodes R) D.height) := by
  change 131072 + 3 * D.height + (fixedNodes R).card ≤ 262144 at hroom
  let A := B.α
  let V := fun j => (B.β j).map twist
  let s := amplitudeDegree (A 0) (A 1)
  let t := amplitudeDegree (V 0) (V 1)
  have htw (P : (Polynomial K)) : (P.map twist).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective twist.injective _
  have ht : t = amplitudeDegree (B.β 0) (B.β 1) := by simp only [t, V, amplitudeDegree, htw]
  have ha : B.a.natDegree + t ≤ D.height := ht ▸ B.first_degree
  have hb : B.b.natDegree + s ≤ D.height := B.second_degree
  have hv : IsCoprime (V 0) (V 1) := B.β_primitive.map (mapRingHom twist)
  have hout (j l : Fin 2) : (W.output j l).natDegree < 131072 + D.height := by
    by_cases hz : W.output j l = 0
    · simp [hz]
    · exact (natDegree_lt_iff_degree_lt hz).mpr (W.output_degree j l)
  let L := fun l => A 0 * W.output 1 l - A 1 * W.output 0 l
  let N := fun j => V 1 * W.output j 0 - V 0 * W.output j 1
  let w := fun i => B.a.eval (node i) * ((A 0).eval (node i) * u 1 i - (A 1).eval (node i) * u 0 i)
  let z := fun i => B.b.eval (node i) * ((V 0).eval (node i) * (u 1 i)^p - (V 1).eval (node i) * (u 0 i)^p)
  have hn (i : I) (hi : i ∉ fixedNodes R) (j l : Fin 2) :
      (W.output j l).eval (node i) =
        B.a.eval (node i) * (V l).eval (node i) * u j i -
        B.b.eval (node i) * (A j).eval (node i) * (u l i)^p := by
    rw [← W.nodes i hi]
    simp only [leftCoeff, rightCoeff, eval_mul, eval_neg, A, V]
    ring
  obtain ⟨P, hP, heP⟩ := primitive_lift (fixedNodes R) V L w (131072 + D.height + s) hv
    (fun l => contraction_degree (amp_le A 0) (amp_le A 1) (hout 1 l) (hout 0 l))
    (by intro i hi j; simp only [L, w, eval_sub, eval_mul, hn i hi]; ring)
    (by change t < _; omega) (by change _ + t + _ ≤ _; omega)
  obtain ⟨Q, hQ, heQ⟩ := primitive_lift (fixedNodes R) A N z (131072 + D.height + t) B.α_primitive
    (fun j => contraction_degree (amp_le V 1) (amp_le V 0) (hout j 0) (hout j 1))
    (by intro i hi j; simp only [N, z, eval_sub, eval_mul, hn i hi]; ring)
    (by change s < _; omega) (by change _ + s + _ ≤ _; omega)
  change P.natDegree + t < 131072 + D.height + s at hP
  change Q.natDegree + s < 131072 + D.height + t at hQ
  let σ := RingEquiv.ofBijective twist ⟨twist.injective, Finite.surjective_of_injective twist.injective⟩
  let τ := σ.symm.toRingHom
  have hundo (x : K) : τ (twist x) = x := σ.symm_apply_apply x
  have hfixed (i : I) : τ (node i) = node i := by
    have hh : twist (node i) = node i := Native.native_domain_fixed i
    simpa only [hh] using hundo (node i)
  have hmap (F : (Polynomial K)) (i : I) : (F.map τ).eval (node i) = τ (F.eval (node i)) :=
    Strata.eval_coefficient_map τ _ _ (hfixed i)
  have hβ (l : Fin 2) (i : I) : (V l).eval (node i) = twist ((B.β l).eval (node i)) :=
    Strata.eval_coefficient_map twist _ _ (Native.native_domain_fixed i)
  let b := B.b.map τ
  let Q' := Q.map τ
  have heQ' (i : I) (hi : i ∉ fixedNodes R) : Q'.eval (node i) = b.eval (node i) *
      ((B.β 0).eval (node i) * u 1 i - (B.β 1).eval (node i) * u 0 i) := by
    rw [show Q'.eval (node i) = τ (Q.eval (node i)) from hmap Q i, heQ i hi]
    change τ (B.b.eval (node i) * ((V 0).eval (node i) * twist (u 1 i) -
      (V 1).eval (node i) * twist (u 0 i))) = _
    simp only [b, hmap, hβ, map_mul, map_sub, hundo]
  let det := A 0 * B.β 1 - A 1 * B.β 0
  let denom := B.a * b * det
  let num := fun j => b * B.β j * P - B.a * A j * Q'
  have hb' : b.natDegree = B.b.natDegree := natDegree_map_eq_of_injective τ.injective _
  have hQ' : Q'.natDegree = Q.natDegree := natDegree_map_eq_of_injective τ.injective _
  have hvdeg (j : Fin 2) : (B.β j).natDegree ≤ t := ht ▸ amp_le B.β j
  have hadeg (j : Fin 2) : (A j).natDegree ≤ s := amp_le A j
  have ddet : det.natDegree ≤ s + t := (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (hadeg 0) (hvdeg 1)))
    (natDegree_mul_le.trans (Nat.add_le_add (hadeg 1) (hvdeg 0))))
  refine ⟨⟨denom, mul_ne_zero (mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff τ.injective).mpr B.b_ne)) hnp,
    ?_, num, ?_, ?_⟩⟩
  · calc
      denom.natDegree ≤ B.a.natDegree + b.natDegree + det.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
      _ ≤ 2 * D.height := by omega
  · intro j
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show (num j).natDegree < 131072 + 2 * D.height from by
      apply (natDegree_sub_le _ _).trans_lt
      apply max_lt
      · have := hvdeg j
        exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt (by omega)
      · have := hadeg j
        exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt (by omega))
  · intro i hi j
    fin_cases j
    · change denom.eval (node i) * u 0 i = (num 0).eval (node i)
      simp only [denom, num, det, eval_mul, eval_sub, heP i hi, heQ' i hi, w]
      ring
    · change denom.eval (node i) * u 1 i = (num 1).eval (node i)
      simp only [denom, num, det, eval_mul, eval_sub, heP i hi, heQ' i hi, w]
      ring
end
end Front6960_3
end
section
namespace Front6960_3
noncomputable section
open Front6960
open P1_3 (Bank)
open scoped BigOperators
open P1_3 (jet_quotient)
open P0_6 (sum_rows ceil_sq_div_eq)
private theorem source_st : K1_10.sourceDim sourceCutoff 5 20 17 = 1980273442 := by
  let rows : Fin 6 → ℕ := ![812952651, 547908600, 339148214, 183717540, 78138341, 18408096]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 6, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 1980273442 := by decide
private theorem source_ts : K1_10.sourceDim sourceCutoff 5 17 20 = 1980273442 := by
  let rows : Fin 6 → ℕ := ![823693176, 548867355, 335619008, 179421330, 75223232, 17449341]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 6, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 1980273442 := by decide
private theorem multiple_st : K1_10.sourceDim 563827 4 19 16 = 992329821 := by
  let rows : Fin 5 → ℕ := ![478743200, 290637034, 152129916, 60063703, 10755968]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 5, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 992329821 := by decide
private theorem multiple_ts : K1_10.sourceDim 563827 4 16 19 = 992329821 := by
  let rows : Fin 5 → ℕ := ![483861650, 290087872, 149807955, 58290904, 10281440]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 5, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 992329821 := by decide
private theorem source_corner (bank : Bank) :
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second = 1980273442 := by
  cases bank
  · exact source_st
  · exact source_ts
private theorem multiple_corner (bank : Bank) :
    K1_10.sourceDim 563827 4 (bank.first - 1) (bank.second - 1) = 992329821 := by
  cases bank
  · exact multiple_st
  · exact multiple_ts
theorem minimum_surplus (bank : Bank) :
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second -
      K1_10.sourceDim 563827 4 (bank.first - 1) (bank.second - 1) =
      blockLength * 3765 + 971461 := by
  rw [source_corner, multiple_corner]
  decide
theorem bank_surplus (bank : Bank) (n h : ℕ) (hn : n ≤ blockLength) (hh : 24373 ≤ h) :
    quotientSurplus bank n h := by
  let s := bank.first - 1
  let t := bank.second - 1
  have hm : K1_10.sourceDim (sourceCutoff - (k - 1) - h) 4 s t ≤
      K1_10.sourceDim 563827 4 s t := by
    have hcut : sourceCutoff - (k - 1) - 24373 = 563827 := by decide
    rw [← hcut]
    unfold K1_10.sourceDim
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.sub_le_sub_left hh _) _) _))
  unfold quotientSurplus
  rw [jet_quotient]
  have hd := minimum_surplus bank
  have hs : n * 3765 ≤ blockLength * 3765 := Nat.mul_le_mul_right _ hn
  calc
    n * 3765 ≤ blockLength * 3765 := hs
    _ < blockLength * 3765 + 971461 := Nat.lt_add_of_pos_right (by decide)
    _ = _ := hd.symm
    _ ≤ _ := Nat.sub_le_sub_left hm _
theorem regularPrice_exact : regularPrice = 175383076967335670 := by
  unfold regularPrice incidenceRatio
  exact ceil_sq_div_eq 0x147ffafff86 48747 210 175383076967335670
    (by decide) (by decide) (by decide) (by decide)
theorem bank_price_le (bank : Bank) : regularPrice + bank.graphFee ≤ 250000000000000000 := by
  rw [regularPrice_exact]
  cases bank <;> decide
end
end Front6960_3
end
section
namespace Front6960_3
noncomputable section
open Front6960 FrobeniusLocator ProximityPrize.Benchmark Polynomial
open P1_3 (Adjugate)
open P0_6 (natDegree_lt_of_degree_lt_pos)
theorem mark_disjoint {u : Words} {T : TwoActive u} {R : Relation T} (D : Reduction u T R)
    {γ : K} (hn : Normal u γ) (M : BadMark u γ) :
    Disjoint M.support (fixedNodes R) := by
  apply Finset.disjoint_left.mpr
  intro i hi hfix
  exact D.deleted_error γ hn M i hfix (M.hits i hi)
theorem no_small_normal {u : Words} (T : TwoActive u) {R : Relation T}
    (D : Reduction u T R) (J : Adjugate u (fixedNodes R) D.height)
    (hsmall : 2 * D.height < Front6960.L) {γ : K} (hn : Normal u γ) (M : BadMark u γ) : False := by
  classical
  let F := J.numer 0 + C γ * J.numer 1 - J.denom * M.decoder
  have hfit : Front6960.k + 2 * D.height < Front6960.agreement := by
    have hsum : Front6960.k + Front6960.L = Front6960.agreement := by decide
    omega
  have hdeg : F.natDegree < Front6960.agreement := by
    have hj (j : Fin 2) : (J.numer j).natDegree < Front6960.k + 2 * D.height :=
      natDegree_lt_of_degree_lt_pos (by
        have hk : 0 < Front6960.k := by decide
        omega) (J.numer_degree j)
    have hP : M.decoder.natDegree < Front6960.k := natDegree_lt_of_degree_lt_pos (by decide) M.degree
    have hnum := (natDegree_add_le (J.numer 0) (C γ * J.numer 1)).trans
      (max_le_max_left _ (natDegree_C_mul_le γ (J.numer 1)))
    have hprod := natDegree_mul_le (p := J.denom) (q := M.decoder)
    have hsub := natDegree_sub_le (J.numer 0 + C γ * J.numer 1) (J.denom * M.decoder)
    change (J.numer 0 + C γ * J.numer 1 - J.denom * M.decoder).natDegree < Front6960.agreement
    have := J.denom_degree
    apply hsub.trans_lt
    apply max_lt
    · exact hnum.trans_lt (max_lt (by have := hj 0; omega) (by have := hj 1; omega))
    · exact hprod.trans_lt (by omega)
  have hF : F = 0 := by
    by_contra hf
    have hroot := Strata.root_nodes_card_le node IRSProfile.domain.injective F hf M.support
      (by
        intro i hi
        have hd : i ∉ fixedNodes R := fun h => (Finset.disjoint_left.mp (mark_disjoint D hn M)) hi h
        simp only [F, eval_sub, eval_add, eval_mul, eval_C, ← J.nodes i hd, M.hits i hi]
        ring)
    have := M.agreement
    omega
  let zeros := Finset.univ.filter (fun i : I => J.denom.eval (node i) = 0)
  let E := fixedNodes R ∪ zeros
  have hZ : zeros.card ≤ J.denom.natDegree := Strata.root_nodes_card_le node
    IRSProfile.domain.injective _ J.nonzero zeros (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hE : E.card ≤ (fixedNodes R).card + 2 * D.height := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (hZ.trans J.denom_degree) _)
  have hoff (i : I) (hi : i ∉ E) : u 0 i + γ * u 1 i = M.decoder.eval (node i) := by
    have hd : i ∉ fixedNodes R := fun h => hi (Finset.mem_union_left _ h)
    have hz : J.denom.eval (node i) ≠ 0 :=
      fun h => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hf : F.eval (node i) = 0 := by rw [hF, eval_zero]
    simp only [F, eval_sub, eval_add, eval_mul, eval_C, ← J.nodes i hd] at hf
    apply mul_left_cancel₀ hz
    linear_combination hf
  have hbal := relation_height_balance T
  have hheight := D.height_eq
  have hs := actual_stackRank u
  have hcard : Front6960.k + Front6960.L + Front6960.t ≤ Fintype.card I := by
    rw [IRSProfile.card_index]
    decide
  have hfix (b : Fin 2) (i : I) : iterateFrobenius K p b.val (node i) = node i := by
    fin_cases b
    · exact iterateFrobenius_zero_apply K p _
    · exact (iterateFrobenius_one_apply K p _).trans (Native.native_domain_fixed i)
  change ((stacked p node (u 0) (u 1) Front6960.L Front6960.t).map (evalRingHom γ)).rank = stackRank u at hn
  rw [Strata.stacked_eq_frobeniusStacked, Strata.frobeniusStacked_eval,
    Strata.conjugateHankel_error_rank _ node _ IRSProfile.domain.injective hfix M.decoder
      Front6960.k Front6960.L Front6960.t M.degree hcard E (by omega) hoff] at hn
  have hr := Matrix.rank_le_card_width (Strata.conjugateErrors
    (fun b : Fin 2 => iterateFrobenius K p b.val) (fun i : E => node i.val)
    (fun i : E => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)) Front6960.L)
  rw [Fintype.card_coe, hn] at hr
  have hsize : 2 * D.height + (fixedNodes R).card < stackRank u := by
    omega
  omega
end
end Front6960_3
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Front6960_3
noncomputable section
open Front6960 Polynomial FrobeniusLocator
open P1_3 (Plane)
open P0_6 (column column_ne column_bound column_dvd firstColumn_normal threeU_fun tight_pair outputs slice_bound nodes_of_columns relationOn_fun)
private theorem left_eq {u T R D} (B : RankThree u T R D) :
    threeU B.a B.β = column p (leftCoeff B) := by
  rw [threeU_fun]
  exact (firstColumn_normal p B.a B.β).trans (congrArg (column p)
    (show (fun j => B.a * (B.β j).map twist) = leftCoeff B by rfl))
private theorem right_eq {u T R D} (B : RankThree u T R D) :
    threeV B.b B.α = column 1 (rightCoeff B) := by
  simp only [threeV, rightCoeff, column, liftX, seed, Polynomial.map_mul, Polynomial.map_neg, pow_one]
  ring
theorem plane_of_rankThree {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} (B : RankThree u T R D) :
    Nonempty (Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B)) := by
  let U := leftCoeff B
  let V := rightCoeff B
  have amp_ne (v : Fin 2 → (Polynomial K)) (hv : IsCoprime (v 0) (v 1)) : ∃ j, v j ≠ 0 := by
    by_contra! hz
    obtain ⟨a,b,hab⟩ := hv
    simp [hz] at hab
  obtain ⟨l,hl⟩ := amp_ne B.β B.β_primitive
  obtain ⟨j,hj⟩ := amp_ne B.α B.α_primitive
  have hU : ∃ l, U l ≠ 0 :=
    ⟨l, mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff twist.injective).mpr hl)⟩
  have hV : ∃ j, V j ≠ 0 := ⟨j, neg_ne_zero.mpr (mul_ne_zero B.b_ne hj)⟩
  have hu : amplitudeDegree (U 0) (U 1) ≤ D.height := by
    unfold amplitudeDegree
    apply max_le
    all_goals
      apply natDegree_mul_le.trans
      apply le_trans _ B.first_degree
      apply Nat.add_le_add_left
      rw [natDegree_map_eq_of_injective twist.injective]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv : amplitudeDegree (V 0) (V 1) ≤ D.height := by
    unfold amplitudeDegree
    apply max_le
    all_goals
      simp only [V, rightCoeff, natDegree_neg]
      apply natDegree_mul_le.trans
      apply le_trans _ B.second_degree
      apply Nat.add_le_add_left
    · exact le_max_left _ _
    · exact le_max_right _ _
  let φ := algebraMap (Polynomial K) Frac
  have hinj : Function.Injective φ := IsFractionRing.injective (Polynomial K) Frac
  have hd (P : Bivar) : (extendSeed P).natDegree = P.natDegree := natDegree_map_eq_of_injective hinj _
  have hn {P : Bivar} (hp : P ≠ 0) : extendSeed P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hdir := B.same_direction
  rw [sameDirection, left_eq, right_eq] at hdir
  have he := congrArg (Polynomial.map φ) hdir
  simp only [Polynomial.map_mul] at he
  have hdom := max_le_max (column_bound p U) (column_bound 1 V)
  obtain ⟨htight,hcp⟩ := tight_pair (extendSeed D.U) (extendSeed D.V)
    (extendSeed (column p U)) (extendSeed (column 1 V))
    (hn D.U_ne) (hn D.V_ne) (hn (column_ne (by decide : p ≠ 0) hU)) D.coprime he
    (by simp only [hd, D.max_degree]; exact hdom.trans (max_le hu hv))
  simp only [hd, D.max_degree] at htight
  refine ⟨⟨outputs p B.output, hU, hV, ?_, ?_, ?_, ?_⟩⟩
  · exact le_antisymm (max_le hu hv) (htight ▸ hdom)
  · intro f hfU hfV
    have hunit := hcp.isUnit_of_dvd'
      ((mapRingHom φ).map_dvd (column_dvd p U f hfU))
      ((mapRingHom φ).map_dvd (column_dvd 1 V f hfV))
    apply isUnit_iff_degree_eq_zero.mpr
    change IsUnit ((f.map Polynomial.C).map φ) at hunit
    simpa only [degree_map_eq_of_injective hinj,
      degree_map_eq_of_injective Polynomial.C_injective] using isUnit_iff_degree_eq_zero.mp hunit
  · intro j l
    apply degree_le_natDegree.trans_lt
    have ht : B.output.natDegree < P0.k + D.height := by
      by_cases hz : B.output = 0
      · simp [hz]
      · exact (natDegree_lt_iff_degree_lt hz).mpr B.output_degree
    exact_mod_cast (slice_bound B.output _).trans_lt ht
  · apply nodes_of_columns p (by decide) u (fixedNodes R) U V B.output
    have h := B.nodes
    rwa [relationOn_fun, left_eq, right_eq] at h
end
end Front6960_3
end
section
namespace Front6960_3
noncomputable section
open Front6960 Polynomial
open P1_3 (Bank Plane ScalarSource)
def c1 : Prop :=
  ∀ bank u deleted h U V, Plane u deleted h U V → 24373 ≤ h →
    h + deleted.card ≤ heightCap → quotientSurplus bank (blockLength - deleted.card) h →
    ∃ A : ScalarSource bank, ∀ γ (M : BadMark u γ), Disjoint M.support deleted →
      A.atDecoder γ M.decoder = 0
def c2 : Prop :=
  ∀ bank u (A : ScalarSource bank) (Γ : Finset K),
    (∀ γ ∈ Γ, A.atLabel γ ≠ 0 ∧ ∃ M : BadMark u γ, A.atDecoder γ M.decoder = 0) →
    Γ.card ≤ regularPrice
private theorem zero_specializations {bank : Bank} (A : ScalarSource bank) (Γ : Finset K)
    (hΓ : ∀ γ ∈ Γ, A.atLabel γ = 0) : Γ.card ≤ bank.graphFee := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr A.nonzero
  have hlt : bank.first + 5 < p := by cases bank <;> decide
  apply K1_10.frobenius_coefficient_exception_count p (bank.first + 5) bank.second
    (by decide) (A.poly.coeff e) (MvPolynomial.mem_support_iff.mp he)
    (A.s_degree e he) hlt (A.t_degree e he) Γ
  intro γ hγ
  have hh := congrArg (fun P : MvPolynomial (Fin 2) K => P.coeff e) (hΓ γ hγ)
  simpa only [ScalarSource.atLabel, MvPolynomial.coeff_map,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hh
private theorem count_with_bank (h1 : c1) (h2 : c2) (bank : Bank) : Front6960.c3 := by
  classical
  intro u hu T R D B _hsat hnp Γ hΓ hn
  obtain ⟨W⟩ := plane_of_rankThree B
  have hh : D.height + (fixedNodes R).card ≤ heightCap :=
    D.height_eq ▸ relation_height_le hu T
  by_cases hsmall : 2 * D.height < L
  · have hshort := (shortened_guards D hu).1
    have hcap : heightCap ≤ blockLength := by decide
    have hroom : k + 3 * D.height + (fixedNodes R).card ≤ blockLength := by omega
    obtain ⟨J⟩ := adjugate_of_plane B hnp W hroom
    have hempty : Γ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro γ hγ
      obtain ⟨M⟩ := bad_mark u Γ hΓ γ hγ
      exact no_small_normal T D J hsmall (hn γ hγ) M)
    simp [hempty]
  have hmin : 24373 ≤ D.height := by
    change ¬ 2 * D.height < 48746 at hsmall
    omega
  obtain ⟨A, hA⟩ := h1 bank u _ D.height _ _ W hmin hh
    (bank_surplus bank _ _ (Nat.sub_le _ _) hmin)
  let good := Γ.filter (fun γ => A.atLabel γ ≠ 0)
  let exc := Γ.filter (fun γ => ¬ A.atLabel γ ≠ 0)
  have hexc : exc.card ≤ bank.graphFee := zero_specializations A exc (by
    intro γ hγ
    exact not_ne_iff.mp (Finset.mem_filter.mp hγ).2)
  have hgood : good.card ≤ regularPrice := h2 bank u A good (by
    intro γ hγ
    obtain ⟨hγΓ, hnonzero⟩ := Finset.mem_filter.mp hγ
    obtain ⟨M⟩ := bad_mark u Γ hΓ γ hγΓ
    exact ⟨hnonzero, M, hA γ M (mark_disjoint D (hn γ hγΓ) M)⟩)
  have hsum : good.card + exc.card = Γ.card :=
    Finset.card_filter_add_card_filter_not (s := Γ) (p := fun γ => A.atLabel γ ≠ 0)
  exact hsum ▸ (Nat.add_le_add hgood hexc).trans (bank_price_le bank)
theorem of_children (h1 : c1) (h2 : c2) : Front6960.c3 :=
  count_with_bank h1 h2 .ts
end
end Front6960_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace Front6960_3_1
noncomputable section
open MvPolynomial K1_11
open K1_10_1 (Contacts relationBounds)
open Front6960_3 (sourceCutoff)
open P1_3_1 (Multipliers)
open P1_3_1 (localMultiply LocalSpace local_finrank)
open P0_6_1 (exists_kernel_outside)
abbrev Source (F : Type*) [Field F] (bank : P1_3.Bank) :=
  filtered (F := F) (sourceWeights 131071) (sourceBounds sourceCutoff 5 bank.first bank.second)
variable {F : Type*} [Field F] {N : ℕ} {L : MvPolynomial (Fin 5) F}
variable (bank : P1_3.Bank) (C : Contacts N L) {h : ℕ}
    (hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = relationBounds h j)
private def nodeMap (i : Fin N) : Source F bank →ₗ[F] LocalSpace bank C hdeg i :=
  (LinearMap.range (localMultiply bank C hdeg i)).mkQ.comp
    (sourceToJet sourceCutoff 131071 5 bank.first bank.second 3 (C.x i) (C.first i) (C.firstSlope i)
      (C.second i) (C.secondSlope i))
include hdeg in
theorem quotientSource (hL : L ≠ 0) (hh : h ≤ 33579) (hs : Front6960_3.quotientSurplus bank N h) :
    ∃ G : Source F bank, ¬ L ∣ G.val ∧ ∀ i, ∃ R : Multipliers F bank,
      C.shifted i G.val - C.shifted i L * R.val ∈ restrictWeightedOrder contactWeight 4 := by
  have hfit : ∀ j, relationBounds h j ≤ sourceBounds sourceCutoff 5 bank.first bank.second j := by
    have hcapacity : 131071 + 33579 ≤ sourceCutoff := by decide
    intro j
    cases bank <;> fin_cases j <;> simp [relationBounds, sourceBounds, P1_3.Bank.first, P1_3.Bank.second] <;> omega
  have hshift : (fun j => sourceBounds sourceCutoff 5 bank.first bank.second j - relationBounds h j) =
      sourceBounds (sourceCutoff - 131071 - h) 4 (bank.first - 1) (bank.second - 1) := by
    funext j
    fin_cases j <;> simp [sourceBounds, relationBounds, Nat.sub_sub]
    omega
  let mult := filteredMul (sourceWeights 131071) (sourceBounds sourceCutoff 5 bank.first bank.second)
    (relationBounds h) L hL hdeg hfit
  have hmult : Module.finrank F (LinearMap.range mult) =
      V (sourceCutoff - 131071 - h) 131071 4 (bank.first - 1) (bank.second - 1) := by
    rw [LinearMap.finrank_range_of_inj (filteredMul_injective _ _ _ L hL hdeg hfit),
      hshift, source_filtered_finrank]
  let (i : Fin N) : Module.Free F (LocalSpace bank C hdeg i) := Module.Free.of_divisionRing F _
  let : Module F (∀ i : Fin N, LocalSpace bank C hdeg i) := Pi.module _ _ _
  have hlocal : Module.finrank F (∀ i : Fin N, LocalSpace bank C hdeg i) =
      N * (J 4 bank.first bank.second - J 3 (bank.first - 1) (bank.second - 1)) := by
    rw [Module.finrank_pi_fintype]
    simp only [local_finrank bank C hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdim : Module.finrank F (∀ i : Fin N, LocalSpace bank C hdeg i) +
      Module.finrank F (LinearMap.range mult) < Module.finrank F (Source F bank) := by
    rw [hlocal, hmult, source_filtered_finrank]
    change N * (J 4 bank.first bank.second - J 3 (bank.first - 1) (bank.second - 1)) <
      V sourceCutoff 131071 5 bank.first bank.second -
        V (sourceCutoff - 131071 - h) 131071 4 (bank.first - 1) (bank.second - 1) at hs
    omega
  have hk := P0_6_1.exists_kernel_outside (G := ∀ i : Fin N, LocalSpace bank C hdeg i)
    (LinearMap.pi (nodeMap bank C hdeg)) (LinearMap.range mult) hdim
  obtain ⟨G, hG, hnot⟩ := hk
  refine ⟨G, (mem_filteredMul_range_iff _ _ _ L hL hdeg hfit G).not.mp hnot, ?_⟩
  intro i
  have hi : nodeMap bank C hdeg i G = 0 := congrFun hG i
  obtain ⟨R, hR⟩ := (Submodule.Quotient.mk_eq_zero _).mp hi
  refine ⟨R, (weightedTruncation_eq_zero_iff _ _ _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val hR).symm
end
end Front6960_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace Front6960_3_1
noncomputable section
open MvPolynomial K1_11
open Front6960 (K I Words node p blockLength agreement twist heightCap BadMark)
open P1_3 (Plane)
open Front6960_3 (sourceCutoff)
open P1_3_1 (toScalarSource toScalarSource_atDecoder)
open K1_10_1 (Contacts denominator numerator planeRelation planeRelation_view relationBounds)
open P0_6_1 (coeff_bounds denominator_ne relation_eval)
open K1_11 (scalar_total_weight_le)
private theorem mark_degree {u : Words} {γ : K} (M : BadMark u γ) :
    M.decoder.natDegree ≤ 131071 := by
  apply Polynomial.natDegree_le_of_degree_le
  exact Order.le_of_lt_succ (show M.decoder.degree < (131072 : ℕ) from M.degree)
private theorem correctOn_mark {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {γ : K} (M : BadMark u γ) :
    correctOn u P M.decoder (M.decoder.map twist) γ (γ ^ p) (indexedSupport P M.support) := by
  intro i hi
  have h := M.hits (P.index i) ((mem_indexedSupport P M.support i).mp hi)
  refine ⟨h, ?_⟩
  change (M.decoder.map twist).eval (node (P.index i)) =
    u 0 (P.index i) ^ p + γ ^ p * u 1 (P.index i) ^ p
  rw [FrobeniusLocator.Strata.eval_coefficient_map twist M.decoder _
    (FrobeniusLocator.Native.native_domain_fixed (P.index i)), h]
  simp only [map_add, map_mul, P0.twist, frobenius_def]
private theorem relation_at_decoder {u : Words} {deleted : Finset I} {h : ℕ}
    {U V : Fin 2 → Polynomial K} (W : Plane u deleted h U V) (P : Puncture deleted)
    (hdeg : (planeRelation U V W.output).weightedTotalDegree (sourceWeights 131071 0) ≤ 131071 + h)
    (hh : h ≤ 33579) (Q Q' : Polynomial K) (hq : Q.natDegree ≤ 131071)
    (hq' : Q'.natDegree ≤ 131071) (s t : K) (S : Finset (Fin P.N)) (hS : agreement ≤ S.card)
    (hc : correctOn u P Q Q' s t S) :
    aeval (decoderImages Q Q' s t) (planeRelation U V W.output) = 0 := by
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 1
  · intro j hj
    rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, relation_eval]
    have hi : P.index j ∉ deleted := (P.retained _).mp ⟨j, rfl⟩
    have hcj := hc j hj
    change Q.eval (node (P.index j)) = u 0 (P.index j) + s * u 1 (P.index j) ∧
      Q'.eval (node (P.index j)) = u 0 (P.index j) ^ p + t * u 1 (P.index j) ^ p at hcj
    simp only [Puncture.nodes, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hcj.1, hcj.2]
    linear_combination W.nodes _ hi 0 0 + s * W.nodes _ hi 1 0 +
      t * W.nodes _ hi 0 1 + (s * t) * W.nodes _ hi 1 1
  · have hd := decoder_eval_degree 131071 (131071 + h) _ hdeg Q Q' hq hq' s t
    have hcapacity : 131071 + 33579 < agreement := by decide
    omega
theorem proof : Front6960_3.c1 := by
  intro bank u deleted h U V W _ hh hs
  have hheight : h ≤ 33579 := by
    have hh' : h + deleted.card ≤ heightCap := hh
    change h + deleted.card ≤ 33579 at hh'
    omega
  let P := nativePuncture deleted
  let L := planeRelation U V W.output
  let a := numerator U W.output
  let b := denominator V
  have hb : b ≠ 0 := denominator_ne W.V_ne
  have hview : polynomialView L = Polynomial.C b * Polynomial.X - Polynomial.C a :=
    planeRelation_view U V W.output
  have hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = relationBounds h j :=
    K1_10_1_1.proof u deleted h U V W
  have hl : L ≠ 0 := by
    intro hz
    have hpos := hdeg 1
    simp [hz, relationBounds, weightedTotalDegree] at hpos
  let C : Contacts P.N L :=
    ⟨P.nodes, fun i => u 0 (P.index i), fun i => u 1 (P.index i),
      fun i => u 0 (P.index i) ^ p, fun i => u 1 (P.index i) ^ p,
      fun i => K1_10_1_2.proof u deleted h U V W (P.index i) ((P.retained _).mp ⟨i, rfl⟩)⟩
  have hN : P.N = blockLength - deleted.card := by
    have hsize : P.N + deleted.card = blockLength := P.size
    omega
  obtain ⟨G, hnot, hcontacts⟩ := quotientSource bank C hdeg hl hheight (hN ▸ hs)
  let Q := scalarEliminant 5 G.val a b
  have hne : Q ≠ 0 := scalarEliminant_ne_zero sourceCutoff 131071 5 bank.first bank.second
    G.val L G.property hnot a b hb hview (K1_10_1_3.proof u deleted h U V W)
  have hLsource : L ∈ filtered (sourceWeights 131071) (sourceBounds (131071 + h) 1 1 1) := by
    apply (mem_filtered _ _ _).mpr
    intro j
    rw [hdeg j]
    rfl
  obtain ⟨haY, hbY, haS, hbS, haT, hbT⟩ := coeff_bounds L a b _ hLsource hview hb
  obtain ⟨hY, hS, hT⟩ := polynomialView_source_coefficients
    sourceCutoff 131071 5 bank.first bank.second G.val G.property
  have hy : Q.weightedTotalDegree scalarWeightY ≤ 5 :=
    clearedEval_weight_bound scalarWeightY 5 5 1 1 0 (polynomialView G.val) a b
      (by simpa using hY) haY hbY (by decide)
  have hs' : Q.weightedTotalDegree scalarWeightYS ≤ bank.first + 5 :=
    clearedEval_weight_bound scalarWeightYS 5 bank.first 0 1 1 (polynomialView G.val) a b
      (by simpa using hS) haS hbS (by decide)
  have ht' : Q.weightedTotalDegree scalarWeightT ≤ bank.second :=
    clearedEval_weight_bound scalarWeightT 5 bank.second 1 1 0 (polynomialView G.val) a b
      (by simpa using hT) haT hbT (by decide)
  have htotal : Q.weightedTotalDegree scalarWeightTotal ≤ 42 :=
    (scalar_total_weight_le Q _ _ hs' ht').trans (by cases bank <;> decide)
  refine ⟨toScalarSource Q hne hy hs' ht' htotal, ?_⟩
  intro γ M hdis
  rw [toScalarSource_atDecoder]
  let S := indexedSupport P M.support
  have hS' : agreement ≤ S.card := by
    rw [indexedSupport_card P M.support
      (fun i hi hid => Finset.disjoint_left.mp hdis hi hid)]
    exact M.agreement
  have hd := mark_degree M
  have hd' : (M.decoder.map twist).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hd
  have hcorrect := correctOn_mark P M
  have hrel := relation_at_decoder W P (le_of_eq (hdeg 0)) hheight
    _ _ hd hd' γ (γ ^ p) S hS' hcorrect
  apply scalarEliminant_annihilates sourceCutoff 131071 5 bank.first bank.second
    G.val L G.property a b hview M.decoder (M.decoder.map twist) γ (γ ^ p) hrel
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 4
  · intro i hi
    obtain ⟨R, hR⟩ := hcontacts i
    exact decoder_contact_multiplicity 4 _ _ _ _ _ γ (γ ^ p) _ _ G.val L R.val
      (hcorrect i hi).1 (hcorrect i hi).2 hrel hR
  · have hdG := decoder_eval_degree 131071 sourceCutoff G.val
      ((mem_filtered _ _ _).mp G.property 0) _ _ hd hd' γ (γ ^ p)
    have hcut : sourceCutoff < 4 * agreement := by decide
    omega
end
end Front6960_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace Front6960_3_2
noncomputable section
open Front6960 Polynomial MvPolynomial ProximityPrize.Benchmark
open P1_3 (cutDegree)
open P1_3_2 (nodeCut_degree)
open Front6960_3 (incidenceRatio)
open K1_10_2 (GenericRow point surface_count_with_terminal RegularRoot
  derivativeOrder toGeneric atTrajectory)
open scoped Polynomial
open P1_3_2 (assign_charts)
open K1_10_2_2 (nodeCut eval_nodeCut)
open K1_10_2 (derivativeOrder_degree eval_toGeneric)
private abbrev Marks (u : Words) (Γ : Finset K) := ∀ γ ∈ Γ, BadMark u γ
private structure TaylorCuts {u : Words} {Γ : Finset K} (F : Marks u Γ) where
  equation : I → GenericRow
  degree : ∀ i, (equation i).totalDegree ≤ cutDegree
  agrees : ∀ γ (hγ : γ ∈ Γ) i,
    MvPolynomial.eval (point γ (F γ hγ).decoder) (equation i) = 0 ↔
      (F γ hγ).decoder.eval (node i) = u 0 i + γ * u 1 i
private theorem pencil_count {u : Words} (Γ : Finset K) (F : Marks u Γ)
    (P Q : (Polynomial K)) (hP : P.degree < 131072) (hQ : Q.degree < 131072)
    (hpencil : ∀ γ (hγ : γ ∈ Γ), (F γ hγ).decoder = P + Polynomial.C γ * Q) :
    Γ.card ≤ 82327 := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  let S := (F r hr).support
  let mismatch (i : I) := P.eval (node i) ≠ u 0 i ∨ Q.eval (node i) ≠ u 1 i
  have hits {γ : K} (hγ : γ ∈ Γ) {i : I} (hi : i ∈ (F γ hγ).support) :
      P.eval (node i) + γ * Q.eval (node i) = u 0 i + γ * u 1 i := by
    simpa only [hpencil γ hγ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      using (F γ hγ).hits i hi
  have unique {γ δ : K} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) {i : I}
      (hi : i ∈ (F γ hγ).support) (hj : i ∈ (F δ hδ).support) (hm : mismatch i) :
      γ = δ := by
    by_contra hne
    have hγi := hits hγ hi
    have hδi := hits hδ hj
    have h := show (γ - δ) * (Q.eval (node i) - u 1 i) = 0 by
      linear_combination hγi - hδi
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
    rw [he, add_right_cancel_iff] at hγi
    exact hm.elim (fun hbad => hbad hγi) (fun hbad => hbad he)
  have witness (γ : ↥(Γ.erase r)) :
      ∃ i ∈ (F γ.val (Finset.mem_erase.mp γ.property).2).support, mismatch i := by
    let M := F γ.val (Finset.mem_erase.mp γ.property).2
    by_contra hw
    apply M.nonjoint
    refine ⟨⟨P, hP, ?_⟩, ⟨Q, hQ, ?_⟩⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i, hi, Or.inl hn⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i, hi, Or.inr hn⟩
  choose index hindex hmismatch using witness
  let f : ↥(Γ.erase r) → ↥((Finset.univ : Finset I) \ S) := fun γ =>
    ⟨index γ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi =>
      (Finset.mem_erase.mp γ.property).1
        (unique (Finset.mem_erase.mp γ.property).2 hr (hindex γ) hi (hmismatch γ))⟩⟩
  have hf : Function.Injective f := by
    intro γ δ h
    have he : index γ = index δ := congrArg Subtype.val h
    have hδ := hindex δ
    rw [← he] at hδ
    exact Subtype.ext (unique (Finset.mem_erase.mp γ.property).2
      (Finset.mem_erase.mp δ.property).2 (hindex γ) hδ (hmismatch γ))
  have hcard := Finset.card_le_card_of_injective hf
  have he := Finset.card_erase_add_one hr
  have hS : 179818 ≤ S.card := (F r hr).agreement
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    IRSProfile.card_index] at hcard
  omega
private theorem persistent_count {u : Words} {Γ : Finset K} {F : Marks u Γ}
    (C : TaylorCuts F) (J : Ideal GenericRow) (W : Finset K) (hW : W ⊆ Γ)
    (hzero : ∀ γ (hγ : γ ∈ W), point γ (F γ (hW hγ)).decoder ∈ zeroLocus Frac J)
    (hpersistent : 131072 ≤ {i | C.equation i ∈ J}.ncard) :
    W.card ≤ 82327 := by
  classical
  let keep := Finset.univ.filter fun i => C.equation i ∈ J
  have hk : 131072 ≤ keep.card := by
    rw [← Set.ncard_coe_finset]
    exact hpersistent.trans_eq (congrArg Set.ncard (by ext i; simp [keep]))
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
  let P := Lagrange.interpolate S node (u 0)
  let Q := Lagrange.interpolate S node (u 1)
  have hinj : Set.InjOn node (S : Set I) := node.injective.injOn
  have hP : P.degree < (131072 : ℕ) := by
    simpa only [P, hcard] using Lagrange.degree_interpolate_lt (u 0) hinj
  have hQ : Q.degree < (131072 : ℕ) := by
    simpa only [Q, hcard] using Lagrange.degree_interpolate_lt (u 1) hinj
  apply pencil_count W (fun γ hγ => F γ (hW hγ)) P Q hP hQ
  intro γ hγ
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj
  · rw [hcard]
    exact (F γ (hW hγ)).degree
  · rw [hcard]
    have hm : (Polynomial.C γ * Q).degree ≤ Q.degree := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := γ)) Q.degree
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hP (hm.trans_lt hQ))
  · intro i hi
    have hcut := (Finset.mem_filter.mp (hS hi)).2
    have hz := hzero γ hγ _ hcut
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact (C.agrees γ (hW hγ) i).mp hz |>.trans (by
      rw [Lagrange.eval_interpolate_at_node _ hinj hi, Lagrange.eval_interpolate_at_node _ hinj hi])
private theorem terminal_price_le : (82327 : ℚ) ≤ incidenceRatio := by
  change ((82327 : ℕ) : ℚ) ≤ ((0x147ffafff86 : ℕ) : ℚ) / ((48747 : ℕ) : ℚ)
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (show (82327 : ℕ) * 48747 ≤ 0x147ffafff86 by decide)
private theorem node_incidence (m : ℕ) (hm : m < 131072) :
    (((Fintype.card I - m) * cutDegree : ℕ) : ℚ) ≤
      incidenceRatio * ((179818 - m : ℕ) : ℚ) := by
  rw [IRSProfile.card_index, Nat.cast_mul]
  have hn : (262144 - m) * 48747 ≤ 131073 * (179818 - m) := by omega
  have hq : ((262144 - m : ℕ) : ℚ) * 48747 ≤ 131073 * ((179818 - m : ℕ) : ℚ) := by
    exact_mod_cast hn
  change ((262144 - m : ℕ) : ℚ) * (cutDegree : ℚ) ≤
    (((131073 : ℕ) * cutDegree : ℕ) : ℚ) / 48747 * ((179818 - m : ℕ) : ℚ)
  rw [Nat.cast_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (((262144 - m : ℕ) : ℚ) * 48747) * (cutDegree : ℚ) := by ring
    _ ≤ (131073 * ((179818 - m : ℕ) : ℚ)) * (cutDegree : ℚ) :=
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring
private theorem count_chart {u : Words} {Γ : Finset K} (F : Marks u Γ) (C : TaylorCuts F)
    (g s : GenericRow) (hg : g ≠ 0) (hdeg : g.totalDegree ≤ 42)
    (hroot : ∀ γ (hγ : γ ∈ Γ), MvPolynomial.eval (point γ (F γ hγ).decoder) g = 0 ∧
      MvPolynomial.eval (point γ (F γ hγ).decoder) s ≠ 0) :
    (Γ.card : ℚ) ≤ 42 * incidenceRatio ^ 2 := by
  classical
  let x : Γ → (Fin 3 → Frac) := fun γ => point γ (F γ γ.property).decoder
  have hinj : Function.Injective x := by
    intro γ δ h
    apply Subtype.ext
    apply Polynomial.C_injective
    apply IsFractionRing.injective (Polynomial K) Frac
    exact congrFun h 1
  let S := Γ.attach.image x
  have hcard : S.card = Γ.card := by
    simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  rw [← hcard]
  refine surface_count_with_terminal g s hg C.equation (L := 131072) (A := 179818)
    (by decide) hdeg C.degree ((by norm_num : (1 : ℚ) ≤ 82327).trans terminal_price_le)
    node_incidence S
    (fun y hy => ?_) (fun y hy => ?_) (fun J hJ => ?_)
  · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hy
    exact hroot γ γ.property
  · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hy
    let M := F γ γ.property
    have hsub : (M.support : Set I) ⊆ {i | aeval (x γ) (C.equation i) = 0} :=
      fun i hi => (C.agrees γ γ.property i).mpr (M.hits i hi)
    exact M.agreement.trans (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub)
  · let W := Γ.attach.filter fun γ => x γ ∈ zeroLocus Frac J
    let V := W.image (fun γ : Γ => (γ : K))
    have hV : V ⊆ Γ := fun γ hγ => by
      obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hγ
      exact δ.property
    have hV0 : ∀ γ (hγ : γ ∈ V), point γ (F γ (hV hγ)).decoder ∈ zeroLocus Frac J := by
      intro γ hγ
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hγ
      exact (Finset.mem_filter.mp hδ).2
    have hcount := persistent_count C J V hV hV0 hJ
    have hW : W.card = V.card := (Finset.card_image_of_injective W Subtype.val_injective).symm
    have he : (S : Set (Fin 3 → Frac)) ∩ zeroLocus Frac J = (W.image x : Finset _) := by
      ext y
      simp only [S, W, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨γ, hγ, rfl⟩, h⟩
        exact ⟨γ, ⟨hγ, h⟩, rfl⟩
      · rintro ⟨γ, ⟨hγ, h⟩, rfl⟩
        exact ⟨⟨γ, hγ, rfl⟩, h⟩
    rw [he, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, hW]
    exact (by exact_mod_cast hcount : (V.card : ℚ) ≤ 82327).trans terminal_price_le
theorem proof : Front6960_3.c2 := by
  classical
  intro bank u A Γ hΓ
  let F : Marks u Γ := fun γ hγ => Classical.choose (hΓ γ hγ).2
  have hF (γ : K) (hγ : γ ∈ Γ) :
      A.atLabel γ ≠ 0 ∧ A.atDecoder γ (F γ hγ).decoder = 0 :=
    ⟨(hΓ γ hγ).1, Classical.choose_spec (hΓ γ hγ).2⟩
  obtain ⟨g, hg, hassign⟩ := assign_charts A Γ (fun γ hγ => (F γ hγ).decoder) hF
  let charts (j : Fin 5) := Γ.filter fun γ =>
    ∃ hγ : γ ∈ Γ, RegularRoot (derivativeOrder g j) γ (F γ hγ).decoder
  have hsub (j : Fin 5) : charts j ⊆ Γ := Finset.filter_subset _ _
  have hcover : Γ ⊆ Finset.univ.biUnion charts := by
    intro γ hγ
    obtain ⟨j, hj⟩ := hassign γ hγ
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, hγ, hj⟩⟩
  have hchart (j : Fin 5) : ((charts j).card : ℚ) ≤ 42 * incidenceRatio ^ 2 := by
    rcases (charts j).eq_empty_or_nonempty with hempty | ⟨γ₀, hγ₀⟩
    · simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    let G := derivativeOrder g j
    let M : Marks u (charts j) := fun γ hγ => F γ (hsub j hγ)
    have hregular (γ : K) (hγ : γ ∈ charts j) : RegularRoot G γ (M γ hγ).decoder := by
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hγ).2
      exact hr
    have hG : G.totalDegree ≤ 42 := (derivativeOrder_degree g j).trans hg
    let C : TaylorCuts M :=
      ⟨nodeCut u G, nodeCut_degree u G hG, fun γ hγ i =>
        eval_nodeCut u G γ (M γ hγ).decoder (hregular γ hγ) (M γ hγ).degree i⟩
    have hinj := IsFractionRing.injective (Polynomial K) Frac
    have hGne : G ≠ 0 := by
      intro h
      exact (hregular γ₀ hγ₀).2 (by simp [h, atTrajectory])
    have hgne : toGeneric G ≠ 0 := by
      intro h
      exact hGne (MvPolynomial.map_injective (algebraMap (Polynomial K) Frac) hinj
        (by simpa [toGeneric] using h))
    have hgd : (toGeneric G).totalDegree ≤ 42 := by
      simpa only [toGeneric, totalDegree, support_map_of_injective G hinj] using hG
    apply count_chart M C (toGeneric G) (toGeneric (MvPolynomial.pderiv 0 G)) hgne hgd
    intro γ hγ
    obtain ⟨hr, hs⟩ := hregular γ hγ
    rw [K1_10_2.eval_toGeneric, K1_10_2.eval_toGeneric, hr, map_zero]
    exact ⟨rfl, by simpa only [map_zero] using hinj.ne hs⟩
  have hnat : Γ.card ≤ ∑ j : Fin 5, (charts j).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hrat : (Γ.card : ℚ) ≤ 5 * 42 * incidenceRatio ^ 2 := by
    calc
      (Γ.card : ℚ) ≤ ∑ j : Fin 5, ((charts j).card : ℚ) := by exact_mod_cast hnat
      _ ≤ ∑ _j : Fin 5, (42 * incidenceRatio ^ 2 : ℚ) :=
        Finset.sum_le_sum fun j _ => hchart j
      _ = _ := by simp; ring
  have hrounded : (Γ.card : ℚ) ≤ (Front6960_3.regularPrice : ℚ) := by
    unfold Front6960_3.regularPrice
    apply hrat.trans
    rw [show (5 : ℚ) * 42 = ((210 : ℕ) : ℚ) by norm_num]
    exact Nat.le_ceil _
  exact_mod_cast hrounded
end
end Front6960_3_2
end

end ZMerged_R6960Front6960Rank3

section ZMerged_R6960MonicChartActual
set_option Elab.async false

-- merged module R6960Low6960Tiles18
section Merged_R6960Low6960Tiles18

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Low6960Allocation.Group18
open K1_13 (Shape InBox)
open K1_13_8 (Valid)


namespace Top1





















end Top1

namespace Top2





















end Top2

namespace Top3





















end Top3

namespace Top4



















end Top4

namespace Top5



















end Top5

namespace Top6

















end Top6

namespace Top7

















end Top7

namespace Top8

















end Top8

namespace Top9















end Top9

namespace Top10















end Top10

namespace Top11















end Top11

namespace Top12













end Top12





















end Low6960Allocation.Group18

end Merged_R6960Low6960Tiles18

-- merged module R6960Low6960Count
section Merged_R6960Low6960Count

set_option Elab.async false

namespace Lower6960.Low




































end Lower6960.Low

end Merged_R6960Low6960Count

-- merged module R6960Front6960Assembly
section Merged_R6960Front6960Assembly
set_option Elab.async false
namespace Lower6960
open ProximityPrize.Benchmark
open ProximityPrize.SubmissionLower.Front6960Radius (p q)

















end Lower6960

end Merged_R6960Front6960Assembly

-- merged module R6960RetainedCompressionAssembly
section Merged_R6960RetainedCompressionAssembly

set_option Elab.async false
namespace Lower6960









end Lower6960

end Merged_R6960RetainedCompressionAssembly

-- merged module R6960RetainedLinearBase
section Merged_R6960RetainedLinearBase
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial nonZeroDivisors
variable {F E : Type} [Field F] [Field E] [Algebra F E]
abbrev Fn (F : Type) [Field F] := FractionRing (Polynomial F)
def constants : (Polynomial F) →+* (Polynomial E) := mapRingHom (algebraMap F E)
theorem constants_injective : Function.Injective (constants (F:=F) (E:=E)) :=
  Polynomial.map_injective _ (algebraMap F E).injective
def rationalConstants : Fn F →+* Fn E :=
  IsFractionRing.map (constants_injective (F:=F) (E:=E))
abbrev incl (F : Type) [Field F] := algebraMap (Polynomial F) (Fn F)
theorem incl_injective (F : Type) [Field F] : Function.Injective (incl F) :=
  IsFractionRing.injective (Polynomial F) (Fn F)
@[simp] theorem rationalConstants_incl (a : (Polynomial F)) :
    rationalConstants (E:=E) (incl F a)=incl E (constants a) := by
  unfold rationalConstants IsFractionRing.map
  exact IsLocalization.map_eq _ _
@[simp] theorem eval_constants (a : (Polynomial F)) (x : F) :
    (constants (E:=E) a).eval (algebraMap F E x)=algebraMap F E (a.eval x) :=
  Polynomial.eval_map_apply (algebraMap F E) (p:=a) x
private theorem base_multiple_linear [Algebra.IsAlgebraic F E] (x : F) (r : E)
    (away : r≠algebraMap F E x) :
    ∃ b : (Polynomial F), b.eval x≠0 ∧ (Polynomial.X-C r)∣constants b := by
  have integ : IsIntegral F r := Algebra.IsIntegral.isIntegral r
  let b := minpoly F r
  have root : (constants (E:=E) b).eval r=0 := by
    change (b.map (algebraMap F E)).eval r=0
    rw [eval_map]
    exact minpoly.aeval F r
  refine ⟨b,?_ ,dvd_iff_isRoot.mpr root⟩
  intro zero
  have dvd : Polynomial.X-C x∣b := dvd_iff_isRoot.mpr zero
  have assoc := (irreducible_X_sub_C x).associated_of_dvd (minpoly.irreducible integ) dvd
  obtain ⟨a,eq⟩ := assoc.symm.dvd
  have mapped := congrArg (fun g : (Polynomial F) => (constants (E:=E) g).eval r) eq
  change (constants (E:=E) (Polynomial.X-C x)).eval r=(constants (E:=E) (b*a)).eval r at mapped
  rw [map_mul,eval_mul,root,zero_mul] at mapped
  have eq' : (constants (E:=E) (Polynomial.X-C x)).eval r=r-algebraMap F E x := by
    simp only [constants,coe_mapRingHom,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,eval_sub,eval_X,eval_C]
  rw [eq'] at mapped
  exact away (sub_eq_zero.mp mapped)
theorem base_multiple [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    (x : F) (q : (Polynomial E)) (regular : q.eval (algebraMap F E x)≠0) :
    ∃ b : (Polynomial F), b.eval x≠0 ∧ q∣constants b := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at regular
  | unit q hu => exact ⟨1,by simp,hu.dvd⟩
  | mul a q an ir ih =>
    rw [eval_mul] at regular
    have qa : a.eval (algebraMap F E x)≠0 := fun z=>regular (by rw [z,mul_zero])
    have qq : q.eval (algebraMap F E x)≠0 := fun z=>regular (by rw [z,zero_mul])
    obtain ⟨u,hu,dU⟩ := ih qa
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_root q (degree_pos_of_irreducible ir).ne'
    have away : r≠algebraMap F E x := fun h=>qq (h ▸ hr)
    have n : Polynomial.X-C r∣q := dvd_iff_isRoot.mpr hr
    have tied := (irreducible_X_sub_C r).associated_of_dvd ir n
    obtain ⟨v,hv,dV⟩ := base_multiple_linear x r away
    exact ⟨v*u,by rw [eval_mul]; exact mul_ne_zero hv hu,
      by rw [map_mul]; exact mul_dvd_mul (tied.symm.dvd.trans dV) dU⟩
def base : (Polynomial F) →+* Fn E := (incl E).comp constants
theorem polynomial_integral [Algebra.IsAlgebraic F E] (p : (Polynomial E)) :
    (base (F:=F) (E:=E)).IsIntegralElem (incl E p) := by
  let j := base (F:=F) (E:=E)
  letI : Algebra (Polynomial F) (Fn E) := j.toAlgebra
  have const (a : E) : IsIntegral (Polynomial F) (incl E (C a)) := by
    let η : E →+* Fn E := (incl E).comp C
    have h : (algebraMap F E).IsIntegralElem a := Algebra.IsIntegral.isIntegral a
    have mapped := h.map η
    have eq : η.comp (algebraMap F E)=j.comp C := by
      apply RingHom.ext
      intro t
      simp [η,j,base,constants]
    rw [eq] at mapped
    exact mapped.of_comp
  have abscissa : IsIntegral (Polynomial F) (incl E (Polynomial.X : (Polynomial E))) := by
    have eq : (algebraMap (Polynomial F) (Fn E)) Polynomial.X=incl E (Polynomial.X : (Polynomial E)) := by
      change j Polynomial.X=_
      simp [j,base,constants]
    exact eq ▸ isIntegral_algebraMap
  change IsIntegral (Polynomial F) (incl E p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact (const a).mul (abscissa.pow n)
theorem integral_is_polynomial {r : Fn E} (h : (base (F:=F) (E:=E)).IsIntegralElem r) :
    ∃ p : (Polynomial E), incl E p=r := by
  have integral : IsIntegral (Polynomial E) r := h.of_comp
  exact (isIntegrallyClosed_iff (K:=Fn E)).mp (inferInstance : IsIntegrallyClosed (Polynomial E)) integral
end
end Lower6960.RetainedLinear

end Merged_R6960RetainedLinearBase

-- merged module R6960RetainedLinearFactor
section Merged_R6960RetainedLinearFactor
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial nonZeroDivisors
variable {F E : Type} [Field F] [Field E] [Algebra F E]
abbrev Plane (F : Type) [Field F] := Polynomial (Polynomial F)
def arithmetic (P : Plane F) : Polynomial (Fn F) := P.map (incl F)
def geometric (P : Plane F) : Polynomial (Fn E) := P.map (base (E:=E))
theorem geometric_map (P : Plane F) : geometric (E:=E) P=(arithmetic P).map rationalConstants := by
  unfold geometric arithmetic
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro a
  simp [base]
theorem geometric_deg (P : Plane F) : (geometric (E:=E) P).natDegree=P.natDegree := by
  have injective : Function.Injective (base (F:=F) (E:=E)) :=
    (incl_injective E).comp (constants_injective (F:=F) (E:=E))
  exact natDegree_map_eq_of_injective injective P
theorem arithmetic_irred {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree) :
    Irreducible (arithmetic P) :=
  (ir.isPrimitive (Nat.ne_of_gt pos)).irreducible_iff_irreducible_map_fraction_map.mp ir
theorem node_not_zero {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree) (x : F) :
    P.map (evalRingHom x)≠0 := by
  intro zero
  have prime := ir.isPrimitive (Nat.ne_of_gt pos)
  apply (irreducible_X_sub_C x).not_isUnit
  apply isPrimitive_iff_isUnit_of_C_dvd.mp prime
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  have gone := congrArg (fun Q : (Polynomial F) => Q.coeff i) zero
  simpa only [Polynomial.IsRoot,coeff_map,coe_evalRingHom,coeff_zero] using gone
abbrev numerator (r : Fn E) : (Polynomial E) := IsFractionRing.num (Polynomial E) r
abbrev denominator (r : Fn E) : (Polynomial E) := (IsFractionRing.den (Polynomial E) r).val
theorem denominator_ne (r : Fn E) : denominator r≠0 :=
  nonZeroDivisors.coe_ne_zero (IsFractionRing.den (Polynomial E) r)
theorem numerator_eq (r : Fn E) : r*incl E (denominator r)=incl E (numerator r) :=
  (IsFractionRing.num_mul_den_eq_num_iff_eq' (A:=(Polynomial E))).mpr rfl
private def line (r : Fn E) : Plane E := C (denominator r)*Polynomial.X+C (-numerator r)
private theorem line_primitive (r : Fn E) : (line r).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro b hb
  have coef := (C_dvd_iff_dvd_coeff ..).mp hb
  have first : b∣denominator r := by simpa [line] using coef 1
  have second : b∣numerator r := dvd_neg.mp (by simpa [line] using coef 0)
  exact IsFractionRing.num_den_reduced (Polynomial E) r second first
private theorem mapped_line (r : Fn E) :
    (line r).map (incl E)=C (incl E (denominator r))*(Polynomial.X-C r) := by
  simp only [line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_neg,map_neg]
  rw [← numerator_eq r]
  rw [mul_sub, mul_comm r, C_mul]
  ring
private theorem line_prod_primitive (s : Multiset (Fn E)) : ((s.map line).prod).IsPrimitive := by
  letI : NormalizedGCDMonoid (Polynomial E) := Classical.choice inferInstance
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact (line_primitive r).mul ih
private theorem mapped_lines (s : Multiset (Fn E)) :
    ((s.map line).prod).map (incl E)=C ((s.map (fun r=>incl E (denominator r))).prod) *
      (s.map (fun r=>Polynomial.X-C r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,mapped_line,ih,C_mul]
    ring
theorem exists_regular_root {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree)
    (splits : (geometric (E:=E) P).Splits) (x t : F) (hit : (P.map (evalRingHom x)).eval t=0) :
    ∃ r ∈ (geometric (E:=E) P).roots,
      (denominator r).eval (algebraMap F E x)≠0 ∧
      (numerator r).eval (algebraMap F E x)=(denominator r).eval (algebraMap F E x)*algebraMap F E t := by
  classical
  let Qe := P.map (constants (F:=F) (E:=E))
  let L := geometric (E:=E) P
  let rs := L.roots
  let G := (rs.map line).prod
  let b := (rs.map (fun r=>incl E (denominator r))).prod
  have Pn := ir.ne_zero
  have geo : Qe.map (incl E)=L := by
    simp [Qe, L, geometric, base, Polynomial.map_map]
  have dn : b≠0 := by
    apply Multiset.prod_ne_zero
    intro mem
    obtain ⟨r,_,eq⟩ := Multiset.mem_map.mp mem
    exact ((map_ne_zero_iff _ (incl_injective E)).mpr (denominator_ne r)) eq
  have Gmap : G.map (incl E)=C b*(rs.map (fun r=>Polynomial.X-C r)).prod := mapped_lines rs
  have fac := splits.eq_prod_roots
  have mapped_dvd : G.map (incl E)∣Qe.map (incl E) := by
    refine ⟨C (L.leadingCoeff/b),?_⟩
    rw [geo,Gmap]
    change L=C b*(rs.map (fun r=>Polynomial.X-C r)).prod*C (L.leadingCoeff/b)
    calc
      _ = C L.leadingCoeff*(rs.map (fun r=>Polynomial.X-C r)).prod := fac
      _ = _ := by
        rw [mul_right_comm,← C_mul,← mul_div_assoc,mul_div_cancel_left₀ _ dn]
  obtain ⟨q,hq⟩ := (line_prod_primitive rs).dvd_of_fraction_map_dvd_fraction_map mapped_dvd
  have Gn : G≠0 := (line_prod_primitive rs).ne_zero
  have Yn : Qe≠0 := by
    have inj : Function.Injective (Polynomial.mapRingHom (constants (F:=F) (E:=E))) :=
      Polynomial.map_injective _ (constants_injective (F:=F) (E:=E))
    exact (map_ne_zero_iff _ inj).mpr Pn
  have qn : q≠0 := fun z=>Yn (by rw [hq,z,mul_zero])
  have degg : G.natDegree=P.natDegree := by
    rw [← natDegree_map_eq_of_injective (incl_injective E) G,Gmap,natDegree_C_mul dn,
      natDegree_multiset_prod_X_sub_C_eq_card,← splits.natDegree_eq_card_roots]
    exact geometric_deg P
  have degY : Qe.natDegree=P.natDegree := natDegree_map_eq_of_injective constants_injective _
  have size : q.natDegree=0 := by
    rw [hq,natDegree_mul Gn qn,degg] at degY
    omega
  let c := q.coeff 0
  have facY : Qe=G*C c := hq.trans (by rw [eq_C_of_natDegree_eq_zero size])
  let x' := algebraMap F E x
  let t' := algebraMap F E t
  let node := evalRingHom x'
  have compare : Qe.map node=(P.map (evalRingHom x)).map (algebraMap F E) := by
    apply Polynomial.ext
    intro i
    simp only [Qe,coeff_map,node,coe_evalRingHom,eval_constants,x']
  have Yn' : Qe.map node≠0 := by
    rw [compare]
    intro zero
    apply node_not_zero ir pos x
    apply Polynomial.map_injective _ (algebraMap F E).injective
    simpa only [Polynomial.map_zero] using zero
  have cn' : c.eval x'≠0 := by
    intro ch
    apply Yn'
    rw [facY,Polynomial.map_mul,Polynomial.map_C,coe_evalRingHom,ch,C_0,mul_zero]
  have hit' : (Qe.map node).eval t'=0 := by
    rw [compare,eval_map_apply,hit,map_zero]
  let select : Plane E →+* E := (evalRingHom t').comp (mapRingHom node)
  change select Qe=0 at hit'
  rw [facY,map_mul] at hit'
  have pc : select (C c)=c.eval x' := by
    simp only [select, RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C,
      coe_evalRingHom,eval_C,node]
  rw [pc] at hit'
  have gone := (mul_eq_zero.mp hit').resolve_right cn'
  change select (rs.map line).prod=0 at gone
  rw [← Multiset.prod_hom, Multiset.map_map] at gone
  obtain ⟨r,hr,val⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp gone)
  have v : (denominator r).eval x'*t'+(-(numerator r)).eval x'=0 := by
    simpa [select,node,line] using val
  rw [eval_neg] at v
  have relation : (numerator r).eval x'=(denominator r).eval x'*t' := by
    linear_combination -v
  have den : (denominator r).eval x'≠0 := by
    intro collapse
    have num : (numerator r).eval x'=0 := by rw [relation,collapse,zero_mul]
    have d₀ : Polynomial.X-C x'∣numerator r := dvd_iff_isRoot.mpr num
    have d₁ : Polynomial.X-C x'∣denominator r := dvd_iff_isRoot.mpr collapse
    exact (irreducible_X_sub_C x').not_isUnit (IsFractionRing.num_den_reduced (Polynomial E) r d₀ d₁)
  exact ⟨r,hr,den,relation⟩
end
end Lower6960.RetainedLinear

end Merged_R6960RetainedLinearFactor

-- merged module R6960RetainedLinearConjugacy
section Merged_R6960RetainedLinearConjugacy

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000

namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]

private theorem base_injective : Function.Injective (base (F:=F) (E:=E)) :=
  (incl_injective E).comp (constants_injective (F:=F) (E:=E))

private theorem adjoint_conjugates {P : Plane F} (ir : Irreducible P) (pos : 0<P.natDegree)
    (b : (Polynomial F)) (x t : F) {r s : Fn E} (hr : r∈(geometric (E:=E) P).roots)
    (hs : s∈(geometric (E:=E) P).roots) :
    (base (F:=F) (E:=E)).IsIntegralElem ((base b)*(r-base (C t))/(base (Polynomial.X-C x))) →
    (base (F:=F) (E:=E)).IsIntegralElem ((base b)*(s-base (C t))/(base (Polynomial.X-C x))) := by
  let Q := arithmetic P
  letI : Fact (Irreducible Q) := ⟨arithmetic_irred ir pos⟩
  let j := (AdjoinRoot.of Q).comp (incl F)
  let u : AdjoinRoot Q := j b*(AdjoinRoot.root Q-j (C t))/j (Polynomial.X-C x)
  have raw (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :
      Q.eval₂ (rationalConstants (F:=F) (E:=E)) a=0 := by
    have injective : Function.Injective (Polynomial.mapRingHom (base (F:=F) (E:=E))) :=
      Polynomial.map_injective _ base_injective
    have nonzero : geometric (E:=E) P≠0 := (map_ne_zero_iff _ injective).mpr ir.ne_zero
    have ez := (mem_roots nonzero).mp ha
    change (geometric (E:=E) P).eval a=0 at ez
    rw [geometric_map,eval_map] at ez
    exact ez
  let lift (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :=
    AdjoinRoot.lift (rationalConstants (F:=F) (E:=E)) a (raw a ha)
  have extends_base (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :
      (lift a ha).comp j=base (F:=F) (E:=E) := by
    apply RingHom.ext
    intro a'
    dsimp [lift,j]
    rw [AdjoinRoot.lift_of,rationalConstants_incl]
    rfl
  have eq (a : Fn E) (ha : a∈(geometric (E:=E) P).roots) :
      lift a ha u=base b*(a-base (C t))/base (Polynomial.X-C x) := by
    simp only [u,map_div₀,map_mul,map_sub]
    have root : lift a ha (AdjoinRoot.root Q)=a := AdjoinRoot.lift_root (raw a ha)
    have one (v : (Polynomial F)) : lift a ha (j v)=base v := DFunLike.congr_fun (extends_base a ha) v
    simp only [root,one]
  intro original
  have at_r : ((lift r hr).comp j).IsIntegralElem (lift r hr u) := by
    rwa [extends_base r hr,eq r hr]
  have integral : j.IsIntegralElem u :=
    at_r.of_map (lift r hr).injective
  have at_s := integral.map (lift s hs)
  rwa [extends_base s hs,eq s hs] at at_s

/-- Lift the received ordinate along one primitive branch. Every conjugate
has a common arithmetic denominator and the same physical residue. -/
theorem common_numerators [IsAlgClosed E] [Algebra.IsAlgebraic F E] {P : Plane F}
    (ir : Irreducible P) (pos : 0<P.natDegree)
    (splits : (geometric (E:=E) P).Splits) (x t : F) (hit : (P.map (evalRingHom x)).eval t=0) :
    ∃ b : (Polynomial F), b.eval x≠0 ∧
      ∀ r∈(geometric (E:=E) P).roots, ∃ a : (Polynomial E),
        incl E a=base b*r ∧
        a.eval (algebraMap F E x)=algebraMap F E (b.eval x)*algebraMap F E t := by
  obtain ⟨r,hr,rden,rt⟩ := exists_regular_root (E:=E) ir pos splits x t hit
  obtain ⟨b,hb,m,hm⟩ := base_multiple x (denominator r) rden
  let x' := algebraMap F E x
  let t' := algebraMap F E t
  let pX : (Polynomial E) := Polynomial.X-C x'
  have pX_image : base (Polynomial.X-C x) = incl E pX := by
    simp [base,constants,pX,x']
  have x_nonzero : base (E:=E) (Polynomial.X-C x)≠0 :=
    (map_ne_zero_iff _ base_injective).mpr (X_sub_C_ne_zero _)
  have t_image : base (C t)=incl E (C t') := by simp [base,constants,t']
  have exact_root : pX ∣ numerator r-C t'*denominator r := by
    apply dvd_iff_isRoot.mpr
    change (numerator r-C t'*denominator r).eval x'=0
    rw [eval_sub,eval_mul,eval_C,rt]
    ring
  obtain ⟨c,hc⟩ := exact_root
  have b_image : base b=incl E (denominator r*m) := by
    change incl E (constants b)=_
    rw [hm]
  have b_slope : base b*(r-base (C t))/base (Polynomial.X-C x)=incl E (c*m) := by
    apply (div_eq_iff x_nonzero).mpr
    calc
      _ = incl E ((numerator r-C t'*denominator r)*m) := by
        rw [b_image,t_image]
        simp only [map_mul,map_sub]
        rw [← numerator_eq r]
        ring
      _ = _ := by rw [hc,pX_image]; simp only [map_mul]; ring
  have regular : (base (F:=F) (E:=E)).IsIntegralElem
      (base b*(r-base (C t))/base (Polynomial.X-C x)) := by
    rw [b_slope]
    exact polynomial_integral (c*m)
  refine ⟨b,hb,?_⟩
  intro s hs
  have h := adjoint_conjugates ir pos b x t hr hs regular
  obtain ⟨n,hn⟩ := integral_is_polynomial h
  let a := constants (E:=E) b*C t'+pX*n
  have eq : base b*(s-base (C t))=incl E n*base (Polynomial.X-C x) :=
    (div_eq_iff x_nonzero).mp hn.symm
  refine ⟨a,?_ ,?_⟩
  · unfold a
    simp only [map_add,map_mul]
    have b_incl : incl E (constants (E:=E) b)=base b := rfl
    rw [b_incl,← t_image,← pX_image]
    linear_combination -eq
  · simp [a,pX,x',t',eval_constants]

end
end Lower6960.RetainedLinear

end Merged_R6960RetainedLinearConjugacy

-- merged module R6960RetainedLinearSpecialization
section Merged_R6960RetainedLinearSpecialization
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial
open scoped Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
private def linearAt (B A : (Polynomial E)) : Plane E := C B*Polynomial.X-C A
private theorem map_linearAt (B A : (Polynomial E)) (r : Fn E) (ha : incl E A=incl E B*r) :
    (linearAt B A).map (incl E)=C (incl E B)*(Polynomial.X-C r) := by
  simp only [linearAt,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    ha,C_mul,mul_sub]
private theorem mapped_all (B : (Polynomial E)) (A : Fn E→(Polynomial E)) (s : Multiset (Fn E))
    (h : ∀ r∈s,incl E (A r)=incl E B*r) :
    ((s.map (fun r=>linearAt B (A r))).prod).map (incl E)=C ((incl E B)^s.card) *
      (s.map (fun r=>Polynomial.X-C r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr := h r (Multiset.mem_cons_self r s)
    have rest := ih (fun a ha=>(h a (Multiset.mem_cons_of_mem ha)))
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,map_linearAt B _ r hr,
      rest,Multiset.card_cons,pow_succ,C_mul]
    ring
private theorem specialized_all (B : (Polynomial E)) (A : Fn E→(Polynomial E)) (s : Multiset (Fn E)) (x t : E)
    (h : ∀ r∈s,(A r).eval x=B.eval x*t) :
    ((s.map (fun r=>linearAt B (A r))).prod).map (evalRingHom x)=
      C ((B.eval x)^s.card)*(Polynomial.X-C t)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr := h r (Multiset.mem_cons_self r s)
    have first : (linearAt B (A r)).map (evalRingHom x)=C (B.eval x)*(Polynomial.X-C t) := by
      simp only [linearAt,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_X,coe_evalRingHom,hr,C_mul,mul_sub]
    have rest := ih (fun a ha=>h a (Multiset.mem_cons_of_mem ha))
    simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,first,rest,
      Multiset.card_cons,pow_succ,C_mul]
    ring
theorem pure_specialization [IsAlgClosed E] [Algebra.IsAlgebraic F E] {P : Plane F}
    (ir : Irreducible P) (pos : 0<P.natDegree) (splits : (geometric (E:=E) P).Splits)
    (x t : F) (hit : (P.map (evalRingHom x)).eval t=0) :
    P.map (evalRingHom x)=C (P.map (evalRingHom x)).leadingCoeff*(Polynomial.X-C t)^P.natDegree := by
  classical
  let G := geometric (E:=E) P
  let roots := G.roots
  let Q := P.map (constants (F:=F) (E:=E))
  let x' := algebraMap F E x
  let t' := algebraMap F E t
  let atX := evalRingHom x'
  let degree := P.natDegree
  have lifts : Q.map (incl E)=G := by
    simp [Q,G,geometric,base,Polynomial.map_map]
  have d : roots.card=degree := splits.natDegree_eq_card_roots.symm.trans (geometric_deg P)
  obtain ⟨b,hb,numerators⟩ := common_numerators (E:=E) ir pos splits x t hit
  let B := constants (E:=E) b
  let A (r : Fn E) : (Polynomial E) := if h : r∈roots then (numerators r h).choose else 0
  have den : B.eval x'≠0 := by rw [eval_constants]; exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr hb
  have both (r : Fn E) (h : r∈roots) :
      incl E (A r)=incl E B*r ∧ (A r).eval x'=B.eval x'*t' := by
    simpa only [A,dite_eq_left h,eval_constants,x',t',B,base,RingHom.comp_apply] using
      (numerators r h).choose_spec
  let H := (roots.map (fun r=>linearAt B (A r))).prod
  have shape : H.map (incl E)=C ((incl E B)^degree)*(roots.map (fun r=>Polynomial.X-C r)).prod := by
    rw [mapped_all B A roots (fun r hr=>(both r hr).1),d]
  have fibre : H.map atX=C ((B.eval x')^degree)*(Polynomial.X-C t')^degree := by
    rw [specialized_all B A roots x' t' (fun r hr=>(both r hr).2),d]
  have lead : incl E Q.leadingCoeff=G.leadingCoeff := by
    rw [← lifts, leadingCoeff_map_of_injective (incl_injective E)]
  have packed : C (B^degree)*Q=C Q.leadingCoeff*H := by
    apply Polynomial.map_injective _ (incl_injective E)
    rw [Polynomial.map_mul,Polynomial.map_C,map_pow,lifts,Polynomial.map_mul,Polynomial.map_C,lead,shape]
    calc
      C ((incl E B)^degree)*G =
          C ((incl E B)^degree)*(C G.leadingCoeff*(roots.map (fun r=>Polynomial.X-C r)).prod) :=
        congrArg _ splits.eq_prod_roots
      _ = _ := by ring
  have mapped := congrArg (Polynomial.map atX) packed
  simp only [Polynomial.map_mul,Polynomial.map_C,atX,coe_evalRingHom,eval_pow] at mapped
  change C ((B.eval x')^degree)*(Q.map atX)=C (Q.leadingCoeff.eval x')*(H.map atX) at mapped
  rw [fibre] at mapped
  have qeq : Q.map atX=C (Q.leadingCoeff.eval x')*(Polynomial.X-C t')^degree := by
    apply mul_left_cancel₀ (a:=C ((B.eval x')^degree)) (C_ne_zero.mpr (pow_ne_zero _ den))
    calc
      _ = C (Q.leadingCoeff.eval x')*(C ((B.eval x')^degree)*(Polynomial.X-C t')^degree) := mapped
      _ = _ := by ring
  have lead_eq : (Q.map atX).leadingCoeff=Q.leadingCoeff.eval x' := by
    have monic : ((Polynomial.X-C t')^degree).Monic := (monic_X_sub_C t').pow _
    rw [qeq,leadingCoeff_mul,leadingCoeff_C,monic.leadingCoeff,mul_one]
  rw [← lead_eq] at qeq
  have recover : Q.map atX=(P.map (evalRingHom x)).map (algebraMap F E) := by
    apply Polynomial.ext
    intro i
    simp only [Q,atX,coeff_map,coe_evalRingHom,eval_constants,x']
  apply Polynomial.map_injective _ (algebraMap F E).injective
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,← leadingCoeff_map_of_injective (algebraMap F E).injective,← recover]
  exact qeq
end
end Lower6960.RetainedLinear

end Merged_R6960RetainedLinearSpecialization

-- merged module R6960RetainedLinearAssembly
section Merged_R6960RetainedLinearAssembly
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace Lower6960.RetainedLinear
noncomputable section
open Polynomial Finset
open K1 (K I node)
open K1_14 (L liftPoly)
open CurvatureSquares (Ordinate)
open RescueGeometry (Model Family)
open RetainedShortening (Word)
open RetainedCompression (Curve ordinate parameter height heightCap MarkedFiber PureNodes atNode view view_y)

open scoped Polynomial
abbrev Seed := Fn L
def toSeed : Ordinate →+* Plane Seed :=
  mapRingHom (mapRingHom (incl L))
theorem toSeed_injective : Function.Injective toSeed :=
  Polynomial.map_injective _ (Polynomial.map_injective _ (incl_injective L))
theorem toSeed_degree (P : Ordinate) : (toSeed P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ (incl_injective L)) P
private def seedScalar (b : (Polynomial L)) : Plane Seed := C (C (incl L b))
private theorem seedScalar_isUnit (b : (Polynomial L)) (hb : b≠0) : IsUnit (seedScalar b) :=
  isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (incl_injective L)).mpr hb)))
private theorem clear_seed (Q : Plane Seed) :
    ∃ (b : (Polynomial L)) (R : Ordinate), b≠0 ∧ toSeed R=seedScalar b*Q := by
  obtain ⟨b,R,nonzero,hr⟩ := RetainedCompression.clear_abscissa Q
  refine ⟨b,R.map Bivariate.swap.toRingHom,nonzero,?_⟩
  show (R.map Bivariate.swap.toRingHom).map (mapRingHom (incl L))=_
  rw [Polynomial.map_map]
  exact hr
private theorem lifted_scalar_product (P : Ordinate) (a b : (Polynomial L)) :
    toSeed (C (C (a*b))*P)=seedScalar a*seedScalar b*toSeed P := by
  rw [map_mul]
  simp only [toSeed,coe_mapRingHom,Polynomial.map_C,map_mul,seedScalar]
theorem toSeed_irreducible {P : Ordinate} (ir : Irreducible P) (pos : 0<P.natDegree) :
    Irreducible (toSeed P) := by
  have pn : toSeed P≠0 := (map_ne_zero_iff _ toSeed_injective).mpr ir.ne_zero
  have prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp ir
  refine ⟨fun u => ?_, fun A B split => ?_⟩
  · have d := natDegree_eq_zero_of_isUnit u
    rw [toSeed_degree] at d
    omega
  obtain ⟨a,U,an,ua⟩ := clear_seed A
  obtain ⟨b,V,bn,vb⟩ := clear_seed B
  have product : U*V=P*C (C (a*b)) := by
    apply toSeed_injective
    rw [mul_comm P, lifted_scalar_product,map_mul,ua,vb,split]
    ring
  have dvd : P∣U*V := ⟨_,product⟩
  have with_unit {c : (Polynomial L)} {H : Ordinate} {J : Plane Seed}
      (cn : c≠0) (h : toSeed H=seedScalar c*J) (dv : P∣H) : toSeed P∣J := by
    have image := map_dvd toSeed dv
    rw [h] at image
    exact (seedScalar_isUnit c cn).dvd_mul_left.mp image
  have other {J K : Plane Seed} (dv : toSeed P∣J) (eq : toSeed P=J*K) : IsUnit K := by
    obtain ⟨c,fac⟩ := dv
    have unit : (1 : Plane Seed)=c*K := by
      apply mul_left_cancel₀ pn
      rw [mul_one,← mul_assoc,← fac,← eq]
    exact isUnit_of_dvd_one ⟨c,unit.trans (mul_comm c K)⟩
  rcases prime.dvd_mul.mp dvd with h | h
  · exact Or.inr (other (with_unit an ua h) split)
  · exact Or.inl (other (with_unit bn vb h) (split.trans (mul_comm A B)))
def GeometricallyLinear (P : Ordinate) : Prop :=
  (geometric (E:=AlgebraicClosure Seed) (toSeed P)).Splits
private theorem node_map (P : Ordinate) (i : I) :
    (toSeed P).map (evalRingHom (incl L (C (algebraMap K L (node i)))))=
    (atNode P i).map (incl L) := by
  apply Polynomial.ext
  intro j
  simp only [toSeed,atNode,coe_mapRingHom,coeff_map,coe_evalRingHom]
  exact Polynomial.eval_map_apply (incl L) _
theorem pure_of_geometrically_linear (w : I→K) (P : Ordinate)
    (ir : Irreducible P) (pos : 0<P.natDegree) (linear : GeometricallyLinear P) :
    PureNodes w P := by
  intro i hit
  let x := incl L (C (algebraMap K L (node i)))
  let t := incl L (C (algebraMap K L (w i)))
  have equal : (toSeed P).map (evalRingHom x)=(atNode P i).map (incl L) := node_map P i
  have root : ((toSeed P).map (evalRingHom x)).eval t=0 := by
    rw [equal,eval_map_apply,hit,map_zero]
  have degree : 0<(toSeed P).natDegree := by rw [toSeed_degree]; exact pos
  have formula := pure_specialization (E:=AlgebraicClosure Seed)
    (toSeed_irreducible ir pos) degree linear x t root
  rw [equal,toSeed_degree] at formula
  apply Polynomial.map_injective _ (incl_injective L)
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,← leadingCoeff_map_of_injective (incl_injective L)]
  exact formula























end
end Lower6960.RetainedLinear

end Merged_R6960RetainedLinearAssembly

-- merged module R6960MonicChartFinite
section Merged_R6960MonicChartFinite
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open scoped Polynomial Differential
theorem constant_evaluation_avoids {K : Type*} [Field K] [Infinite K]
    (f : (Polynomial (Polynomial K))) (primitive : f.IsPrimitive) (q : (Polynomial K)) (ir : Irreducible q) :
    ∃ c : K, ¬q∣f.eval (C c) := by
  let J : Ideal (Polynomial K) := Ideal.span {q}
  letI : J.IsPrime := (Ideal.span_singleton_prime ir.ne_zero).mpr ir.prime
  let ρ := Ideal.Quotient.mk J
  let embed : K→+*((Polynomial K)⧸J) := ρ.comp C
  by_contra! no
  have roots : (Set.range embed : Set ((Polynomial K)⧸J)) ⊆ {z | (f.map ρ).IsRoot z} := by
    rintro _ ⟨c,rfl⟩
    change (f.map ρ).eval (ρ (C c))=0
    rw [Polynomial.eval_map_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr (no c)
  have zero : f.map ρ=0 := eq_zero_of_infinite_isRoot (f.map ρ)
    ((Set.infinite_range_of_injective embed.injective).mono roots)
  apply ir.not_isUnit
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp primitive) q
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro j
  have vanish := congrArg (fun P : (Polynomial ((Polynomial K)⧸J)) => P.coeff j) zero
  rw [coeff_map,coeff_zero] at vanish
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp vanish)
section Finite
variable {K F E : Type*} [Field K] [Infinite K] [Field F] [Field E]
    [Algebra (Polynomial K) F] [IsFractionRing (Polynomial K) F] [Algebra F E] [Algebra (Polynomial K) E]
    [IsScalarTower (Polynomial K) F E] [Algebra.IsSeparable F E] [FiniteDimensional F E]
    [Differential (Polynomial K)] [Differential E] [DifferentialAlgebra (Polynomial K) E]
theorem clears_finite (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (primitive : f.IsPrimitive)
    (e2 : 2≤f.natDegree) (degree : f.natDegree=b.dim) (tame : (f.natDegree:F)≠0)
    (root : aeval b.gen f=0) (x : E) (integral : IsIntegral (Polynomial K) x) :
    IsIntegral (Polynomial K) (algebraMap (Polynomial K) E ((paddedRes f)^2)*x′) := by
  apply ChartIntegrality.integral_from_places F
  intro q ir
  obtain ⟨c,n⟩ := constant_evaluation_avoids f primitive q ir
  let u := f.eval (C c)
  have un : u≠0 := by
    intro h
    apply n
    change q∣u
    rw [h]
    exact dvd_zero q
  let k := 2*((f.natDegree-1)*(f.natDegree-2))
  refine ⟨u^k,fun h=>n (ir.prime.dvd_of_dvd_pow h),?_⟩
  rw [←mul_assoc,←map_mul]
  exact scaled_raw_square_clears b f (C c) un e2 degree tame root x integral
end Finite
section Actual
open K1_14 (L)
open RetainedCompression (Curve ordinate view view_y)
abbrev Scalar := RetainedLinear.Seed






































end Actual
end
end Lower6960.MonicChart

end Merged_R6960MonicChartFinite

-- merged module R6960MonicChartInfinityClearing
section Merged_R6960MonicChartInfinityClearing

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 3600000

namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra
open scoped Polynomial Differential

private def scaleBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b : PowerBasis F E) (u : Fˣ) : PowerBasis F E where
  gen := algebraMap F E (u:F)*b.gen
  dim := b.dim
  basis := b.basis.unitsSMul (fun j=>u^j.val)
  basis_eq_pow j := by
    rw [Module.Basis.unitsSMul_apply,Units.smul_def,Units.val_pow_eq_pow_val,b.basis_eq_pow,
      Algebra.smul_def,map_pow,mul_pow]

section Infinity

variable {K E : Type*} [Field K] [Infinite K] [DecidableEq (RatFunc K)]
    [Field E] [Algebra (RatFunc K) E] [Algebra (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    [Algebra (Infinity K) E] [IsScalarTower (Infinity K) (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Differential (Infinity K)] [Differential E] [DifferentialAlgebra (Infinity K) E]

local notation "S" => Infinity K
local notation "F" => RatFunc K

private theorem primitive_unit_infty (p : (Polynomial (Polynomial K))) (prim : p.IsPrimitive) :
    ∃ i, IsUnit ((p.map (inftyRingEval K)).coeff i) := by
  by_contra! no
  have dvd : C (Polynomial.X : (Polynomial K))∣p := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro j
    apply X_dvd_iff.mpr
    by_contra nz
    exact no j (by rw [coeff_map]; exact inftyRingEval_isUnit _ nz)
  exact not_isUnit_X ((isPrimitive_iff_isUnit_of_C_dvd.mp prim) _ dvd)

/-- The weighted infinity chart controls derivatives by its own padded
resultant. Primitive part is taken before choosing the monic chart, and
its content factor is returned to the resultant. -/
theorem clears_homogeneous_infinity (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (H d : ℕ)
    (e2 : 2≤f.natDegree) (dim : f.natDegree=b.dim)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (root : aeval b.gen f=0) (x : E) (hx : IsIntegral S x) :
    IsIntegral S (algebraMap S E ((inftyRingEval K (paddedRes (weightedInfinity f H d)))^2)*x′) := by
  classical
  letI : NormalizedGCDMonoid (Polynomial K) := Classical.choice inferInstance
  let e := f.natDegree
  let t := ((RatFunc.X : F)⁻¹)
  let a := t^d
  have an : a≠0 := pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
  let v := scaleBasis b (Units.mk0 a an)
  have vg : v.gen=algebraMap F E a*b.gen := rfl
  have vd : v.dim=b.dim := rfl
  let fI := weightedInfinity f H d
  let j := inftyRingEval K
  let r := fI.map j
  let p := fI.primPart.map j
  let c := j fI.content
  let ι := algebraMap S F
  have rdegree : r.natDegree=e := (natDegree_map_eq_of_injective inftyRingEval_injective _).trans
    (infinity_degree f H d)
  have pdegree : p.natDegree=e := by
    rw [natDegree_map_eq_of_injective inftyRingEval_injective,natDegree_primPart,infinity_degree]
  have rawSplit : r=C c*p := by
    have eq := congrArg (Polynomial.map j) fI.eq_C_content_mul_primPart
    simpa only [Polynomial.map_mul,Polynomial.map_C] using eq
  have cn : c≠0 := by
    intro zero
    rw [rawSplit,zero,C_0,zero_mul,natDegree_zero] at rdegree
    omega
  have mapped_r : r.map ι=fI.map (AtInfinity K) := by
    rw [Polynomial.map_map]
    rfl
  have rroot : aeval v.gen r=0 := by
    rw [← aeval_map_algebraMap F,mapped_r,infinity_field f H d weights,map_mul]
    have baseRoot : aeval b.gen (f.map (algebraMap (Polynomial K) F))=0 := by
      rw [aeval_map_algebraMap]
      exact root
    have newRoot : aeval v.gen ((f.map (algebraMap (Polynomial K) F)).scaleRoots a)=0 := by
      rw [vg]
      exact scaleRoots_eval₂_eq_zero (algebraMap F E) baseRoot
    rw [newRoot,mul_zero]
  have proot : aeval v.gen p=0 := by
    rw [rawSplit,map_mul,aeval_C] at rroot
    have injective : Function.Injective (algebraMap S E) := by
      rw [IsScalarTower.algebraMap_eq S F E]
      exact (algebraMap F E).injective.comp (IsFractionRing.injective _ _)
    exact (mul_eq_zero.mp rroot).resolve_left ((map_ne_zero_iff _ injective).mpr cn)
  let emb : K→+*IsLocalRing.ResidueField S := (IsLocalRing.residue S).comp (j.comp C)
  letI : Infinite (IsLocalRing.ResidueField S) := Infinite.of_injective emb emb.injective
  have unit : ∃ i, IsUnit (p.coeff i) := primitive_unit_infty _ fI.isPrimitive_primPart
  have bounded := raw_square_clears_local v p unit (pdegree.trans (dim.trans vd.symm))
    (pdegree.symm ▸ e2) proot x hx
  have mapped_result : j (paddedRes fI)=paddedRes r := by
    unfold paddedRes
    rw [←resultant_map_map,←derivative_map]
    have d := natDegree_map_eq_of_injective inftyRingEval_injective fI
    rw [←d]
  have content_result : paddedRes r=c^(e+(e-1))*paddedRes p := by
    unfold paddedRes
    rw [rdegree,rawSplit,derivative_C_mul,resultant_C_mul_left,resultant_C_mul_right,←mul_assoc,←pow_add]
    rw [show e-1+e=e+(e-1) by omega,←pdegree]
  rw [mapped_result,content_result,mul_pow,map_mul,mul_assoc]
  exact isIntegral_algebraMap.mul bounded

end Infinity

end
end Lower6960.MonicChart

end Merged_R6960MonicChartInfinityClearing

-- merged module R6960MonicChartCoboundary
section Merged_R6960MonicChartCoboundary
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial Algebra
open scoped Polynomial Differential
open Lower6960.RetainedCompression (derivative_weighted_add_le)





private theorem derivative_power_zero {E : Type*} [Field E] [Differential E]
    (p : ℕ) [CharP E p] (x : E) : (x^p)′=0 := by
  rw [Differential.deriv.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
section Inverse
variable {K E : Type*} [Field K] [Infinite K] [DecidableEq (RatFunc K)]
    [Field E] [Algebra (RatFunc K) E] [Algebra (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    [Algebra (Infinity K) E] [IsScalarTower (Infinity K) (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Differential (Infinity K)] [Differential E] [DifferentialAlgebra (Infinity K) E]
local notation "S" => Infinity K
local notation "F" => RatFunc K
theorem clears_inverse_power (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (H d : ℕ)
    (e2 : 2≤f.natDegree) (dim : f.natDegree=b.dim) (tame : (f.natDegree:K)≠0)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (resBound : (paddedRes f).natDegree≤resultantWidth f.natDegree H d)
    (nonzero : paddedRes f≠0) (root : aeval b.gen f=0) (x : E) (hx : IsIntegral S x) :
    IsIntegral S (algebraMap F E (((RatFunc.X : F)⁻¹)^
      (2*(resultantWidth f.natDegree H d-(paddedRes f).natDegree)))*x′) := by
  let r := resultantWidth f.natDegree H d-(paddedRes f).natDegree
  let t := inftyRingEval K (Polynomial.X : (Polynomial K))
  let u := inftyRingEval K (paddedRes f).reverse
  have co : ((paddedRes f).reverse).coeff 0≠0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr nonzero
  have unit : IsUnit u := inftyRingEval_isUnit _ co
  obtain ⟨w,hw⟩ := unit
  have hom := clears_homogeneous_infinity b f H d e2 dim weights root x hx
  rw [infinity_resultant f H d (by omega) tame weights resBound,
    reflected_local_factor _ _ resBound] at hom
  change IsIntegral S (algebraMap S E ((t^r*u)^2)*x′) at hom
  have cancel : (↑w⁻¹:S)^2*(t^r*u)^2=t^(2*r) := by
    have single : (↑w⁻¹:S)*(t^r*u)=t^r := by
      rw [←hw,mul_comm (↑w⁻¹:S),mul_assoc,Units.mul_inv,mul_one]
    rw [←mul_pow,single,←pow_mul,Nat.mul_comm]
  have mul := (isIntegral_algebraMap (x:=(↑w⁻¹:S)^2)).mul hom
  rw [←mul_assoc,←map_mul,cancel] at mul
  have loc : algebraMap S F t=(RatFunc.X : F)⁻¹ := mapped_X_infty
  rw [IsScalarTower.algebraMap_apply S F E,map_pow,loc] at mul
  exact mul
section Both
variable [Differential (Polynomial K)] [DifferentialAlgebra (Polynomial K) E]
theorem common_coboundary_zero_generic (b : PowerBasis F E) (f : (Polynomial (Polynomial K))) (H d p : ℕ)
    [CharP E p] (primitive : f.IsPrimitive) (e2 : 2≤f.natDegree) (dim : f.natDegree=b.dim)
    (tame : (f.natDegree:K)≠0)
    (weights : ∀ i≤f.natDegree,(f.coeff i).natDegree+d*i≤H)
    (resBound : (paddedRes f).natDegree≤resultantWidth f.natDegree H d)
    (widthRoom : 2*resultantWidth f.natDegree H d<p)
    (nonzero : paddedRes f≠0) (root : aeval b.gen f=0)
    (x y z : E) (fx : IsIntegral (Polynomial K) x) (iy : IsIntegral S y)
    (overlap : y=(algebraMap F E RatFunc.X)^p*x+z^p) :
    x′=0 := by
  let r := resultantWidth f.natDegree H d-(paddedRes f).natDegree
  let Xval := algebraMap F E (RatFunc.X : F)
  have xn : Xval≠0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr RatFunc.X_ne_zero
  have inv := clears_inverse_power b f H d e2 dim tame weights resBound nonzero root y iy
  have dv : y′=Xval^p*x′ := by
    rw [overlap,map_add,Differential.deriv.leibniz,derivative_power_zero p,
      derivative_power_zero p,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,add_zero]
  rw [dv] at inv
  have le : 2*r≤p := by dsimp only [r]; omega
  have cancel : (Xval⁻¹)^(2*r)*Xval^p=Xval^(p-2*r) := by
    have e : p=2*r+(p-2*r) := (Nat.add_sub_of_le le).symm
    calc
      _ = (Xval⁻¹)^(2*r)*(Xval^(2*r)*Xval^(p-2*r)) := by
        rw [←pow_add,←e]
      _ = _ := by rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ xn,one_pow,one_mul]
  have hi : IsIntegral S (Xval^(p-2*r)*x′) := by
    rw [←cancel,mul_assoc]
    change IsIntegral S (((algebraMap F E (RatFunc.X : F))⁻¹)^(2*r)*(Xval^p*x′))
    rw [←map_inv₀,←map_pow]
    exact inv
  have fit : 2*(paddedRes f).natDegree<p-2*r := by dsimp only [r]; omega
  have tame' : (f.natDegree:F)≠0 := by
    simpa only [map_natCast] using
      (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr tame
  exact DifferentialPoles.pole_budget (paddedRes f) nonzero (p-2*r) fit (x′)
    (clears_finite b f primitive e2 dim tame' root x fx) hi
end Both
end Inverse
end
end Lower6960.MonicChart

end Merged_R6960MonicChartCoboundary

-- merged module R6960MonicChartActual
section Merged_R6960MonicChartActual

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open K1_14 (L)
open RetainedCompression (Curve ordinate view view_y height heightCap abscissa_coeff_height)
open scoped Polynomial Differential
open Lower6960.RetainedCompression (derivative_weighted_add_le)





























































































end
end Lower6960.MonicChart

end Merged_R6960MonicChartActual

end ZMerged_R6960MonicChartActual
