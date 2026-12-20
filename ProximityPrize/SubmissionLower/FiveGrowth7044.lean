import ProximityPrize.SubmissionLower.FiveRank7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Five

open Polynomial MvPolynomial Finset
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc
  emb45Exp_apply_last emb45Exp_zero emb45Exp_add emb45Exp_single toGeo5 proj54 ext5
  proj54_toGeo5 proj54_X_last proj54_rename ker_proj54 mem_ext5_iff
  lastSlotSet lastSlotSet_finite instFiniteLastSlotSet lastSlotSet_nsmul_finite
  zero_mem_nsmul_lastSlotSet DimLE4 OfDim4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Seed
open scoped BigOperators Pointwise ENat
noncomputable section


open K1_13_6_2_4_1 (Form Represents gradedHilbert squarefree_degree)
open Low48BentCycle (slot)

lemma graded_rank (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (t : Grade) :
    gradedHilbert (slot B) (gradedIdeal B P) t =
      rankQ (diagonalExponents B t) P := by
  have h1 := diagonal_hilbert B h0 P t 1
  rw [one_smul] at h1
  have haff := K1_13_6_2_4_1_2.quotient_image_finrank
    (MvPolynomial.restrictTotalDegree (diagonalExponents B t) GeoField 1)
    (diagonalIdeal B P t) P (MvPolynomial.monomialMap GeoField (diagonalExponents B t))
    le_rfl (fun _ _ h => h)
  have hzero_diag : (0 : Exponent) ∈ diagonalExponents B t :=
    ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
  have himg := K1_13_6_2_4_1_2.affine_image (diagonalExponents B t) hzero_diag 1
  rw [one_smul] at himg
  rw [h1]
  change Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (diagonalExponents B t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal B P t)).toLinearMap) = _
  rw [haff, himg]

lemma rank_product (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) (S : Ideal Poly4) (t : Grade) :
    rankQ (diagonalExponents (layers cs h) t) (geo (S.map Polynomial.C)) =
      ((∑ i, t i * h i) + 1) * rankQ (diagonalExponents (family4 cs) t) (ext5 S) := by
  rw [← layers_simple cs,layers_eq,layers_eq,expand_rank (flat_eq cs t)]
  unfold rankQ
  rw [expand_base]

def factor (h : Fin 5 → ℕ) : Form :=
  1 + ∑ i, MvPolynomial.C (h i : ℚ) * MvPolynomial.X i

lemma factor_eval (h : Fin 5 → ℕ) (t : Grade) :
    MvPolynomial.eval (fun j => (t j : ℚ)) (factor h) = ((∑ i, t i * h i : ℕ) + 1 : ℕ) := by
  simp only [factor,map_add,map_one,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Nat.cast_add,Nat.cast_sum,Nat.cast_one,Nat.cast_mul]
  rw [add_comm]
  exact congrArg (· + 1) (sum_congr rfl (fun i _ => mul_comm _ _))

lemma lift_growth (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) (S : Ideal Poly4) {p : Form}
    (hp : Represents p (fun t => gradedHilbert (slot (family4 cs))
      (gradedIdeal (family4 cs) (ext5 S)) t)) :
    Represents (factor h * p) (fun t => gradedHilbert (slot (layers cs h))
      (gradedIdeal (layers cs h) (geo (S.map Polynomial.C))) t) := by
  obtain ⟨n,hn⟩ := hp
  refine ⟨n,fun t ht => ?_⟩
  rw [map_mul,factor_eval,hn t ht]
  dsimp only
  rw [graded_rank _ (zero_mem_family4 _),
    graded_rank _ (layers_zero _ _),rank_product,Nat.cast_mul]

lemma top_three (p : Form) (hp : p.totalDegree ≤ 2) :
    p.coeff (squarefree {0,1,2}) = 0 := by
  by_contra hn
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
  change (squarefree {0,1,2}).degree ≤ p.totalDegree at h
  rw [squarefree_degree,show ({0,1,2} : Finset (Fin 5)).card = 3 by decide] at h
  omega

lemma lift_coeff (h : Fin 5 → ℕ) (p : Form) (hp : p.totalDegree ≤ 2) :
    (factor h * p).coeff (squarefree {0,1,2}) =
      (h 0 : ℚ) * p.coeff (squarefree {1,2}) + (h 1 : ℚ) * p.coeff (squarefree {0,2}) +
      (h 2 : ℚ) * p.coeff (squarefree {0,1}) := by
  have h0 : squarefree {0,1,2} - Finsupp.single 0 1 = squarefree {1,2} := by
    ext j; fin_cases j <;> norm_num [squarefree,unitGrade,Finsupp.single_apply]
  have h1 : squarefree {0,1,2} - Finsupp.single 1 1 = squarefree {0,2} := by
    ext j; fin_cases j <;> norm_num [squarefree,unitGrade,Finsupp.single_apply]
  have h2 : squarefree {0,1,2} - Finsupp.single 2 1 = squarefree {0,1} := by
    ext j; fin_cases j <;> norm_num [squarefree,unitGrade,Finsupp.single_apply]
  rw [factor,add_mul,one_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,top_three _ hp,zero_add,
    Finset.sum_mul,MvPolynomial.coeff_sum,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty,mul_assoc,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_mul']
  norm_num [h0,h1,h2]
  norm_num [squarefree,unitGrade,Finsupp.single_apply,add_assoc]


theorem cylinder_mass {cs : Fin 4 → Class4} {h : Fin 5 → ℕ} {S : Ideal Poly4}
    (hc : CoversCoords4 cs) (hh : 1 ≤ h 4) (hd : DimLE4 S 2) :
    mass (box cs h hc hh) (S.map Polynomial.C) {0,1,2} =
      (h 0 : ℚ) / 2 * mixedDeg4 cs S {1,2} + (h 1 : ℚ) / 2 * mixedDeg4 cs S {0,2} +
      (h 2 : ℚ) / 2 * mixedDeg4 cs S {0,1} := by
  obtain ⟨p,_,hp,_,_⟩ := forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator (family4 cs)) (slot (family4 cs))
    (gradedIdeal (family4 cs) (ext5 S)) (gradedIdeal (family4 cs) (ext5 S))
    (gradedIdeal_homogeneous (family4 cs) (ext5 S))
    (gradedIdeal_homogeneous (family4 cs) (ext5 S)) le_rfl
  have diag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t n
  have deg := gradedIdeal_degree_le _ _ hd hp diag
  have lift := lift_growth cs h S hp
  have hl (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert (layers cs h) (layers_zero cs h) (geo (S.map Polynomial.C)) t n
  have main := mixedDegree_eq _ _ {0,1,2} lift hl
  rw [lift_coeff _ _ deg,show ({0,1,2} : Finset (Fin 5)).card = 3 by decide] at main
  change mixedDegree (layers cs h) (geo (S.map Polynomial.C)) {0,1,2} = _
  rw [main]
  unfold mixedDeg4
  rw [show ({1,2} : Finset (Fin 4)).image Fin.castSucc = {1,2} by decide,
    show ({0,2} : Finset (Fin 4)).image Fin.castSucc = {0,2} by decide,
    show ({0,1} : Finset (Fin 4)).image Fin.castSucc = {0,1} by decide,
    mixedDegree_eq _ _ {1,2} hp diag,mixedDegree_eq _ _ {0,2} hp diag,
    mixedDegree_eq _ _ {0,1} hp diag,show ({1,2} : Finset (Fin 5)).card = 2 by decide,
    show ({0,2} : Finset (Fin 5)).card = 2 by decide,show ({0,1} : Finset (Fin 5)).card = 2 by decide]
  ring


end
end Koala7044.Five
