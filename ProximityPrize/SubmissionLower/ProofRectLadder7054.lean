import ProximityPrize.SubmissionLower.ProofRectSection7054

set_option autoImplicit false
set_option Elab.async false

section RectLadder7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit92 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

def shiftD (F : ℕ → ℚ) (n : ℕ) := F (n+1) - F n

lemma eventual_gap {A B : ℕ → ℚ} {e : ℚ} (he : 0 < e) {N : ℕ}
    (h : ∀ n, N ≤ n → shiftD A n + e ≤ shiftD B n) :
    ∃ M : ℕ, ∀ n, M ≤ n → A n + e ≤ B n := by
  have ha (i : ℕ) : A (N+i) - B (N+i) + i * e ≤ A N - B N := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := h (N+i) (by omega)
      simp only [shiftD] at hh
      rw [←Nat.add_assoc,Nat.cast_succ]
      linarith only [hh,ih]
  obtain ⟨k,hk⟩ := exists_nat_gt ((A N - B N + e) / e)
  rw [div_lt_iff₀ he] at hk
  refine ⟨N+k,fun n hn => ?_⟩
  have hh := ha (n-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at hh
  have hx := mul_le_mul_of_nonneg_right (show (k:ℚ) ≤ ((n-N:ℕ):ℚ) by exact_mod_cast (by omega : k ≤ n-N)) he.le
  linarith only [hh,hk,hx]

lemma gap_go {A B : ℕ → ℚ} (d : ℕ) {e : ℚ} (he : 0 < e) {N : ℕ}
    (h : ∀ n, N ≤ n → (shiftD^[d] A) n + e ≤ (shiftD^[d] B) n) :
    ∃ M : ℕ, ∀ n, M ≤ n → A n + e ≤ B n := by
  induction d generalizing N with
  | zero => exact ⟨N,h⟩
  | succ d ih =>
    simp only [Function.iterate_succ_apply'] at h
    obtain ⟨M,hM⟩ := eventual_gap he h
    exact ih hM

theorem limit {A B : ℕ → ℚ} (d : ℕ) {x y : ℚ} {N : ℕ}
    (hA : ∀ n, N ≤ n → (shiftD^[d] A) n = x)
    (hB : ∀ n, N ≤ n → (shiftD^[d] B) n = y)
    (h : ∀ n, N ≤ n → A n ≤ B n) : x ≤ y := by
  by_contra! hx
  have he := sub_pos.mpr hx
  obtain ⟨M,hM⟩ := gap_go (A:=B) (B:=A) (N:=N) d he (by
    intro n hn
    rw [hA n hn,hB n hn]
    linarith)
  linarith only [he,hM (N+M) (by omega),h (N+M) (by omega)]

lemma ultimate (dirs : List (Fin 5)) (hn : dirs.Nodup)
    (p : Form) (hp : p.totalDegree ≤ dirs.length) :
    dirs.foldl (fun q j => backwardDiff j q) p = C (p.coeff (squarefree dirs.toFinset)) := by
  induction dirs generalizing p with
  | nil =>
    have hz : p.totalDegree = 0 := Nat.eq_zero_of_le_zero hp
    simpa only [List.foldl_nil, List.toFinset_nil, squarefree, Finset.sum_empty] using
      (totalDegree_eq_zero_iff_eq_C.mp hz)
  | cons i dirs ih =>
    have hd := (List.nodup_cons.mp hn)
    have hp' : p.totalDegree ≤ dirs.toFinset.card + 1 := by
      rw [List.toFinset_card_of_nodup hd.2]
      exact hp
    have hnot : i ∉ dirs.toFinset := by simpa using hd.1
    rw [List.foldl_cons, ih hd.2 _ (backwardDiff_degree_le i hp),
      backwardDiff_coeff_squarefree i hnot hp', List.toFinset_cons]

end Ladder
end Rect

end
end Koala7054

end RectLadder7054

section RectIncrement7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit93 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

def sequence (U A : Set Exponent) (J : Ideal GeoJets5) (n : ℕ) : ℚ :=
  rankQ (A + n • U) J

lemma diagonal_plus (B : Family) (t : Grade) (i : Fin 5) :
    diagonalExponents B (t + unitGrade i) = diagonalExponents B t + B i := by
  rw [diagonal_sum,diagonal_sum]
  simp only [Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [unitGrade]
  · intro j _ hj
    simp [unitGrade,Ne.symm hj]
  · simp


lemma seq_plus (B : Family) (t : Grade) (J : Ideal GeoJets5) {U : Set Exponent} {i : Fin 5}
    (he : B i = U) (n : ℕ) :
    sequence U (diagonalExponents B (t + unitGrade i)) J n =
      sequence U (diagonalExponents B t) J (n+1) := by
  rw [diagonal_plus,he,sequence,sequence,add_assoc,add_comm U,←succ_nsmul]

lemma seq_move {F G : ℕ → ℚ} (he : ∀ n, F n = G (n+1)) (d n : ℕ) :
    (shiftD^[d] F) n = (shiftD^[d] G) (n+1) := by
  induction d generalizing n with
  | zero => exact he _
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',shiftD,shiftD,ih,ih]

lemma induction_step {B : Family} {J : Ideal GeoJets5} {N : ℕ} {p : Form}
    {U : Set Exponent} {d : ℕ} {z : Grade}
    (h : ∀ t : Grade, (∀ i, N ≤ t i) →
    eval (fun i => ((t+z) i : ℚ)) p = (shiftD^[d] (sequence U (diagonalExponents B t) J)) 0)
    {i : Fin 5} (hi : B i = U) :
    ∀ (t : Grade), (∀ j, N ≤ t j) →
    eval (fun j => ((t + (z + unitGrade i)) j : ℚ)) (backwardDiff i p) =
      (shiftD^[d+1] (sequence U (diagonalExponents B t) J)) 0 := by
  intro t ht
  have hh (j) : N ≤ (t+unitGrade i) j := (ht j).trans (Nat.le_add_right _ _)
  rw [←add_assoc,backwardDiff_apply,map_sub,previous_eval,h t ht,add_right_comm t z,
    h _ hh,seq_move (seq_plus B t J hi),Function.iterate_succ_apply',shiftD]

end Ladder
end Rect

end
end Koala7054

end RectIncrement7054

section RectCapLead7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit94 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

variable {B : Family} {J : Ideal GeoJets5} {N : ℕ} {p : Form} {U : Set Exponent} {I : Finset (Fin 5)}

lemma induction_end (dirs : List (Fin 5)) (he : ∀ i ∈ dirs, B i = U)
    (h : ∀ t : Grade, (∀ i, N ≤ t i) →
      eval (fun i => (t i : ℚ)) p = sequence U (diagonalExponents B t) J 0) :
    ∃ z : Grade, ∀ t : Grade, (∀ i, N ≤ t i) →
    eval (fun i => ((t+z) i : ℚ)) (dirs.foldl (fun q j => backwardDiff j q) p) =
      (shiftD^[dirs.length] (sequence U (diagonalExponents B t) J)) 0 := by
  induction dirs using List.reverseRecOn with
  | nil => exact ⟨0,by simpa using h⟩
  | append_singleton d i ih =>
    obtain ⟨z,hz⟩ := ih (fun j hj => he j (by simp [hj]))
    refine ⟨z+unitGrade i,?_⟩
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    exact induction_step hz (he i (by simp))

lemma propagate {d : ℕ} {x : ℚ} (i : Fin 5) (hi : B i = U)
    (h : ∀ t : Grade, (∀ i, N ≤ t i) →
      (shiftD^[d] (sequence U (diagonalExponents B t) J)) 0 = x)
    (t : Grade) (ht : ∀ i, N ≤ t i) (n : ℕ) :
    (shiftD^[d] (sequence U (diagonalExponents B t) J)) n = x := by
  induction n generalizing t with
  | zero => exact h _ ht
  | succ n ih =>
    rw [←seq_move (seq_plus B t J hi)]
    exact ih _ (fun j => (ht j).trans (Nat.le_add_right _ _))

lemma top [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i) (hd : DimLE J I.card)
    (hI : I.Nonempty) (he : ∀ i ∈ I, B i = U) :
    ∃ N : ℕ, ∀ t : Grade, (∀ i, N ≤ t i) → ∀ n : ℕ,
    (shiftD^[I.card] (sequence U (diagonalExponents B t) J)) n =
       mixedDegree B J I * 2 ^ I.card := by
  have hh := Low48BentCycle.gradedIdeal_homogeneous B J
  obtain ⟨p,_,hp,_⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (slot B) (gradedIdeal B J) (gradedIdeal B J) hh hh le_rfl
  have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) := diagonal_hilbert B h0 J t n
  have hdeg := Low48BentCycle.gradedIdeal_degree_le B J hd hp hdiag
  rw [mixedDegree_eq B J I hp hdiag, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨N,hN⟩ := hp
  have hb (t : Grade) (ht : ∀ i, N ≤ t i) :
      eval (fun i => (t i : ℚ)) p = sequence U (diagonalExponents B t) J 0 := by
    simpa only [graded_rank B h0,sequence,zero_smul,add_zero] using hN t ht
  obtain ⟨z,hz⟩ := induction_end I.toList (fun i hi => he i (Finset.mem_toList.mp hi)) hb
  obtain ⟨i,hi⟩ := hI
  refine ⟨N,propagate i (he i hi) (fun t ht => ?_)⟩
  have H := hz t ht
  rw [ultimate _ I.nodup_toList p (by simpa using hdeg),eval_C,Finset.toList_toFinset,
    Finset.length_toList] at H
  exact H.symm

end Ladder
end Rect

end
end Koala7054

end RectCapLead7054

section RectCapCompare7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit95 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

lemma double (d : ℕ) {P : Polynomial ℚ} (hd : P.natDegree = d)
    {A : ℕ → ℚ} {r : ℚ} {j : ℕ} {N : ℕ} (h : ∀ n, N ≤ n →
      A n = r * P.eval (2 * (n + (j:ℚ)))) :
    ∀ n, N ≤ n → (shiftD^[d] A) n = r * (d.factorial * P.leadingCoeff) * 2^d := by
  induction d generalizing j A P with
  | zero =>
    intro n hn
    rw [Function.iterate_zero_apply,h n hn,Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp
  | succ d ih =>
    obtain ⟨he,hf⟩ := Polynomial.natDegree_backwardDifference_eq_and_leadingCoeff_of_ne_zero
      (show (2:ℚ) ≠ 0 by norm_num) (P:=P) (by omega)
    have h1 (n) (hn : N ≤ n) : shiftD A n =
        r * (Polynomial.backwardDifference 2 P).eval (2 * (n + ((j+1:ℕ):ℚ))) := by
      rw [shiftD,h _ (by omega : N ≤ n+1),h n hn,Polynomial.eval_backwardDifference,
        Nat.cast_succ,Nat.cast_succ,show 2 * ((n:ℚ) + (j + 1)) - 2 = 2 * (n+j) by ring,
        show (n:ℚ) + 1 + j = n + (j+1) by ring,mul_sub]
    intro n hn
    rw [hd,Nat.add_sub_cancel] at he
    rw [Function.iterate_succ_apply,ih he h1 n hn,hf,hd,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

theorem compare {B : Family} [∀ i, Finite (B i)] {J : Ideal GeoJets5}
    {U : Set Exponent} {I : Finset (Fin 5)} (h0 : ∀ i, 0 ∈ B i)
    (hd : DimLE J I.card) (hI : I.Nonempty) (he : ∀ i ∈ I, B i = U)
    {σ : Type} [Finite σ] {Z₀ : Ideal (MvPolynomial σ BaseField)}
    (hz : (affineHilbertPolynomial Z₀).natDegree = I.card) {r : ℕ}
    (h : ∀ N : ℕ, ∃ t : Grade, (∀ i, N ≤ t i) ∧ ∀ n : ℕ,
      r * affineHilbertFunction Z₀ (2*n) ≤ rankQ (diagonalExponents B t + n • U) J) :
    r * affineDegree Z₀ ≤ mixedDegree B J I := by
  obtain ⟨N,hN⟩ := top h0 hd hI he
  obtain ⟨t,ht,hn⟩ := h N
  let A (n : ℕ) : ℚ := (r * affineHilbertFunction Z₀ (2*n) : ℕ)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (eventually_eval_affineHilbertPolynomial Z₀)
  have ha (n) (hn' : M ≤ n) : A n = (r:ℚ) * (affineHilbertPolynomial Z₀).eval (2 * (n + ((0:ℕ):ℚ))) := by
    simpa [A] using congrArg (fun x : ℚ => (r:ℚ) * x) (hM (2*n) (by omega)).symm
  have hstep := limit I.card (double _ hz ha) (fun n _ => hN t ht n)
    (fun n _ => Nat.cast_le.mpr (hn n))
  have hm := le_of_mul_le_mul_right hstep (by positivity)
  simpa only [affineDegree,hz] using hm

end Ladder
end Rect

end
end Koala7054

end RectCapCompare7054

section RectSpread7054

set_option maxHeartbeats 760000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit96 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

open scoped TensorProduct
set_option synthInstance.maxHeartbeats 100000
section
abbrev shadow {F σ : Type*} [Field F] (I : Ideal (MvPolynomial σ F)) (S : Set (σ →₀ ℕ)) : Submodule F (MvPolynomial σ F ⧸ I) :=
  (MvPolynomial.restrictSupport F S).map (Ideal.Quotient.mkₐ F I).toLinearMap
variable {F E σ : Type*} [Field F] [Field E] [Algebra F E]
private def quotientTensor (I : Ideal (MvPolynomial σ F)) :
    E ⊗[F] (MvPolynomial σ F ⧸ I) ≃ₐ[E]
      MvPolynomial σ E ⧸ I.map (MvPolynomial.map (algebraMap F E)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) F E
  let ι : MvPolynomial σ F →ₐ[F] E ⊗[F] MvPolynomial σ F := Algebra.TensorProduct.includeRight
  have hcomp : e.toRingHom.comp ι.toRingHom = MvPolynomial.map (algebraMap F E) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[F] p) = _
    simp [e]
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := F) E _ E I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  exact ((Ideal.map_map (I := I) ι.toRingHom e.toRingHom).trans
    (congrArg (fun f => I.map f) hcomp)).symm
private theorem quotientTensor_tmul_one (I : Ideal (MvPolynomial σ F)) (p : MvPolynomial σ F) :
    quotientTensor (E := E) I (1 ⊗ₜ[F] (Ideal.Quotient.mk I p)) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap F E) p) := by
  simp [quotientTensor]
theorem shadow_change (I : Ideal (MvPolynomial σ F)) (S : Set (σ →₀ ℕ)) :
    Module.finrank E (shadow (I.map (MvPolynomial.map (algebraMap F E))) S) =
      Module.finrank F (shadow I S) := by
  let e := (quotientTensor (E := E) I).toLinearEquiv
  let V := shadow I S
  have h : (V.baseChange E).map e.toLinearMap =
      shadow (I.map (MvPolynomial.map (algebraMap F E))) S := by
    dsimp only [V, shadow]
    simp only [restrictSupport_eq_span, Submodule.map_span, Submodule.baseChange_span,
      Set.image_image]
    congr 1
    apply Set.image_congr
    intro m hm
    change quotientTensor (E := E) I (1 ⊗ₜ[F] (Ideal.Quotient.mk I (monomial m 1))) =
      Ideal.Quotient.mk _ (monomial m 1)
    rw [quotientTensor_tmul_one, MvPolynomial.map_monomial, map_one]
  rw [← h,
    ← (Submodule.equivMapOfInjective e.toLinearMap e.injective (V.baseChange E)).finrank_eq,
    ← (Submodule.toBaseChange.toLinearEquiv E V).finrank_eq, Module.finrank_baseChange]

end

lemma rank_spread (W : Ideal Poly5) (S : Set Exponent) :
    rankQ S (geo W) = Module.finrank BaseField (shadow (W.map (pack BaseField)) S) := by
  rw [geo_eq]
  exact shadow_change (E:=GeoField) (W.map (pack BaseField)) S

end Ladder
end Rect

end
end Koala7054

end RectSpread7054

section RectFactorSpace7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit97 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

def Separate (R : Ideal (MvPolynomial σ BaseField)) (P : Ideal Jets5)
    (a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5) (v : Fin r → Jets5) :=
  ∀ f : Fin r → MvPolynomial σ BaseField, ∑ i, v i * a₀ (f i) ∈ P → ∀ i, f i ∈ R

lemma spread_product {a b : Jets5} (ha : a ∈ restrictSupport BaseField S)
    (hb : b ∈ restrictSupport BaseField U) : a * b ∈ restrictSupport BaseField (S+U) := by
  rw [mem_restrictSupport_iff] at ha hb ⊢
  intro m hm
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul a b hm)
  exact ⟨i,ha hi,j,hb hj,rfl⟩

lemma lift_row (R : Ideal (MvPolynomial σ BaseField)) (d : ℕ) :
    ∃ e : quotientDegreeLE R d →ₗ[BaseField] MvPolynomial σ BaseField,
      ∀ x, (e x).totalDegree ≤ d ∧ Ideal.Quotient.mk R (e x) = x.val := by
  let T := restrictTotalDegree σ BaseField d
  let b := (Ideal.Quotient.mkₐ BaseField R).toLinearMap
  let g : T →ₗ[BaseField] quotientDegreeLE R d :=
    (b.comp T.subtype).codRestrict _ (fun x => ⟨x,x.property,rfl⟩)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨f,hf,he⟩ := x.property
    exact ⟨⟨f,hf⟩,Subtype.ext he⟩
  obtain ⟨e,he⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  refine ⟨T.subtype.comp e,fun x => ⟨(mem_restrictTotalDegree _ d _).mp (e x).property,?_⟩⟩
  exact congrArg Subtype.val (DFunLike.congr_fun he x)

end Ladder
end Rect

end
end Koala7054

end RectFactorSpace7054

section RectFiberSpan7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit98 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

lemma Separate.lower (h : Separate R P a₀ v) (hv : ∀ i, v i ∈ restrictSupport BaseField S)
    {d : ℕ} (ha : ∀ f : MvPolynomial σ BaseField, f.totalDegree ≤ d →
      a₀ f ∈ restrictSupport BaseField U) [Finite ↥(S+U)] :
    r * affineHilbertFunction R d ≤ Module.finrank BaseField (shadow P (S+U)) := by
  obtain ⟨e,he⟩ := lift_row R d
  let T := quotientDegreeLE R d
  let c : (Fin r → T) →ₗ[BaseField] Jets5 :=
    { toFun := fun g => ∑ i, v i * a₀ (e (g i))
      map_add' := by
        intro g b
        simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro k g
        simp only [Pi.smul_apply,map_smul,mul_smul_comm,smul_sum,RingHom.id_apply] }
  let f := ((Ideal.Quotient.mkₐ BaseField P).toLinearMap.comp c).codRestrict
    (shadow P (S+U)) (fun g => by
      refine ⟨c g,?_,rfl⟩
      exact Submodule.sum_mem _ fun i _ => spread_product (hv i) (ha _ (he _).1))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 : Ideal.Quotient.mk P (∑ i, v i * a₀ (e (g i))) = 0 := congrArg Subtype.val hg
    have hh := h (fun i => e (g i)) (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    funext i
    apply Subtype.ext
    exact (he _).2.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hh i))
  letI : Module.Finite BaseField (restrictSupport BaseField (S+U)) :=
    Module.Finite.of_basis (basisRestrictSupport BaseField _)
  have hl := LinearMap.finrank_le_finrank_of_injective hf
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,affineHilbertFunction,T] using hl

end Ladder
end Rect

end
end Koala7054

end RectFiberSpan7054

section RectPatch7054

set_option maxHeartbeats 430000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit99 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

lemma pad (B : Shape) (i : Fin 5) {m : Exponent} (hm : m ∈ B.B i) : m ∈ ∑ j, B.B j := by
  let f := fun j => if j = i then m else (0:Exponent)
  have he : m = ∑ j, f j := by simp [f]
  rw [he]
  apply Set.finsetSum_mem_finsetSum
  intro j _
  by_cases h : j = i
  · simpa [h,f] using hm
  · simpa [f,h] using B.zero j

lemma within (B : Shape) (f : Jets5) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    f ∈ restrictSupport BaseField (k • ∑ j, B.B j) := by
  let T := ∑ j, B.B j
  have h0 : 0 ∈ T := pad B 0 (B.zero 0)
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun k _ => ?_⟩
    rw [mem_restrictSupport_iff]
    intro m hm
    have h := support_C_subset hm
    have he : m = 0 := Finset.mem_singleton.mp h
    rw [he]
    simpa only [smul_zero] using Set.nsmul_mem_nsmul (n:=k) h0
  | add a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j,fun k hk => Submodule.add_mem _ (hi _ (by omega)) (hj _ (by omega))⟩
  | mul_X a i ha =>
    obtain ⟨j,hj⟩ := B.coords i
    have hx : MvPolynomial.X i ∈ restrictSupport BaseField T := by
      rw [mem_restrictSupport_iff,support_X]
      rw [Finset.coe_singleton]
      exact Set.singleton_subset_iff.mpr (pad B _ hj)
    obtain ⟨l,hl⟩ := ha
    refine ⟨l+1,fun k hk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
    rw [succ_nsmul]
    exact spread_product (hl k (by omega)) hx

lemma patch (B : Shape) (v : Fin r → Jets5) (N : ℕ) :
    ∃ t : Grade, (∀ i, N ≤ t i) ∧ ∀ i, v i ∈ restrictSupport BaseField (diagonalExponents B.B t) := by
  choose m hm using fun i => within B (v i)
  let k := N + univ.sup m
  let t : Grade := Finsupp.equivFunOnFinite.symm fun _ => k
  refine ⟨t,fun _ => (show N ≤ k by exact Nat.le_add_right _ _),fun i => ?_⟩
  rw [diagonal_sum]
  change v i ∈ restrictSupport BaseField (∑ j, k • B.B j)
  have he (z : ℕ) : ∑ j, z • B.B j = z • ∑ j, B.B j := by
    induction z with
    | zero => simp
    | succ z ih => rw [succ_nsmul];simp only [succ_nsmul,Finset.sum_add_distrib,ih]
  rw [he]
  exact hm i _ ((le_sup (f:=m) (mem_univ i)).trans (Nat.le_add_left _ _))

end Ladder
end Rect

end
end Koala7054

end RectPatch7054

section RectProjection7054

set_option maxHeartbeats 550000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance explicit100 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

variable {B : Shape} {I : Finset (Fin 5)} {φ : σ → Fin 5}

def FitsProjection (B : Shape) (I : Finset (Fin 5)) (φ : σ → Fin 5) : Prop :=
  Function.Injective φ ∧ I.Nonempty ∧ ∃ T : Set Exponent, 0 ∈ T ∧
    (∀ i, Finsupp.single (φ i) 1 ∈ T) ∧ ∀ i ∈ I, B.B i = 2 • T

omit [Finite σ] in
lemma inject_row (hi : Function.Injective φ) (h0 : 0 ∈ U)
    (hu : ∀ i, Finsupp.single (φ i) 1 ∈ U)
    (f : MvPolynomial σ BaseField) {n : ℕ} (hf : f.totalDegree ≤ 2*n) :
    rename φ f ∈ restrictSupport BaseField (n • (2 • U)) := by
  rw [mem_restrictSupport_iff,support_rename_of_injective hi]
  intro m hm
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
  rw [←mul_nsmul]
  refine Set.nsmul_subset_nsmul_right h0 ((le_totalDegree ha).trans hf) ?_
  change (∑ i ∈ a.support, Finsupp.single (φ i) (a i)) ∈ (∑ i ∈ a.support, a i) • U
  rw [←Finset.sum_nsmul_assoc]
  apply Set.finsetSum_mem_finsetSum
  intro i _
  simpa [←Finsupp.single_smul] using Set.nsmul_mem_nsmul (n:=a i) (hu i)

attribute [local instance] Shape.finite

theorem Separate.price (h : Separate R (W.map (pack BaseField)) (rename φ) v)
    (hf : FitsProjection B I φ) (hw : Bound W I.card)
    (hr : (affineHilbertPolynomial R).natDegree = I.card) :
    r * affineDegree R ≤ mass B W I := by
  obtain ⟨hi,hn,T,h0,ht,he⟩ := hf
  refine compare B.zero hw hn he hr (r:=r) (fun N => ?_)
  obtain ⟨t,ht',hv⟩ := patch B v N
  refine ⟨t,ht',fun n => ?_⟩
  rw [rank_spread]
  have hh : Finite ↥((2:ℕ) • T) := by
    obtain ⟨i,hi'⟩ := hn
    rw [←he i hi']
    exact B.finite _
  have hnsm (m : ℕ) : Finite ↥(m • (2 • T)) := by
    induction m with
    | zero => rw [zero_smul];infer_instance
    | succ m ih => rw [succ_nsmul];exact ((Set.toFinite _).add (Set.toFinite _)).to_subtype
  have := hnsm n
  have : Finite ↥(diagonalExponents B.B t + n • (2 • T)) :=
    ((Set.toFinite _).add (Set.toFinite _)).to_subtype
  apply h.lower hv
  exact fun f ha => inject_row hi h0 ht f ha

theorem Separate.price_bot (h : Separate ⊥ (W.map (pack BaseField)) (rename φ) v)
    (hf : FitsProjection B I φ) (hw : Bound W I.card) (hr : Nat.card σ = I.card) :
    (r:ℚ) ≤ mass B W I := by
  simpa only [affineDegree_bot,mul_one] using h.price hf hw
    (natDegree_affineHilbertPolynomial_bot.trans hr)

end Ladder
end Rect

end
end Koala7054

end RectProjection7054
