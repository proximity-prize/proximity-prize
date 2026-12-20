import ProximityPrize.SubmissionLower.FiveLast7044
import ProximityPrize.SubmissionLower.FivePay7044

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
local instance ringFiveBudget7044 : CommRing Poly5 := inferInstance
open scoped Classical

namespace Plan


variable {p : Plan} {T D : Ideal Poly5} {x : Pt}

lemma weight_le (ht : T ∈ p.nodes) (hd : D ∈ p.branches T) (hl : Live p.F D) :
    (p.weight T D : ℕ∞) ≤ localLength (R := Poly5) (T ⊔ Ideal.span {p.cut T}) D
      ((p.mem_branches _ _).mp hd).isPrime := by
  have hone := one_le_localLength ((p.mem_branches _ _).mp hd)
  unfold weight
  by_cases hh : p.high T
  · rw [ite_eq_left hh,Nat.cast_one]; exact hone
  rw [ite_eq_right hh]
  by_cases hf : Full p.F p.g D
  · rw [ite_eq_left hf]
    have he : p.cut T = nextCut p.F T := ite_eq_right hh
    have hv := second_length (T := T) (branch_props ht hd).1 hl p.safe hf
    rw [← he] at hv
    exact hv
  rw [ite_eq_right hf,Nat.cast_one]
  exact hone

def active (p : Plan) (T : Ideal Poly5) := (p.branches T).filter (fun D => Live p.F D)

lemma branch_budget (ht : T ∈ p.nodes) :
    (∑ D ∈ p.active T, (p.weight T D : ℚ) * mass p.b D {p.slot T}) ≤
      mass p.b T {0,1} := by
  obtain ⟨hp,-,-,-,hb,-⟩ := node_props ht
  let i : Fin 5 := if p.high T then 0 else 1
  have hi : i ∉ ({p.slot T} : Finset (Fin 5)) := by
    by_cases hh : p.high T <;> simp [hh,i,slot]
  have hfit : Fits p.b i (p.cut T) := by
    by_cases hh : p.high T
    · rw [cut,ite_eq_left hh,show i = 0 from ite_eq_left hh]
      exact p.slotG
    · rw [cut,ite_eq_right hh,show i = 1 from ite_eq_right hh]
      exact p.slotD _
  have he : insert i {p.slot T} = ({0,1} : Finset (Fin 5)) := by
    by_cases hh : p.high T
    · simp [i,slot,hh]
    · simp only [i,slot,ite_eq_right hh]; decide
  rw [← he]
  refine divisor p.b T {p.slot T} i hp hi (by simpa using hb) _ hfit (cut_proper ht)
    (p.active T) id (p.weight T) (Set.injOn_id _) ?_
  intro D hD
  obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hD
  exact ⟨(p.mem_branches _ _).mp hd,weight_le ht hd hl⟩

lemma bill_eq (_ht : T ∈ p.nodes) (G : Finset Pt) (hm : ∀ x ∈ G, p.Mark x) :
    ∑ x ∈ G, p.bill T x =
      ∑ D ∈ p.active T, p.weight T D * (p.scale T D * (G.filter (p.inside D)).card) := by
  unfold bill
  rw [Finset.sum_comm]
  have he (D : Ideal Poly5) : ∑ x ∈ G, (if p.inside D x then p.weight T D * p.scale T D else 0) =
      p.weight T D * (p.scale T D * (G.filter (p.inside D)).card) := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    ring
  simp_rw [he]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro D hD hn
  have hz : G.filter (p.inside D) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hg,hx⟩ := Finset.mem_filter.mp hx
    exact hn (Finset.mem_filter.mpr ⟨hD,(hm x hg).live.mono hx⟩)
  rw [hz,Finset.card_empty,mul_zero,mul_zero]

lemma bill_upper (ht : T ∈ p.nodes) (G : Finset Pt) (hm : ∀ x ∈ G, p.Mark x) :
    ((∑ x ∈ G, p.bill T x : ℕ) : ℚ) ≤ mass p.b T {0,1} := by
  rw [bill_eq ht G hm,Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum ?_) (branch_budget ht)
  intro D hD
  obtain ⟨hd,_⟩ := Finset.mem_filter.mp hD
  rw [Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (last_bound ht hd _ (fun x hx => hm x (mem_filter.mp hx).1)
    (fun x hx => (mem_filter.mp hx).2)) (Nat.cast_nonneg _)

lemma node_budget (p : Plan) :
    (∑ T ∈ p.nodes, (depth p.F T : ℚ) * mass p.b T {0,1}) ≤
    mass p.b (p.S.map Polynomial.C) {0,1,2} := by
  rw [show ({0,1,2} : Finset (Fin 5)) = insert 2 {0,1} by decide]
  refine divisor p.b (p.S.map Polynomial.C) {0,1} 2 (cylinder_prime p.hs)
    (by decide) (by simpa using cylinder_bound p.bd) _ p.slotF p.proper p.nodes id
    (depth p.F) (Set.injOn_id _) ?_
  intro T ht
  obtain ⟨ht',hs,hf,-,-,hl⟩ := node_props ht
  exact ⟨((p.mem_nodes _).mp ht).1,first_length ht' hl p.safe hs hf⟩

/-- Total point estimate for all surviving marks outside full curves. -/
theorem charge (p : Plan) (G : Finset Pt) (hm : ∀ x ∈ G, p.Mark x) :
    (p.g : ℚ) * G.card ≤ mass p.b (p.S.map Polynomial.C) {0,1,2} := by
  have h : p.g * G.card ≤ ∑ T ∈ p.nodes, depth p.F T * (∑ x ∈ G, p.bill T x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (show p.g * G.card = ∑ _ ∈ G, p.g by simp [mul_comm]).le.trans
      (sum_le_sum fun x hx => (hm x hx).lower)
  have hc := Nat.cast_le (α := ℚ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_sum] at hc
  refine hc.trans (le_trans (Finset.sum_le_sum ?_) p.node_budget)
  intro T ht
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (bill_upper ht G hm) (Nat.cast_nonneg _)


end Plan

end
end Koala7044.Five
