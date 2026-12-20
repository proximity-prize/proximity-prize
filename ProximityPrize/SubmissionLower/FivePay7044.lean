import ProximityPrize.SubmissionLower.FivePlan7044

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
local instance ringFivePay7044 : CommRing Poly5 := inferInstance
open scoped Classical

namespace Plan


variable {p : Plan} {T D : Ideal Poly5} {x : Pt}

lemma branch_bill (hd : D ∈ p.branches T) (hx : p.inside D x) :
    p.weight T D * p.scale T D ≤ p.bill T x := by
  classical
  unfold bill
  apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd)
  rw [ite_eq_left hx]

lemma low_branch (ht : T ∈ p.nodes) (hl : ¬ p.high T) (h : T ≤ D)
    (hd : D.IsPrime) (hdim : d5 D = 1) (hfull : Full p.F p.g D) :
    D ∈ p.branches T := by
  have hc : p.cut T ∈ D := by
    rw [cut,ite_eq_right hl]
    exact hfull _ (le_of_not_gt hl)
  rw [mem_branches]
  refine ⟨⟨hd,sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr hc)⟩,fun Q hq hle => ?_⟩
  by_contra hn
  have hT : T < Q := lt_of_le_not_ge (le_sup_left.trans hq.2)
    (fun hx => cut_proper ht (hx (hq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))))
  have hQ : Q < D := lt_of_le_not_ge hle hn
  obtain ⟨ht',-,-,he,-⟩ := node_props ht
  have h1 := strict_dim ht' hq.1 hT
  have h2 := strict_dim hq.1 hd hQ
  omega

lemma Mark.shared (h : p.Mark x) (ht : T ∈ p.nodes) (hd : D ∈ p.branches T)
    (hx : p.inside D x) (hfull : Full p.F p.g D)
    (hall : ∀ Q ∈ p.nodes, p.inside Q x → ¬ p.high Q) :
    p.g ≤ ∑ Q ∈ p.nodes, depth p.F Q * p.bill Q x := by
  obtain ⟨hd',htd,-,hdim,-⟩ := branch_props ht hd
  let t := p.nodes.filter (fun Q => Q ≤ D)
  have hs : p.S.map Polynomial.C ≤ D := (node_props ht).2.1.trans htd
  have hcost := full_charge p.hs hd' hs (h.live.mono hx) hfull (t := t)
    (fun Q hq hc he => by
      have hq' := (p.mem_nodes _).mpr ⟨hq,hc⟩
      exact ⟨Finset.mem_filter.mpr ⟨hq',he⟩,le_of_not_gt (hall Q hq' (he.trans hx))⟩)
  refine hcost.trans (le_trans ?_
    (sum_le_sum_of_subset (f := fun Q => depth p.F Q * p.bill Q x) (filter_subset (fun Q => Q ≤ D) p.nodes)))
  apply Finset.sum_le_sum
  intro Q hQ
  obtain ⟨hq,hqd⟩ := Finset.mem_filter.mp hQ
  have hl := hall Q hq (hqd.trans hx)
  have hb := branch_bill (low_branch hq hl hqd hd' hdim hfull) hx
  rw [weight,scale,ite_eq_right hl,ite_eq_right hl,ite_eq_left hfull,ite_eq_left hfull,mul_one] at hb
  exact Nat.mul_le_mul_left _ hb

theorem Mark.lower (h : p.Mark x) :
    p.g ≤ ∑ T ∈ p.nodes, depth p.F T * p.bill T x := by
  have one (T : Ideal Poly5) (ht : T ∈ p.nodes) :
      depth p.F T * p.bill T x ≤ ∑ Q ∈ p.nodes, depth p.F Q * p.bill Q x :=
    Finset.single_le_sum (f := fun Q => depth p.F Q * p.bill Q x) (fun _ _ => Nat.zero_le _) ht
  by_cases hn : ∃ Q ∈ p.nodes, p.inside Q x ∧ p.high Q
  · obtain ⟨Q,hq,hx,hh⟩ := hn
    obtain ⟨D,hd,hy⟩ := h.below hq hx
    have hb := branch_bill hd hy
    rw [weight,scale,ite_eq_left hh,ite_eq_left hh,mul_one] at hb
    exact (le_trans (show p.g ≤ depth p.F Q from le_of_lt hh)
      (Nat.le_mul_of_pos_right _ hb)).trans (one Q hq)
  have hall : ∀ Q ∈ p.nodes, p.inside Q x → ¬ p.high Q :=
    fun Q hq hx hh => hn ⟨Q,hq,hx,hh⟩
  obtain ⟨Q,hq,hx⟩ := h.pick
  obtain ⟨D,hd,hy⟩ := h.below hq hx
  by_cases hf : Full p.F p.g D
  · exact h.shared hq hd hy hf hall
  have hb := branch_bill hd hy
  have hl := hall Q hq hx
  rw [weight,scale,ite_eq_right hl,ite_eq_right hl,ite_eq_right hf,ite_eq_right hf,one_mul] at hb
  exact (hb.trans (Nat.le_mul_of_pos_left _ (node_pos hq))).trans (one Q hq)


end Plan

end
end Koala7044.Five
