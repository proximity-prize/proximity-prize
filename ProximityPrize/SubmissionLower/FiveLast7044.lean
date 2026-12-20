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
local instance ringFiveLast7044 : CommRing Poly5 := inferInstance
open scoped Classical

namespace Plan


variable {p : Plan} {T D : Ideal Poly5} {x : Pt}

lemma Mark.proper_aux (h : p.Mark x) (ht : T ∈ p.nodes) (hd : D ∈ p.branches T)
    (hx : p.inside D x) (hfull : Full p.F p.g D) (hg : graph p.z ∈ D) : p.F₀ ∉ D := by
  intro hf
  obtain ⟨hd',htd,-,he,-⟩ := branch_props ht hd
  let C := D.comap Polynomial.C
  have eq : D = locus p.z C := on_graph hg
  have hc : C.IsPrime := Ideal.IsPrime.comap _ (hK := hd')
  have hs : p.S ≤ C := Ideal.map_le_iff_le_comap.mp ((node_props ht).2.1.trans htd)
  have hl : C ≤ pointKer4 x :=
    (Ideal.comap_mono (f := Polynomial.C) hx).trans (locus_comap _ _).le
  rw [eq] at he hf hfull
  rw [locus_dim] at he
  have hm := base_min p.hs hc hs p.hf₀ (mem_locus.mp hf) (by rw [he,p.dim])
  exact h.avoids C hm hl hfull

lemma high_full (ht : T ∈ p.nodes) (hd : D ∈ p.branches T) (hh : p.high T) :
    Full p.F p.g D ∧ graph p.z ∈ D := by
  obtain ⟨-,htd,hc,-⟩ := branch_props ht hd
  rw [cut,ite_eq_left hh] at hc
  exact ⟨fun i hi => htd (depth_lt _ _ _ (hi.trans_lt hh)),hc⟩

lemma last_bound (ht : T ∈ p.nodes) (hd : D ∈ p.branches T) (G : Finset Pt)
    (hm : ∀ x ∈ G, p.Mark x) (hx : ∀ x ∈ G, p.inside D x) :
    (p.scale T D : ℚ) * G.card ≤ mass p.b D {p.slot T} := by
  obtain ⟨hD,-,-,he,hb⟩ := branch_props ht hd
  rcases G.eq_empty_or_nonempty with h0|hne
  · rw [h0,Finset.card_empty,Nat.cast_zero,mul_zero]
    exact mass_nonneg _ _ _ (by simpa using hb)
  obtain ⟨x,hx'⟩ := hne
  have hp := (hm x hx').proper_aux ht hd (hx x hx')
  by_cases hh : p.high T
  · obtain ⟨hf,hg⟩ := high_full ht hd hh
    rw [slot,scale,ite_eq_left hh,ite_eq_left hh,Nat.cast_one,one_mul]
    exact points_one hD he hb _ G hx p.slotB (hp hf hg) (fun y hy => (hm y hy).aux)
  rw [slot,scale,ite_eq_right hh,ite_eq_right hh]
  by_cases hf : Full p.F p.g D
  · rw [ite_eq_left hf,Nat.cast_one,one_mul]
    by_cases hg : graph p.z ∈ D
    · exact points_one hD he hb _ G hx p.slotA (hp hf hg) (fun y hy => (hm y hy).aux)
    · exact points_one hD he hb _ G hx p.slotG hg (fun y _ => graph_mem _ _)
  rw [ite_eq_right hf]
  unfold Full at hf
  push Not at hf
  obtain ⟨i,hi,hf⟩ := hf
  exact points_mass hD he hb _ G hx p.hg (p.slotHigh i) hf (fun y hy => (hm y hy).van i hi)



end Plan

end
end Koala7044.Five
