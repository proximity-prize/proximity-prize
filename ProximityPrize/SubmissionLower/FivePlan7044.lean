import ProximityPrize.SubmissionLower.FivePoint7044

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

local instance ringPlan : CommRing Poly5 := inferInstance
open scoped Classical

/-- Two helper polynomials on the same cylinder. -/
structure Plan where
  S : Ideal Poly4
  z : Poly4
  F : Poly5
  F₀ : Poly5
  g : ℕ
  b : Shape
  hs : S.IsPrime
  bd : DimLE4 S 2
  dim : d4 S = 2
  hf : Polynomial.eval z F ∉ S
  hf₀ : Polynomial.eval z F₀ ∉ S
  hg : 0 < g
  safe : Safe F
  slotF : Fits b 2 F
  slotD : ∀ i, Fits b 1 (Polynomial.hasseDeriv i F)
  slotHigh : ∀ i, Fits b 0 ((Polynomial.hasseDeriv i F)^g)
  slotG : Fits b 0 (graph z)
  slotA : Fits b 0 F₀
  slotB : Fits b 1 F₀

namespace Plan
variable (p : Plan)

def first : Ideal Poly5 := p.S.map Polynomial.C ⊔ Ideal.span {p.F}

def nodes : Finset (Ideal Poly5) :=
  p.first.minimalPrimesFinset.filter fun T => T.comap Polynomial.C = p.S

def high (T : Ideal Poly5) : Prop := p.g < depth p.F T

def cut (T : Ideal Poly5) : Poly5 :=
  if p.high T then graph p.z else nextCut p.F T

def branches (T : Ideal Poly5) : Finset (Ideal Poly5) :=
  (T ⊔ Ideal.span {p.cut T}).minimalPrimesFinset

def weight (T D : Ideal Poly5) : ℕ :=
  if p.high T then 1 else if Full p.F p.g D then cutOrder p.F p.g T D else 1

def scale (T D : Ideal Poly5) : ℕ :=
  if p.high T then 1 else if Full p.F p.g D then 1 else p.g

def slot (T : Ideal Poly5) : Fin 5 := if p.high T then 1 else 0

def inside (D : Ideal Poly5) (x : Pt) : Prop := D ≤ point p.z x

def bill (T : Ideal Poly5) (x : Pt) : ℕ :=
  ∑ D ∈ p.branches T, if p.inside D x then p.weight T D * p.scale T D else 0

structure Mark (x : Pt) : Prop where
  onBase : p.S ≤ pointKer4 x
  live : Live p.F (point p.z x)
  van : Full p.F p.g (point p.z x)
  aux : p.F₀ ∈ point p.z x
  avoids : ∀ C : Ideal Poly4,
    (p.S ⊔ Ideal.span {Polynomial.eval p.z p.F₀}).IsMinimalPrime C →
    C ≤ pointKer4 x → ¬Full p.F p.g (locus p.z C)

lemma mem_nodes (T : Ideal Poly5) :
    T ∈ p.nodes ↔ p.first.IsMinimalPrime T ∧ T.comap Polynomial.C = p.S := by
  rw [nodes,Finset.mem_filter,Ideal.mem_minimalPrimesFinset]; rfl

lemma mem_branches (T D : Ideal Poly5) :
    D ∈ p.branches T ↔ (T ⊔ Ideal.span {p.cut T}).IsMinimalPrime D :=
  Ideal.mem_minimalPrimesFinset

lemma proper : p.F ∉ p.S.map Polynomial.C := fun h =>
  p.hf (mem_locus.mp ((show p.S.map Polynomial.C ≤ locus p.z p.S
    by rw [locus_eq]; exact le_sup_left) h))

lemma base_dim : d5 (p.S.map Polynomial.C) = 3 := by rw [dim_cylinder p.hs,p.dim]

variable {p} {T D : Ideal Poly5} {x : Pt}

lemma node_props (ht : T ∈ p.nodes) :
    T.IsPrime ∧ p.S.map Polynomial.C ≤ T ∧ p.F ∈ T ∧ d5 T = 2 ∧ Bound T 2 ∧ Live p.F T := by
  obtain ⟨hm,hc⟩ := (p.mem_nodes T).mp ht
  have hd := next_dim (cylinder_prime p.hs) p.proper hm
  rw [p.base_dim] at hd
  refine ⟨hm.isPrime,le_sup_left.trans hm.le,hm.le (Ideal.mem_sup_right (Ideal.subset_span rfl)),
    by omega,after_prime (cylinder_prime p.hs) (cylinder_bound p.bd) p.proper hm.le,?_⟩
  by_contra hn
  apply p.proper
  rw [Ideal.mem_map_C_iff]
  intro i
  rw [← hc,Ideal.mem_comap]
  exact by_contra fun hi => hn ⟨i,hi⟩

lemma node_pos (ht : T ∈ p.nodes) : 0 < depth p.F T := by
  obtain ⟨-,-,hf,-,-,hl⟩ := node_props ht
  exact hl.pos hf

lemma cut_proper (ht : T ∈ p.nodes) : p.cut T ∉ T := by
  obtain ⟨-,-,hf,-,-,hl⟩ := node_props ht
  unfold cut
  split
  · exact graph_misses ((p.mem_nodes T).mp ht).2 hf p.hf
  · exact hl.first

lemma branch_props (ht : T ∈ p.nodes) (hd : D ∈ p.branches T) :
    D.IsPrime ∧ T ≤ D ∧ p.cut T ∈ D ∧ d5 D = 1 ∧ Bound D 1 := by
  obtain ⟨ht',-,-,he,hb,-⟩ := node_props ht
  have hm := (p.mem_branches _ _).mp hd
  have hdim := next_dim ht' (cut_proper ht) hm
  rw [he] at hdim
  exact ⟨hm.isPrime,le_sup_left.trans hm.le,hm.le (Ideal.mem_sup_right (Ideal.subset_span rfl)),
    by omega,after_prime ht' hb (cut_proper ht) hm.le⟩

lemma Mark.over (h : p.Mark x) : p.S.map Polynomial.C ≤ point p.z x :=
  Ideal.map_le_iff_le_comap.mpr (by rw [point,locus_comap]; exact h.onBase)

lemma Mark.pick (h : p.Mark x) : ∃ T ∈ p.nodes, p.inside T x := by
  obtain ⟨T,hm,hc,hl⟩ := exists_horizontal p.hs (point_prime p.z x) h.over h.live h.van.mem
  exact ⟨T,(p.mem_nodes _).mpr ⟨hm,hc⟩,hl⟩

lemma Mark.below (h : p.Mark x) (ht : T ∈ p.nodes) (hx : p.inside T x) :
    ∃ D ∈ p.branches T, p.inside D x := by
  have := point_prime p.z x
  have hc : p.cut T ∈ point p.z x := by
    unfold cut
    split
    · exact graph_mem _ _
    · next hh => exact h.van _ (le_of_not_gt hh)
  have hh : T ⊔ Ideal.span {p.cut T} ≤ point p.z x :=
    sup_le hx ((Ideal.span_singleton_le_iff_mem _).mpr hc)
  obtain ⟨D,hd,hl⟩ := Ideal.exists_minimalPrimes_le hh
  exact ⟨D,Ideal.mem_minimalPrimesFinset.mpr hd,hl⟩
end Plan


end
end Koala7044.Five
