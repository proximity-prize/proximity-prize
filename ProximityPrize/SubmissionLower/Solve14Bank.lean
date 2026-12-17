import ProximityPrize.SubmissionLower.Grid91
import ProximityPrize.SubmissionLower.GraphPair91
import ProximityPrize.SubmissionLower.GraphSeries99A
import ProximityPrize.SubmissionLower.GraphSeries99B
import ProximityPrize.SubmissionLower.GraphSeries99C
import ProximityPrize.SubmissionLower.GraphSeries99D
import ProximityPrize.SubmissionLower.Link09Pole
import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.Port79_19
/-!
# Lower equation in the native five-variable chart

All labels use a single seed exception and a single lower product.
The degree, index, separant, and open graph refer to the original row.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial
open Koala6978.Jet4.AlgGeo (cycleWeight)

def Rmax91 (b j:ℕ) := if 7≤j ∧ (j≤b ∨ (b=11 ∧ j=12)) then R₉₁ b j else R₀ b j
def Zmax91 (b j:ℕ) := if b=20 ∧ j=11 then 21136 else if b=14 ∧ j=12 then 16624 else if b=18 ∧ j=11 then 18326 else if b=21 ∧ j=11 then 22541 else if b=22 ∧ j=11 then 23945 else if b=27 ∧ j=10 then 22074 else if b=16 ∧ j=12 then 20496 else if b=31 ∧ j=9 then 17580 else  «Z» b j

/-- Uniform cycle data for an explicitly chosen filtration. -/
structure FieldSizes91 {k:Type*} [Field k] (T:Slices k (Jets k 5))
    (F D d U:Jets k 5) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j):Prop where
  prime: (locus F D d).IsPrime
  minimal: (pairIdeal F D).IsMinimalPrime (locus F D d)
  graphHeight: (locus F D d).height = 2
  proper:U ∉ locus F D d
  graphSize:delta T (locus F D d) 3 ≤ Zmax91 b j
  sectionPrimes: ∀ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    P.height = 3 ∧ d ∉ P ∧ (tri F D U).IsMinimalPrime P ∧
      cycleWeight (sectionIdeal F D d U) P = cycleWeight (tri F D U) P
  sectionSize: (∑ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    (cycleWeight (tri F D U) P:ℝ) * delta T P 2) ≤ contactOrder87 * Rmax91 b j

theorem FieldSizes91.of_upper {k:Type*} [Field k] {T:Slices k (Jets k 5)}
    {F D d U:Jets k 5} {b j:ℕ} {hb:2 ≤ b} {hj:3 ≤ j}
    (h:MixedSizes F D d U hb hj)
    (hu:Upper T (locus F D d) 3 (Zmax91 b j))
    (hv:Upper T (sectionIdeal F D d U) 2 (contactOrder87 * Rmax91 b j)) :
    FieldSizes91 T F D d U hb hj:=by
  refine ⟨h.prime,h.minimal,h.graphHeight,h.proper,hu.delta_le,h.sectionPrimes,?_⟩
  let L:=sectionIdeal F D d U
  have hL:∀ P ∈ L.minimalPrimesFinset,L.IsMinimalPrime P:=
    fun _ h => Ideal.mem_minimalPrimesFinset.mp h
  refine le_trans (b:= ∑ P ∈ L.minimalPrimesFinset,(cycleWeight L P:ℝ) *
    delta T P 2) ?_ (prime_budget _ L _ hL hv)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro P hp
  rw [← (h.sectionPrimes P hp).2.2.2]

private theorem pair_price91 {k:Type*} [Field k] {b j:ℕ}
    (hb:2 ≤ b) (hj:3 ≤ j) (hj7:7≤j) (hjb:j≤b+1)
    {A:Jets k 4} (hA:up A ∈ five.box k ![b-2,j-6,0]) (hz:A≠0)
    {f a c:Jets k 4} (hf:Prime f) (hc:c∉Ideal.span {f})
    (hF:up f ∈ five.box k (firstCap b j))
    (hG:graphEq a c ∈ five.box k (graphCap b j))
    (hu:Upper (chartSlices k hb hj) (graphPrime f a c) 3 («Z» b j)) :
    Upper (chart91 A hb hj) (graphPrime f a c) 3 (Zmax91 b j):=by
  unfold Zmax91
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph91 _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph94 _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph96 _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph97 _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph99A _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph99B _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph99C _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩:=h
    exact Twisted.price_graph99D _ _ (Twisted.graph_pair_bound91 hb hj hj7 hjb hA hz hf hc hF hG)
  exact chart91_upper hA hu

end
end Koala6979.Proof04

namespace Koala6979.Solve14
noncomputable section
open P1 (K I)
open K1_13 (Geom extend PoleData Row atJet)
open K1_13_4 (trajectory)
open K1_13_6 (GenericField)
open Koala6978.Jet4 (jetPoint5 evalGeneric5 polyToGeneric_injective)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv atJet_liftRow cycleWeight)
open Proof04 (rowMap up mark3 mark5 slope deg idx chartSlices graphEq graphSection
  graphPrime sectionIdeal locus tri)
open Part23 (five four graphDirection pairIdeal Upper delta)
open Finset

abbrev Three:=Part23.Jets GenericField 3
abbrev Four:=Part23.Jets GenericField 4
abbrev Five:=Part23.Jets GenericField 5
abbrev Labels:=Finset K
abbrev Scalar:=K → Polynomial K
variable {Γ Δ E:Labels} {s:Scalar} {w:I → K}

theorem mark3_eq (S:Polynomial Geom) :
    mark3 S = RingHom.ker (MvPolynomial.eval (trajectory S)):=by
  have h: ((evalGeneric5 S).comp up).comp up = MvPolynomial.eval (trajectory S):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [up,evalGeneric5]
    · intro i
      simp [up,evalGeneric5,jetPoint5,trajectory,K1_13.jet]
  unfold mark3 mark5
  rw [RingHom.comap_ker,RingHom.comap_ker,h]

theorem jets_inj (hm:Part19.Messages6979 w Γ s) :
    Set.InjOn (fun a => jetPoint5 (extend (s a))) (Γ:Set K):=by
  intro a ha b hb h
  have h₀:=congrFun h (0:Fin 5)
  apply hm.extend_injective ha hb
  apply polyToGeneric_injective
  simpa only [jetPoint5,K1_13.jet,Fin.val_zero,Polynomial.hasseDeriv_zero'] using h₀

/-- The split into the exceptional factor and the padded resultant
is retained for consumers that use the two degree estimates separately. -/
structure Pair (Γ E:Labels) (s:Scalar) where
  r:Three
  h:Three
  nr:r ≠ 0
  nh:h ≠ 0
  rb:r.totalDegree ≤ largeMax99 regime87.tier
  rj:idx r ≤ largeIdx99 regime87.tier
  hb:h.totalDegree ≤ smallMax97 regime87.tier
  hj:idx h ≤ smallIdx97 regime87.tier
  contact: ∀ a ∈ Γ \ E,h ∉ mark3 (extend (s a)) → r ∈ mark3 (extend (s a)) ^ contactOrder87

def Pair.u (A:Pair Γ E s):=Proof04.lowerProduct A.r A.h

theorem Pair.wideB (A:Pair Γ E s):A.h.totalDegree ≤ 608:=
  A.hb.trans (by unfold smallMax97; split_ifs <;> decide)
theorem Pair.wideJ (A:Pair Γ E s):idx A.h ≤ 154:=
  A.hj.trans (by unfold smallIdx97; split_ifs <;> decide)

theorem Pair.sizes (A:Pair Γ E s) :
    A.u ≠ 0 ∧ A.u.totalDegree ≤ capTotal97 regime87.tier ∧ idx A.u ≤ capIndex97 regime87.tier:=
  Proof04.lower_product_bounds A.nr A.nh A.rb A.rj A.hb A.hj

theorem Pair.sharpen97 (A:Pair Γ E s):
    A.u.totalDegree ≤ capTotal97 regime87.tier ∧ idx A.u ≤ capIndex97 regime87.tier:=
  A.sizes.2

theorem Pair.sharp_index (A:Pair Γ E s):idx A.u ≤ 141162598:=
  A.sharpen97.2.trans (tier_bounds99 _).2.2.2

theorem Pair.order (A:Pair Γ E s) {a:K} (ha:a ∈ Γ \ E) :
    A.u ∈ mark3 (extend (s a)) ^ contactOrder87:=by
  unfold Pair.u Proof04.lowerProduct
  have hc:=A.contact a ha
  generalize (contactOrder87:ℕ) = n at hc ⊢
  exact Proof04.lower_product_order hc

def lifted (F:Row 4):=rowMap (liftRow F)
def derived (F:Row 4):=rowMap (totalDeriv F)
def openCoord (F:Row 4):=lifted (slope F)
def graph (F:Row 4):=locus (lifted F) (derived F) (openCoord F)
def sectionOf (F:Row 4) (u:Three):=
  sectionIdeal (lifted F) (derived F) (openCoord F) (up (up u))
def point (s:Scalar) (a:K):=mark5 (extend (s a))

theorem lifted_mem (F:Row 4) (s:Scalar) (a:K) :
    lifted F ∈ point s a ↔ atJet F (extend (s a)) = 0:=by
  unfold lifted point
  exact (Koala6978.Jet4.atJet_eq_zero_iff_evalGeneric5 (liftRow F) _).symm.trans
    (by rw [atJet_liftRow])

/-- Both the mark and the chosen prime lie on the separant open.
The mark order concerns the lower product and remains separate from
the cycle weight of the displayed minimal prime. -/
def Through (s:Scalar) (F:Row 4) (u:Three) (a:K):Prop:=
  graph F ≤ point s a ∧ openCoord F ∉ point s a ∧
    up (up u) ∈ point s a ^ contactOrder87 ∧
    ∃ P ∈ (sectionOf F u).minimalPrimesFinset,P ≤ point s a

theorem Pair.through_iff (A:Pair Γ E s) {F:Row 4} {a:K} (ha:a ∈ Γ \ E) :
    Through s F A.u a ↔
      atJet F (extend (s a)) = 0 ∧ atJet (slope F) (extend (s a)) ≠ 0:=by
  constructor
  · rintro ⟨hg,hd,_⟩
    refine ⟨(lifted_mem _ _ _).mp (hg ?_),mt (lifted_mem _ _ _).mpr hd⟩
    exact Proof04.le_sat _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rintro ⟨hf,hs⟩
  have hd:openCoord F ∉ point s a:=mt (lifted_mem _ _ _).mp hs
  have hp: (point s a).IsPrime:=RingHom.ker_isPrime _
  refine ⟨Proof04.sat_le hp hd ?_,hd,?_⟩
  swap
  ·
    unfold point sectionOf openCoord lifted derived
    have ho:=A.order ha
    have hn:1 ≤ (contactOrder87:ℕ):=by rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> omega
    generalize (contactOrder87:ℕ) = n at ho hn ⊢
    exact Proof04.marked_section hn hf hs ho
  rw [pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  refine ⟨(lifted_mem _ _ _).mpr hf,?_⟩
  exact (Koala6978.Jet4.atJet_eq_zero_iff_evalGeneric5 (totalDeriv F) _).mp
    (Koala6978.Jet4.AlgGeo.totalDeriv_atJet_eq_zero hf)


/-- The two differentiations lower the total weight by two and the index by six. -/
theorem twist91_weight (F:Row 4) :
    up (twist91 F) ∈ five.box GenericField ![deg (rowMap F)-2,idx (rowMap F)-6,0] := by
  classical
  unfold twist91
  split
  · rw [map_one]
    apply five.mem_box.mpr
    intro i
    change MvPolynomial.weightedTotalDegree _ (1:Five) ≤ _
    rw [← map_one (MvPolynomial.C:GenericField →+* Five),MvPolynomial.weightedTotalDegree_C]
    exact Nat.zero_le _
  apply five.mem_box.mpr
  rw [Proof04.deg_five]
  have hw (w:Fin 4 → ℕ) :
      MvPolynomial.weightedTotalDegree w (second91 F) ≤
        MvPolynomial.weightedTotalDegree w (rowMap F) - w 3 - w 3 := by
    rw [second91,Proof04.rowMap_wt,Proof04.rowMap_wt]
    exact (MvPolynomial.weightedTotalDegree_pderiv_le_sub _ _ _).trans
      (Nat.sub_le_sub_right (MvPolynomial.weightedTotalDegree_pderiv_le_sub _ _ _) _)
  have ht:=hw 1
  have hj:=hw Fin.val
  change _ ≤ _ - 1 - 1 at ht
  change _ ≤ _ - 3 - 3 at hj
  intro i
  fin_cases i
  · change deg (second91 F)≤deg (rowMap F)-2
    exact ht.trans (by unfold deg;omega)
  · change idx (second91 F)≤ idx (rowMap F)-6
    exact hj.trans (by unfold idx;omega)
  exact le_rfl

theorem graph_vanish91 (F:Row 4) : vanish91 F ≤ graph F := by
  exact le_trans le_sup_right (Proof04.le_sat _ _)
theorem section_vanish91 (F:Row 4) (u:Three) : vanish91 F ≤ sectionOf F u := by
  exact le_trans (le_trans le_sup_right le_sup_left) (Proof04.le_sat _ _)

/-- The filtration bounds include the full graph and lower divisor
before passing to the sums of local lengths. -/
structure Geometry (F:Row 4) (u:Three) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j):Prop where
  sizes:Proof04.FieldSizes91 (field91 F hb hj) (lifted F) (derived F) (openCoord F) (up (up u)) hb hj
  graphUpper:Upper (field91 F hb hj) (graph F) 3 (Proof04.Zmax91 b j)
  lowerUpper:Upper (field91 F hb hj) (sectionOf F u) 2 (contactOrder87 * Proof04.Rmax91 b j)

theorem Pair.geometry (A:Pair Γ E s) {F:Row 4} {q:Four}
    (hf:Irreducible F) (ht:0 < F.degreeOf 3)
    (hq:q ≠ 0) (hdvd:rowMap F ∣ q) (hbox:Part27.Fits 32160 13920 4320 q)
    (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) :
    Geometry F A.u hb hj:=by
  have ht' :0 < (rowMap F).degreeOf 3:=by rw [Proof04.rowMap_deg]; exact ht
  obtain ⟨_,hj',hcap,_,hp⟩:=Proof04.factor_range ht' hq hdvd hbox
  rw [Proof04.rowMap_deg] at hp
  have prime:=Proof04.rowMap_prime hf ht
  have slope' :=Proof04.slope_proper (n:=3) hf ht hp (by decide)
  have flow:=Proof04.flow_five (f:=F) (by omega) hj
  obtain ⟨hn,hb',hi⟩:=A.sizes
  have proper:up A.u ∉ Ideal.span {rowMap F}:=by
    intro hx
    have h:=MvPolynomial.weightedTotalDegree_le_of_dvd
      (Pi.single (Fin.last 3) 1:Fin 4 → ℕ)
      (Ideal.mem_span_singleton.mp hx) (Proof04.up_ne hn)
    rw [MvPolynomial.weightedTotalDegree_piSingle,MvPolynomial.weightedTotalDegree_piSingle,
      Proof04.deg_up] at h
    exact ht'.not_ge h
  have phys:=Proof04.physical_sizes hf ht hb hq hdvd hbox hn hb' hi
  suffices hu:Upper (field91 F hb hj) (graph F) 3
      (Proof04.Zmax91 (deg (rowMap F)) (idx (rowMap F))) ∧
      Upper (field91 F hb hj) (sectionOf F A.u) 2
        (contactOrder87 * Proof04.Rmax91 (deg (rowMap F)) (idx (rowMap F))) by
    exact ⟨Proof04.FieldSizes91.of_upper phys hu.1 hu.2,hu.1,hu.2⟩
  suffices hu:Upper (target91 F hb hj) (graph F) 3
      (Proof04.Zmax91 (deg (rowMap F)) (idx (rowMap F))) ∧
      Upper (target91 F hb hj) (sectionOf F A.u) 2
        (contactOrder87 * Proof04.Rmax91 (deg (rowMap F)) (idx (rowMap F))) by
    exact ⟨trim_upper91 (graph_vanish91 F) hu.1,trim_upper91 (section_vanish91 F A.u) hu.2⟩
  unfold graph sectionOf openCoord lifted derived
  rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
  have hF:=five.mem_box.mpr (Proof04.deg_five (rowMap F)).le
  have hG:=(Proof04.graph_pair prime slope' hb hj flow).2
  unfold target91
  split
  · rename_i h
    obtain ⟨hj7,hjb,_,_⟩:=h
    have hA:=twist91_weight F
    constructor
    · exact Proof04.pair_price91 hb hj hj7 (by omega) hA (twist91_ne F) prime slope' hF flow hG
    · have h:=Proof04.Twisted.graph_triple_upper91 hb hj hj7 hjb hA (twist91_ne F)
        (by omega) prime slope' proper hF flow (Proof04.twist_box97 A.sharpen97.1 A.sharpen97.2)
      rw [Proof04.Rmax91,ite_eq_left ⟨hj7,hjb⟩]
      intro a ha
      exact (h a ha).trans_eq (by unfold Proof04.R₉₁; rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> norm_num <;> ring)
  · rename_i h
    have hx:¬(7≤ idx (rowMap F) ∧ (idx (rowMap F)≤deg (rowMap F) ∨ (deg (rowMap F)=11 ∧ idx (rowMap F)=12))) :=
      fun w => h ⟨w.1,w.2,rfl,rfl⟩
    have hy:¬(deg (rowMap F)=20 ∧ idx (rowMap F)=11) :=by omega
    have hy':¬(deg (rowMap F)=14 ∧ idx (rowMap F)=12) :=by omega
    have hy'':¬(deg (rowMap F)=18 ∧ idx (rowMap F)=11) :=by omega
    have hy3:¬(deg (rowMap F)=21 ∧ idx (rowMap F)=11) :=by omega
    have hy4:¬(deg (rowMap F)=22 ∧ idx (rowMap F)=11) :=by omega
    have hy5:¬(deg (rowMap F)=27 ∧ idx (rowMap F)=10) :=by omega
    have hy6:¬(deg (rowMap F)=16 ∧ idx (rowMap F)=12) :=by omega
    have hy7:¬(deg (rowMap F)=31 ∧ idx (rowMap F)=9) :=by omega
    rw [Proof04.Rmax91,ite_eq_right hx,Proof04.Zmax91,ite_eq_right hy,ite_eq_right hy',ite_eq_right hy'',ite_eq_right hy3,ite_eq_right hy4,ite_eq_right hy5,ite_eq_right hy6,ite_eq_right hy7]
    refine ⟨hG,?_⟩
    have h:=Proof04.graph_triple_upper hb hj hj' (by omega) prime slope' proper
      hF flow (Proof04.lower_box hb' hi)
    intro a ha
    exact (h a ha).trans_eq (by unfold Proof04.R₀; rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> norm_num <;> ring)

end
end Koala6979.Solve14

