import ProximityPrize.SubmissionLower.Twist91Upper
import ProximityPrize.SubmissionLower.Proof04

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
variable [regime87 : ContactRegime87]

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial
open K1_13 (Geom Row atJet)
open Koala6978.Jet4 (evalGeneric5 atJet_eq_zero_iff_evalGeneric5)
open Koala6978.Jet4.AlgGeo (cycleWeight totalDeriv liftRow atJet_liftRow totalDeriv_atJet_eq_zero)

def R₉₁ (b j:ℕ) :=
  (pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) twistCap97 - correction b j)
  / contactOrder87

variable {k:Type*} [Field k]
theorem chart91_upper {A:Jets k 4} {b j d:ℕ} {hb:2≤b} {hj:3≤j}
    {I:Ideal (Jets k 5)} {z:ℝ} (hA:up A ∈ five.box k ![b-2,j-6,0])
    (hu:Upper (chartSlices k hb hj) I d z):Upper (chart91 A hb hj) I d z:=by
  rintro a ⟨ha,c,hc⟩
  apply hu a
  refine ⟨ha,c,fun n=> (hc n).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply sliceRank_mono
  rw [chart91_eq A hb hj hA]
  exact Twisted.space_sub (show up A∈five.box k (Twisted.box91 (Twisted.step b j)) from hA)
    (by simp [graphDirection])

structure MixedSizes91 (A:Jets k 4) (F D d U:Jets k 5) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j):Prop where
  prime: (locus F D d).IsPrime
  minimal: (pairIdeal F D).IsMinimalPrime (locus F D d)
  graphHeight: (locus F D d).height = 2
  proper:U ∉ locus F D d
  graphSize:delta (chart91 A hb hj) (locus F D d) 3 ≤ «Z» b j
  sectionPrimes: ∀ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    P.height = 3 ∧ d ∉ P ∧ (tri F D U).IsMinimalPrime P ∧
      cycleWeight (sectionIdeal F D d U) P = cycleWeight (tri F D U) P
  sectionSize: (∑ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    (cycleWeight (tri F D U) P:ℝ) * delta (chart91 A hb hj) P 2) ≤ contactOrder87 * R₉₁ b j


theorem graph_sizes91 {f a c:Jets k 4} {u:Jets k 3}
    {A:Jets k 4} (hA:up A ∈ five.box k ![deg f-2,idx f-6,0]) (hz:A≠0)
    (hj7:7 ≤ idx f) (hjb:idx f≤deg f)
    (hf:Prime f) (ht:0 < f.degreeOf 3) (hc:c ∉ Ideal.span {f})
    (hb:2 ≤ deg f) (hb' :deg f ≤ 149208355)
    (hg:graphEq a c ∈ five.box k (graphCap (deg f) (idx f)))
    (hu:u ≠ 0) (hd:u.totalDegree ≤ capTotal97 regime87.tier)
    (hi:weightedTotalDegree Fin.val u ≤ capIndex97 regime87.tier) :
    MixedSizes91 A (up f) (graphEq a c) (up c) (up (up u)) hb (support_range ht).1:=by
  obtain ⟨hj,hj'⟩:=support_range ht
  have hcut:up u ∉ Ideal.span {f}:=by
    intro hm
    have he:=weightedTotalDegree_le_of_dvd (Pi.single (Fin.last 3) 1:Fin 4 → ℕ)
      (Ideal.mem_span_singleton.mp hm) (up_ne hu)
    rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,deg_up] at he
    exact ht.not_ge he
  have hjoint:=Twisted.graph_triple_upper91 hb hj hj7 (Or.inl hjb) hA hz hb' hf hc hcut
    (five.mem_box.mpr (deg_five f).le) hg (twist_box97 hd hi)
  let T:=graphSection f a c (up u)
  have hT: ∀ P ∈ T.minimalPrimesFinset,T.IsMinimalPrime P:=
    fun _ h => Ideal.mem_minimalPrimesFinset.mp h
  have hP:=fun P h => section_height a hf hc hcut (hT P h)
  refine ⟨graph_prime a hf hc,graph_minimal a hf hc,graph_height a hf hc,
    mt (graph_up a (up u) hf hc).mp hcut,(chart91_upper hA (graph_pair hf hc hb hj hg).2).delta_le,hP,?_⟩
  refine le_trans (b:= ∑ P ∈ T.minimalPrimesFinset,(cycleWeight T P:ℝ) *
    delta (chart91 A hb hj) P 2) ?_ ?_
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro P hp
    rw [← (hP P hp).2.2.2]
  · refine (prime_budget _ T _ hT hjoint).trans (le_of_eq ?_)
    unfold R₉₁
    rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> norm_num <;> ring

theorem native_sizes91 [CharP k K1.p] (δ:k → k) {f q:Jets k 4} {u:Jets k 3}
    {A:Jets k 4} (hA:up A ∈ five.box k ![deg f-2,idx f-6,0]) (hz:A≠0)
    (hj7:7 ≤ idx f) (hjb:idx f≤deg f)
    (hf:Irreducible f) (ht:0 < f.degreeOf 3) (hb:2 ≤ deg f)
    (hq:q ≠ 0) (hdvd:f ∣ q) (hbox:Part27.Fits 32160 13920 4320 q)
    (hu:u ≠ 0) (hd:u.totalDegree ≤ capTotal97 regime87.tier) (hi:idx u ≤ capIndex97 regime87.tier) :
    MixedSizes91 A (up f) (genericFlow δ f) (up (genericSlope f)) (up (up u))
      hb (support_range ht).1:=by
  obtain ⟨hj,_,hcap,_,hp⟩:=factor_range ht hq hdvd hbox
  have hn: (4:k) ≠ 0:=by
    have h: ((4:ℕ):k) ≠ 0:=fun e => (show 4 < K1.p by decide).not_ge
      (Nat.le_of_dvd (by decide:0 < 4) ((CharP.cast_eq_zero_iff k K1.p _).mp e))
    simpa only [Nat.cast_ofNat] using h
  have hs:genericSlope f ∉ Ideal.span {f}:=by
    intro he
    exact top_proper ht hp (((Ideal.span {f}).unit_mul_mem_iff_mem
      ((isUnit_iff_ne_zero.mpr hn).map C)).mp he)
  have hg:=generic_box δ hb hj
  rw [generic_eq] at hg ⊢
  exact graph_sizes91 hA hz hj7 hjb hf.prime ht hs hb (by omega) hg hu hd hi

theorem physical_sizes91 {f:Row 4} {q:Jets K 4} {u:Jets K 3}
    {A:Jets K 4} (hA:up A ∈ five.box K ![deg (rowMap f)-2,idx (rowMap f)-6,0]) (hz:A≠0)
    (hj7:7 ≤ idx (rowMap f)) (hjb:idx (rowMap f)≤deg (rowMap f))
    (hf:Irreducible f) (ht:0 < f.degreeOf 3)
    (hb:2 ≤ deg (rowMap f)) (hq:q ≠ 0) (hdvd:rowMap f ∣ q)
    (hbox:Part27.Fits 32160 13920 4320 q)
    (hu:u ≠ 0) (hd:u.totalDegree ≤ capTotal97 regime87.tier)
    (hi:weightedTotalDegree Fin.val u ≤ capIndex97 regime87.tier) :
    MixedSizes91 A (rowMap (liftRow f)) (rowMap (totalDeriv f)) (rowMap (liftRow (slope f)))
      (up (up u)) hb (support_range (f:=rowMap f) (by rw [rowMap_deg]; exact ht)).1:=by
  have ht' :0 < (rowMap f).degreeOf 3:=by rw [rowMap_deg]; exact ht
  obtain ⟨hj,_,hcap,_,hp⟩:=factor_range ht' hq hdvd hbox
  rw [rowMap_deg] at hp
  rw [rowMap_lift,rowMap_lift,flow_eq]
  exact graph_sizes91 hA hz hj7 hjb (rowMap_prime hf ht) ht' (slope_proper (n:=3) hf ht hp (by decide))
    hb (by omega) (flow_five (by omega) hj) hu hd hi


