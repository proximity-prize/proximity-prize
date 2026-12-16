import ProximityPrize.SubmissionLower.Proof04Sizes
import ProximityPrize.SubmissionLower.Link09Pole

/-!
# Mixed sizes on the low chart (allocation 01, §§7–8)

The graph equations are the image of the original row and its total
derivative. The bound on the section counts local lengths of the actual
three equations. Saturation selects which minimal primes to sum over.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

/-- A priced regime records whether the common equation has a top moving divisor. -/
class ContactRegime87 where
  tier : ℕ
  priced : Option Bool := none

def tier88 (b : ℕ) : ℕ :=
  if 21 ≤ b then 3 else if 17 ≤ b then 2 else if 13 ≤ b then 1 else if 9 ≤ b then 4 else 0

def newContactOrder87 (tier : ℕ) : ℕ :=
  if tier = 4 then 10804 else if tier = 3 then 12364 else if tier = 2 then 12116
  else if tier = 1 then 11421 else 8728

def contactOrder87 [c : ContactRegime87] : ℕ :=
  if c.priced.isSome then newContactOrder87 c.tier
  else if c.tier = 4 then 11017 else if c.tier = 3 then 12600 else if c.tier = 2 then 12363
  else if c.tier = 1 then 11648 else 8949

theorem contactOrder87_cases [c : ContactRegime87] :
    contactOrder87 = 8949 ∨ contactOrder87 = 11648 ∨ contactOrder87 = 12363 ∨
    contactOrder87 = 12600 ∨ contactOrder87 = 11017 ∨ contactOrder87 = 8728 ∨
    contactOrder87 = 11421 ∨ contactOrder87 = 12116 ∨ contactOrder87 = 12364 ∨
    contactOrder87 = 10804 := by
  unfold contactOrder87 newContactOrder87
  split_ifs <;> simp

def pricedRegime87 (b : ℕ) (top : Bool) : ContactRegime87 :=
  {tier := tier88 b, priced := some top}

def sectionPower87 [c : ContactRegime87] (j : ℕ) : ℕ :=
  match c.priced with
  | none => 29447501
  | some top => (56350000 + contactOrder87 * Low6969Fat.commonIndexAt c.tier j top + 1) / 2

def sectionExtra87 [c : ContactRegime87] (b j : ℕ) : ℕ :=
  match c.priced with
  | none => 144458876
  | some top =>
    166649800 + contactOrder87 * Low6969Fat.commonTotalAt c.tier b j top - sectionPower87 j

variable [regime87 : ContactRegime87]

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial
open K1_13 (Geom Row atJet)
open Koala6978.Jet4 (evalGeneric5 atJet_eq_zero_iff_evalGeneric5)
open Koala6978.Jet4.AlgGeo (cycleWeight totalDeriv liftRow atJet_liftRow totalDeriv_atJet_eq_zero)

def «Z» (b j:ℕ):=pol5 (graphDirection b j) (firstCap b j) (graphCap b j)
def R₀At (b j:ℕ) (cap : Caps 3) :=
  pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) cap / contactOrder87

def R₀ (b j:ℕ) :=
  pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap / contactOrder87

def sectionCap (b j : ℕ) := lo (sectionPower87 j) (sectionExtra87 b j)

theorem section_price (b j : ℕ) (cap : Caps 3) :
    pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) cap =
      contactOrder87 * R₀At b j cap := by
  unfold R₀At
  rcases contactOrder87_cases with h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> norm_num <;> ring

variable {k:Type*} [Field k]

def chartSlices (k:Type*) [Field k] {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j):=
  five.along k (graphDirection b j) (graphDirection_pos hb hj)

/-- All minimal primes of the pair are included before restricting to
the graph open. The second conclusion is for the single graph prime. -/
theorem graph_pair {f a c:Jets k 4} (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (hb:2 ≤ deg f) (hj:3 ≤ idx f)
    (hg:graphEq a c ∈ five.box k (graphCap (deg f) (idx f))) :
    let I:=pairIdeal (up f) (graphEq a c)
    (∑ P ∈ I.minimalPrimesFinset,(cycleWeight I P:ℝ) *
      delta (chartSlices k hb hj) P 3) ≤ «Z» (deg f) (idx f) ∧
    Upper (chartSlices k hb hj) (graphPrime f a c) 3 («Z» (deg f) (idx f)):=by
  have hn:=proper_graph a hc
  have hu:=up_prime hf
  have hgn:graphEq a c ≠ 0:=fun e => hn (e.symm ▸ (Ideal.span {up f}).zero_mem)
  have hv:Feasible (graphDirection (deg f) (idx f)):=by change 1 ≤ deg f - 1; omega
  have h₁:Feasible (firstCap (deg f) (idx f)):=Nat.zero_le _
  have h₂:Feasible (graphCap (deg f) (idx f)):=by change 1 ≤ deg f; omega
  have h:=pair_upper_explicit five (d:=3) rfl (graphDirection_pos hb hj)
    hu.ne_zero hgn (deg_five f) hg
    (RegularMod.of_prime ((Ideal.span_singleton_prime hu.ne_zero).mpr hu) hn)
    (polar_five hv h₁ h₂)
  exact ⟨prime_budget _ _ _ (fun _ hP => Ideal.mem_minimalPrimesFinset.mp hP) h,
    h.of_le (le_sat _ _)⟩

/-- The ideal of the graph and the ideal of its lower section, expressed
in terms of the unmodified equations F and D. -/
def locus (F D d:Jets k 5):=sat d (pairIdeal F D)
def sectionIdeal (F D d U:Jets k 5):=sat d (tri F D U)

structure MixedSizes (F D d U:Jets k 5) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j) (cap : Caps 3 := lowerCap):Prop where
  prime: (locus F D d).IsPrime
  minimal: (pairIdeal F D).IsMinimalPrime (locus F D d)
  graphHeight: (locus F D d).height = 2
  proper:U ∉ locus F D d
  graphSize:delta (chartSlices k hb hj) (locus F D d) 3 ≤ «Z» b j
  sectionPrimes: ∀ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    P.height = 3 ∧ d ∉ P ∧ (tri F D U).IsMinimalPrime P ∧
      cycleWeight (sectionIdeal F D d U) P = cycleWeight (tri F D U) P
  sectionSize: (∑ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,
    (cycleWeight (tri F D U) P:ℝ) * delta (chartSlices k hb hj) P 2) ≤ contactOrder87 * R₀At b j cap

/-- A lower polynomial in the first three jets cuts properly by its
nonvanishing and by the positive fourth-jet degree of the first row. -/
theorem graph_sizes_at {power extra : ℕ} {f a c:Jets k 4} {u:Jets k 3}
    (hf:Prime f) (ht:0 < f.degreeOf 3) (hc:c ∉ Ideal.span {f})
    (hb:2 ≤ deg f) (hb' :deg f ≤ extra)
    (hg:graphEq a c ∈ five.box k (graphCap (deg f) (idx f)))
    (hu:u ≠ 0) (hd:u.totalDegree ≤ power+extra)
    (hi:weightedTotalDegree Fin.val u ≤ 2*power) :
    MixedSizes (up f) (graphEq a c) (up c) (up (up u)) hb (support_range ht).1 (lo power extra):=by
  obtain ⟨hj,hj'⟩:=support_range ht
  have hcut:up u ∉ Ideal.span {f}:=by
    intro hm
    have he:=weightedTotalDegree_le_of_dvd (Pi.single (Fin.last 3) 1:Fin 4 → ℕ)
      (Ideal.mem_span_singleton.mp hm) (up_ne hu)
    rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,deg_up] at he
    exact ht.not_ge he
  have hjoint:=graph_triple_at hb hj hj' hb' hf hc hcut
    (five.mem_box.mpr (deg_five f).le) hg (lower_box_at hd hi)
  let T:=graphSection f a c (up u)
  have hT: ∀ P ∈ T.minimalPrimesFinset,T.IsMinimalPrime P:=
    fun _ h => Ideal.mem_minimalPrimesFinset.mp h
  have hP:=fun P h => section_height a hf hc hcut (hT P h)
  refine ⟨graph_prime a hf hc,graph_minimal a hf hc,graph_height a hf hc,
    mt (graph_up a (up u) hf hc).mp hcut,(graph_pair hf hc hb hj hg).2.delta_le,hP,?_⟩
  refine le_trans (b:= ∑ P ∈ T.minimalPrimesFinset,(cycleWeight T P:ℝ) *
    delta (chartSlices k hb hj) P 2) ?_ ?_
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro P hp
    rw [← (hP P hp).2.2.2]
  · refine (prime_budget _ T _ hT hjoint).trans (le_of_eq ?_)
    exact section_price _ _ _

theorem graph_sizes {f a c:Jets k 4} {u:Jets k 3}
    (hf:Prime f) (ht:0 < f.degreeOf 3) (hc:c ∉ Ideal.span {f})
    (hb:2 ≤ deg f) (hb' :deg f ≤ 144458876)
    (hg:graphEq a c ∈ five.box k (graphCap (deg f) (idx f)))
    (hu:u ≠ 0) (hd:u.totalDegree ≤ 173906377)
    (hi:weightedTotalDegree Fin.val u ≤ 58895002) :
    MixedSizes (up f) (graphEq a c) (up c) (up (up u)) hb (support_range ht).1:=
  graph_sizes_at (power:=29447501) (extra:=144458876) hf ht hc hb hb' hg hu hd hi

/-- The native graph of a physical factor. All cap equalities, the
separant test, the regularity of powers and the comparison family have
been discharged here. A bank multiple supplies the upper degree bounds. -/
theorem physical_sizes_at {power extra : ℕ} {f:Row 4} {q:Jets K 4} {u:Jets K 3}
    (hf:Irreducible f) (ht:0 < f.degreeOf 3)
    (hb:2 ≤ deg (rowMap f)) (hx : deg (rowMap f) ≤ extra) (hq:q ≠ 0) (hdvd:rowMap f ∣ q)
    (hbox:Part27.Fits 32160 13920 4320 q)
    (hu:u ≠ 0) (hd:u.totalDegree ≤ power+extra)
    (hi:weightedTotalDegree Fin.val u ≤ 2*power) :
    MixedSizes (rowMap (liftRow f)) (rowMap (totalDeriv f)) (rowMap (liftRow (slope f)))
      (up (up u)) hb (support_range (f:=rowMap f) (by rw [rowMap_deg]; exact ht)).1 (lo power extra):=by
  have ht' :0 < (rowMap f).degreeOf 3:=by rw [rowMap_deg]; exact ht
  obtain ⟨hj,_,hcap,_,hp⟩:=factor_range ht' hq hdvd hbox
  rw [rowMap_deg] at hp
  rw [rowMap_lift,rowMap_lift,flow_eq]
  exact graph_sizes_at (rowMap_prime hf ht) ht' (slope_proper (n:=3) hf ht hp (by decide))
    hb hx (flow_five (by omega) hj) hu hd hi

theorem physical_sizes {f:Row 4} {q:Jets K 4} {u:Jets K 3}
    (hf:Irreducible f) (ht:0 < f.degreeOf 3)
    (hb:2 ≤ deg (rowMap f)) (hq:q ≠ 0) (hdvd:rowMap f ∣ q)
    (hbox:Part27.Fits 32160 13920 4320 q)
    (hu:u ≠ 0) (hd:u.totalDegree ≤ 173906377)
    (hi:weightedTotalDegree Fin.val u ≤ 58895002) :
    MixedSizes (rowMap (liftRow f)) (rowMap (totalDeriv f)) (rowMap (liftRow (slope f)))
      (up (up u)) hb (support_range (f:=rowMap f) (by rw [rowMap_deg]; exact ht)).1:=by
  have ht' : 0 < (rowMap f).degreeOf 3 := by rw [rowMap_deg]; exact ht
  obtain ⟨_,_,hcap,_,_⟩ := factor_range ht' hq hdvd hbox
  exact physical_sizes_at (power:=29447501) (extra:=144458876) hf ht hb (by omega)
    hq hdvd hbox hu hd hi

/-- Pair in the four-variable graph of a three-variable lower factor. -/
theorem lower_graph {f:Row 3} (hf:Irreducible f) (ht:0 < f.degreeOf 2)
    (hp:f.degreeOf 2 < K1.p) (hb:0 < deg (rowMap f)) (hj:2 ≤ idx (rowMap f)) :
    let b:=deg (rowMap f)
    let j:=idx (rowMap f)
    let v:Caps 2:= ![b,j]
    let hv: ∀ i,0 < v i:=by
      intro i
      fin_cases i
      · exact hb
      · exact lt_of_lt_of_le (by decide:0 < 2) hj
    let I:=pairIdeal (rowMap (liftRow f)) (rowMap (totalDeriv f))
    (∀ P ∈ I.minimalPrimesFinset,P.height = 2) ∧
    ∑ P ∈ I.minimalPrimesFinset,(cycleWeight I P:ℝ) *
      delta (four.along K v hv) P 2 ≤ pol4 v ![b,j] ![b,j+1]:=by
  let b:=deg (rowMap f)
  let j:=idx (rowMap f)
  have hv: ∀ i,0 < (![b,j]:Caps 2) i:=by
    intro i
    fin_cases i
    · exact hb
    · exact lt_of_lt_of_le (by decide:0 < 2) hj
  have he:rowMap (totalDeriv f) ∉ Ideal.span {rowMap (liftRow f)}:=by
    rw [rowMap_lift,flow_eq]
    exact proper_graph _ (slope_proper (n:=2) hf ht hp (by decide))
  have ha:rowMap (totalDeriv f) ∈ four.box K ![b,j+1]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact flow_bound 1 b 0 (by simp) (fun _ => hb) f (rowMap_wt f 1).symm.le
    · exact flow_bound Fin.val j 1 (fun _ => le_rfl)
        (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) f (rowMap_wt f Fin.val).symm.le
  have hx:Prime (rowMap (liftRow f)):=by
    rw [rowMap_lift]
    exact up_prime (rowMap_prime hf ht)
  have h₁:deg (rowMap (liftRow f)) = b:=by
    rw [rowMap_lift]
    exact wt_up _ _
  have h₂:idx (rowMap (liftRow f)) = j:=by
    rw [rowMap_lift]
    exact wt_up _ _
  have h:=four_budget hv hx he ha (pairIdeal _ _).minimalPrimesFinset
    (fun _ hP => Ideal.mem_minimalPrimesFinset.mp hP)
  rw [h₁,h₂] at h
  exact h

def mark5 (S:Polynomial Geom):=RingHom.ker (evalGeneric5 S)
def mark3 (S:Polynomial Geom):Ideal (Jets K 3):= ((mark5 S).comap up).comap up

theorem lift_order {u:Jets K 3} {S:Polynomial Geom} {r:ℕ}
    (h:u ∈ mark3 S ^ r):up (up u) ∈ mark5 S ^ r:=by
  have e:=Ideal.mem_map_of_mem up (Ideal.mem_map_of_mem up h)
  rw [Ideal.map_pow,Ideal.map_pow] at e
  refine Ideal.pow_right_mono ?_ _ e
  rw [Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap]
  exact le_rfl

/-- The point order is preserved separately from the cycle length.
The resulting prime belongs to the very finset used in sectionSize. -/
theorem marked_section {n:ℕ} (hn:1 ≤ n) {f:Row 4} {u:Jets K 3} {S:Polynomial Geom}
    (hf:atJet f S = 0) (hs:atJet (slope f) S ≠ 0)
    (hu:u ∈ mark3 S ^ n) :
    up (up u) ∈ mark5 S ^ n ∧
    ∃ P ∈ (sectionIdeal (rowMap (liftRow f)) (rowMap (totalDeriv f))
      (rowMap (liftRow (slope f))) (up (up u))).minimalPrimesFinset,P ≤ mark5 S:=by
  have h:=lift_order (u:=u) (S:=S) (r:=n) hu
  have hm (g:Row 5):rowMap g ∈ mark5 S ↔ atJet g S = 0:=
    (atJet_eq_zero_iff_evalGeneric5 g S).symm
  letI: (mark5 S).IsPrime:=RingHom.ker_isPrime _
  have hd:rowMap (liftRow (slope f)) ∉ mark5 S:=by
    rw [hm,atJet_liftRow]
    exact hs
  have he:tri (rowMap (liftRow f)) (rowMap (totalDeriv f)) (up (up u)) ≤ mark5 S:=by
    simp only [tri,pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    refine ⟨⟨(hm _).mpr (by rw [atJet_liftRow,hf]),(hm _).mpr (totalDeriv_atJet_eq_zero hf)⟩,?_⟩
    have h' :up (up u) ∈ mark5 S ^ 1:=Ideal.pow_le_pow_right hn h
    simpa only [pow_one] using h'
  obtain ⟨P,hP,hsub⟩:=Ideal.exists_minimalPrimes_le (sat_le (inferInstance: (mark5 S).IsPrime) hd he)
  exact ⟨h,P,Ideal.mem_minimalPrimesFinset.mpr hP,hsub⟩


/-- Product used after the two lower banks. -/
def lowerProduct (r h:Jets k 3):=r * h ^ contactOrder87

theorem lower_product_bounds {r h:Jets k 3}
    (hr:r ≠ 0) (hh:h ≠ 0) (hrb:r.totalDegree ≤ 168211177)
    (hrj:idx r ≤ 56879000) (hhb:h.totalDegree ≤ 452) (hhj:idx h ≤ 160) :
    lowerProduct r h ≠ 0 ∧ (lowerProduct r h).totalDegree ≤ 173906377 ∧
    idx (lowerProduct r h) ≤ 58895002:=by
  unfold lowerProduct
  refine ⟨mul_ne_zero hr (pow_ne_zero _ hh),?_,?_⟩
  · refine (totalDegree_mul _ _).trans ((Nat.add_le_add hrb
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hhb))).trans ?_)
    rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> decide
  · refine (weightedTotalDegree_mul_le Fin.val _ _).trans ((Nat.add_le_add hrj
      ((weightedTotalDegree_pow_le Fin.val h contactOrder87).trans (Nat.mul_le_mul_left _ hhj))).trans ?_)
    rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> decide

theorem lower_product_order {n:ℕ} {r h:Jets k 3} {M:Ideal (Jets k 3)}
    (hres:h ∉ M → r ∈ M ^ n):r * h ^ n ∈ M ^ n:=by
  by_cases he:h ∈ M
  · exact (M ^ n).mul_mem_left _ (Ideal.pow_mem_pow he n)
  · exact (M ^ n).mul_mem_right _ (hres he)

theorem lower_at_marks {n:ℕ} (hn:1 ≤ n) {f:Row 4} {r h:Jets K 3}
    (S:Polynomial Geom) (hf:atJet f S = 0) (hs:atJet (slope f) S ≠ 0)
    (hres:h ∉ mark3 S → r ∈ mark3 S ^ n) :
    up (up (r * h ^ n)) ∈ mark5 S ^ n ∧
    ∃ P ∈ (sectionIdeal (rowMap (liftRow f)) (rowMap (totalDeriv f))
      (rowMap (liftRow (slope f))) (up (up (r * h ^ n)))).minimalPrimesFinset,P ≤ mark5 S:=
  marked_section hn hf hs (lower_product_order hres)

/-- Simultaneous graph estimate and incidence on the support of its
length-weighted section. No bounds on the cap of the product or its
order are requested from the caller. -/
theorem low_intersection {f:Row 4} {q:Jets K 4} {r h:Jets K 3}
    (hf:Irreducible f) (ht:0 < f.degreeOf 3) (hb:2 ≤ deg (rowMap f))
    (hq:q ≠ 0) (hdvd:rowMap f ∣ q) (hbox:Part27.Fits 32160 13920 4320 q)
    (hr:r ≠ 0) (hh:h ≠ 0) (hrb:r.totalDegree ≤ 168211177)
    (hrj:idx r ≤ 56879000) (hhb:h.totalDegree ≤ 452) (hhj:idx h ≤ 160) :
    ∀ n:ℕ,n = contactOrder87 →
    let F:=rowMap (liftRow f)
    let D:=rowMap (totalDeriv f)
    let d:=rowMap (liftRow (slope f))
    let U:=up (up (r * h ^ n))
    MixedSizes F D d U hb (support_range (f:=rowMap f) (by rw [rowMap_deg]; exact ht)).1 ∧
    ∀ S:Polynomial Geom,atJet f S = 0 → atJet (slope f) S ≠ 0 →
      (h ∉ mark3 S → r ∈ mark3 S ^ n) →
      U ∈ mark5 S ^ n ∧
      ∃ P ∈ (sectionIdeal F D d U).minimalPrimesFinset,P ≤ mark5 S:=by
  obtain ⟨hu,hd,hi⟩:=lower_product_bounds hr hh hrb hrj hhb hhj
  intro n hn
  have e:lowerProduct r h = r * h ^ n:=by rw [hn]; rfl
  rw [e] at hu hd hi
  refine ⟨physical_sizes hf ht hb hq hdvd hbox hu hd hi,?_⟩
  exact lower_at_marks (f:=f) (r:=r) (h:=h) (n:=n) (by rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 <;> omega)

section Generic
/-! Factors may already be in the coefficient field, without a chosen
primitive row lift. The support argument works for every choice of
coefficient derivative. -/

def coefficientPart (δ:k → k) (f:Jets k 4):=
  ∑ m ∈ f.support,monomial m (δ (f.coeff m))

def genericPart (δ:k → k) (f:Jets k 4):=
  coefficientPart δ f + ∑ i:Fin 3,
    C ((i.val + 1:ℕ):k) * pderiv i.castSucc f * MvPolynomial.X i.succ

def genericSlope (f:Jets k 4):=C (4:k) * pderiv 3 f

def genericFlow (δ:k → k) (f:Jets k 4):=
  up (coefficientPart δ f) + ∑ i:Fin 4,
    up (C ((i.val + 1:ℕ):k) * pderiv i f) * MvPolynomial.X i.succ

theorem generic_eq (δ:k → k) (f:Jets k 4) :
    genericFlow δ f = graphEq (genericPart δ f) (genericSlope f):=by
  rw [genericFlow,Fin.sum_univ_castSucc,← add_assoc,graphEq,genericPart,map_add,map_sum]
  have e (i:Fin 3):up (C ((i.val + 1:ℕ):k) * pderiv i.castSucc f * MvPolynomial.X i.succ) =
      up (C ((i.castSucc.val + 1:ℕ):k) * pderiv i.castSucc f) * MvPolynomial.X i.castSucc.succ:=by
    rw [map_mul]
    exact congrArg (fun v => up (C ((i.val+1:ℕ):k) * pderiv i.castSucc f) * v)
      (rename_X Fin.castSucc i.succ)
  simp only [e,genericSlope,Fin.val_last,Nat.cast_ofNat] <;> rfl

private theorem generic_bound (δ:k → k) (f:Jets k 4) (w:Fin 5 → ℕ)
    (d u:ℕ) (shift: ∀ i:Fin 4,w i.succ ≤ w i.castSucc + u)
    (cost: ∀ i:Fin 4,w i.castSucc ≤ d)
    (h:weightedTotalDegree (w ∘ Fin.castSucc) f ≤ d) :
    weightedTotalDegree w (genericFlow δ f) ≤ d + u:=by
  have hc: (coefficientPart δ f).support ⊆ f.support:=by
    intro m hm
    by_contra he
    apply mem_support_iff.mp hm
    rw [coefficientPart,coeff_sum]
    refine Finset.sum_eq_zero fun e he' => ?_
    rw [coeff_monomial,if_neg (show e ≠ m from fun eq => he (eq ▸ he'))]
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold genericFlow
  apply Submodule.add_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [wt_up]
    exact (Finset.sup_mono hc).trans (h.trans (Nat.le_add_right _ _))
  apply Submodule.sum_mem
  intro i _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  rw [wt_up]
  refine (Nat.add_le_add (weightedTotalDegree_mul_le _ _ _) le_rfl).trans ?_
  rw [weightedTotalDegree_C,zero_add]
  have hx:weightedTotalDegree w (MvPolynomial.X i.succ:Jets k 5) ≤ w i.succ:=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ le_rfl)
  have hp:weightedTotalDegree (w ∘ Fin.castSucc) (pderiv i f) ≤ d - w i.castSucc:=
    (weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right h _)
  have hs:=shift i
  have hi:=cost i
  omega

theorem generic_box (δ:k → k) {f:Jets k 4}
    (hb:2 ≤ deg f) (hj:3 ≤ idx f) :
    genericFlow δ f ∈ five.box k (graphCap (deg f) (idx f)):=by
  apply five.mem_box.mpr
  intro i
  fin_cases i
  · exact generic_bound δ f 1 (deg f) 0 (by simp) (fun _ => show 1 ≤ deg f by omega) le_rfl
  · exact generic_bound δ f Fin.val (idx f) 1 (fun _ => le_rfl)
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) le_rfl
  · let w:Fin 5 → ℕ:=Pi.single 4 1
    have hw:w ∘ Fin.castSucc = (0:Fin 4 → ℕ):=by
      funext i
      have hi:i.castSucc ≠ (4:Fin 5):=Fin.castSucc_ne_last i
      simp [w,hi]
    exact generic_bound δ f w 0 1 (by intro i; fin_cases i <;> simp [w,Pi.single_apply])
      (fun i => (congrFun hw i).le) (by
        rw [hw]
        simp [weightedTotalDegree,Finsupp.weight_apply])

theorem native_sizes [CharP k K1.p] (δ:k → k) {f q:Jets k 4} {u:Jets k 3}
    (hf:Irreducible f) (ht:0 < f.degreeOf 3) (hb:2 ≤ deg f)
    (hq:q ≠ 0) (hdvd:f ∣ q) (hbox:Part27.Fits 32160 13920 4320 q)
    (hu:u ≠ 0) (hd:u.totalDegree ≤ 173906377) (hi:idx u ≤ 58895002) :
    MixedSizes (up f) (genericFlow δ f) (up (genericSlope f)) (up (up u))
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
  exact graph_sizes hf.prime ht hs hb (by omega) hg hu hd hi

end Generic


end
end Koala6979.Proof04
