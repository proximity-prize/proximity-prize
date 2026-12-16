import ProximityPrize.SubmissionLower.Link24Join
import ProximityPrize.SubmissionLower.Solve15Dimension
import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Critical02

/-! From local intersection orders to the site tests in Crit02.
The curve's set of labels includes every incident mark. The allocated
order may be zero even at some of those marks. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Sites87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row Geom shape atJet extend indexDegree)
open K1_13_6 (GenericField)
open Koala6978.Jet4.AlgGeo (totalDeriv totalDeriv_atJet_eq_zero cycleWeight)
open Join03 (Word Messages Surface Jets mark)
open Proof06 (point)
open Part19 (Messages6979)
open Part23 (four)
open Crit01 (Reads ray)
open MvPolynomial (pderiv weightedTotalDegree)
open scoped Classical BigOperators

local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Δ L:Finset K} {s:Messages} {P C:Surface}
  {b j t:ℕ} {F:Row 3}

/-- Site interpolation works for the differentiated row itself. Its
irreducible factors and their coefficient weights need not be chosen. -/
theorem Regular.read (h:Regular F) (hb:0 < b) (hj:2 ≤ j)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    Reads b j 1 s Δ:=by
  have box:=flow_shape hb hj db dj
  have hd:weightedTotalDegree 1 (totalDeriv F) ≤ b:=by
    rw [MvPolynomial.weightedTotalDegree_one]
    exact box.1
  have hi:weightedTotalDegree Fin.val (totalDeriv F) ≤ j+1:=by
    rw [← K1_13_1.indexDegree_eq]
    exact box.2.1
  exact (Crit01.graph_recurrence hb hj hd hi (h.linear hb hj db dj)).read (by decide) hb
    fun a ha => ⟨totalDeriv_atJet_eq_zero (here a ha),(regular_at F _).mpr (reg a ha)⟩

private theorem tests_of_reads (hm:Messages6979 w L s) (hb:0 < b) (hj:0 < j)
    (read:Reads b j t s L) (ne:L.Nonempty) (hp:C.IsPrime)
    (lt: ∀ a ∈ L,C < point s a) {n:K → ℕ}
    (ord: ∀ a ∈ L,0 < n a → Crit01.AtLeast C (point s a) (n a)) :
    Crit02.SiteTests (Crit02.plane hb hj) (point s) C w s L n t:=by
  let V:=Crit02.plane hb hj
  have values:=Crit01.values_of_reads (Crit01.positive hb hj) hm read (C:=C)
    (fun a ha => by rw [Crit02.prime_mark]; exact lt a ha)
  have from_box {A:Finset K} {p:ℕ} (sub:A ⊆ L) {y:Jets} (hy:y ∉ C)
      (box:y ∈ four.box GenericField (p • ray b j)) (hit: ∀ a ∈ A,y ∈ mark s a) :
      Crit02.Test V (point s) C A n p:=by
    refine ⟨y,hy,four.shift_box (v:=ray b j) box p le_rfl,?_⟩
    intro a ha
    have hy' :y ∈ point s a:=by rw [← Crit02.prime_mark]; exact hit a ha
    refine ⟨hy',?_⟩
    rcases Nat.eq_zero_or_pos (n a) with h | h
    · exact h.le.trans (Nat.zero_le _)
    exact ((ord a (sub ha) h).2 y hy hy').2
  constructor
  · intro small
    obtain ⟨y,hy,box,hit⟩:=values.1 (le_antisymm small (card_pos.mpr ne))
    exact from_box (p:=4) (Subset.refl L) hy (V.mono (by decide:3 ≤ 4) box) hit
  intro i miss
  by_cases many:1 < L.card
  · obtain ⟨y,hy,box,hit⟩:=values.2 many i miss
    rw [Nat.mul_comm] at box
    exact from_box (filter_subset _ _) hy box hit
  refine ⟨1,hp.one_notMem,fun m x hx => ?_,?_⟩
  · rw [one_mul]
    exact V.mono (Nat.le_add_right _ _) hx
  · intro a ha
    obtain ⟨z,hz,missed⟩:=miss
    obtain ⟨ha,hit⟩:=mem_filter.mp ha
    rw [card_le_one.mp (le_of_not_gt many) a ha z hz] at hit
    exact (missed hit).elim

/-- A pair of dimension two with Taylor readings already has *all*
proper-cut section tests, at every positive local contact order. -/
theorem sections (hm:Messages6979 w Δ s) (hb:0 < b) (hj:0 < j)
    (read:Reads b j t s Δ) (hp:P.IsPrime) (dim:Solve15.dim P = 2)
    (inc: ∀ a ∈ Δ,P ≤ point s a) :
    Crit02.Sections w s Δ P hb hj t:=by
  intro x hx r hr contact
  let J:=P ⊔ Ideal.span {x}
  let T:=J.minimalPrimesFinset
  have alloc (a:K) (ha:a ∈ Δ):=Solve15.allocate (Crit02.plane hb hj)
    hp dim hx hr (Part26.nativeMark_maximal (extend (s a))) (inc a ha) (contact a ha)
  choose! m spec using alloc
  have hC (C:Surface) (hc:C ∈ T):J.IsMinimalPrime C:=
    Ideal.mem_minimalPrimesFinset.mp hc
  refine ⟨T,fun C a => m a C,hC,fun a ha => (spec a ha).1,?_⟩
  intro C hc
  let L:=Δ.filter fun a => C ≤ point s a
  have sub:L ⊆ Δ:=filter_subset _ _
  have dc:Solve15.dim C = 1:=Solve15.curve_dim hp dim hx (hC C hc)
  constructor
  · intro a ha no
    exact Nat.eq_zero_of_not_pos (fun pos => no ((spec a ha).2 C hc pos).1.le)
  · intro ne
    refine tests_of_reads (hm.mono sub) hb hj (read.restrict sub) ne (hC C hc).isPrime
      (fun a ha => lt_of_le_of_ne (mem_filter.mp ha).2 ?_)
      (fun a ha pos => ((spec a (sub ha)).2 C hc pos).2)
    intro eq
    have zero:Solve15.dim (point s a) = 0:=
      Solve15.dim_closed _ (Part26.nativeMark_maximal _)
    rw [eq,zero] at dc
    omega

theorem Regular.dim (h:Regular F):Solve15.dim (component F) = 2:=by
  have hp:Prime (row₀ F):=by
    rw [row₀,Proof04.rowMap_lift]
    exact Proof04.up_prime (Proof04.rowMap_prime h.irr h.top)
  have hq:row₁ F ∉ Ideal.span {row₀ F}:=by
    rw [row₀,row₁,Proof04.rowMap_lift,Proof04.flow_eq]
    exact Proof04.proper_graph _ h.proper
  letI hi:= (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have one:=MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one
    hp.ne_zero hi.ne_top
  rw [Nat.card_fin] at one
  have two:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hq
    h.minimal
  unfold Solve15.dim
  omega

theorem Regular.sections (h:Regular F) (hm:Messages6979 w Δ s)
    (hb:0 < b) (hj:2 ≤ j) (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    Crit02.Sections w s Δ (component F) hb (by omega:0 < j) 1:=
  Link24.sections hm hb (by omega) (h.read hb hj db dj here reg) h.minimal.isPrime h.dim
    (fun a ha => incidence (here a ha) (reg a ha))


end
end Koala6979.Link24
