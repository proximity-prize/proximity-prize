import ProximityPrize.SubmissionLower.Edge93
import ProximityPrize.SubmissionLower.Link24Budget
import ProximityPrize.SubmissionLower.Solve15AllBoundary

/-! A mark may be exceptional for one component and regular for
another. Put the labels on the individual failing components before
applying the ordinary degree estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Boundary87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row atJet extend InBox)
open K1_13_6 (separant)
open K1_13_7_2 (liftLower lowerFlow)
open MvPolynomial (pderiv)
open Koala6978.Jet4.AlgGeo (totalDeriv)
open Koala6978.Jet4.Subcase2b (toGen)
open Koala6978.Jet4.Subcase2bCore (shape4 one_le_totalDegree_of_irreducible)
open Join03 (Word Messages Point Surface Jets mark RadicalFactors Head)
open Part19 (Messages6979)
open Proof06 (components point)
open Crit02 (outside lowEdge edge boundaryPrice «Y»)
open scoped Classical

variable {w:Word} {Γ Δ seed:Finset K} {s:Messages} {f:Jets} {D:Row 3}
  {P M:Surface} {S:Finset Jets} {H:Head w} {R:Row 4}

theorem ordinary_eq (b:ℕ):Crit01.ordinary b = «Y» b:=by
  have eq:Crit01.lam = Crit02.lambda:=by
    norm_num [Crit01.lam,Part25.lowLambda,Crit02.lambda]
  rw [Crit01.ordinary,eq,«Y»]

theorem lower_edge (hm:Messages6979 w Δ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht: (shape4 f).t = 0)
    (rep:Proof05.Represents f (liftLower D)) (here: ∀ a ∈ Δ,f ∈ mark s a) :
    ((lowEdge s Δ D).card:ℝ) ≤ Solve15.edge93 (shape4 f).b:=by
  have sub:lowEdge s Δ D ⊆ Crit01.lowerBoundary Δ s (liftLower D):=by
    intro a ha
    obtain ⟨inc,zero⟩:=mem_filter.mp ha
    refine mem_filter.mpr ⟨inc,Proof05.row_mem.mp (rep.mem (here a inc)),?_⟩
    change atJet (separant (lowerFlow D)) (extend (s a)) = 0
    rw [lower_eq]
    by_contra h
    exact (regular_at D _).mp h zero
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (le_min ?_ (Solve15.lowerBoundary93 hm hi box ht rep))
  change _ ≤ (↑((shape4 f).b^2:ℕ):ℝ) * «Y» (shape4 f).b
  rw [←ordinary_eq]
  exact Solve15.lower_boundary hm hi box ht rep

def failed (Δ:Finset K) (s:Messages) (f:Jets) (P:Surface):=
  Δ.filter fun a => P ≤ mark s a ∧ ¬ Crit01.predecessor f P (mark s a)

theorem no_predecessor (le:P ≤ M)
    (bad: (∀ r:ℕ,(pderiv 3)^[r] f ∈ P) ∨
      ∃ r:ℕ,(∀ k ≤ r,(pderiv 3)^[k] f ∈ P) ∧
        (pderiv 3)^[r+1] f ∉ P ∧ (pderiv 3)^[r+1] f ∈ M) :
    ¬ Crit01.predecessor f P M:=by
  rintro ⟨k,pre,out⟩
  rcases bad with all | ⟨r,early,exitP,hit⟩
  · exact out (le (all _))
  rcases lt_trichotomy k r with lt | rfl | gt
  · exact out (le (early _ lt))
  · exact out hit
  · exact exitP (pre _ gt)

theorem edge_sub (Δ:Finset K) (s:Messages) (f:Jets) :
    edge s Δ f ⊆ (components f (pderiv 3 f)).biUnion (failed Δ s f):=by
  intro a ha
  obtain ⟨sg,P,hP,inc,bad⟩:=mem_filter.mp ha
  refine mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨(mem_filter.mp sg).1,?_⟩⟩
  rw [Crit02.prime_mark]
  exact ⟨inc,no_predecessor inc bad⟩

theorem failed_section (pair:Proof06.Pair f (pderiv 3 f)) (cap: (shape4 f).b ≤ 358) (lim:(shape4 f).j≤155)
    (h: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P) :
    ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ (shape4 x).j ≤ 158 ∧ x ∉ P ∧
      ∀ a ∈ failed Δ s f P,Solve15.cut P x ≤ mark s a:=by
  have hf:f ∈ P:=h.le (Ideal.subset_span (by simp))
  by_cases ex:Solve15.hasExit f P
  · obtain ⟨k,pre,out⟩:=Solve15.first_out hf ex
    refine ⟨_,(Solve15.drop_total f (k+1)).trans (Nat.sub_le _ _),
      (Solve15.iterIndex93 f (k+1)).trans (lim.trans (by decide)),out,?_⟩
    intro a ha
    obtain ⟨inc,fail⟩:= (mem_filter.mp ha).2
    refine Solve15.cut_le.mpr ⟨inc,?_⟩
    by_contra ne
    exact fail ⟨k,pre,ne⟩
  have all (k:ℕ): (pderiv 3)^[k] f ∈ P:=Classical.byContradiction fun n => ex ⟨k,n⟩
  obtain ⟨x,cost,jx,out,on⟩:=Solve15.closed_cutter93 pair cap lim h all
    (fun k => by simpa only [Function.iterate_succ_apply] using all (k+1))
  exact ⟨x,cost,jx,out,fun _ ha => Solve15.cut_le.mpr
    ⟨(mem_filter.mp ha).2.1,on _ (mem_filter.mp ha).2.1⟩⟩

theorem upper_edge_raw (hm:Messages6979 w Δ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t) :
    ((edge s Δ f).card:ℝ) ≤ boundaryPrice (shape4 f).b:=by
  have hb:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible hi
  obtain ⟨pair,bd,_⟩:= (Crit01.slope hi box ht).pair_derivative hi ht
  have pos:0 ≤ Crit01.ordinary (shape4 f).b:=by
    have:=Crit01.lam_pos
    unfold Crit01.ordinary
    positivity
  refine (Nat.cast_le.mpr (card_le_card (edge_sub Δ s f))).trans ?_
  refine (Crit01.pair_bill Solve15.dir13 pair
    (show (shape4 (pderiv 3 f)).b ≤ (shape4 f).b-1 from bd)
    (le_refl (shape4 (pderiv 3 f)).j) (failed Δ s f) pos ?_).trans ?_
  · intro P h fin _
    obtain ⟨x,cap,_,out,on⟩:=failed_section (Δ:=Δ) (s:=s) pair box.1 box.2.1 h
    have bill:=Solve15.all_family hm h.isPrime (pair.dim h) fin out cap hb
      (show f ∈ P from h.le (Ideal.subset_span (by simp))) hi box.1
      (show failed Δ s f P ⊆ Δ from filter_subset _ _) on
    have one: (1:ℝ) ≤ Proof06.mult f (pderiv 3 f) P:=by exact_mod_cast pair.positive h
    refine bill.trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left fin.nonneg one) pos))
    exact le_of_eq (by unfold Crit01.ordinary; ring)
  · rw [Solve15.polar_ordinary,Nat.cast_sub hb,Nat.cast_one,boundaryPrice,← ordinary_eq,
      mul_comm _ (Crit01.ordinary _)]
    apply mul_le_mul_of_nonneg_left _ pos
    have h1: (1:ℝ) ≤ (shape4 f).b:=by exact_mod_cast hb
    linarith only [h1]

theorem upper_edge (hm:Messages6979 w Δ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t) :
    ((edge s Δ f).card:ℝ) ≤ Solve15.edge93 (shape4 f).b:=by
  refine le_min ((upper_edge_raw hm hi box ht).trans ?_) ?_
  · change boundaryPrice (shape4 f).b ≤ (↑((shape4 f).b^2:ℕ):ℝ) * «Y» (shape4 f).b
    unfold boundaryPrice
    rw [Nat.cast_pow]
    refine mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) ?_
    rw [←ordinary_eq]
    have := Crit01.lam_pos
    unfold Crit01.ordinary
    positivity
  obtain ⟨pair,bd,_⟩:= (Crit01.slope hi box ht).pair_derivative hi ht
  have j : (shape4 (pderiv 3 f)).j ≤ 158:=
    (Solve15.iterIndex93 f 1).trans (box.2.1.trans (by decide))
  exact (Nat.cast_le.mpr (card_le_card (edge_sub Δ s f))).trans
    (Solve15.priced93 hm pair box ((bd.trans (Nat.sub_le _ _)).trans box.1) j
      (failed Δ s f) (fun _=>filter_subset _ _) (fun _ h=>failed_section pair box.1 box.2.1 h))

theorem boundaries (hm:Messages6979 w Γ s) (hp:Point Γ s R)
    (hs:RadicalFactors (Part21.generic R) S):Boundaries Γ seed s H S:=by
  constructor
  · intro g hg
    dsimp only
    intro _ zero D rep
    obtain ⟨hi,_,box⟩:=Crit02.factor_box hp hs hg
    have sub:outside Γ seed s H g ⊆ Γ:=Solve15.outside_sub
    exact lower_edge (hm.mono sub) hi box zero rep fun _ ha => Solve15.on_factor ha
  · intro g hg
    dsimp only
    intro _ pos _ F rep
    obtain ⟨hi,_,box⟩:=Crit02.factor_box hp hs hg
    have sub:outside Γ seed s H g ⊆ Γ:=Solve15.outside_sub
    have eq:=Crit02.represents_shape rep
    rw [← eq] at pos box ⊢
    exact upper_edge (hm.mono sub) (Crit02.represents_prime hi rep) box pos

theorem point_payable (hm:Messages6979 w Γ s) (hp:Point Γ s R)
    (full:H.Full) (hs:RadicalFactors (Part21.generic R) S)
    (cover: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a)
    (book:Crit02.HeadBook Γ s H)
    (plan:Crit02.Plan hm H
      (Part27.combinedBudget - book.price (shape4 H.product).b (shape4 H.product).j)) :
    ∃ D:Join03.Removal w Γ s R,D.Payable:=
  payable hm hp full hs cover book (boundaries hm hp hs) plan

end
end Koala6979.Link24
