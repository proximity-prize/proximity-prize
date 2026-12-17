import ProximityPrize.SubmissionLower.Pool93
import ProximityPrize.SubmissionLower.Link24Factor
import ProximityPrize.SubmissionLower.Solve15

/-! Only the ordinary boundary loci need a further count at the point
factors. All prices are evaluated at the original native factor. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Budget87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row atJet extend InBox Shape)
open K1_13_7_2 (liftLower eval_liftLower)
open Koala6978.Jet4.Subcase2b (toGen)
open Koala6978.Jet4.Subcase2bCore (shape4 one_le_totalDegree_of_irreducible)
open Join03 (Point Jets Word Messages Head RadicalFactors mark delay)
open Part19 (Messages6979)
open Crit02 («Y» lowerRate lowerSize rate limit Covered lowEdge edge singular outside
  boundaryPrice singRate singSize directRate regSize)
open Proof06 (components point)
open MvPolynomial (pderiv)
open scoped Classical

variable {Γ Δ seed:Finset K} {s:Messages} {w:Word} {g:Jets}
  {D:Row 3} {R F Q:Row 4} {S:Finset Jets} {H:Head w}

theorem index_ge (rep:Proof05.Represents g (liftLower D)) {a:K}
    (hd:atJet (pderiv 2 D) (extend (s a)) ≠ 0):2 ≤ (shape4 g).j:=by
  have e:= (physical_degrees rep).2
  rw [Proof04.idx,Proof04.rowMap_wt] at e
  by_contra! low
  have zero:pderiv 2 D = 0:=by
    apply MvPolynomial.ext
    intro m
    have hz:D.coeff (m + Finsupp.single 2 1) = 0:=by
      by_contra nonzero
      have le:= (MvPolynomial.le_weightedTotalDegree Fin.val
        (MvPolynomial.mem_support_iff.mpr nonzero)).trans e.le
      rw [map_add,Finsupp.weight_single,one_smul] at le
      have h: (2:Fin 3).val = 2:=rfl
      omega
    simp [MvPolynomial.coeff_pderiv,hz]
  exact hd (by rw [zero,atJet,map_zero])

/-- The rounded allowance also pays b squared times «Y» on the lower boundary.
This covers rows independent of jet two without testing their index. -/
theorem bottom_price (w:Word) (hi:Irreducible g)
    (box:InBox (shape4 g) ⟨386,167,51⟩) :
    let b:= (shape4 g).b
    let j:= (shape4 g).j
    Solve15.edge93 b + max 0 (lowerRate b j * lowerSize b j) ≤ rate w g:=by
  let b:= (shape4 g).b
  let j:= (shape4 g).j
  obtain ⟨vert,graphFee,_⟩:=Solve15.rectangles b j (one_le_totalDegree_of_irreducible hi)
    (Nat.zero_le _) box.1 box.2.1 (Solve15.index_le g)
  have v: Solve15.edge93 b ≤ Crit02.baseFee g:=vert
  have p: Solve15.edge93 b + 2*(lowerRate b j * lowerSize b j) ≤ Crit02.baseFee g:=by
    have e:2*(lowerRate b j * lowerSize b j) =
        Solve15.sr b j * Solve15.graphSize b j:=by
      change 2*(Solve15.lam*(Part26.q0 b j:ℝ)/4 * Solve15.graphSize b j) = _
      unfold Solve15.sr
      ring
    rw [e]
    exact graphFee
  refine le_trans ?_ (Nat.cast_le.mpr
    (show Crit02.baseFee g ≤ rate w g from Nat.le_add_right _ _) :
    (Crit02.baseFee g:ℝ) ≤ rate w g)
  change Solve15.edge93 b + max 0 (lowerRate b j * lowerSize b j) ≤ _
  rcases le_total 0 (lowerRate b j * lowerSize b j) with pos | neg
  · rw [max_eq_right pos]
    linarith only [p,v]
  · rw [max_eq_left neg,add_zero]
    exact v

theorem top_price (pr:Solve15.highCost (shape4 g).b (shape4 g).j (delay w g) ≤ (rate w g:ℝ)) (hb:0 < (shape4 g).b)
    (he:5 ≤ delay w g) :
    let b:= (shape4 g).b
    let j:= (shape4 g).j
    Solve15.edge93 b + Solve15.price93 b j (delay w g) * singSize b j +
      directRate b j (delay w g) * regSize b j ≤ rate w g:=by
  exact pr

theorem bottom_covered (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ) (hp:Point Γ s R)
    (rep:Proof05.Represents g (liftLower D)) (dvd:g ∣ Part21.generic R)
    (box:InBox (shape4 g) ⟨386,167,51⟩) (hb:0 < (shape4 g).b)
    (here: ∀ a ∈ Δ,g ∈ mark s a) (hi:Irreducible g)
    (cost: ((lowEdge s Δ D).card:ℝ) ≤ Solve15.edge93 (shape4 g).b) :
    Covered w s Δ g:=by
  let E:=lowEdge s Δ D
  let L:=Δ \ E
  let T:Finset Join03.Surface:= {component D}
  have subE:E ⊆ Δ:=filter_subset _ _
  have subL:L ⊆ Δ:=sdiff_subset
  have reg (a:K) (ha:a ∈ L):atJet (pderiv 2 D) (extend (s a)) ≠ 0:=
    fun z => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨subL ha,z⟩)
  have onD (a:K) (ha:a ∈ L):atJet D (extend (s a)) = 0:=by
    have h:=Proof05.row_mem.mp (rep.mem (here a (subL ha)))
    rwa [eval_liftLower] at h
  have bill: ((Crit02.lacking w s L T).card:ℝ) ≤
      max 0 (lowerRate (shape4 g).b (shape4 g).j * lowerSize (shape4 g).b (shape4 g).j):=by
    rcases L.eq_empty_or_nonempty with empty | ⟨a,ha⟩
    · simp [empty,Crit02.lacking]
    exact (singleton hm (subL.trans sub) hp rep dvd box hb (index_ge rep (reg a ha))
      onD reg).1
  refine ⟨T,?_,Nat.cast_le.mp ((Crit02.lacking_delete (s:=s) (w:=w) subE T).trans
    ((add_le_add cost bill).trans (bottom_price w hi box)))⟩
  rw [show T = {component D} from rfl,card_singleton]
  exact Nat.mul_pos hb (Nat.succ_pos _)

theorem top_covered (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (rep:Proof05.Represents g F) (rd:Solve13.Ready F Q)
    (pair:Proof06.RegularPair (toGen F) (toGen Q) Γ s (delay w g))
    (box:InBox (shape4 g) ⟨386,167,51⟩) (hb:0 < (shape4 g).b)
    (ht:0 < (shape4 g).t) (he:5 ≤ delay w g) (here: ∀ a ∈ Δ,g ∈ mark s a)
    (pr:Solve15.highCost (shape4 g).b (shape4 g).j (delay w g) ≤ (rate w g:ℝ))
    (cost: ((edge s Δ (toGen F)).card:ℝ) ≤ Solve15.edge93 (shape4 g).b) :
    Covered w s Δ g:=by
  let f:=toGen F
  let b:= (shape4 g).b
  let j:= (shape4 g).j
  let A:=components f (pderiv 3 f)
  let B:=components f (toGen Q)
  have eq:shape4 f = shape4 g:=Crit02.represents_shape rep
  have d: (shape4 f).b = b:=congrArg Shape.b eq
  have i: (shape4 f).j = j:=congrArg Shape.j eq
  have t:0 < (shape4 f).t:=by rwa [eq]
  have fj:3 ≤ j:= (Proof04.support_range (f:=f) t).1.trans i.le
  have caps:InBox (shape4 f) ⟨386,167,51⟩:=by rwa [eq]
  have onF (a:K) (ha:a ∈ Δ):f ∈ point s a:=by
    rw [← Crit02.prime_mark]
    exact rep.mem (here a ha)
  have countA:A.card ≤ b*(b-1):= (Crit02.sing_upper hb box.1 fj pair.irred t d i).2.2.1
  have countB:B.card ≤ b*32160:=rd.pair.count.trans (Nat.mul_le_mul d.le pair.box.1)
  have hs:singular s Δ f ⊆ Δ:=filter_subset _ _
  have es:edge s Δ f ⊆ singular s Δ f:=filter_subset _ _
  have off:Δ \ singular s Δ f ⊆ Δ:=sdiff_subset
  have reg:∀ a∈Δ \ singular s Δ f,f ∈ point s a ∧ pderiv 3 f ∉ point s a:=
    fun a ha => ⟨onF a (off ha),
      fun hx => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨off ha,hx⟩)⟩
  have social: ((Crit02.lacking w s (singular s Δ f \ edge s Δ f) A).card:ℝ) +
      ((Crit02.lacking w s (Δ \ singular s Δ f) B).card:ℝ) ≤
      Solve15.price93 b j (delay w g)*singSize b j + directRate b j (delay w g)*regSize b j:=by
    unfold Solve15.price93
    split
    · have sg:=Solve13.singular_payment hm sub rd.ir rd.light hb box.1 fj pair.irred t d i caps onF
      have rg:=Solve13.regular_payment hm rd pair hb box.1 fj d i caps he (off.trans sub) reg
      exact add_le_add sg rg
    · rename_i h90
      have sg:=Solve13.singular_payment93 rd pair (by omega) hm sub rd.ir rd.light hb box.1 fj
        pair.irred t d i caps onF
      have rg:=Solve13.regular_payment93 hm rd pair hb box.1 fj d i caps he (off.trans sub) reg
      refine (add_le_add sg rg).trans ?_
      change lowerRate b j * singSize b j + _ + (_ - _) ≤
        lowerRate b j * singSize b j + _
      exact le_of_eq (by ring)
  have first:=Crit02.lacking_delete (s:=s) (w:=w) es A
  refine ⟨A ∪ B,?_,Nat.cast_le.mp ((Crit02.lacking_split (w:=w) (s:=s) hs A B).trans
    ((add_le_add first le_rfl).trans ?_))⟩
  swap
  · rw [add_assoc]
    exact (add_le_add cost social).trans (by rw [←add_assoc];exact top_price pr hb he)
  refine (card_union_le _ _).trans ((Nat.add_le_add countA countB).trans ?_)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left b (by change b-1+32160 ≤ 32160+b+1; omega)

/-- Counts solely on the exceptional labels of the two row types.
Neither a charge on regular marks nor a comparison of rates is an input. -/
structure Boundaries (Γ seed:Finset K) (s:Messages) (H:Head w) (S:Finset Jets) :
    Prop where
  lower: ∀ g ∈ S,let Δ:=outside Γ seed s H g
    Δ.Nonempty → (shape4 g).t = 0 → ∀ D:Row 3,Proof05.Represents g (liftLower D) →
    ((lowEdge s Δ D).card:ℝ) ≤ Solve15.edge93 (shape4 g).b
  upper: ∀ g ∈ S,let Δ:=outside Γ seed s H g
    Δ.Nonempty → 0 < (shape4 g).t → 2 ≤ (shape4 g).b →
    ∀ F:Row 4,Proof05.Represents g F →
    ((edge s Δ (toGen F)).card:ℝ) ≤ Solve15.edge93 (shape4 g).b

theorem all_factors (hm:Messages6979 w Γ s) (hp:Point Γ s R)
    (full:H.Full) (hs:RadicalFactors (Part21.generic R) S)
    (bd:Boundaries Γ seed s H S) (hg:g ∈ S) :
    Covered w s (outside Γ seed s H g) g:=by
  let Δ:=outside Γ seed s H g
  rcases Δ.eq_empty_or_nonempty with empty | ne
  · rw [show outside Γ seed s H g = ∅ from empty]
    exact Crit02.covered_empty _ _ _
  have sub:Δ ⊆ Γ:=Solve15.outside_sub
  have inc: ∀ a ∈ Δ,g ∈ mark s a:=fun _ h => Solve15.on_factor h
  obtain ⟨hi,dvd,box⟩:=Crit02.factor_box hp hs hg
  have hb:=one_le_totalDegree_of_irreducible hi
  
  rcases Nat.eq_zero_or_pos (shape4 g).t with zero | pos
  · obtain ⟨F,hF⟩:=Proof05.representative hi
    obtain ⟨D,rfl⟩:=Crit02.lower_exists (F:=F) (by rwa [hF.shape_eq])
    exact bottom_covered hm sub hp hF dvd box hb inc hi (bd.lower g hg ne zero D hF)
  by_cases small: (shape4 g).b ≤ 1
  · exact Crit02.covered_full_delete ((Proof05.linear_fibre hm sub hi small pos inc).trans
      ((by decide:8 ≤ 1000000000000).trans (Crit02.min_fee hb)))
  obtain ⟨he,pr⟩:=Solve15.top_le full hi box pos ne
  obtain ⟨F,Q,rep,rd,pair,_⟩:=Solve13.companion hm hp hs hg pos he
  exact top_covered hm sub rep rd pair box hb pos he inc pr
    (bd.upper g hg ne pos (by omega) F rep)

theorem payable (hm:Messages6979 w Γ s) (hp:Point Γ s R)
    (full:H.Full) (hs:RadicalFactors (Part21.generic R) S)
    (cover: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a)
    (book:Crit02.HeadBook Γ s H) (bd:Boundaries Γ book.seed s H S)
    (plan:Crit02.Plan hm H
      (Part27.combinedBudget - book.price (shape4 H.product).b (shape4 H.product).j)) :
    ∃ D:Join03.Removal w Γ s R,D.Payable:=
  Crit02.assemble hm hs cover book (fun _ hg => all_factors hm hp full hs bd hg) plan


end
end Koala6979.Link24
