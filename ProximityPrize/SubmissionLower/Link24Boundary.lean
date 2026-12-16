import ProximityPrize.SubmissionLower.Pool93
import ProximityPrize.SubmissionLower.Link24Factor
import ProximityPrize.SubmissionLower.Solve15
import ProximityPrize.SubmissionLower.Edge93
import ProximityPrize.SubmissionLower.Solve15AllBoundary

section Pack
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
    (box:InBox (shape4 g) ⟨358,155,48⟩) :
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

theorem top_price (pr:Solve15.Prices w g) (hb:0 < (shape4 g).b)
    (he:11 ≤ delay w g) :
    let b:= (shape4 g).b
    let j:= (shape4 g).j
    Solve15.edge93 b + Solve15.price93 b j (delay w g) * singSize b j +
      directRate b j (delay w g) * regSize b j ≤ rate w g:=by
  exact pr.top he

theorem bottom_covered (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ) (hp:Point Γ s R)
    (rep:Proof05.Represents g (liftLower D)) (dvd:g ∣ Part21.generic R)
    (box:InBox (shape4 g) ⟨358,155,48⟩) (hb:0 < (shape4 g).b)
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
    (box:InBox (shape4 g) ⟨358,155,48⟩) (hb:0 < (shape4 g).b)
    (ht:0 < (shape4 g).t) (he:11 ≤ delay w g) (here: ∀ a ∈ Δ,g ∈ mark s a)
    (pr:Solve15.Prices w g)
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
  have caps:InBox (shape4 f) ⟨358,155,48⟩:=by rwa [eq]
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
  have pr:=Solve15.prices w hi box
  rcases Nat.eq_zero_or_pos (shape4 g).t with zero | pos
  · obtain ⟨F,hF⟩:=Proof05.representative hi
    obtain ⟨D,rfl⟩:=Crit02.lower_exists (F:=F) (by rwa [hF.shape_eq])
    exact bottom_covered hm sub hp hF dvd box hb inc hi (bd.lower g hg ne zero D hF)
  by_cases small: (shape4 g).b ≤ 1
  · exact Crit02.covered_full_delete ((Proof05.linear_fibre hm sub hi small pos inc).trans
      ((by decide:8 ≤ 1000000000000).trans (Crit02.min_fee hb)))
  have he:= (Solve15.top_le full hi box pos ne).1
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
end Pack

section Pack
/-! A mark may be exceptional for one component and regular for
another. Put the labels on the individual failing components before
applying the ordinary degree estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Boundary87 : ContactRegime87 := ⟨0⟩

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
end Pack
