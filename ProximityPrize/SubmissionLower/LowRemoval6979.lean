import ProximityPrize.SubmissionLower.LowPrices6979
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical
variable {w:Word} {Γ:Finset K} {s:Messages}
open MvPolynomial (pderiv)
variable {T:Finset Surface} {E:Jets}
variable {wt:Surface → ℕ}


section Removal

/-- The point equation used for the deletion step is a physical row.
Both weights and evaluations refer to that same row. -/
def Point (Γ:Finset K) (s:Messages) (R:Row 4):Prop:=
  R ≠ 0 ∧ InBox (shape4 (Part21.generic R)) ⟨386,167,51⟩ ∧
    K1_13.TrueWeightLE R (K1.p-1) ∧ ∀ a ∈ Γ,K1_13.atJet R (extend (s a)) = 0

def mark (s:Messages) (a:K):=Part25.nativeMark (extend (s a))

def chartSpace (P:Surface):Submodule GenericField Jets:=
  P.restrictScalars GenericField ⊓ Box4Submodule GenericField 386 168 51

def Witness (s:Messages) (a:K) (P:Surface):Prop:=
  Part25.Assigned P (extend (s a)) ∧
  ∃ f ∈ chartSpace P,pderiv 3 f ∉ mark s a

def Chart (s:Messages) (P:Surface) (Δ:Finset K):Prop:=
  ∃ f:Jets,Irreducible f ∧ f ∈ P ∧ InBox (shape4 f) ⟨386,168,51⟩ ∧
    pderiv 3 f ∉ P ∧ ∀ a ∈ Δ,pderiv 3 f ∉ mark s a

theorem common_chart {P:Surface} {Δ:Finset K} (hp:P.IsPrime) (hn:Δ.Nonempty)
    (hw: ∀ a ∈ Δ,Witness s a P):Chart s P Δ:=by
  have:Infinite GenericField:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  obtain ⟨g,q,hi,hg,hgq,hg',hq,hu⟩:=
    Part27.common_chart Δ hn (mark s) hp (fun a h => (hw a h).1.native)
      (chartSpace P) (fun _ h => h.1) (pderiv 3) (fun a h => (hw a h).2)
  have hq0:q ≠ 0:=fun hz => hq (hz.symm ▸ P.zero_mem)
  have hbox:=mem_box4Submodule_iff.mp hgq.2
  have he:=shape4_mul_eq hi.ne_zero hq0
  refine ⟨g,hi,hg,?_,hg',fun a h => (hu a h).1⟩
  unfold InBox
  dsimp only
  omega

/-- Only test the price recursion on shapes of subproducts. -/
def Head.state (H:Head w) (b j:ℕ):Prop:=
  Feasible b j ∧ ∃ S ⊆ H.factors,
    (∑ f ∈ S,(shape4 f).b) = b ∧ (∑ f ∈ S,(shape4 f).j) = j

/-- Local removal data. The cover can overlap, but the derivative tests
have to hold at the very same marks that survived all earlier payments. -/
structure Removal (w:Word) (Γ:Finset K) (s:Messages) (R:Row 4) where
  head:Head w
  seed:Finset K
  seed_bound:seed.card ≤ 59600
  early:Jets → Finset K
  price:ℕ → ℕ → ℕ
  early_cost: ∀ f ∈ head.factors,(early f).card ≤ price (shape4 f).b (shape4 f).j
  merge: ∀ x y u v,head.state x y → head.state u v → head.state (x+u) (y+v) →
    price x y + price u v ≤ price (x+u) (y+v)
  factors:Finset Jets
  divisor: (∏ f ∈ factors,f) ∣ Part21.generic R
  rel: ∀ f ∈ factors,∀ g ∈ factors,f ≠ g → IsRelPrime f g
  base:Jets → ℕ
  extra:Jets → ℕ
  base_rate: ∀ f ∈ factors,121 * base f ≤
    286230000000000 * ((shape4 f).b + 36*(shape4 f).j)
  extra_rate: ∀ f ∈ factors,delay w f ≤ 89 →
    63 * extra f ≤ 1500000000000000 * Part27.adjust95 (ν f) (delay w f)
  deleted:Jets → Finset K
  del_cost: ∀ f ∈ factors,(deleted f).card ≤
    base f + if delay w f ≤ 89 then extra f else 0
  candidates:Finset Surface
  allowed:K → Surface → Prop
  count:candidates.card ≤ ∑ f ∈ factors,(shape4 f).b * (32160 + (shape4 f).b + 1)
  cover: ∀ a ∈ Γ,a ∉ seed → a ∉ head.factors.biUnion early → a ∉ factors.biUnion deleted →
    head.product ∉ mark s a ∧
      ∃ P ∈ candidates,Branch w P ∧ Witness s a P ∧ allowed a P

variable {R:Row 4}

namespace Removal

variable (D:Removal w Γ s R)

def live:=Γ \ ((D.seed ∪ D.head.factors.biUnion D.early) ∪ D.factors.biUnion D.deleted)

theorem remaining (a:K) (ha:a ∈ D.live) :
    D.head.product ∉ mark s a ∧
      ∃ P ∈ D.candidates,Branch w P ∧ Witness s a P ∧ D.allowed a P:=by
  obtain ⟨hg,he⟩:=mem_sdiff.mp ha
  exact D.cover a hg (fun h => he (mem_union_left _ (mem_union_left _ h)))
    (fun h => he (mem_union_left _ (mem_union_right _ h))) (fun h => he (mem_union_right _ h))

def headFee:=D.price (shape4 D.head.product).b (shape4 D.head.product).j

theorem early_sum: (∑ f ∈ D.head.factors,(D.early f).card) ≤ D.headFee:=by
  unfold headFee
  rw [D.head.shape.1,D.head.shape.2.1]
  exact Part28.early_bound D.head.factors (fun f => (shape4 f).b) (fun f => (shape4 f).j)
    (fun f => (D.early f).card) D.head.state D.price
    (fun S sub => ⟨D.head.feasible S sub,S,sub,rfl,rfl⟩) D.early_cost D.merge

/-- The shape and delay charges follow from the point equation and
factor divisibility. Prices at distinct factors are the only rate inputs. -/
def deletions (hp:Point Γ s R):Part27.DeletionData D.factors:=by
  have hn:Part21.generic R ≠ 0:=by
    intro h
    exact hp.1 (Koala6978.Jet4.Subcase2b.toGen_injective
      (show Koala6978.Jet4.Subcase2b.toGen R = Koala6978.Jet4.Subcase2b.toGen 0 from
        h.trans (map_zero Part21.generic).symm))
  let Q:=Classical.choose D.divisor
  have hQ:Part21.generic R = (∏ f ∈ D.factors,f) * Q:=Classical.choose_spec D.divisor
  have hn' : (∏ f ∈ D.factors,f) * Q ≠ 0:=by rwa [← hQ]
  have hd:= (mul_ne_zero_iff.mp hn').1
  have hq:= (mul_ne_zero_iff.mp hn').2
  have hfs: ∀ f ∈ D.factors,f ≠ 0:=prod_ne_zero_iff.mp hd
  have hshape:=shape_product D.factors (fun f => f) hfs
  have hmul:=shape4_mul_eq hd hq
  rw [← hQ] at hmul
  have hb: (shape4 (Part21.generic R)).b ≤ 386:=hp.2.1.1
  have hj: (shape4 (Part21.generic R)).j ≤ 167:=hp.2.1.2.1
  exact {
    b:=fun f => (shape4 f).b
    j:=fun f => (shape4 f).j
    delay:=delay w
    base:=D.base
    extra:=D.extra
    bsum:=by omega
    jsum:=by omega
    massBound:=delay_budget D.factors (delay w) hfs D.rel (fun f _ => delay_spec w f)
    baseRate:=D.base_rate
    extraRate:=D.extra_rate
  }

/-- Remaining geometric and numerical tasks after assigning labels.
No choice of a surface order or of the spaces entering the mass bound
is delegated to this interface. -/
def Payable:Prop:=
  D.headFee ≤ Part27.combinedBudget ∧
  ∀ (T:Finset Surface) (A:Surface → Finset K),T.Nonempty → T ⊆ D.candidates →
    (∀ P ∈ T,2 ≤ (A P).card ∧ A P ⊆ D.live ∧
      ∀ a ∈ A P,Witness s a P ∧ D.allowed a P) →
    (∀ P Q,P ≠ Q → Disjoint (A P) (A Q)) →
    (∀ P ∈ T,Chart s P (A P)) →
    ∀ hb: (∀ P ∈ T,Branch w P),(∀ P ∈ T,D.head.product ∉ P) →
    let wt:=fun P => (A P).card
    Part41.MixedPairs (data wt hb) ∧
      Strategy D.head hb wt (Part27.combinedBudget-D.headFee)

theorem retained (pay:D.Payable) (hp:Point Γ s R) :
    D.live.card ≤ 386 * (32160+387) + (Part27.combinedBudget-D.headFee):=by
  obtain ⟨T,A,sub,hs,hg,hd⟩:=Part27.retained_assignment D.live D.candidates
    (fun a P => Branch w P ∧ Witness s a P ∧ D.allowed a P) (fun a ha => (D.remaining a ha).2)
  have count:D.candidates.card ≤ 386 * (32160+387):=
    D.count.trans (D.deletions hp).group_sum
  refine hs.trans (Nat.add_le_add count ?_)
  rcases T.eq_empty_or_nonempty with h | ht
  · rw [h,sum_empty]
    exact Nat.zero_le _
  have many (P:Surface) (hP:P ∈ T): (A P).Nonempty:=
    card_pos.mp (lt_of_lt_of_le (by decide:0 < 2) (hg P hP).1)
  have hb (P:Surface) (hP:P ∈ T):Branch w P:=by
    obtain ⟨a,ha⟩:=many P hP
    exact ((hg P hP).2 a ha).2.1
  have ha (P:Surface) (hP:P ∈ T):D.head.product ∉ P:=by
    obtain ⟨a,hm⟩:=many P hP
    obtain ⟨hl,_,hw⟩:= (hg P hP).2 a hm
    exact fun he => (D.remaining a hl).1 (hw.1.1.native he)
  have hgroup (P:Surface) (hP:P ∈ T) :
      2 ≤ (A P).card ∧ A P ⊆ D.live ∧ ∀ a ∈ A P,Witness s a P ∧ D.allowed a P:=
    ⟨(hg P hP).1,fun a h => ((hg P hP).2 a h).1,fun a h => ((hg P hP).2 a h).2.2⟩
  have hchart (P:Surface) (hP:P ∈ T):Chart s P (A P):=
    common_chart (hb P hP).prime (many P hP) (fun a h => ((hgroup P hP).2.2 a h).1)
  obtain ⟨hm,hplan⟩:=pay.2 T A ht sub hgroup hd hchart hb ha
  exact hplan.bound ha hm

theorem settle (hp:Point Γ s R) (pay:D.Payable) :
    Γ.card ≤ 274662973133441317 ∧ Γ.card ≤ 274662973133441317:=by
  refine Part28.low_window Γ D.seed D.live D.head.factors D.factors D.early D.deleted
    (fun f => (D.early f).card) (D.deletions hp).fee D.headFee
    (Part27.combinedBudget-D.headFee) ?_ D.seed_bound (fun _ _ => le_rfl)
    D.del_cost D.early_sum (D.deletions hp).price_sum (D.retained pay hp) ?_
  · intro a ha
    by_cases h:a ∈ (D.seed ∪ D.head.factors.biUnion D.early) ∪ D.factors.biUnion D.deleted
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
  · exact (Nat.add_sub_of_le pay.1).le

end Removal
end Removal

end
end Koala6979.Join03
