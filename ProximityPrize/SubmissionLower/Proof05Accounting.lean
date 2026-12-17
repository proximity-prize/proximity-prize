import ProximityPrize.SubmissionLower.Proof05Low

/-!
Cardinalities of the actual deletion and survivor sets. All local
overruns are kept explicit. The list and singleton budgets need no
assumption about geometric prices or the choice of accepted marks.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof05
noncomputable section

open Finset
open K1_13 (Row extend InBox)
open Part25 (NativeJets)
open Koala6978.Jet4.Subcase2bCore
open Join03 (Word Head Point delay Branch Witness Chart RadicalFactors)
open scoped Classical

variable {w:Word} {Γ seed:Labels} {s:Scalar} {R:Row 4}
    {H:Head w} {S:Finset NativeJets}

def baseCap (f:NativeJets):ℕ:=
  286230000000000 * ((shape4 f).b + 36*(shape4 f).j) / 121

def extraCap (f:NativeJets):ℕ:=1500000000000000 * Join03.ν f / 63

def plus95 (w:Word) (f:NativeJets):ℕ:=
  1500000000000000 * Part27.adjust95 (Join03.ν f) (delay w f) / 63

def deletionCap (w:Word) (f:NativeJets):ℕ:=
  baseCap f + if delay w f ≤ 89 then plus95 w f else 0

theorem base_rate (f:NativeJets) :
    121 * baseCap f ≤ 286230000000000 * ((shape4 f).b + 36*(shape4 f).j):=by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem extra_rate (f:NativeJets) :
    63 * extraCap f ≤ 1500000000000000 * Join03.ν f:=by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem factor_caps (hp:Point Γ s R) (hS:RadicalFactors (Part21.generic R) S) :
    (∑ f ∈ S,(shape4 f).b) ≤ 386 ∧ (∑ f ∈ S,(shape4 f).j) ≤ 167:=by
  have h:=box_trans (box_dvd (row_nonzero hp.1) hS.2.2.1) hp.2.1
  have he:=sum_shape S (fun x => x) (fun f hf => (hS.1 f hf).ne_zero)
  unfold InBox at h
  rw [he.1,he.2.1] at h
  exact ⟨h.1,h.2.1⟩

/-- The full numerical envelope, before comparing any deletion count to it. -/
theorem deletion_budget (w:Word) (hp:Point Γ s R) (hS:RadicalFactors (Part21.generic R) S) :
    (∑ f ∈ S,deletionCap w f) ≤ 17862973120818575:=by
  have hb:=factor_caps hp hS
  have hd:=Join03.delay_budget S (delay w) (fun f hf => (hS.1 f hf).ne_zero)
    hS.2.1 (fun f _ => Join03.delay_spec w f)
  let D:Part27.DeletionData S:={
    b:=fun f=>(shape4 f).b
    j:=fun f=>(shape4 f).j
    delay:=delay w
    base:=baseCap
    extra:=plus95 w
    bsum:=hb.1
    jsum:=hb.2
    massBound:=hd
    baseRate:=fun f _=>base_rate f
    extraRate:=fun f _ _=>by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _}
  exact D.price_sum

def Accept (w:Word) (s:Scalar) (ok:K1.K → Surface → Prop)
    (a:K1.K) (P:Surface):Prop:=
  Branch w P ∧ Regular P (extend (s a)) ∧ ok a P

namespace Allocation

variable (D:Allocation Γ seed s H S) (ok:K1.K → Surface → Prop)

def pool:=S.biUnion D.lists

theorem pool_count :
    D.pool.card ≤ ∑ f ∈ S,(shape4 f).b * (32160+(shape4 f).b+1):=
  card_biUnion_le.trans (sum_le_sum fun f hf => (D.info f hf).count)

theorem pool_size (hp:Point Γ s R) (hS:RadicalFactors (Part21.generic R) S) :
    D.pool.card ≤ 12563142:=by
  have hb:= (factor_caps hp hS).1
  calc
    _ ≤ _:=D.pool_count
    _ ≤ ∑ f ∈ S,(shape4 f).b * (32160+386+1):=by
      apply sum_le_sum
      intro f hf
      have h:= (single_le_sum (f:=fun x => (shape4 x).b) (fun _ _ => Nat.zero_le _) hf).trans hb
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 12563142:=by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hb

def deleted (f:NativeJets):=
  (D.part f).filter fun a => ¬ ∃ P ∈ D.lists f,Accept w s ok a P

def removed:=S.biUnion (D.deleted ok)

def live:=D.rest \ D.removed ok

theorem deleted_inside (f) (hf:f ∈ S):D.deleted ok f ⊆ D.rest:=
  fun _ h => D.split.inside f hf (mem_filter.mp h).1

theorem removed_inside:D.removed ok ⊆ D.rest:=by
  intro a ha
  obtain ⟨f,hf,hm⟩:=mem_biUnion.mp ha
  exact D.deleted_inside ok f hf hm

theorem deleted_disjoint: (S:Set NativeJets).PairwiseDisjoint (D.deleted ok):=by
  intro f hf g hg hfg
  exact (D.split.disjoint hf hg hfg).mono (filter_subset _ _) (filter_subset _ _)

theorem removed_count :
    (D.removed ok).card = ∑ f ∈ S,(D.deleted ok f).card:=
  card_biUnion (D.deleted_disjoint ok)

theorem accounting :
    (Γ \ seed).card = (∑ f ∈ H.factors,(D.early f).card) +
      (∑ f ∈ S,(D.deleted ok f).card) + (D.live ok).card:=by
  have h:=card_sdiff_add_card_eq_card (D.removed_inside ok)
  change (D.live ok).card + (D.removed ok).card = D.rest.card at h
  rw [D.removed_count ok] at h
  rw [D.count]
  omega

theorem avoidance {a:K1.K} (ha:a ∈ D.live ok):H.product ∉ point s a:=
  ((D.off a).mp (mem_sdiff.mp ha).1).2

theorem retained {a:K1.K} (ha:a ∈ D.live ok) :
    ∃ P ∈ D.pool,Accept w s ok a P:=by
  obtain ⟨h,hn⟩:=mem_sdiff.mp ha
  rw [D.split.cover] at h
  obtain ⟨f,hf,haf⟩:=mem_biUnion.mp h
  have hex: ∃ P ∈ D.lists f,Accept w s ok a P:=by
    by_contra hno
    exact hn (mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨haf,hno⟩⟩)
  obtain ⟨P,hp,hP⟩:=hex
  exact ⟨P,mem_biUnion.mpr ⟨f,hf,hp⟩,hP⟩

theorem removal_cover (a:K1.K) (ha:a ∈ Γ) (hs:a ∉ seed)
    (he:a ∉ H.factors.biUnion D.early) (hd:a ∉ S.biUnion (D.deleted ok)) :
    H.product ∉ Join03.mark s a ∧ ∃ P ∈ D.pool,Branch w P ∧ Witness s a P ∧ ok a P:=by
  have hm:a ∈ Γ \ seed:=mem_sdiff.mpr ⟨ha,hs⟩
  rw [D.toFirst.cover] at hm
  have hl:a ∈ D.live ok:=mem_sdiff.mpr ⟨(mem_union.mp hm).resolve_left he,hd⟩
  obtain ⟨P,hp,hb,hr,ho⟩:=D.retained ok hl
  exact ⟨D.avoidance ok hl,P,hp,hb,⟨hr.1,hr.native⟩,ho⟩

/-- A common irreducible chart and avoidance for each nonsingleton
group. The extra condition ok is preserved at the exact assigned mark. -/
theorem groups (hp:Point Γ s R) (hS:RadicalFactors (Part21.generic R) S) :
    ∃ T ⊆ D.pool,∃ A:Surface → Labels,
      Part28.Groups (D.live ok) T (Accept w s ok) A ∧
      (∀ P ∈ T,Branch w P ∧ H.product ∉ P ∧ Chart s P (A P)) ∧
      (Γ \ seed).card ≤ (∑ f ∈ H.factors,(D.early f).card) +
        (∑ f ∈ S,(D.deleted ok f).card) + 12563142 + ∑ P ∈ T,(A P).card:=by
  obtain ⟨T,hT,A,hg,hc⟩:=Part28.assign (D.live ok) D.pool (Accept w s ok)
    (fun _ => D.retained ok)
  refine ⟨T,hT,A,hg,?_,?_⟩
  · intro P hP
    obtain ⟨hm,sub,hw⟩:=hg.1 P hP
    have hn: (A P).Nonempty:=card_pos.mp (by omega)
    obtain ⟨a,ha⟩:=hn
    obtain ⟨hb,hr,_⟩:=hw a ha
    exact ⟨hb,fun he => D.avoidance ok (sub ha) (hr.1.native he),
      Join03.common_chart hb.prime ⟨a,ha⟩
        (fun b h => ⟨(hw b h).2.1.1,(hw b h).2.1.native⟩)⟩
  · rw [D.accounting ok,Nat.add_assoc _ 12563142]
    exact Nat.add_le_add_left (hc.trans (Nat.add_le_add_right (D.pool_size hp hS) _)) _

/-- The uncovered part is a concrete sum of local excesses, measurable
even before any geometric charge theorem is supplied. -/
theorem deletion_excess (hp:Point Γ s R) (hS:RadicalFactors (Part21.generic R) S) :
    (D.removed ok).card ≤ 17862973120818575 +
      ∑ f ∈ S,((D.deleted ok f).card - deletionCap w f):=by
  rw [D.removed_count ok]
  refine le_trans ?_ (Nat.add_le_add_right (deletion_budget w hp hS) _)
  rw [← sum_add_distrib]
  exact sum_le_sum (fun _ _ => by omega)

/-- The two cost inequalities and the price merger are the remaining
hypotheses of the removal constructor. No list, assignment or count
hypothesis is required. -/
def removal (hS:RadicalFactors (Part21.generic R) S) (hs:seed.card ≤ 59600)
    (price:ℕ → ℕ → ℕ)
    (he: ∀ f ∈ H.factors,(D.early f).card ≤ price (shape4 f).b (shape4 f).j)
    (hm: ∀ x y u v,H.state x y → H.state u v → H.state (x+u) (y+v) →
      price x y + price u v ≤ price (x+u) (y+v))
    (hd: ∀ f ∈ S,(D.deleted ok f).card ≤ deletionCap w f) :
    Join03.Removal w Γ s R where
  head:=H
  seed:=seed
  seed_bound:=hs
  early:=D.early
  price:=price
  early_cost:=he
  merge:=hm
  factors:=S
  divisor:=hS.2.2.1
  rel:=hS.2.1
  base:=baseCap
  extra:=plus95 w
  base_rate:=fun f _ => base_rate f
  extra_rate:=fun f _ _ => by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  deleted:=D.deleted ok
  del_cost:=hd
  candidates:=D.pool
  allowed:=ok
  count:=D.pool_count
  cover:=D.removal_cover ok

end Allocation


end
end Koala6979.Proof05
