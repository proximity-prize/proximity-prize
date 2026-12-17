import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.LocalRingGlue
import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.Proof05Routes
import ProximityPrize.SubmissionLower.Proof05Linear
import ProximityPrize.SubmissionLower.Proof06
import ProximityPrize.SubmissionLower.Proof07Continued
/-! Allocation 01. All incidences below refer to the original scalar map. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Crit02
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row shape Shape InBox extend atJet TrueWeightLE)
open K1_13_6 (GenericField GeoJets markIdeal toGeneric separant)
open MvPolynomial (pderiv)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq one_le_totalDegree_of_irreducible)
open Koala6978.Jet4.Subcase2b (genToGeo toGen genToGeo_comp_toGen)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Join03
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ Δ:Finset K} {s:Messages} {R:Row 4} {H:Head w}
  {S:Finset Jets} {g q:Jets} {P:Surface}

theorem good (h:Part19.Messages6979 w Γ s):Part21.Good w Γ s:=
  fun a ha => ⟨h.degree a ha,h.hits a ha⟩

/-- The Hasse tests and the rank bound use a single sequence of spaces. -/
theorem source (h:Part19.Messages6979 w Γ s) :
    Proof06.Source jetColumns24000 (Part21.U w) Γ s:=
  ⟨columns_down,columns_box,columns_card,
   fun i _ hx => Part21.support_spanAt (w:=w) (t:=Part21.limit i) hx,
   fun i _ hx => Part21.simultaneous (good h) (r:=i) hx,Part21.layers,source_mass w⟩

theorem prime_mark (s:Messages) (a:K):mark s a = Proof06.point s a:=
  Part26.mark_comap _

theorem branch (hs:Proof06.Survivor (Part21.U w) P):Branch w P:=by
  obtain ⟨«Z»,hz,he,ht,hl,hv⟩:=hs.generator_test
  exact ⟨«Z»,hz,he,ht,hl,fun i W hW => hv i W (Part21.generator_mem hW)⟩

/-- A single deep physical generator controls all leading representatives. -/
theorem leading_rows (H:Head w) :
    ∃ W:Row 4,W ≠ 0 ∧ W ∈ Part21.bank w (Part21.limit 269) ∧
      ∀ f ∈ H.factors,∃ F:Row 4,Proof05.Represents f F ∧
        F^255 ∣ W ∧ (shape F).b ≤ 126 ∧ TrueWeightLE F 33759987 ∧
        TrueWeightLE F (K1.p-1):=by
  obtain ⟨W,hn,hW,_⟩:=Part21.deep_generator w
  refine ⟨W,hn,hW,?_⟩
  intro f hf
  obtain ⟨F,hF⟩:=Proof05.representative (H.irr f hf)
  have hd:f ∣ H.product:=dvd_prod_of_mem (fun x:Jets => x) hf
  have hp:f^255 ∣ Part21.generic W:=
    (pow_dvd_pow_of_dvd hd 255).trans (H.early 269 W hW)
  exact ⟨F,hF,hF.early_weight (H.top f hf).1 hn hp
    (Part21.generator_weight_deep (r:=269) (by decide) hW) (Part21.generator_shape hW).1⟩

theorem factor_box (hp:Point Γ s R) (hs:RadicalFactors (Part21.generic R) S)
    (hg:g ∈ S) :
    Irreducible g ∧ g ∣ Part21.generic R ∧ InBox (shape4 g) ⟨386,167,51⟩:=by
  have hd:g ∣ Part21.generic R:=
    (dvd_prod_of_mem (fun x:Jets => x) hg).trans hs.2.2.1
  exact ⟨hs.1 g hg,hd,Proof05.box_trans (Proof05.box_dvd (Proof05.row_nonzero hp.1) hd) hp.2.1⟩

/-- The delay is taken at the original native factor. The companion is
a derivative of the attaining *physical* generator at this same delay. -/
theorem companion (h:Part19.Messages6979 w Γ s) (hp:Point Γ s R)
    (hs:RadicalFactors (Part21.generic R) S) (hg:g ∈ S)
    (ht:0 < (shape4 g).t) (he:5 ≤ delay w g) :
    ∃ F Q:Row 4,Proof05.Represents g F ∧ TrueWeightLE F (K1.p-1) ∧
      Proof05.Companion Γ s (delay w g) F Q ∧
      Proof06.RegularPair (toGen F) (toGen Q) Γ s (delay w g):=by
  obtain ⟨hi,hd,hb⟩:=factor_box hp hs hg
  obtain ⟨F,hF⟩:=Proof05.representative hi
  obtain ⟨W,r,a,hW,hw,hr,hdv,hn⟩:=attaining (w:=w) (f:=g)
    (show 0 < delay w g by omega) le_rfl
  have hchar: (shape4 g).t < K1.p:=hb.2.2.trans_lt (by decide)
  have hO (γ:K) (hγ:γ ∈ Γ):K1_13.OrderAt W (extend (s γ)) (delay w g+a):=
    fun m hm => (show delay w g+a ≤ r by omega).trans
      (Part21.generator_order (good h) (r:=r) hW γ hγ m hm)
  let Q:=separant^[a] W
  have hQ:Proof05.Companion Γ s (delay w g) F Q:=
    Proof05.physical_companion hi ht hchar hF hw (Part21.generator_shape hW) hO hdv hn
  have hi' :Irreducible (Part25.nativeRow F):=by
    obtain ⟨u,hu,hu'⟩:=hF.eq
    rw [hu',mul_comm]
    exact (associated_mul_unit_right g _ ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)).irreducible hi
  have hFb: (toGen F).totalDegree ≤ 386:=
    (Join14.native_row_degree F).trans (show (shape F).b ≤ 386 by rw [hF.shape_eq]; exact hb.1)
  have hQb: (toGen Q).totalDegree ≤ 32160:= (Join14.native_row_degree Q).trans hQ.box.1
  refine ⟨F,Q,hF,hF.point_weight ht hp.1 hd hp.2.2.1,hQ,
    ⟨hi',Join14.native_row_rel hF.irr hQ.proper,Nat.mul_le_mul hFb hQb⟩,?_,?_,Q,rfl,
    hQ.weight⟩
  · change InBox (shape4 (Part25.nativeRow Q)) _
    rw [Proof05.row_shape]
    exact hQ.box
  · intro γ hγ
    rw [← prime_mark]
    exact hQ.orders γ hγ

/-- A native prime has a unique chosen lift on the nonsplit locus.
This avoids a choice depending on the individual label. -/
def lifted (P:Surface):=P.map Part26.extendJets

def Allowed (w:Word) (s:Messages) (γ:K) (P:Surface):Prop:=
  Proof06.Survivor (Part21.U w) P ∧ Proof07.Incident (lifted P) (extend (s γ))

theorem lift_spec (h:Proof06.Survivor (Part21.U w) P):Proof06.Lift P (lifted P):=by
  obtain ⟨«Z»,hZ,he,_⟩:=h
  unfold lifted
  rwa [he]

theorem native_witness {γ:K} (h:Proof06.Incidence (Part21.U w) s γ P) :
    Witness s γ P:=by
  obtain ⟨hs,hm,f,hf,hb,hr,_⟩:=h
  have hz:=lift_spec hs
  refine ⟨⟨lifted P,hz.prime,hz.over,Part26.branch_through_mark (hz.over.le.trans hm)⟩,
    f,⟨hf,Koala6978.Jet4.Subcase2bCore.mem_box4Submodule_iff.mpr hb⟩,?_⟩
  rwa [prime_mark]

def Kept (w:Word) (s:Messages) (γ:K) (P:Surface):Prop:=
  Witness s γ P ∧ Allowed w s γ P

/-- Membership and its successor are tested on the lift of this exact
prime. The complement of the charged set excludes *every* simple curve. -/
theorem kept_unpaid {γ:K} (hγ:γ ∈ Γ) (c:Proof07.Cut)
    (hb:InBox (shape c.F) ⟨386,168,51⟩)
    (hs:Proof06.Survivor (Part21.U w) P)
    (hm:P ≤ Proof06.point s γ) (hf:toGen c.F ∈ P)
    (hr:pderiv 3 (toGen c.F) ∉ Proof06.point s γ)
    (hi:Proof06.Stable (Proof06.flow (toGen c.F)) P)
    (hz: (K1_13_6.intersectionIdeal c.F c.Q).IsMinimalPrime (lifted P))
    (hl: (c.l:ℕ∞) ≤ K1_13_6.cycleLength
      (K1_13_6.intersectionIdeal c.F c.Q) (lifted P) hz.isPrime)
    (hno:γ ∉ c.paid Γ s):Kept w s γ P:=by
  have hZ:=lift_spec hs
  have hv:InBox (shape4 (toGen c.F)) Proof06.chartBox:=by
    change InBox (shape4 (Part25.nativeRow c.F)) _
    rw [Proof05.row_shape]
    exact hb
  have hi' :=Proof06.stable_chart hZ hf hi (f:=c.F) (u:=1) (one_mul _).symm
  have hreg:atJet (separant c.F) (extend (s γ)) ≠ 0:=by
    intro hzero
    apply hr
    rw [← Proof06.sep_native]
    exact (Proof06.native_mark_row _ _).mpr hzero
  refine ⟨native_witness (w:=w) ⟨hs,hm,toGen c.F,hf,hv,hr,hi⟩,hs,c.F,?_,
    c.open_of_unpaid hγ hno ⟨hz,hl,(hZ.row_mem _).mpr hf,hi',
      Part26.branch_through_mark (hZ.over.le.trans hm),hreg⟩⟩
  exact Proof05.box_trans hb ⟨by decide,by decide,by decide⟩

/-- Both equations in this assertion are physical. The native cycle
weight of their pair is a lower bound for the length on the lift. -/
theorem regular_kept {γ:K} (hγ:γ ∈ Γ) {F Q:Row 4}
    (hb:Proof05.FitsPoint F) (hm: (Ideal.span {toGen F,toGen Q}).IsMinimalPrime P)
    (pair:Proof06.Pair (toGen F) (toGen Q))
    (hs:Proof06.Survivor (Part21.U w) P) (hP:P ≤ Proof06.point s γ)
    (hr:pderiv 3 (toGen F) ∉ Proof06.point s γ)
    (hi:Proof06.Stable (Proof06.flow (toGen F)) P)
    (hn:3 ≤ Proof06.mult (toGen F) (toGen Q) P)
    (hno:γ ∉ (Proof07.Cut.mk F Q 3 (shape F).b).paid Γ s) :
    Kept w s γ P:=by
  have hZ:=lift_spec hs
  have ef:Part26.extendJets (toGen F) = toGeneric F:=Join14.extend_row F
  have eq:Part26.extendJets (toGen Q) = toGeneric Q:=Join14.extend_row Q
  have hz: (K1_13_6.intersectionIdeal F Q).IsMinimalPrime (lifted P):=by
    have h:=Part26.lift_minimal hm hZ.prime hZ.over
    rw [Join14.extend_span,ef,eq] at h
    exact h
  have hl:=Join14.pair_length_le (g:=toGen F) (q:=toGen Q) hm.isPrime hZ.prime hZ.over
  rw [pair.length_eq hm,ef,eq] at hl
  exact kept_unpaid hγ ⟨F,Q,3,(shape F).b⟩
    ⟨hb.1,hb.2.1.trans (by decide),hb.2.2⟩ hs hP
    (hm.le (Ideal.subset_span (by simp))) hr hi hz ((Nat.cast_le.mpr hn).trans hl) hno

/-- The actual retained groups suffice for (9.1), including labels
which came from different charts or different factors of the point row. -/
theorem retained_groups (h:Part19.Messages6979 w Γ s)
    {T:Finset Surface} {A:Surface → Finset K}
    (hg: ∀ P ∈ T,2 ≤ (A P).card ∧ A P ⊆ Γ ∧ ∀ a ∈ A P,Allowed w s a P)
    (hd: ∀ P Q,P ≠ Q → Disjoint (A P) (A Q)) :
    ∃ D:Proof07.Retained h,D.T = T ∧ D.bin = A ∧ D.over = lifted:=by
  have hn (P:Surface) (hp:P ∈ T): (A P).Nonempty:=
    card_pos.mp (lt_of_lt_of_le (by decide:0 < 2) (hg P hp).1)
  have hz (P:Surface) (hp:P ∈ T):Proof06.Lift P (lifted P):=by
    obtain ⟨a,ha⟩:=hn P hp
    exact lift_spec ((hg P hp).2.2 a ha).1
  refine ⟨⟨T,A,lifted,fun P hp => (hz P hp).over,?_,fun P hp => (hg P hp).1,hd⟩,
    rfl,rfl,rfl⟩
  intro P hp
  exact Classical.choice (Proof07.common_surface h (hz P hp).prime (hz P hp).height
    (hg P hp).2.1 (hn P hp) (fun a ha => ((hg P hp).2.2 a ha).2))

section Ledger

def baseFee (g:Jets):=
  286230000000000 * ((shape4 g).b + 36*(shape4 g).j) / 121

def extraFee (w:Word) (g:Jets):=1500000000000000 * Part27.adjust95 (ν g) (delay w g) / 63

def rate (w:Word) (g:Jets):=
  baseFee g + if delay w g ≤ 89 then extraFee w g else 0

def limit (g:Jets):= (shape4 g).b * (32160+(shape4 g).b+1)

def outside (Γ seed:Finset K) (s:Messages) (H:Head w) (g:Jets):=
  (incident Γ seed s g).filter fun a => H.product ∉ mark s a

/-- All regular unpaid incidences are available, including overlaps.
Only a label with no such incidence on the entire list is deleted. -/
def lacking (w:Word) (s:Messages) (Δ:Finset K) (T:Finset Surface):=
  Δ.filter fun a => ¬ ∃ P ∈ T,Kept w s a P

def Covered (w:Word) (s:Messages) (Δ:Finset K) (g:Jets):Prop:=
  ∃ T:Finset Surface,T.card ≤ limit g ∧ (lacking w s Δ T).card ≤ rate w g

theorem covered_empty (g:Jets) (w:Word) (s:Messages):Covered w s ∅ g:=
  ⟨∅,by simp,by simp [lacking]⟩

theorem covered_full_delete (h:Δ.card ≤ rate w g):Covered w s Δ g:=
  ⟨∅,by simp,(card_le_card (filter_subset _ _)).trans h⟩

/-- This is numerical input for the dynamic program on subproduct shapes.
Neither the recurrence nor the single-factor charge is used on an
unattainable state. -/
structure HeadBook (Γ:Finset K) (s:Messages) (H:Head w) where
  seed:Finset K
  bound:seed.card ≤ 59600
  price:ℕ → ℕ → ℕ
  first: ∀ g ∈ H.factors,(incident Γ seed s g).card ≤ price (shape4 g).b (shape4 g).j
  merge: ∀ x y u v,H.state x y → H.state u v → H.state (x+u) (y+v) →
    price x y + price u v ≤ price (x+u) (y+v)
  fee:price (shape4 H.product).b (shape4 H.product).j ≤ Part27.combinedBudget

def Plan (h:Part19.Messages6979 w Γ s) (H:Head w) (cap:ℕ):Prop:=
  ∀ D:Proof07.Retained h,D.T.Nonempty →
    ∀ hb: (∀ P ∈ D.T,Branch w P),(∀ P ∈ D.T,H.product ∉ P) →
    Strategy H hb (fun P => (D.bin P).card) cap

theorem mixed_plan (h:Part19.Messages6979 w Γ s) {cap:ℕ}
    (plan:Plan h H cap)
    {T:Finset Surface} {A:Surface → Finset K}
    (hne:T.Nonempty)
    (hg: ∀ P ∈ T,2 ≤ (A P).card ∧ A P ⊆ Γ ∧ ∀ a ∈ A P,Allowed w s a P)
    (hd: ∀ P Q,P ≠ Q → Disjoint (A P) (A Q))
    (hb: ∀ P ∈ T,Branch w P) (ha: ∀ P ∈ T,H.product ∉ P) :
    Part41.MixedPairs (data (fun P => (A P).card) hb) ∧
      Strategy H hb (fun P => (A P).card) cap:=by
  obtain ⟨D,rfl,rfl,_⟩:=retained_groups h hg hd
  exact ⟨D.mixed,plan D hne hb ha⟩

/-- Independent finite choices at each radical factor produce one
Removal. The native index of an overlapping group is never duplicated. -/
theorem assemble (h:Part19.Messages6979 w Γ s)
    (hs:RadicalFactors (Part21.generic R) S)
    (hc: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a)
    (B:HeadBook Γ s H)
    (hcover: ∀ g ∈ S,Covered w s (outside Γ B.seed s H g) g)
    (plan:Plan h H
      (Part27.combinedBudget - B.price (shape4 H.product).b (shape4 H.product).j)) :
    ∃ D:Removal w Γ s R,D.Payable:=by
  have pickList (g:Jets): ∃ T:Finset Surface,g ∈ S →
      T.card ≤ limit g ∧ (lacking w s (outside Γ B.seed s H g) T).card ≤ rate w g:=by
    by_cases hg:g ∈ S
    · obtain ⟨T,ht⟩:=hcover g hg
      exact ⟨T,fun _ => ht⟩
    · exact ⟨∅,fun e => (hg e).elim⟩
  choose T hT using pickList
  let L:LocalPayments Γ s H S:= {
    seed:=B.seed
    seed_bound:=B.bound
    price:=B.price
    early_cost:=B.first
    merge:=B.merge
    base:=baseFee
    extra:=extraFee w
    base_rate:=fun g _ => by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    extra_rate:=fun g _ _ => by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    deleted:=fun g => lacking w s (outside Γ B.seed s H g) (T g)
    del_cost:=fun g hg => (hT g hg).2
    primes:=T
    count:=fun g hg => (hT g hg).1
    allowed:=fun _ a P => Allowed w s a P
    assign:=by
      intro g hg a ha hn he hm hdel
      have hx:a ∈ outside Γ B.seed s H g:=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hn⟩,hm⟩,he⟩
      have keep: ∃ P ∈ T g,Kept w s a P:=by
        by_contra h'
        exact hdel (mem_filter.mpr ⟨hx,h'⟩)
      obtain ⟨P,hP,hw,hal⟩:=keep
      exact ⟨P,hP,branch hal.1,hw,hal⟩
  }
  refine ⟨L.assemble hs hc,B.fee,?_⟩
  intro U A hn _ hg hd _ hb ha
  refine mixed_plan h plan hn ?_ hd hb ha
  intro P hp
  obtain ⟨hm,sub,hw⟩:=hg P hp
  refine ⟨hm,fun a h' => (mem_sdiff.mp (sub h')).1,?_⟩
  intro a h'
  obtain ⟨_,_,_,_,hal⟩:= (hw a h').2
  exact hal

end Ledger

section Cycle
open Part23 (Slices Upper Lower delta)
open Koala6978.Jet4.AlgGeo (cycleLength cycleLength_pos)
variable {k A:Type*} [Field k] [CommRing A] [Algebra k A]
  {V:Slices k A} {J «Z» :Ideal A} {B:ℝ}

/-- A nonzero constant survives every proper quotient. -/
theorem rank_one (one:1 ∈ V.space 0) (hj:J ≠ ⊤) (n:ℕ) :
    1 ≤ Part23.H V J n:=by
  let y:Part23.imageSlice J (V.space n):=
    ⟨Ideal.Quotient.mk J 1,1,V.mono (Nat.zero_le _) one,rfl⟩
  have hy:y ≠ 0:=by
    intro e
    have hx:Ideal.Quotient.mk J 1 = 0:=congrArg Subtype.val e
    exact hj (J.eq_top_of_isUnit_mem (Ideal.Quotient.eq_zero_iff_mem.mp hx) isUnit_one)
  letI:Nontrivial (Part23.imageSlice J (V.space n)):= ⟨y,0,hy⟩
  exact Module.finrank_pos

theorem zero_rank (hb:Upper V J 0 B) (n:ℕ): (Part23.H V J n:ℝ) ≤ B:=by
  refine hb _ ⟨Nat.cast_nonneg _,n,fun m => ?_⟩
  simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
    (Nat.cast_le (α:=ℝ)).mpr (Part23.H_mono V J (Nat.le_add_left n m))

/-- A bounded zero-dimensional filtration forces minimality at every
incident prime. This also works at nonreduced zero-dimensional cuts. -/
theorem zero_minimal (one:1 ∈ V.space 0) (hb:Upper V J 0 B)
    (hz: «Z».IsPrime) (hle:J ≤ «Z»):J.IsMinimalPrime «Z» :=by
  refine ⟨⟨hz,hle⟩,?_⟩
  intro Q hQ hQZ
  by_contra hnot
  obtain ⟨x,hx,hx'⟩:=Set.not_subset.mp
    (show ¬ («Z» :Set A) ⊆ (Q:Set A) from hnot)
  obtain ⟨c,hc⟩:=V.shift x
  have hproper:Q ⊔ Ideal.span {x} ≠ ⊤ :=by
    have he:Q ⊔ Ideal.span {x} ≤ «Z» :=
      sup_le hQZ ((Ideal.span_singleton_le_iff_mem «Z»).mpr hx)
    exact fun ht => hz.ne_top (top_unique (ht ▸ he))
  have growth (m:ℕ): ∃ n,m ≤ Part23.H V Q n:=by
    induction m with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n,hn⟩:=ih
      have hstep:=Part23.H_step V Q x hc n
      rw [(Part23.RegularMod.of_prime hQ.1 hx').colon_eq] at hstep
      exact ⟨n+c,by have:=rank_one one hproper (n+c); omega⟩
  obtain ⟨m,hm⟩:=exists_nat_gt B
  obtain ⟨n,hn⟩:=growth m
  exact hm.not_ge ((Nat.cast_le.mpr hn).trans (zero_rank (hb.of_le hQ.2) n))

variable [IsNoetherianRing A]

theorem weight_pos (V:Slices k A) (hm:J.IsMinimalPrime «Z») :
    1 ≤ cycleWeight J «Z» :=by
  letI:=hm.isPrime
  have hf:= (Part23.prime_filtration V J ∅ (by simp)).1 «Z» hm
  have hp:1 ≤ cycleLength J «Z» :=cycleLength_pos hm.le
  unfold cycleWeight
  rw [dite_eq_left hm.isPrime]
  have he:=ENat.natCast_toNat hf
  exact ENat.natCast_le_natCast.mp (by rw [he]; simpa using hp)

/-- Count independent point demands with their local lengths. Each mark
is indexed only once, even if it lies on multiple earlier components. -/
theorem points (one:1 ∈ V.space 0) (hb:Upper V J 0 B)
    (M:K → Ideal A) (inj:Set.InjOn M (Δ:Set K))
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (hi: ∀ a ∈ Δ,J ≤ M a)
    (r:K → ℕ) (hr: ∀ a ∈ Δ,r a ≤ cycleWeight J (M a)) :
    ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤ B:=by
  have hm («Z» :Ideal A) (hz: «Z» ∈ Δ.image M):J.IsMinimalPrime «Z» :=by
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hz
    exact zero_minimal one hb (hp a ha) (hi a ha)
  have h:=Part23.prime_budget V J (Δ.image M) hm hb
  rw [sum_image inj] at h
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum ?_) h
  intro a ha
  have hδ:1 ≤ delta V (M a) 0:=by
    refine (hb.of_le (hi a ha)).at_delta 1 ⟨by norm_num,0,fun n => ?_⟩
    simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
      (Nat.cast_le (α:=ℝ)).mpr (rank_one one (hp a ha).ne_top (n+0))
  exact (Nat.cast_le.mpr (hr a ha)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hδ)

/-- Uniform rate on each minimal prime, after restriction to an open.
Both the sum over local lengths and the restriction are proved here. -/
theorem cycle_pay {d:ℕ} (hb:Upper V J d B)
    (M:K → Ideal A) (u:A)
    (select:Ideal A → Prop)
    (hj: ∀ a ∈ Δ,∃ «Z»,J.IsMinimalPrime «Z» ∧ select «Z» ∧ «Z» ≤ M a)
    (hu: ∀ a ∈ Δ,u ∉ M a) {c:ℝ} (hc:0 ≤ c)
    (pay: ∀ «Z» :Ideal A,J.IsMinimalPrime «Z» → u ∉ «Z» → select «Z» →
      ∀ L ⊆ Δ,L.Nonempty → (∀ a ∈ L,«Z» ≤ M a) →
        (L.card:ℝ) ≤ c * ((cycleWeight J «Z» :ℝ) * delta V «Z» d)) :
    (Δ.card:ℝ) ≤ c*B:=by
  let J' :=Proof04.sat u J
  let T:=J'.minimalPrimesFinset.filter select
  have hsub:J ≤ J' :=Proof04.le_sat u J
  have hT («Z» :Ideal A) (hz: «Z» ∈ T):J'.IsMinimalPrime «Z» :=
    Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp hz).1
  have lift (a:K) (ha:a ∈ Δ): ∃ «Z» ∈ T,«Z» ≤ M a:=by
    obtain ⟨«Z»,hz,sel,hle⟩:=hj a ha
    have ho:u ∉ «Z» :=fun e => hu a ha (hle e)
    exact ⟨«Z»,mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr
      ((Proof04.minimal_sat ho).mpr hz),sel⟩,hle⟩
  obtain ⟨L,hL⟩:=Proof05.choose_fibres Δ T (fun a «Z» => «Z» ≤ M a) lift
  have h:=mul_le_mul_of_nonneg_left
    (Part23.prime_budget V J' T hT (hb.of_le hsub)) hc
  rw [hL.count,Nat.cast_sum]
  rw [mul_sum] at h
  refine le_trans (sum_le_sum ?_) h
  intro «Z» hz
  have hn:=hT «Z» hz
  have ho:u ∉ «Z» :=Proof04.sat_minimal_avoids hn
  rcases (L «Z»).eq_empty_or_nonempty with h0 | hne
  · rw [h0,card_empty,Nat.cast_zero]
    exact mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _)
      (hb.of_le (hsub.trans hn.le)).delta_nonneg)
  rw [show cycleWeight J' «Z» = cycleWeight J «Z» from Proof04.sat_cycle hn.isPrime ho]
  exact pay «Z» ((Proof04.minimal_sat ho).mp hn) ho (mem_filter.mp hz).2
    _ (hL.inside «Z» hz) hne (hL.on «Z» hz)

end Cycle

section Sites
open Part23 (Slices Upper delta)

def lambda:ℝ:=262144 * 133500 / 179516

theorem lambda_pos:0 < lambda:=by unfold lambda; norm_num

def hits (w:Word) (s:Messages) (Δ:Finset K) (i:I):=
  Δ.filter fun a => (s a).eval (node i) = w i

def miss (w:Word) (s:Messages) (Δ:Finset K) (i:I):=
  ∃ a ∈ Δ,(s a).eval (node i) ≠ w i

/-- Proper coefficient sections only have to be produced for sites
with an actual miss on this piece. This includes the integral rounding. -/
theorem pay_integral (h:Occupancy w Γ s) (sub:Δ ⊆ Γ)
    {D:ℝ} (hD:1 ≤ D)
    (hc: ∀ i,miss w s Δ i → ((hits w s Δ i).card:ℝ) ≤ D) :
    (Δ.card:ℝ) ≤ 2*D:=by
  have hd:1 ≤ ⌊D⌋₊ :=Nat.le_floor (by simpa using hD)
  have hn:=h Δ sub ⌊D⌋₊ hd (fun i hi => Nat.le_floor (hc i hi))
  have hx: (Δ.card:ℝ) ≤ ((2 * ⌊D⌋₊ :ℕ):ℝ):=Nat.cast_le.mpr hn
  rw [Nat.cast_mul,Nat.cast_ofNat] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

/-- The common set is recalculated after every restriction, and all
weights may vary on that same subset. The scaled estimate in
Part19.weighted_site keeps the coefficient of lambda while using
133483 minus the common-hit count for the Taylor prefix. -/
theorem pay_weighted (h:Part19.Messages6979 w Δ s) (r:K → ℕ)
    {D:ℝ}
    (single:Δ.card ≤ 1 → ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤ lambda*D)
    (tests: ∀ i,miss w s Δ i →
      ((∑ a ∈ hits w s Δ i,r a:ℕ):ℝ) ≤
        ((133483 - (Part19.commonHits w Δ s).card:ℕ):ℝ)*D) :
    ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤ lambda*D:=by
  by_cases hm:1 < Δ.card
  · obtain ⟨i,hi,_,hc⟩:=Part19.weighted_site h hm r
    let l:=133483 - (Part19.commonHits w Δ s).card
    have hl:0 < l:=Nat.sub_pos_of_lt (Nat.lt_succ_of_le ((h.common_le hm).trans (by decide : 133474 ≤ 133482)))
    have hcast:179516 * (l:ℝ) * ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤
        133500 * 262144 * ((∑ a ∈ hits w s Δ i,r a:ℕ):ℝ):=by
      exact_mod_cast hc
    have step:=hcast.trans (mul_le_mul_of_nonneg_left (tests i hi) (by norm_num))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 179516 * (l:ℝ) by positivity)
    exact step.trans_eq (by unfold lambda; dsimp only [l]; ring)
  exact single (le_of_not_gt hm)

variable {k A:Type*} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {V:Slices k A} {M:K → Ideal A} {«Z» :Ideal A} {B:ℝ}

/-- A proper section with the specified local orders. The cost is an
integer number of steps along the filtration, prior to averaging. -/
def Test (V:Slices k A) (M:K → Ideal A) («Z» :Ideal A)
    (L:Finset K) (r:K → ℕ) (p:ℕ):Prop:=
  ∃ y:A,y ∉ «Z» ∧
    (∀ n,∀ x ∈ V.space n,y*x ∈ V.space (n+p)) ∧
    ∀ a ∈ L,y ∈ M a ∧ r a ≤ cycleWeight («Z» ⊔ Ideal.span {y}) (M a)

theorem test_count (one:1 ∈ V.space 0)
    (hz: «Z».IsPrime) (hb:Upper V «Z» 1 B)
    (inj:Set.InjOn M (Δ:Set K)) (hp: ∀ a ∈ Δ,(M a).IsPrime)
    (hi: ∀ a ∈ Δ,«Z» ≤ M a)
    {L:Finset K} (hl:L ⊆ Δ) {r:K → ℕ} {p:ℕ} (pos:0 < p)
    (test:Test V M «Z» L r p) :
    ((∑ a ∈ L,r a:ℕ):ℝ) ≤ (p:ℝ)*delta V «Z» 1:=by
  obtain ⟨y,hy,cost,hL⟩:=test
  have cut:=Part23.cut_upper (F:=V) (d:=0) (Part23.RegularMod.of_prime hz hy) pos
    (by decide:0 < 1) (fun n x hx => by rw [pow_one]; exact cost n x hx) hb.at_delta
  rw [Nat.cast_one,div_one] at cut
  exact points one cut M (inj.mono hl) (fun a ha => hp a (hl ha))
    (fun a ha => sup_le (hi a (hl ha)) ((Ideal.span_singleton_le_iff_mem _).mpr (hL a ha).1))
    r (fun a ha => (hL a ha).2)

/-- For direct charts take t = 2, for graph charts take t = 1.
A singleton needs just a coordinate cut of cost at most four. -/
def SiteTests (V:Slices k A) (M:K → Ideal A) («Z» :Ideal A)
    (w:Word) (s:Messages) (L:Finset K) (r:K → ℕ) (t:ℕ):Prop:=
  (L.card ≤ 1 → Test V M «Z» L r 4) ∧
  ∀ i,miss w s L i → Test V M «Z» (hits w s L i) r
    ((133483 - (Part19.commonHits w L s).card)*t)

theorem pay_curve (hm:Part19.Messages6979 w Δ s)
    (one:1 ∈ V.space 0) (hz: «Z».IsPrime) (hb:Upper V «Z» 1 B)
    (inj:Set.InjOn M (Δ:Set K)) (hp: ∀ a ∈ Δ,(M a).IsPrime)
    (hi: ∀ a ∈ Δ,«Z» ≤ M a)
    {r:K → ℕ} {t:ℕ} (ht:0 < t) (tests:SiteTests V M «Z» w s Δ r t) :
    ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤ ((t:ℝ)*lambda)*delta V «Z» 1:=by
  rw [mul_comm (t:ℝ),mul_assoc]
  refine pay_weighted hm r ?_ ?_
  · intro hs
    have h:=test_count one hz hb inj hp hi (Subset.refl Δ) (by decide:0 < 4) (tests.1 hs)
    rw [← mul_assoc]
    have h1: (1:ℝ) ≤ t:=by exact_mod_cast (show 1 ≤ t from ht)
    have h4: ((4:ℕ):ℝ) ≤ lambda * t:=
      (show ((4:ℕ):ℝ) ≤ lambda by norm_num [lambda]).trans
        (le_mul_of_one_le_right lambda_pos.le h1)
    exact h.trans (mul_le_mul_of_nonneg_right h4 hb.delta_nonneg)
  · intro i hi'
    by_cases hs:Δ.card ≤ 1
    · have he:hits w s Δ i = ∅ :=by
        obtain ⟨a,ha,hno⟩:=hi'
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb'
        obtain ⟨hb',hit⟩:=mem_filter.mp hb'
        exact hno (by rw [card_le_one.mp hs a ha b hb']; exact hit)
      rw [he,sum_empty,Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb.delta_nonneg)
    have hl:0 < 133483 - (Part19.commonHits w Δ s).card:=
      Nat.sub_pos_of_lt (Nat.lt_succ_of_le ((hm.common_le (lt_of_not_ge hs)).trans (by decide : 133474 ≤ 133482)))
    have h:=test_count one hz hb inj hp hi (filter_subset _ Δ) (Nat.mul_pos hl ht) (tests.2 i hi')
    rwa [Nat.cast_mul,mul_assoc] at h

/-- Local demand from the components of an actual divisor. A point
may draw from several curves. No global point-count bound occurs here. -/
def Demand (V:Slices k A) (M:K → Ideal A) (J:Ideal A)
    (w:Word) (s:Messages) (Δ:Finset K) (r t:ℕ):Prop:=
  ∃ (T:Finset (Ideal A)) (m:Ideal A → K → ℕ),
    (∀ «Z» ∈ T,J.IsMinimalPrime «Z») ∧
    (∀ a ∈ Δ,r ≤ ∑ «Z» ∈ T,cycleWeight J «Z» * m «Z» a) ∧
    ∀ «Z» ∈ T,
      let L:=Δ.filter fun a => «Z» ≤ M a
      (∀ a ∈ Δ,¬ «Z» ≤ M a → m «Z» a = 0) ∧
      (L.Nonempty → SiteTests V M «Z» w s L (m «Z») t)

theorem pay_demand (hm:Part19.Messages6979 w Δ s)
    (one:1 ∈ V.space 0) (inj:Set.InjOn M (Δ:Set K))
    (hp: ∀ a ∈ Δ,(M a).IsPrime) {J:Ideal A} (hb:Upper V J 1 B)
    {r t:ℕ} (ht:0 < t) (h:Demand V M J w s Δ r t) :
    (r:ℝ)*Δ.card ≤ ((t:ℝ)*lambda)*B:=by
  obtain ⟨T,m,hT,hpt,hsite⟩:=h
  have lo:r*Δ.card ≤ ∑ «Z» ∈ T,cycleWeight J «Z» * ∑ a ∈ Δ,m «Z» a:=by
    calc
      _ = ∑ _a ∈ Δ,r:=by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ a ∈ Δ,∑ «Z» ∈ T,cycleWeight J «Z» * m «Z» a:=sum_le_sum hpt
      _ = _:=by rw [sum_comm]; simp only [mul_sum]
  have low: (r:ℝ)*Δ.card ≤
      ∑ «Z» ∈ T,(cycleWeight J «Z» :ℝ)*((∑ a ∈ Δ,m «Z» a:ℕ):ℝ):=by
    simpa only [Nat.cast_mul,Nat.cast_sum] using (Nat.cast_le (α:=ℝ)).mpr lo
  have up:=mul_le_mul_of_nonneg_left (Part23.prime_budget V J T hT hb)
    (mul_nonneg (Nat.cast_nonneg t) lambda_pos.le)
  rw [mul_sum] at up
  refine low.trans (le_trans (sum_le_sum ?_) up)
  intro «Z» hz
  rw [mul_left_comm ((t:ℝ)*lambda)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let L:=Δ.filter fun a => «Z» ≤ M a
  have sub:L ⊆ Δ:=filter_subset _ _
  have eq: ∑ a ∈ Δ,m «Z» a = ∑ a ∈ L,m «Z» a:=
    (sum_subset sub (fun a ha hn => (hsite «Z» hz).1 a ha
      (fun he => hn (mem_filter.mpr ⟨ha,he⟩)))).symm
  rw [eq]
  have hu:=hb.of_le (hT «Z» hz).le
  rcases L.eq_empty_or_nonempty with he | ne
  · rw [he,sum_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) lambda_pos.le) hu.delta_nonneg
  exact pay_curve (hm.mono sub) one (hT «Z» hz).isPrime hu (inj.mono sub)
    (fun a ha => hp a (sub ha)) (fun _ ha => (mem_filter.mp ha).2) ht ((hsite «Z» hz).2 ne)

end Sites

section Direct
open Part23 (Slices Upper delta four)
open Part26 (q0)
open Proof06 (point mult components)

theorem mark_inj (hm:Part19.Messages6979 w Γ s) :
    Set.InjOn (point s) (Γ:Set K):=by
  intro a ha b hb he
  let y:Row 4:=MvPolynomial.X 0 - MvPolynomial.C (extend (s a))
  have h:toGen y ∈ point s a:=by
    rw [show point s a = Part26.nativeMark (extend (s a)) from rfl,Proof06.native_mark_row]
    simp [y,atJet,K1_13.jet]
  rw [he] at h
  have heq:= (Proof06.native_mark_row y (extend (s b))).mp h
  have hx:extend (s b) = extend (s a):=by simpa [y,atJet,K1_13.jet,sub_eq_zero] using heq
  exact hm.extend_injective ha hb hx.symm

theorem factorial {a:K} (hg:g ∈ point s a) (hs:pderiv 3 g ∉ point s a) :
    Proof06.FactorialAt g (extend (s a)):=
  Proof06.factorialAt_of_regular hg hs (fun hx hy => Join14.mark_factorial hx hy)

theorem filter_one {r t:ℕ} (W:Part23.Weights r t)
    {v:Part23.Caps t} (hv: ∀ i,0 < v i) :
    (1:Part23.Jets GenericField r) ∈ (W.along GenericField v hv).space 0:=by
  apply W.mem_box.mpr
  intro i
  change MvPolynomial.weightedTotalDegree (W.wt i) 1 ≤ _
  rw [← MvPolynomial.C_1,MvPolynomial.weightedTotalDegree_C]
  exact Nat.zero_le _

def plane {b j:ℕ} (hb:0 < b) (hj:0 < j):Slices GenericField Jets:=
  four.along GenericField ![b,j] (by intro i; fin_cases i; exact hb; exact hj)

variable {b j:ℕ}

/-- Convert a rational slope test to the exact integral shift needed
for the power-copy argument, using b*j as a common denominator. -/
theorem direct_upper (hb:0 < b) (hj:0 < j) (hp:P.IsPrime)
    {B:ℝ} (up:Upper (plane hb hj) P 2 B)
    {x:Jets} (hx:x ∉ P) (hd:0 < x.totalDegree)
    {c:ℚ} (fit:Part25.FitsSlope x b j c) :
    Upper (plane hb hj) (P ⊔ Ideal.span {x}) 1
      ((c:ℝ) * delta (plane hb hj) P 2):=by
  let u:=MvPolynomial.weightedTotalDegree (1:Fin 4 → ℕ) x
  let v:=MvPolynomial.weightedTotalDegree Fin.val x
  let p:=max (j*u) (b*v)
  have hu:0 < u:=by unfold u; rwa [MvPolynomial.weightedTotalDegree_one]
  have hp' :0 < p:=lt_of_lt_of_le (Nat.mul_pos hj hu) (le_max_left _ _)
  have hcost: (b*j) • four.degrees x ≤ p • (![b,j]:Part23.Caps 2):=by
    intro i
    simp only [Pi.smul_apply,nsmul_eq_mul]
    fin_cases i
    · change b*j*u ≤ p*b
      rw [mul_assoc,mul_comm p]
      exact Nat.mul_le_mul_left _ (le_max_left _ _)
    · change b*j*v ≤ p*j
      rw [mul_comm b j,mul_assoc,mul_comm p]
      exact Nat.mul_le_mul_left _ (le_max_right _ _)
  have hle: (p:ℚ) / ((b*j:ℕ):ℚ) ≤ c:=by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hb hj): (0:ℚ) < (b*j:ℕ))).mpr
    unfold p
    rw [Nat.cast_max,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    exact max_le
      ((mul_le_mul_of_nonneg_left fit.1 (Nat.cast_nonneg j)).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_left fit.2 (Nat.cast_nonneg b)).trans_eq (by ring))
  have hle' : (p:ℝ) / ((b*j:ℕ):ℝ) ≤ (c:ℝ):=by
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr hle
  have h:=Part23.cut_upper (F:=plane hb hj) (d:=1)
    (Part23.RegularMod.of_prime hp hx) hp' (Nat.mul_pos hb hj)
    (four.shift_box (four.pow_box (four.mem_box.mpr (le_refl (four.degrees x))) (b*j))
      p hcost) up.at_delta
  exact fun a ha => (h a ha).trans (mul_le_mul_of_nonneg_right hle' up.delta_nonneg)

/-- Geometric input at the proper cuts, independent of their prices.
For each marked point one needs a local allocation of its order to
the incident curves, with the resulting final site tests. -/
def Sections (w:Word) (s:Messages) (L:Finset K) (P:Surface)
    (hb:0 < b) (hj:0 < j) (t:ℕ):Prop:=
  ∀ x:Jets,x ∉ P → ∀ r:ℕ,0 < r →
    (∀ a ∈ L,x ∈ point s a ^ r ⊔ P) →
      Demand (plane hb hj) (point s) (P ⊔ Ideal.span {x}) w s L r t

theorem charge (hm:Part19.Messages6979 w Γ s)
    (hb:0 < b) (hj:0 < j) (hp:P.IsPrime) {B:ℝ}
    (up:Upper (plane hb hj) P 2 B) {t:ℕ} (ht:0 < t)
    {z u:ℚ} (hu:0 < u) (cut:Proof06.Cut g P Γ s b j z u)
    (sub:Δ ⊆ Γ) (ne:Δ.Nonempty)
    (hi: ∀ a ∈ Δ,P ≤ point s a)
    (reg: ∀ a ∈ Δ,g ∈ point s a ∧ pderiv 3 g ∉ point s a)
    (hsite:Sections w s Δ P hb hj t) :
    (Δ.card:ℝ) ≤ ((t:ℝ)*lambda*(z:ℝ)/(u:ℝ))*delta (plane hb hj) P 2:=by
  obtain ⟨x,r,c,hx,hr,hc,fit,price,contact⟩:=cut
  have hxM (a:K) (ha:a ∈ Δ):x ∈ point s a ^ r ⊔ P:=
    contact a (sub ha) (hi a ha) (factorial (reg a ha).1 (reg a ha).2)
  obtain ⟨a,ha⟩:=ne
  have hdeg:0 < x.totalDegree:=by
    have hx' :x ∈ point s a:=
      (sup_le (Ideal.pow_le_self hr.ne') (hi a ha)) (hxM a ha)
    by_contra! hz
    have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    rw [he] at hx' hx
    have h0:x.coeff 0 = 0:=by
      simpa using (RingHom.mem_ker.mp hx' :
        MvPolynomial.eval (Part26.nativePoint (extend (s a))) (MvPolynomial.C (x.coeff 0)) = 0)
    exact hx (by rw [h0,map_zero]; exact P.zero_mem)
  have test:=pay_demand (hm.mono sub) (V:=plane hb hj)
    (filter_one four _) (mark_inj (hm.mono sub))
    (fun a _ => (Part26.nativeMark_maximal (extend (s a))).isPrime)
    (direct_upper hb hj hp up hx hdeg fit) ht (hsite x hx r hr hxM)
  have hu' :0 < (u:ℝ):=by exact_mod_cast hu
  have pr: (u:ℝ)*c ≤ (z:ℝ)*r:=by exact_mod_cast price
  have hnon:=mul_nonneg (mul_nonneg (Nat.cast_nonneg t) lambda_pos.le) up.delta_nonneg
  apply le_of_mul_le_mul_left _ (mul_pos hu' (Nat.cast_pos.mpr hr: (0:ℝ) < r))
  calc
    _ = (u:ℝ)*((r:ℝ)*Δ.card):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left test hu'.le
    _ = (↑t*lambda*delta (plane hb hj) P 2)*((u:ℝ)*c):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left pr hnon
    _ = _:=by field_simp <;> ring

theorem pair_upper {a:Part23.Caps 2} (hb:0 < b) (hj:0 < j)
    (h:Proof06.Pair g q) (hq:q ∈ four.box GenericField a) :
    Upper (plane hb hj) (Ideal.span {g,q}) 2
      (Proof04.pol4 ![b,j] ![(shape4 g).b,(shape4 g).j] a):=by
  have hproper:q ∉ Ideal.span {g}:=fun he =>
    h.irred.not_isUnit (h.proper (dvd_refl _) (Ideal.mem_span_singleton.mp he))
  rw [← Part23.pairIdeal_eq,shape4_b_eq]
  exact Proof04.four_upper (v:= ![b,j]) (by intro i; fin_cases i; exact hb; exact hj)
    h.irred.prime hproper hq

end Direct

section Continued
open Part23 (Upper delta)
open Proof06 (point mult components secondary flow Stable Survivor)

def CurveSections (w:Word) (s:Messages) (L:Finset K) (mass:ℝ):Prop:=
  1 ≤ mass ∧ ∀ i,miss w s L i → ((hits w s L i).card:ℝ) ≤ mass

def IntegralPieces (w:Word) (s:Messages) (L:Finset K) (mass:ℝ):Prop:=
  ∃ (I:Finset ℕ) (piece:ℕ → Finset K) (d:ℕ → ℝ),
    L = I.biUnion piece ∧ (∀ i ∈ I,CurveSections w s (piece i) (d i)) ∧
    ∑ i ∈ I,d i ≤ mass

theorem pay_pieces (h:Occupancy w Γ s) (sub:Δ ⊆ Γ)
    {mass:ℝ} (cuts:IntegralPieces w s Δ mass): (Δ.card:ℝ) ≤ 2*mass:=by
  obtain ⟨I,L,d,he,hc,hs⟩:=cuts
  rw [he] at sub ⊢
  have ht: ((I.biUnion L).card:ℝ) ≤ ((∑ i ∈ I,(L i).card:ℕ):ℝ):=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2 by norm_num)))
  rw [mul_sum]
  exact sum_le_sum fun i hi => pay_integral h
    (fun a ha => sub (mem_biUnion.mpr ⟨i,hi,ha⟩)) (hc i hi).1 (hc i hi).2

def SurfaceSections (w:Word) (s:Messages) (L:Finset K) (mass:ℝ):Prop:=
  1 ≤ 2*mass ∧ ∀ i,miss w s L i → IntegralPieces w s (hits w s L i) mass

theorem pay_surface (h:Occupancy w Γ s) (sub:Δ ⊆ Γ)
    {mass:ℝ} (cuts:SurfaceSections w s Δ mass): (Δ.card:ℝ) ≤ 4*mass:=by
  have hc:=pay_integral h sub cuts.1 (fun i hi =>
    pay_pieces h ((filter_subset _ _).trans sub) (cuts.2 i hi))
  exact hc.trans_eq (by ring)

/-- Produce the open incidence directly from the absence of native
continued components. In particular the simple-cut test is universal. -/
theorem secondary_or_kept {F:Row 4} {a:K}
    (hs:Survivor (Part21.U w) P) (hp:P ≤ point s a)
    (hf:toGen F ∈ P) (box:InBox (shape F) ⟨386,168,51⟩)
    (reg:toGen (separant F) ∉ point s a)
    (stable:Stable (flow (toGen F)) P):secondary P F s a ∨ Kept w s a P:=by
  by_cases hsec:secondary P F s a
  · exact Or.inl hsec
  right
  have hz:=lift_spec hs
  have reg' :=reg
  rw [Proof06.sep_native] at reg'
  have hbox:InBox (shape4 (toGen F)) Proof06.chartBox:=by
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen]
    exact box
  have hc:atJet (separant F) (extend (s a)) ≠ 0:=
    fun e => reg ((Proof06.native_mark_row _ _).mpr e)
  refine ⟨native_witness (w:=w) ⟨hs,hp,_,hf,hbox,reg',stable⟩,hs,F,
    Proof05.box_trans box ⟨by decide,by decide,by decide⟩,(hz.row_mem _).mpr hf,
    Proof06.stable_chart hz hf stable (u:=1) (one_mul _).symm,
    Part26.branch_through_mark (hz.over.le.trans hp),hc,?_,?_⟩
  · exact fun h => hsec (Or.inl ((hz.row_mem _).mp h))
  · intro «Y» hy hit
    exact hsec (Proof06.secondary_transfer hz rfl hf hf hp reg reg stable hy hit)

variable {b j:ℕ} {F:Row 4}

theorem membership_fit (hb:0 < b) (hj:2 ≤ j)
    (hB: (shape F).b ≤ b) (hJ: (shape F).j ≤ j+1) :
    Proof06.test F ∈ Part23.four.box GenericField
      ((267344:ℕ) • (![b,j]:Part23.Caps 2)):=by
  have hd:MvPolynomial.weightedTotalDegree 1 F ≤ b:=by
    rw [MvPolynomial.weightedTotalDegree_one]
    exact hB
  have hi:MvPolynomial.weightedTotalDegree Fin.val F ≤ j+1:=by
    rw [← Proof04.rowMap_wt]
    change (shape4 (Part25.nativeRow F)).j ≤ j+1
    rwa [Proof05.row_shape]
  have t:=K1_13_7_1.jet_bound 1 0 (by simp) (show (1:Fin 4 → ℕ) 3 ≤ b from hb)
    hd K1_13.taylorLength
  have u:=K1_13_7_1.jet_bound Fin.val 1 (fun _ => le_rfl)
    (show (3:Fin 4).val ≤ j+1 by change 3 ≤ j+1; omega) hi K1_13.taylorLength
  apply Part23.four.mem_box.mpr
  intro i
  fin_cases i
  · change MvPolynomial.weightedTotalDegree 1 (Proof04.rowMap (K1_13_6.membershipTest F)) ≤
      267344*b
    rw [Proof04.rowMap_wt]
    exact t.trans (by change 1+133672*(2*(b-1)+0) ≤ 267344*b; omega)
  · change MvPolynomial.weightedTotalDegree Fin.val
      (Proof04.rowMap (K1_13_6.membershipTest F)) ≤ 267344*j
    rw [Proof04.rowMap_wt]
    exact u.trans (by change 0+133672*(2*(j+1-3)+1) ≤ 267344*j; omega)

/-- The two coefficient tests are on the current piece only. The curve
test is needed only where membership is a proper section. -/
def Integration (w:Word) (s:Messages) (Δ:Finset K) (P:Surface)
    (F:Row 4) (hb:0 < b) (hj:0 < j):Prop:=
  (Proof06.test F ∈ P →
    SurfaceSections w s Δ (267344 * delta (plane hb hj) P 2)) ∧
  (Proof06.test F ∉ P → ∀ C:Surface,(P ⊔ Ideal.span {Proof06.test F}).IsMinimalPrime C →
    Stable (flow (toGen F)) C → ∀ L ⊆ Δ,L.Nonempty → (∀ a ∈ L,C ≤ point s a) →
      CurveSections w s L (delta (plane hb hj) C 1))

/-- At a proper section the successor forces one of a finite list of
stable native curves. Use only those curves when choosing a label's
component. The degree accounting still includes the full cycle. -/
theorem pay_secondary (h:Occupancy w Γ s) (sub:Δ ⊆ Γ)
    (hb:0 < b) (hj:0 < j) (hj' :2 ≤ j)
    (hB: (shape F).b ≤ b) (hJ: (shape F).j ≤ j+1)
    (hp:P.IsPrime) {B:ℝ} (hu:Upper (plane hb hj) P 2 B)
    (hi:Integration w s Δ P F hb hj)
    (sec: ∀ a ∈ Δ,secondary P F s a) :
    (Δ.card:ℝ) ≤ 1069376 * delta (plane hb hj) P 2:=by
  by_cases hx:Proof06.test F ∈ P
  · exact (pay_surface h sub (hi.1 hx)).trans_eq (by ring)
  let J:=P ⊔ Ideal.span {Proof06.test F}
  let T:=J.minimalPrimesFinset.filter (Stable (flow (toGen F)))
  have hT (C:Surface) (hc:C ∈ T):J.IsMinimalPrime C:=
    Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp hc).1
  have pick (a:K) (ha:a ∈ Δ): ∃ C ∈ T,C ≤ point s a:=by
    obtain ⟨C,hC,stable,hit⟩:= (sec a ha).resolve_left hx
    exact ⟨C,mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hC,stable⟩,hit⟩
  obtain ⟨L,hL⟩:=Proof05.choose_fibres Δ T (fun a C => C ≤ point s a) pick
  have box:=membership_fit hb hj' hB hJ
  have step:Upper (plane hb hj) J 1 (267344 * delta (plane hb hj) P 2):=by
    have hcut:=Part23.cut_upper (F:=plane hb hj) (d:=1)
      (Part23.RegularMod.of_prime hp hx) (by decide:0 < 267344) (by decide:0 < 1)
      (fun n x h' => by
        rw [pow_one]
        exact Part23.four.shift_box box 267344 le_rfl n x h') hu.at_delta
    simpa only [Nat.cast_one,Nat.cast_ofNat,div_one] using hcut
  have mass:=Part23.prime_budget _ J T hT step
  rw [hL.count,Nat.cast_sum]
  have hge:=hu.delta_nonneg
  refine le_trans ?_ (show 2 * (∑ C ∈ T,(cycleWeight J C:ℝ) *
    delta (plane hb hj) C 1) ≤ 1069376 * delta (plane hb hj) P 2 by linarith only [mass,hge])
  rw [mul_sum]
  refine sum_le_sum fun C hc => ?_
  have hδ:= (step.of_le (hT C hc).le).delta_nonneg
  rcases (L C).eq_empty_or_nonempty with he | ne
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have hs:=hi.2 hx C (hT C hc) (mem_filter.mp hc).2 _ (hL.inside C hc) ne (hL.on C hc)
  have hw: (1:ℝ) ≤ cycleWeight J C:=by
    exact_mod_cast weight_pos (plane hb hj) (hT C hc)
  exact (pay_integral h ((hL.inside C hc).trans sub) hs.1 hs.2).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hw) (by norm_num))

end Continued

section PairPayment

open Part23 (Upper delta four)
open Proof06 (point mult components Stable flow Survivor secondary)
open Part26 (q0)

variable {b j t e:ℕ} {B:ℝ}

/-- Give priority to a paid surface when its marks also lie on later
curves. This condition is imposed on the actual chosen fibres. -/
def First (T:Finset Surface) (early:Surface → Prop) (s:Messages)
    (P:Surface) (a:K):Prop:=
  early P ∨ ∀ Q ∈ T,Q ≤ point s a → ¬ early Q

theorem pay_ordered (J:Surface) {V:Part23.Slices GenericField Jets}
    (hu:Upper V J 2 B) (early:Surface → Prop)
    (onJ: ∀ a ∈ Δ,J ≤ point s a)
    {c:ℝ} (hc:0 ≤ c)
    (pay: ∀ P:Surface,J.IsMinimalPrime P → ∀ L ⊆ Δ,L.Nonempty →
      (∀ a ∈ L,P ≤ point s a) →
      (∀ a ∈ L,First J.minimalPrimesFinset early s P a) →
      (L.card:ℝ) ≤ c*((cycleWeight J P:ℝ)*delta V P 2)) :
    (Δ.card:ℝ) ≤ c*B:=by
  let T:=J.minimalPrimesFinset
  have hT (P:Surface) (hp:P ∈ T):=Ideal.mem_minimalPrimesFinset.mp hp
  have pick (a:K) (ha:a ∈ Δ) :
      ∃ P ∈ T,P ≤ point s a ∧ First T early s P a:=by
    by_cases h: ∃ P ∈ T,P ≤ point s a ∧ early P
    · obtain ⟨P,hP,hi,he⟩:=h
      exact ⟨P,hP,hi,Or.inl he⟩
    · letI: (point s a).IsMaximal:=Part26.nativeMark_maximal _
      obtain ⟨P,hP,hi⟩:=Ideal.exists_minimalPrimes_le (onJ a ha)
      exact ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,hi,
        Or.inr (fun Q hQ hq he => h ⟨Q,hQ,hq,he⟩)⟩
  obtain ⟨L,hL⟩:=Proof05.choose_fibres Δ T
    (fun a P => P ≤ point s a ∧ First T early s P a) pick
  rw [hL.count,Nat.cast_sum]
  have bound:=mul_le_mul_of_nonneg_left (Part23.prime_budget V J T hT hu) hc
  rw [mul_sum] at bound
  refine le_trans (sum_le_sum ?_) bound
  intro P hp
  rcases (L P).eq_empty_or_nonempty with he | ne
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (hu.of_le (hT P hp).le).delta_nonneg)
  exact pay P (hT P hp) _ (hL.inside P hp) ne (fun _ ha => (hL.on P hp _ ha).1)
    (fun _ ha => (hL.on P hp _ ha).2)

/-- Inputs remaining on a single component. The local order allocation
is used only on a component with a proper cut. For a retained stable
component only the coefficient sections above are required. -/
def TestsAt (w:Word) (s:Messages) (L:Finset K) (P:Surface)
    (hb:0 < b) (hj:0 < j) (t:ℕ):Prop:=
  Sections w s L P hb hj t ∧
    (Survivor (Part21.U w) P → ∀ F:Row 4,toGen F ∈ P →
      InBox (shape F) ⟨386,168,51⟩ → (shape F).b ≤ b → (shape F).j ≤ j+1 →
      Stable (flow (toGen F)) P →
      (∀ a ∈ L,toGen (separant F) ∉ point s a) →
      (∀ a ∈ L,secondary P F s a) → Integration w s L P F hb hj)

def PairTests (w:Word) (s:Messages) (Δ:Finset K) (g q:Jets)
    (hb:0 < b) (hj:0 < j) (t:ℕ):Prop:=
  ∃ early:Surface → Prop,
    ∀ P:Surface,(Ideal.span {g,q}).IsMinimalPrime P →
    ∀ L ⊆ Δ,L.Nonempty → (∀ a ∈ L,P ≤ point s a) →
      (∀ a ∈ L,First (components g q) early s P a) →
      (∀ a ∈ L,¬ Kept w s a P) → TestsAt w s L P hb hj t

/-- Choose a physical equation for an arbitrary native chart. Its
cofactor is a scalar unit, so every last partial stays regular. -/
theorem charge_stable (occ:Occupancy w Γ s) (sub:Δ ⊆ Γ)
    (hb:0 < b) (hj:0 < j) (hj' :2 ≤ j)
    (hu:Upper (plane hb hj) P 2 B)
    (tests:TestsAt w s Δ P hb hj t)
    (inc: ∀ a ∈ Δ,P ≤ point s a) (bad: ∀ a ∈ Δ,¬ Kept w s a P)
    (sur:Survivor (Part21.U w) P) (hg:g ∈ P)
    (box:InBox (shape4 g) ⟨386,168,51⟩)
    (deg: (shape4 g).b ≤ b) (idx: (shape4 g).j ≤ j+1)
    (st:Stable (flow g) P) (reg: ∀ a ∈ Δ,pderiv 3 g ∉ point s a) :
    (Δ.card:ℝ) ≤ 1069376 * delta (plane hb hj) P 2:=by
  obtain ⟨u,F,unit,eq,shapeEq⟩:=Proof06.clear_unit g
  have hf:toGen F ∈ P:=by rw [eq]; exact P.mul_mem_left _ hg
  have stable:Stable (flow (toGen F)) P:=by
    intro x hx
    rw [eq,Proof06.flow_scaled]
    exact P.add_mem (P.mul_mem_left _ (st x hx)) (P.mul_mem_right _ hg)
  have regular (a:K) (ha:a ∈ Δ):toGen (separant F) ∉ point s a:=by
    rw [Proof06.sep_native,eq,MvPolynomial.pderiv_mul]
    intro hx
    have he:u * pderiv 3 g ∈ point s a:=by
      have hh:= (point s a).mul_mem_left (pderiv 3 u) (inc a ha hg)
      convert (point s a).sub_mem hx hh using 1 <;> ring
    exact reg a ha (((point s a).unit_mul_mem_iff_mem unit).mp he)
  have box' :InBox (shape F) ⟨386,168,51⟩:=by rwa [shapeEq]
  have deg' : (shape F).b ≤ b:=by rwa [shapeEq]
  have idx' : (shape F).j ≤ j+1:=by rwa [shapeEq]
  have sec (a:K) (ha:a ∈ Δ):secondary P F s a:=
    (secondary_or_kept sur (inc a ha) hf box' (regular a ha) stable).resolve_right (bad a ha)
  exact pay_secondary occ sub hb hj hj' deg' idx' sur.prime hu
    (tests.2 sur F hf box' deg' idx' stable regular sec) sec

def directRate (b j e:ℕ):ℝ:=2*lambda*((q0 b j:ℝ)+2) / ((e:ℝ)-1)
def singRate (b j:ℕ):ℝ:=2*lambda*(q0 b j:ℝ)/4
def lowerRate (b j:ℕ):ℝ:=lambda*(q0 b j:ℝ)/4

theorem qge (hb:0 < b) (hc:b ≤ 386) (j:ℕ) :
    (83:ℝ) ≤ (q0 b j:ℝ):=by exact_mod_cast Part26.q0_lower hb hc j

theorem rate_lower (hb:0 < b) (hc:b ≤ 386) (j:ℕ) :
    1069376 ≤ lowerRate b j ∧ 1069376 ≤ singRate b j:=by
  unfold lowerRate singRate lambda
  constructor <;> linarith only [qge hb hc j]

theorem rate_regular (hb:0 < b) (hc:b ≤ 386) (j:ℕ)
    (he:5 ≤ e) {n:ℕ} (hl:e < 2*n) :
    1069376 ≤ directRate b j e * n:=by
  have he' : (1:ℝ) < e:=by exact_mod_cast (show 1 < e by omega)
  have hl' : (e:ℝ) < 2*(n:ℝ):=by exact_mod_cast hl
  unfold directRate lambda
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [he'])]
  linarith only [hl',he',mul_le_mul_of_nonneg_right (qge hb hc j) (Nat.cast_nonneg (α:=ℝ) n)]

theorem reg_rate_pos (hb:0 < b) (hc:b ≤ 386) (j:ℕ) (he:5 ≤ e) :
    0 ≤ directRate b j e:=by
  have hq:0 ≤ (q0 b j:ℝ):=le_trans (by norm_num) (qge hb hc j)
  have hl:=lambda_pos
  have he' :0 < (e:ℝ)-1:=sub_pos.mpr (by exact_mod_cast (show 1 < e by omega))
  unfold directRate
  positivity

def regSize (b j:ℕ):ℝ:=
  Proof04.pol4 ![b,j+1] ![b,j] ![32160,13920]

/-- Sum over the regular part of the true companion pair. A fibre
consists entirely of labels for which no chart on the list succeeded. -/
theorem regular_payment (hm:Part19.Messages6979 w Γ s)
    (hpair:Proof06.RegularPair g q Γ s e)
    (hb:0 < b) (hc:b ≤ 386) (hj:3 ≤ j)
    (hdeg: (shape4 g).b = b) (hidx: (shape4 g).j = j)
    (box:InBox (shape4 g) ⟨386,167,51⟩) (he:5 ≤ e)
    (sub:Δ ⊆ Γ) (reg: ∀ a ∈ Δ,g ∈ point s a ∧ pderiv 3 g ∉ point s a)
    (tests:PairTests w s Δ g q hb (Nat.succ_pos j) 2) :
    ((lacking w s Δ (components g q)).card:ℝ) ≤ directRate b j e * regSize b j:=by
  have hq:q ∈ four.box GenericField ![32160,13920]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq q).symm.le.trans hpair.box.1
    · exact hpair.box.2.1
  have hu:=pair_upper hb (Nat.succ_pos j) hpair.toPair hq
  rw [hdeg,hidx] at hu
  have hsl:Proof06.Slope g b j:=
    ⟨hb,hc,by omega,(shape4_b_eq g).symm.le.trans hdeg.le,hidx.le.trans (Nat.le_succ _)⟩
  obtain ⟨early,ht⟩:=tests
  refine pay_ordered (s:=s) (Ideal.span {g,q}) hu early ?_ (reg_rate_pos hb hc j he) ?_
  · intro a ha
    have hx:= (mem_filter.mp ha).1
    rw [← Part23.pairIdeal_eq,Part23.pairIdeal,sup_le_iff,
      Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    exact ⟨(reg a hx).1,Ideal.pow_le_self (by omega:e ≠ 0) (hpair.contact a (sub hx))⟩
  intro P hP L hL ne inc fst
  have hsub:L ⊆ Δ:=fun _ ha => (mem_filter.mp (hL ha)).1
  have bad (a:K) (ha:a ∈ L): ¬ Kept w s a P:=
    fun h => (mem_filter.mp (hL ha)).2 ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,h⟩
  have tests:=ht P hP L hsub ne inc fst bad
  have hU:=hu.of_le hP.le
  have hr (a:K) (ha:a ∈ L):=reg a (hsub ha)
  obtain ⟨a,ha⟩:=ne
  have hsep:pderiv 3 g ∉ P:=fun h => (hr a ha).2 (inc a ha h)
  rcases (source hm).regular hpair.toPair hsl hpair.box he hpair.contact hP hsep with
      cut | ⟨hl,_,stable,sur⟩
  · have he' : (0:ℚ) < (e:ℚ)-1:=sub_pos.mpr (by exact_mod_cast (show 1 < e by omega))
    have h:=charge hm hb (Nat.succ_pos j) hP.isPrime hU (by decide:0 < 2)
      he' cut (hsub.trans sub) ⟨a,ha⟩ inc hr tests.1
    refine h.trans_eq ?_
    unfold directRate Proof06.mult
    push_cast
    ring
  · have h:=charge_stable (occupancy hm) (hsub.trans sub) hb (Nat.succ_pos j)
      (by omega) hU tests inc bad sur (hP.le (Ideal.subset_span (by simp:g ∈ ({g,q}:Set Jets))))
      ⟨box.1,box.2.1.trans (by decide),box.2.2⟩ hdeg.le
      (hidx.le.trans (by omega)) stable (fun _ ha => (hr _ ha).2)
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (rate_regular hb hc j he hl) hU.delta_nonneg)

end PairPayment

section Layers

open Part23 (Slices Upper delta)
variable {k A:Type*} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {V:Slices k A} {J «Z» :Ideal A} {M:K → Ideal A} {B:ℝ} {d:ℕ}

/-- Local intersection demands add at a mark shared by several components.
The next demand may vary with both the prime and the mark. -/
def Layer (J:Ideal A) (M:K → Ideal A) (Δ:Finset K) (r:K → ℕ)
    (next:Ideal A → Finset K → (K → ℕ) → Prop):Prop:=
  ∃ (T:Finset (Ideal A)) (m:Ideal A → K → ℕ),
    (∀ «Z» ∈ T,J.IsMinimalPrime «Z») ∧
    (∀ a ∈ Δ,r a ≤ ∑ «Z» ∈ T,cycleWeight J «Z» * m «Z» a) ∧
    ∀ «Z» ∈ T,
      let L:=Δ.filter fun a => «Z» ≤ M a
      (∀ a ∈ Δ,¬ «Z» ≤ M a → m «Z» a = 0) ∧
      (L.Nonempty → next «Z» L (m «Z»))

theorem pay_layer (hb:Upper V J d B)
    {r:K → ℕ} {next:Ideal A → Finset K → (K → ℕ) → Prop}
    (layer:Layer J M Δ r next) {c:ℝ} (hc:0 ≤ c)
    (pay: ∀ «Z» :Ideal A,J.IsMinimalPrime «Z» → ∀ L ⊆ Δ,L.Nonempty →
      (∀ a ∈ L,«Z» ≤ M a) → ∀ m,next «Z» L m →
      ((∑ a ∈ L,m a:ℕ):ℝ) ≤ c * delta V «Z» d) :
    ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤ c * B:=by
  obtain ⟨T,m,hT,hpt,hsite⟩:=layer
  have lo: ∑ a ∈ Δ,r a ≤ ∑ «Z» ∈ T,cycleWeight J «Z» * ∑ a ∈ Δ,m «Z» a:=by
    calc
      _ ≤ ∑ a ∈ Δ,∑ «Z» ∈ T,cycleWeight J «Z» * m «Z» a:=sum_le_sum hpt
      _ = _:=by rw [sum_comm]; simp only [mul_sum]
  have low: ((∑ a ∈ Δ,r a:ℕ):ℝ) ≤
      ∑ «Z» ∈ T,(cycleWeight J «Z» :ℝ)*((∑ a ∈ Δ,m «Z» a:ℕ):ℝ):=by
    simpa only [Nat.cast_mul,Nat.cast_sum] using (Nat.cast_le (α:=ℝ)).mpr lo
  have up:=mul_le_mul_of_nonneg_left (Part23.prime_budget V J T hT hb) hc
  rw [mul_sum] at up
  refine low.trans (le_trans (sum_le_sum ?_) up)
  intro «Z» hz
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let L:=Δ.filter fun a => «Z» ≤ M a
  have sub:L ⊆ Δ:=filter_subset _ _
  have eq: ∑ a ∈ Δ,m «Z» a = ∑ a ∈ L,m «Z» a:=
    (sum_subset sub (fun a ha hn => (hsite «Z» hz).1 a ha
      (fun he => hn (mem_filter.mpr ⟨ha,he⟩)))).symm
  rw [eq]
  rcases L.eq_empty_or_nonempty with he | ne
  · rw [he,sum_empty,Nat.cast_zero]
    exact mul_nonneg hc (hb.of_le (hT «Z» hz).le).delta_nonneg
  exact pay «Z» (hT «Z» hz) L sub ne (fun _ ha => (mem_filter.mp ha).2) _ ((hsite «Z» hz).2 ne)

/-- A simultaneous choice of a combination avoiding all the unremoved
components. This applies separately at the two endpoints. -/
theorem avoid [Infinite k] (W:Submodule k A) (T:Finset (Ideal A))
    (h: ∀ «Z» ∈ T,∃ x ∈ W,x ∉ «Z») :
    ∃ x ∈ W,∀ «Z» ∈ T,x ∉ «Z» :=by
  let bad: ↥T → Submodule k W:=
    fun «Z» => («Z».val.restrictScalars k).comap W.subtype
  have proper («Z» : ↥T):bad «Z» ≠ ⊤ :=by
    intro he
    obtain ⟨x,hx,hn⟩:=h «Z».val «Z».property
    have hb: (⟨x,hx⟩:W) ∈ bad «Z» :=by rw [he]; exact Submodule.mem_top
    exact hn hb
  obtain ⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  exact ⟨x.val,x.property,fun «Z» hz => hx ⟨«Z»,hz⟩⟩

def Shift (V:Slices k A) (y:A) (p:ℕ):Prop:=
  ∀ n,∀ x ∈ V.space n,y*x ∈ V.space (n+p)

theorem shift_cut (hb:Upper V J (d+1) B) (hp:J.IsPrime)
    {y:A} (hy:y ∉ J) {p:ℕ} (pos:0 < p) (cost:Shift V y p) :
    Upper V (J ⊔ Ideal.span {y}) d ((p:ℝ)*delta V J (d+1)):=by
  have h:=Part23.cut_upper (F:=V) (d:=d) (Part23.RegularMod.of_prime hp hy)
    pos (by decide:0 < 1) (fun n x hx => by rw [pow_one]; exact cost n x hx) hb.at_delta
  rwa [Nat.cast_one,div_one] at h

def Through (V:Slices k A) (M:K → Ideal A) (p:ℕ)
    (next:Ideal A → Finset K → (K → ℕ) → Prop)
    («Z» :Ideal A) (Δ:Finset K) (m:K → ℕ):Prop:=
  ∃ y:A,y ∉ «Z» ∧ Shift V y p ∧ (∀ a ∈ Δ,y ∈ M a) ∧
    Layer («Z» ⊔ Ideal.span {y}) M Δ m next

def Last (V:Slices k A) (M:K → Ideal A)
    (C:Ideal A) (L:Finset K) (m:K → ℕ):=Test V M C L m 141836

/-- On the lower equation, the order at *each mark* flows through
the two successive cuts. The divisor weights are used only by summation. -/
theorem pay_last (one:1 ∈ V.space 0)
    (inj:Set.InjOn M (Δ:Set K)) (hp: ∀ a ∈ Δ,(M a).IsPrime)
    {D:ℝ} (hb:Upper V J 2 (contactOrder87*D))
    (h:Layer J M Δ (fun _ => contactOrder87) (Through V M 138375 (Last V M))) :
    (Δ.card:ℝ) ≤ D*138375*141836:=by
  have ht:=pay_layer hb h (show (0:ℝ) ≤ 141836*138375 by norm_num)
  have step: ((∑ _a ∈ Δ,contactOrder87:ℕ):ℝ) ≤ 141836*138375*(contactOrder87*D):=by
    apply ht
    rintro «Z» hz L sub _ _ m ⟨y,hy,sy,_,layer⟩
    have hu:=shift_cut (d:=1) (hb.of_le hz.le) hz.isPrime hy
      (by decide:0 < 138375) sy
    rw [mul_assoc]
    refine pay_layer hu layer (by norm_num) ?_
    intro C hc N inc _ onC n hn
    exact test_count one hc.isPrime (hu.of_le hc.le) (inj.mono (inc.trans sub))
      (fun a ha => hp a (sub (inc ha))) onC (Subset.refl N) (by decide:0 < 141836) hn
  rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87,sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at step <;> linarith only [step]

def CurveEnd (V:Slices k A) (M:K → Ideal A) (w:Word) (s:Messages)
    (C:Ideal A) (L:Finset K) (m:K → ℕ):Prop:=
  SiteTests V M C w s L m 1 ∨
    ((∀ a ∈ L,m a ≤ 3462) ∧ CurveSections w s L (delta V C 1))

/-- The length 3462 can be shared across branches of the pair. A
continued curve uses its coefficient section and the integral occupancy. -/
theorem pay_middle (hm:Part19.Messages6979 w Δ s)
    (one:1 ∈ V.space 0) (inj:Set.InjOn M (Δ:Set K))
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (hb:Upper V J 2 B)
    (h:Layer J M Δ (fun _ => 3462) (Through V M 138375 (CurveEnd V M w s))) :
    (Δ.card:ℝ) ≤ (lambda/3462)*138375*B:=by
  have ht:=pay_layer hb h
    (mul_nonneg lambda_pos.le (show (0:ℝ) ≤ 138375 by norm_num))
  have step: ((∑ _a ∈ Δ,3462:ℕ):ℝ) ≤ lambda*138375*B:=by
    apply ht
    rintro «Z» hz L sub _ _ m ⟨y,hy,sy,_,layer⟩
    have hu:=shift_cut (d:=1) (hb.of_le hz.le) hz.isPrime hy
      (by decide:0 < 138375) sy
    rw [mul_assoc]
    refine pay_layer hu layer lambda_pos.le ?_
    intro C hc N inc _ onC n hn
    have hN:=inc.trans sub
    have u:=hu.of_le hc.le
    rcases hn with site | ⟨bound,steps⟩
    · simpa only [Nat.cast_one,one_mul] using pay_curve (hm.mono hN) one hc.isPrime u
        (inj.mono hN) (fun a ha => hp a (hN ha)) onC (by decide:0 < 1) site
    have hcount: ∑ a ∈ N,n a ≤ N.card * 3462:=by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum bound: ∑ a ∈ N,n a ≤ ∑ _a ∈ N,3462)
    have hx:= (Nat.cast_le (α:=ℝ)).mpr hcount
    rw [Nat.cast_mul,Nat.cast_ofNat] at hx
    have hz' :=pay_integral (occupancy hm) hN steps.1 steps.2
    unfold lambda
    linarith only [hx,hz',u.delta_nonneg]
  rw [sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at step
  linarith only [step]

end Layers

section SurfaceTests
open Part23 (Slices Upper delta)
variable {k A:Type*} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {V:Slices k A} {J «Z» :Ideal A} {M:K → Ideal A} {B:ℝ}

/-- Unweighted tests require only an actual proper equation. Its
positive local intersection length follows from the filtration. -/
def Equation (V:Slices k A) (M:K → Ideal A) («Z» :Ideal A)
    (L:Finset K) (p:ℕ):Prop:=
  ∃ x:A,x ∉ «Z» ∧ Shift V x p ∧ ∀ a ∈ L,x ∈ M a

theorem equation_test (one:1 ∈ V.space 0)
    (hz: «Z».IsPrime) (hb:Upper V «Z» 1 B)
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (inc: ∀ a ∈ Δ,«Z» ≤ M a)
    {p:ℕ} (h:Equation V M «Z» Δ p) {r:K → ℕ} (hr: ∀ a ∈ Δ,r a ≤ 1) :
    Test V M «Z» Δ r p:=by
  obtain ⟨x,hx,sx,onX⟩:=h
  have sx' :Shift V x (p+1):=fun n y hy =>
    V.mono (Nat.le_succ (n+p)) (sx n y hy)
  have u:=shift_cut (d:=0) hb hz hx (Nat.succ_pos p) sx'
  refine ⟨x,hx,sx,fun a ha => ⟨onX a ha,(hr a ha).trans (weight_pos V ?_)⟩⟩
  exact zero_minimal one u (hp a ha)
    (sup_le (inc a ha) ((Ideal.span_singleton_le_iff_mem _).mpr (onX a ha)))

def Equations (V:Slices k A) (M:K → Ideal A) («Z» :Ideal A)
    (w:Word) (s:Messages) (L:Finset K) (t:ℕ):Prop:=
  (L.card ≤ 1 → Equation V M «Z» L 4) ∧
  ∀ i,miss w s L i → Equation V M «Z» (hits w s L i)
    ((133483 - (Part19.commonHits w L s).card)*t)

theorem equations_tests (one:1 ∈ V.space 0)
    (hz: «Z».IsPrime) (hb:Upper V «Z» 1 B)
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (inc: ∀ a ∈ Δ,«Z» ≤ M a)
    {r:K → ℕ} (hr: ∀ a ∈ Δ,r a ≤ 1) {t:ℕ}
    (h:Equations V M «Z» w s Δ t):SiteTests V M «Z» w s Δ r t:=by
  refine ⟨fun hs => equation_test one hz hb hp inc (h.1 hs) hr,?_⟩
  intro i hi
  have sub:hits w s Δ i ⊆ Δ:=filter_subset _ _
  exact equation_test one hz hb (fun a ha => hp a (sub ha))
    (fun a ha => inc a (sub ha)) (h.2 i hi) (fun a ha => hr a (sub ha))

/-- At order one, use every incident component. This includes all
overlaps and requires no allocation, smoothness or local order input. -/
theorem simple_demand (one:1 ∈ V.space 0) (hb:Upper V J 1 B)
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (inc: ∀ a ∈ Δ,J ≤ M a)
    {t:ℕ} (eqs: ∀ «Z» :Ideal A,J.IsMinimalPrime «Z» →
      ∀ L ⊆ Δ,L.Nonempty → (∀ a ∈ L,«Z» ≤ M a) → Equations V M «Z» w s L t) :
    Demand V M J w s Δ 1 t:=by
  let T:=J.minimalPrimesFinset
  let m («Z» :Ideal A) (a:K):ℕ:=if «Z» ≤ M a then 1 else 0
  have hT («Z» :Ideal A) (hz: «Z» ∈ T):=Ideal.mem_minimalPrimesFinset.mp hz
  refine ⟨T,m,hT,?_,?_⟩
  · intro a ha
    letI:=hp a ha
    obtain ⟨«Z»,hz,hle⟩:=Ideal.exists_minimalPrimes_le (inc a ha)
    have hZ: «Z» ∈ T:=Ideal.mem_minimalPrimesFinset.mpr hz
    have hn:1 ≤ cycleWeight J «Z» * m «Z» a:=by
      rw [show m «Z» a = 1 by simp [m,hle],mul_one]
      exact weight_pos V hz
    exact hn.trans (single_le_sum (f:=fun P => cycleWeight J P * m P a)
      (fun _ _ => Nat.zero_le _) hZ)
  · intro «Z» hz
    let L:=Δ.filter fun a => «Z» ≤ M a
    have sub:L ⊆ Δ:=filter_subset _ _
    have onZ (a:K) (ha:a ∈ L): «Z» ≤ M a:= (mem_filter.mp ha).2
    refine ⟨fun a _ hn => if_neg hn,fun ne => ?_⟩
    exact equations_tests (r:=m «Z») one (hT «Z» hz).isPrime (hb.of_le (hT «Z» hz).le)
      (fun a ha => hp a (sub ha)) onZ (fun a ha => by simp [m,onZ a ha])
      (eqs «Z» (hT «Z» hz) L sub ne onZ)

def DoubleSite (V:Slices k A) (M:K → Ideal A) (w:Word) (s:Messages)
    («Z» :Ideal A) (L:Finset K) (p:ℕ):Prop:=
  ∃ y:A,y ∉ «Z» ∧ Shift V y p ∧ (∀ a ∈ L,y ∈ M a) ∧
    ∀ C:Ideal A,(«Z» ⊔ Ideal.span {y}).IsMinimalPrime C →
      ∀ N ⊆ L,N.Nonempty → (∀ a ∈ N,C ≤ M a) → Equations V M C w s N 1

def DoubleSites (V:Slices k A) (M:K → Ideal A) (w:Word) (s:Messages)
    («Z» :Ideal A) (L:Finset K):Prop:=
  (L.card ≤ 1 → DoubleSite V M w s «Z» L 4) ∧
    ∀ i,miss w s L i → DoubleSite V M w s «Z» (hits w s L i)
      (133483 - (Part19.commonHits w L s).card)

theorem pay_double (hm:Part19.Messages6979 w Δ s)
    (one:1 ∈ V.space 0) (inj:Set.InjOn M (Δ:Set K))
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (hz: «Z».IsPrime) (hb:Upper V «Z» 2 B)
    (inc: ∀ a ∈ Δ,«Z» ≤ M a) (h:DoubleSites V M w s «Z» Δ) :
    (Δ.card:ℝ) ≤ lambda^2 * delta V «Z» 2:=by
  have oneStep (L:Finset K) (sub:L ⊆ Δ) (p:ℕ) (pos:0 < p)
      (test:DoubleSite V M w s «Z» L p) :
      (L.card:ℝ) ≤ (p:ℝ)*(lambda*delta V «Z» 2):=by
    obtain ⟨y,hy,sy,onY,eqs⟩:=test
    have u:=shift_cut (d:=1) hb hz hy pos sy
    have demand:=simple_demand one u (fun a ha => hp a (sub ha))
      (fun a ha => sup_le (inc a (sub ha))
        ((Ideal.span_singleton_le_iff_mem _).mpr (onY a ha))) eqs
    have h' :=pay_demand (hm.mono sub) one (inj.mono sub) (fun a ha => hp a (sub ha))
      (shift_cut (d:=1) hb hz hy pos sy) (by decide:0 < 1) demand
    rwa [Nat.cast_one,one_mul,one_mul,mul_left_comm lambda] at h'
  by_cases hs:Δ.card ≤ 1
  · refine (oneStep Δ (Subset.refl _) 4 (by decide) (h.1 hs)).trans ?_
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [lambda]) (mul_nonneg lambda_pos.le hb.delta_nonneg)
  rw [sq,mul_assoc]
  have hw:=pay_weighted hm (fun _ => 1) (D:=lambda * delta V «Z» 2)
    (fun e => (hs e).elim) (by
      intro i hi
      have hl:0 < 133483 - (Part19.commonHits w Δ s).card:=
        Nat.sub_pos_of_lt (Nat.lt_succ_of_le ((hm.common_le (lt_of_not_ge hs)).trans (by decide : 133474 ≤ 133482)))
      simpa only [hits,sum_const,smul_eq_mul,mul_one] using
        oneStep _ (filter_subset _ Δ) _ hl (h.2 i hi))
  simpa only [sum_const,smul_eq_mul,mul_one] using hw

def SurfaceEnd (V:Slices k A) (M:K → Ideal A) (w:Word) (s:Messages)
    (J:Ideal A) (Δ:Finset K) (u:A) (select:Ideal A → Prop):Prop:=
  ∀ «Z» :Ideal A,J.IsMinimalPrime «Z» → u ∉ «Z» → select «Z» →
    ∀ L ⊆ Δ,L.Nonempty → (∀ a ∈ L,«Z» ≤ M a) →
      SurfaceSections w s L (133500 * delta V «Z» 2) ∨
        (4876 ≤ cycleWeight J «Z» ∧ DoubleSites V M w s «Z» L)

/-- Continual components and components of high length are counted
in the same saturated divisor, with their original local lengths. -/
theorem pay_first (hm:Part19.Messages6979 w Δ s)
    (one:1 ∈ V.space 0) (inj:Set.InjOn M (Δ:Set K))
    (hp: ∀ a ∈ Δ,(M a).IsPrime) (hb:Upper V J 2 B)
    {u:A} {select:Ideal A → Prop}
    (inc: ∀ a ∈ Δ,∃ «Z»,J.IsMinimalPrime «Z» ∧ select «Z» ∧ «Z» ≤ M a)
    (hu: ∀ a ∈ Δ,u ∉ M a)
    (h:SurfaceEnd V M w s J Δ u select) :
    (Δ.card:ℝ) ≤ lambda^2/4876 * B:=by
  refine cycle_pay hb M u select inc hu (by positivity) ?_
  intro «Z» hz ho sel L sub ne onZ
  have hZ:=hb.of_le hz.le
  rw [← mul_assoc]
  rcases h «Z» hz ho sel L sub ne onZ with sites | ⟨high,sites⟩
  · have h' :=pay_surface (occupancy hm) sub sites
    rw [← mul_assoc] at h'
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ hZ.delta_nonneg)
    have hn: (1:ℝ) ≤ cycleWeight J «Z» :=by exact_mod_cast weight_pos V hz
    unfold lambda
    linarith only [hn]
  · have h' :=pay_double (hm.mono sub) one (inj.mono sub) (fun a ha => hp a (sub ha))
      hz.isPrime hZ onZ sites
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ hZ.delta_nonneg)
    have hn: (4876:ℝ) ≤ cycleWeight J «Z» :=by exact_mod_cast high
    unfold lambda
    linarith only [hn]

def Solid (w:Word) (s:Messages) (Δ:Finset K) (B:ℝ):Prop:=
  1 ≤ 4*B ∧ ∀ i,miss w s Δ i →
    ∃ (T:Finset ℕ) (L:ℕ → Finset K) (d:ℕ → ℝ),
      hits w s Δ i = T.biUnion L ∧ (∀ z ∈ T,SurfaceSections w s (L z) (d z)) ∧
      ∑ z ∈ T,d z ≤ B

theorem pay_solid (h:Occupancy w Γ s) (sub:Δ ⊆ Γ)
    (sites:Solid w s Δ B): (Δ.card:ℝ) ≤ 8*B:=by
  refine (pay_integral h sub sites.1 ?_).trans_eq (by ring)
  intro i hi
  obtain ⟨T,L,d,he,hc,hs⟩:=sites.2 i hi
  have sub' :hits w s Δ i ⊆ Γ:= (filter_subset _ _).trans sub
  rw [he] at sub' ⊢
  have ht: ((T.biUnion L).card:ℝ) ≤ ((∑ z ∈ T,(L z).card:ℕ):ℝ):=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 4 by norm_num)))
  rw [mul_sum]
  exact sum_le_sum fun z hz => pay_surface h
    (fun a ha => sub' (mem_biUnion.mpr ⟨z,hz,ha⟩)) (hc z hz)

end SurfaceTests

section Graph
open Part23 (Slices Upper delta five)
open Proof04 (rowMap slope deg idx up chartSlices)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv atJet_liftRow)
open Koala6978.Jet4 (atJet_eq_zero_iff_evalGeneric5)

abbrev Five:=Part23.Jets GenericField 5
abbrev Three:=Part23.Jets GenericField 3
def graph (F:Row 4):=Proof04.locus (rowMap (liftRow F)) (rowMap (totalDeriv F))
  (rowMap (liftRow (slope F)))
def divisor (F:Row 4) (u:Three):=Proof04.sectionIdeal (rowMap (liftRow F))
  (rowMap (totalDeriv F)) (rowMap (liftRow (slope F))) (up (up u))
def at5 (s:Messages) (a:K):=Proof04.mark5 (extend (s a))

theorem prime5 (s:Messages) (a:K): (at5 s a).IsPrime:=RingHom.ker_isPrime _

theorem row5 (s:Messages) (a:K) (y:Row 5) :
    rowMap y ∈ at5 s a ↔ atJet y (extend (s a)) = 0:=
  (atJet_eq_zero_iff_evalGeneric5 _ _).symm

theorem inj5 (hm:Part19.Messages6979 w Γ s) :
    Set.InjOn (at5 s) (Γ:Set K):=by
  intro a ha b hb he
  let y:Row 5:=MvPolynomial.X 0 - MvPolynomial.C (extend (s a))
  have h:rowMap y ∈ at5 s a:= (row5 s a y).mpr (by simp [y,atJet,K1_13.jet])
  rw [he] at h
  have heq:= (row5 s b y).mp h
  have hx:extend (s b) = extend (s a):=by simpa [y,atJet,K1_13.jet,sub_eq_zero] using heq
  exact hm.extend_injective ha hb hx.symm

/-- The two lower equations are shared by all factors of the head. -/
structure Bank (Γ seed:Finset K) (s:Messages) where
  r:Three
  h:Three
  nr:r ≠ 0
  nh:h ≠ 0
  rb:r.totalDegree ≤ largeMax99 regime87.tier
  rj:idx r ≤ largeIdx99 regime87.tier
  hb:h.totalDegree ≤ smallMax97 regime87.tier
  hj:idx h ≤ smallIdx97 regime87.tier
  contact: ∀ a ∈ Γ \ seed,h ∉ Proof04.mark3 (extend (s a)) →
    r ∈ Proof04.mark3 (extend (s a)) ^ contactOrder87

variable {seed:Finset K} {F W:Row 4} {b j:ℕ}

def Bank.u (A:Bank Γ seed s):=Proof04.lowerProduct A.r A.h

theorem Bank.sizes (A:Bank Γ seed s) :
    A.u ≠ 0 ∧ A.u.totalDegree ≤ capTotal97 regime87.tier ∧ idx A.u ≤ capIndex97 regime87.tier:=
  Proof04.lower_product_bounds A.nr A.nh A.rb A.rj A.hb A.hj

def Marked (s:Messages) (F:Row 4) (u:Three) (a:K):Prop:=
  graph F ≤ at5 s a ∧ rowMap (liftRow (slope F)) ∉ at5 s a ∧
    up (up u) ∈ at5 s a ^ contactOrder87 ∧
    ∃ «Z» ∈ (divisor F u).minimalPrimesFinset,«Z» ≤ at5 s a

theorem Bank.marked (A:Bank Γ seed s) {a:K} (ha:a ∈ Γ \ seed)
    (here:atJet F (extend (s a)) = 0)
    (reg:atJet (slope F) (extend (s a)) ≠ 0) :
    Marked s F A.u a:=by
  have ho:A.u ∈ Proof04.mark3 (extend (s a)) ^ contactOrder87:=by
    unfold Bank.u Proof04.lowerProduct
    have hc:=A.contact a ha
    generalize (contactOrder87:ℕ) = n at hc ⊢
    exact Proof04.lower_product_order hc
  have he:rowMap (liftRow (slope F)) ∉ at5 s a:=by
    rw [row5,atJet_liftRow]
    exact reg
  refine ⟨Proof04.sat_le (prime5 _ _) he ?_,he,
    ?_⟩
  swap
  · have hn:1 ≤ (contactOrder87:ℕ):=by rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> omega
    generalize (contactOrder87:ℕ) = n at ho hn ⊢
    exact Proof04.marked_section hn here reg ho
  rw [Part23.pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem,row5,row5,atJet_liftRow]
  exact ⟨here,Koala6978.Jet4.AlgGeo.totalDeriv_atJet_eq_zero here⟩

/-- Keep the stronger filtration bounds on both saturated ideals, so
that subsequent cuts can be made before summing their local weights. -/
theorem Bank.upper (A:Bank Γ seed s)
    (hf:Irreducible F) (ht:0 < F.degreeOf 3)
    (hw:W ≠ 0) (hW:W ∈ Part21.bank w (Part21.limit 269)) (dvd:F^255 ∣ W)
    (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) :
    let b:=deg (rowMap F)
    let j:=idx (rowMap F)
    (graph F).IsPrime ∧
    Upper (chartSlices GenericField hb hj) (graph F) 3 (Proof04.Z b j) ∧
    Upper (chartSlices GenericField hb hj) (divisor F A.u) 2 (contactOrder87 * Proof04.R₀ b j):=by
  have ht' :0 < (rowMap F).degreeOf 3:=by rw [Proof04.rowMap_deg]; exact ht
  have hd:rowMap F ∣ Part21.generic W:=
    map_dvd Part25.nativeRow ((dvd_pow_self F (by decide:255 ≠ 0)).trans dvd)
  obtain ⟨_,hj',hc,_,hp⟩:=Proof04.factor_range ht' (Proof05.row_nonzero hw) hd
    (columns_fits (Part21.support_spanAt (Part21.generator_mem hW)))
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
  have h:=Proof04.graph_triple_upper hb hj hj' (by omega) prime slope' proper
    (five.mem_box.mpr (Proof04.deg_five _).le) flow (Proof04.lower_box hb' hi)
  dsimp only [graph,divisor]
  rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
  refine ⟨Proof04.graph_prime _ prime slope',(Proof04.graph_pair prime slope' hb hj flow).2,?_⟩
  intro a ha
  exact (h a ha).trans_eq (by unfold Proof04.R₀; rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> norm_num <;> ring)

/-- Paid graph incidences before the singular part. -/
def graphPrice (b j:ℕ):=
  max (8*(133500:ℝ)^2*Proof04.Z b j)
    (Proof04.R₀ b j*138375*141836 +
      (lambda^2/4876+lambda/3462*138375)*(133500*Proof04.Z b j))

def throughSurface (J:Ideal Five) (sel:Ideal Five → Prop) (s:Messages) (a:K):Prop:=
  ∃ «Z»,J.IsMinimalPrime «Z» ∧ sel «Z» ∧ «Z» ≤ at5 s a

/-- All tests are on the two actual ideals. A point surviving the
first two stages is tested again on the lower equation. -/
def GraphTests (w:Word) (s:Messages) (Δ:Finset K) (F:Row 4) (u:Three)
    (hb:2 ≤ b) (hj:3 ≤ j):Prop:=
  let V:=chartSlices GenericField hb hj
  ∃ x:Five,Shift V x 133500 ∧ (∀ a ∈ Δ,x ∈ at5 s a) ∧
    (x ∈ graph F → Solid w s Δ (133500^2 * delta V (graph F) 3)) ∧
    (x ∉ graph F →
      let J:=graph F ⊔ Ideal.span {x}
      ∃ (sel:Ideal Five → Prop) (middle:K → Prop),
        let first:=Δ.filter (throughSurface J sel s)
        let rest:=Δ \ first
        SurfaceEnd V (at5 s) w s J first (rowMap (liftRow (slope F))) sel ∧
        Layer J (at5 s) (rest.filter middle) (fun _ => 3462)
          (Through V (at5 s) 138375 (CurveEnd V (at5 s) w s)) ∧
        Layer (divisor F u) (at5 s) (rest \ rest.filter middle) (fun _ => contactOrder87)
          (Through V (at5 s) 138375 (Last V (at5 s))))

theorem splitCard {L T:Finset K} (sub:T ⊆ L) :
    (L.card:ℝ) = (T.card:ℝ) + ((L \ T).card:ℝ):=by
  have h:=Finset.card_sdiff_add_card_eq_card sub
  rw [add_comm] at h
  exact_mod_cast h.symm

theorem graph_payment (hm:Part19.Messages6979 w Δ s)
    (hb:2 ≤ b) (hj:3 ≤ j) {u:Three}
    (hp: (graph F).IsPrime)
    (hg:Upper (chartSlices GenericField hb hj) (graph F) 3 (Proof04.Z b j))
    (hd:Upper (chartSlices GenericField hb hj) (divisor F u) 2 (contactOrder87 * Proof04.R₀ b j))
    (inc: ∀ a ∈ Δ,Marked s F u a)
    (tests:GraphTests w s Δ F u hb hj) :
    (Δ.card:ℝ) ≤ graphPrice b j:=by
  let V:=chartSlices GenericField hb hj
  have one:1 ∈ V.space 0:=filter_one five _
  obtain ⟨x,sx,_,solid,proper⟩:=tests
  by_cases hx:x ∈ graph F
  · apply le_max_of_le_left
    have h:=pay_solid (occupancy hm) (Subset.refl Δ) (solid hx)
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hg.delta_le (by norm_num))
  apply le_max_of_le_right
  let J:=graph F ⊔ Ideal.span {x}
  have hJ:Upper V J 2 (133500 * Proof04.Z b j):=by
    have hu:=shift_cut (d:=2) hg hp hx (by decide:0 < 133500) sx
    exact fun a ha => (hu a ha).trans (mul_le_mul_of_nonneg_left hg.delta_le (by norm_num))
  obtain ⟨sel,middle,hs,hc,hl⟩:=proper hx
  let first:=Δ.filter (throughSurface J sel s)
  let rest:=Δ \ first
  let mid:=rest.filter middle
  have h1:first ⊆ Δ:=filter_subset _ _
  have h2:rest ⊆ Δ:=sdiff_subset
  have h3:mid ⊆ rest:=filter_subset _ _
  have h4:rest \ mid ⊆ Δ:=sdiff_subset.trans h2
  have s1:=pay_first (hm.mono h1) one ((inj5 hm).mono h1) (fun a _ => prime5 s a)
    hJ (fun _ ha => (mem_filter.mp ha).2) (fun a ha => (inc a (h1 ha)).2.1) hs
  have s2:=pay_middle (hm.mono (h3.trans h2)) one ((inj5 hm).mono (h3.trans h2))
    (fun a _ => prime5 s a) hJ hc
  have s3:=pay_last one ((inj5 hm).mono h4) (fun a _ => prime5 s a) hd hl
  have eq1: (Δ.card:ℝ) = first.card + (rest.card:ℝ):=splitCard h1
  have eq2: (rest.card:ℝ) = mid.card + ((rest \ mid).card:ℝ):=splitCard h3
  rw [eq1,eq2]
  exact (add_le_add s1 (add_le_add s2 s3)).trans_eq (by ring)

end Graph

section Boundary
open Part23 (Slices Upper delta four)
open Proof06 (point components mult)

variable {b j:ℕ}

/-- Projected boundary curves may use fewer coordinates. A finite
projection has at most one rational value. Otherwise the exceptional
separant points have a proper degree-b cut on this same curve. -/
def OrdinaryCurve (w:Word) (s:Messages) (L:Finset K) (b:ℕ) (d:ℝ):Prop:=
  (L.card ≤ 1 ∧ 1 ≤ d) ∨
  ∃ (n:ℕ) (V:Slices GenericField (Part23.Jets GenericField n))
    (M:K → Ideal (Part23.Jets GenericField n)) («Z» :Ideal (Part23.Jets GenericField n))
    (T:Finset K),1 ∈ V.space 0 ∧ «Z».IsPrime ∧ Upper V «Z» 1 d ∧
    Set.InjOn M (L:Set K) ∧ (∀ a ∈ L,(M a).IsPrime) ∧
    (∀ a ∈ L,«Z» ≤ M a) ∧ T ⊆ L ∧
    (T.Nonempty → Equation V M «Z» T b) ∧
    ((L \ T).Nonempty → Equations V M «Z» w s (L \ T) (2*b))

def Ordinary (w:Word) (s:Messages) (Δ:Finset K) (b:ℕ) (D:ℝ):Prop:=
  ∃ (T:Finset ℕ) (L:ℕ → Finset K) (d:ℕ → ℝ),
    Δ = T.biUnion L ∧ (∀ z ∈ T,OrdinaryCurve w s (L z) b (d z)) ∧
    ∑ z ∈ T,d z ≤ D

theorem ordinary_curve (hm:Part19.Messages6979 w Δ s) (hb:0 < b)
    {d:ℝ} (h:OrdinaryCurve w s Δ b d) :
    (Δ.card:ℝ) ≤ (b:ℝ)*(2*lambda+1)*d:=by
  have hl:=lambda_pos
  rcases h with ⟨hs,hd⟩ | ⟨n,V,M,«Z»,T,one,hz,hu,inj,hp,inc,sub,exception,proper⟩
  · have h1: (1:ℝ) ≤ b:=by exact_mod_cast (show 1 ≤ b from hb)
    exact (show (Δ.card:ℝ) ≤ 1 by exact_mod_cast hs).trans
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (by linarith)) hd)
  have hT: (T.card:ℝ) ≤ b * delta V «Z» 1:=by
    rcases T.eq_empty_or_nonempty with he | ne
    · rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hu.delta_nonneg
    have test:=equation_test (r:=fun _ => 1) one hz hu (fun a ha => hp a (sub ha))
      (fun a ha => inc a (sub ha)) (exception ne) (fun _ _ => le_rfl)
    simpa only [sum_const,smul_eq_mul,mul_one] using test_count one hz hu inj hp inc sub hb test
  have hs:Δ \ T ⊆ Δ:=sdiff_subset
  have hr: ((Δ \ T).card:ℝ) ≤ 2*b*lambda*delta V «Z» 1:=by
    rcases (Δ \ T).eq_empty_or_nonempty with he | ne
    · rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) hu.delta_nonneg
    have tests:=equations_tests (r:=fun _ => 1) one hz hu (fun a ha => hp a (hs ha))
      (fun a ha => inc a (hs ha)) (fun _ _ => le_rfl) (proper ne)
    simpa only [sum_const,smul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] using
      pay_curve (hm.mono hs) one hz hu (inj.mono hs) (fun a ha => hp a (hs ha))
        (fun a ha => inc a (hs ha)) (Nat.mul_pos (by decide:0 < 2) hb) tests
  rw [splitCard sub]
  exact (add_le_add hT hr).trans ((le_of_eq (by ring :
    (b:ℝ)*delta V «Z» 1 + 2*b*lambda*delta V «Z» 1 =
      b*(2*lambda+1)*delta V «Z» 1)).trans (mul_le_mul_of_nonneg_left hu.delta_le (by positivity)))

theorem ordinary (hm:Part19.Messages6979 w Δ s) (hb:0 < b)
    {D:ℝ} (h:Ordinary w s Δ b D) :
    (Δ.card:ℝ) ≤ (b:ℝ)*(2*lambda+1)*D:=by
  obtain ⟨T,L,d,he,hc,hs⟩:=h
  rw [he] at hm ⊢
  have ht: ((T.biUnion L).card:ℝ) ≤ ((∑ z ∈ T,(L z).card:ℕ):ℝ):=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at ht
  have hl:=lambda_pos
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs
    (show (0:ℝ) ≤ b*(2*lambda+1) by positivity)))
  rw [mul_sum]
  exact sum_le_sum fun z hz => ordinary_curve
    (hm.mono (fun a ha => mem_biUnion.mpr ⟨z,hz,ha⟩)) hb (hc z hz)

def singular (s:Messages) (Δ:Finset K) (g:Jets):=
  Δ.filter fun a => pderiv 3 g ∈ point s a

def fails (s:Messages) (g:Jets) (a:K):Prop:=
  ∃ P ∈ components g (pderiv 3 g),P ≤ point s a ∧
    ((∀ r:ℕ,(pderiv 3)^[r] g ∈ P) ∨
      ∃ r:ℕ,(∀ k ≤ r,(pderiv 3)^[k] g ∈ P) ∧
        (pderiv 3)^[r+1] g ∉ P ∧ (pderiv 3)^[r+1] g ∈ point s a)

def edge (s:Messages) (Δ:Finset K) (g:Jets):=
  (singular s Δ g).filter (fails s g)

def core (s:Messages) (Δ:Finset K) (g:Jets):=
  singular s Δ g \ edge s Δ g

def «Y» (b:ℕ):= (b:ℝ)^2*(2*lambda+1)
def boundaryPrice (b:ℕ):= ((b:ℝ)^2-1)*«Y» b
def boundaryDegrees (b:ℕ):= (b:ℝ)*((b:ℝ)^2-1)
def singSize (b j:ℕ):ℝ:=Proof04.pol4 ![b,j+1] ![b,j] ![b-1,j-3]

theorem pay_edge (hm:Part19.Messages6979 w Δ s) (hb:0 < b)
    (h:Ordinary w s (edge s Δ g) b (boundaryDegrees b)) :
    ((edge s Δ g).card:ℝ) ≤ boundaryPrice b:=by
  have sub:edge s Δ g ⊆ Δ:= (filter_subset _ _).trans (filter_subset _ _)
  exact (ordinary (hm.mono sub) hb h).trans_eq (by unfold boundaryDegrees boundaryPrice «Y»; ring)

theorem on_pair {a:K} (ha:a ∈ core s Δ g) (here: ∀ a ∈ Δ,g ∈ point s a) :
    Ideal.span {g,pderiv 3 g} ≤ point s a:=by
  obtain ⟨h1,h2⟩:=mem_filter.mp (mem_sdiff.mp ha).1
  rw [← Part23.pairIdeal_eq,Part23.pairIdeal,sup_le_iff,
    Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  exact ⟨here _ h1,h2⟩

theorem core_sub:core s Δ g ⊆ Δ:=sdiff_subset.trans (filter_subset _ _)

theorem split_singular (s:Messages) (Δ:Finset K) (g:Jets) :
    (Δ.card:ℝ) = (edge s Δ g).card + (core s Δ g).card +
      ((Δ \ singular s Δ g).card:ℝ):=by
  rw [splitCard (show singular s Δ g ⊆ Δ from filter_subset _ _),
    splitCard (show edge s Δ g ⊆ singular s Δ g from filter_subset _ _)] <;> rfl

theorem sing_upper (hb:0 < b) (hc:b ≤ 386) (hj:3 ≤ j)
    (hg:Irreducible g) (ht:0 < (shape4 g).t)
    (deg: (shape4 g).b = b) (idx: (shape4 g).j = j) :
    Proof06.Slope g b j ∧
    Proof06.Pair g (pderiv 3 g) ∧
    (components g (pderiv 3 g)).card ≤ b*(b-1) ∧
    Upper (plane hb (Nat.succ_pos j)) (Ideal.span {g,pderiv 3 g}) 2 (singSize b j):=by
  have sl:Proof06.Slope g b j:=
    ⟨hb,hc,by omega,(shape4_b_eq g).symm.le.trans deg.le,idx.le.trans (Nat.le_succ _)⟩
  obtain ⟨pair,hb',hj'⟩:=sl.pair_derivative hg ht
  have box:pderiv 3 g ∈ four.box GenericField ![b-1,j-3]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq _).symm.le.trans hb'
    · exact hj'.trans (Nat.sub_le_sub_right idx.le _)
  have u:=pair_upper hb (Nat.succ_pos j) pair box
  rw [deg,idx] at u
  exact ⟨sl,pair,pair.count.trans (Nat.mul_le_mul deg.le hb'),u⟩

/-- On the surviving part of a singular chart, the same predecessor
works at every one of the chosen marks. -/
theorem predecessor (sl:Proof06.Slope g b j)
    (hg:Irreducible g) (ht:0 < (shape4 g).t)
    (box:InBox (shape4 g) ⟨386,167,51⟩)
    (hz: (Ideal.span {g,pderiv 3 g}).IsMinimalPrime P)
    {L:Finset K} (sub:L ⊆ core s Δ g) (ne:L.Nonempty)
    (inc: ∀ a ∈ L,P ≤ point s a) :
    ∃ f:Jets,Proof06.Slope f b j ∧ Proof06.Pair f g ∧
      (Ideal.span {f,g}).IsMinimalPrime P ∧ f ∈ P ∧
      InBox (shape4 f) ⟨386,168,51⟩ ∧ (shape4 f).j ≤ (shape4 g).j ∧ pderiv 3 f ∉ P ∧
      ∀ a ∈ L,pderiv 3 f ∉ point s a:=by
  have no (a:K) (ha:a ∈ L): ¬ fails s g a:=fun h =>
    (mem_sdiff.mp (sub ha)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (sub ha)).1,h⟩)
  have hP:P ∈ components g (pderiv 3 g):=Ideal.mem_minimalPrimesFinset.mpr hz
  rcases Proof06.singular_charts sl hg ht hz with all |
      ⟨r,f,v,_,prev,he,hf,hv,hn,hs,reg,wf,pair,alt⟩
  · obtain ⟨a,ha⟩:=ne
    exact (no a ha ⟨P,hP,inc a ha,Or.inl all⟩).elim
  have nv:v ≠ 0:=fun h => hv (by rw [h]; exact P.zero_mem)
  have aux (u:Fin 4 → ℕ) (n:ℕ) :
      MvPolynomial.weightedTotalDegree u ((pderiv 3)^[n] g) ≤
        MvPolynomial.weightedTotalDegree u g:=by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MvPolynomial.weightedTotalDegree_pderiv_le u _ _).trans ih
  have h1:=aux 1 r
  have h3:=aux (Pi.single (3:Fin 4) 1) r
  rw [MvPolynomial.weightedTotalDegree_one,MvPolynomial.weightedTotalDegree_one] at h1
  rw [MvPolynomial.weightedTotalDegree_piSingle,MvPolynomial.weightedTotalDegree_piSingle] at h3
  have hd:=Proof05.box_dvd (show (pderiv 3)^[r] g ≠ 0 by rw [he]; exact mul_ne_zero pair.irred.ne_zero nv)
    (show f ∣ (pderiv 3)^[r] g from ⟨v,he⟩)
  refine ⟨f,wf,pair,alt,hf,⟨hd.1.trans (h1.trans box.1),
    hd.2.1.trans ((aux Fin.val r).trans (box.2.1.trans (by decide))),
    hd.2.2.trans (h3.trans box.2.2)⟩,hd.2.1.trans (aux Fin.val r),hs,?_⟩
  exact fun a ha => (reg _ (inc a ha)
    (fun h => no a ha ⟨P,hP,inc a ha,Or.inr ⟨r,prev,hn,h⟩⟩)).1

end Boundary

section Singular
open Part23 (Upper delta Slices)
open Proof06 (point components mult)
open Koala6978.Jet4.AlgGeo (map_rename_castSucc_isPrime)

variable {b j:ℕ} {B:ℝ}

theorem pay_singular (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hb:0 < b) (hc:b ≤ 386) (hj:3 ≤ j)
    (hg:Irreducible g) (ht:0 < (shape4 g).t)
    (deg: (shape4 g).b = b) (idx: (shape4 g).j = j)
    (box:InBox (shape4 g) ⟨386,167,51⟩)
    (here: ∀ a ∈ Δ,g ∈ point s a)
    (tests:PairTests w s (core s Δ g) g (pderiv 3 g) hb (Nat.succ_pos j) 2) :
    ((lacking w s (core s Δ g) (components g (pderiv 3 g))).card:ℝ) ≤
      singRate b j * singSize b j:=by
  obtain ⟨sl,pair,_,hu⟩:=sing_upper hb hc hj hg ht deg idx
  obtain ⟨early,htests⟩:=tests
  have hrate:= (rate_lower hb hc j).2
  have hpos:0 ≤ singRate b j:= (by norm_num: (0:ℝ) ≤ 1069376).trans hrate
  refine pay_ordered (Ideal.span {g,pderiv 3 g}) hu early
    (fun _ ha => on_pair (mem_filter.mp ha).1 here) hpos ?_
  intro P hP L hL ne inc fst
  have rest:L ⊆ core s Δ g:=fun _ ha => (mem_filter.mp (hL ha)).1
  have bad (a:K) (ha:a ∈ L): ¬ Kept w s a P:=
    fun h => (mem_filter.mp (hL ha)).2 ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,h⟩
  have t:=htests P hP L rest ne inc fst bad
  have hU:=hu.of_le hP.le
  have hsub:L ⊆ Γ:=rest.trans (core_sub.trans sub)
  obtain ⟨f,wf,alt,ha,hf,box',_,hs,reg⟩:=predecessor sl hg ht box hP rest ne inc
  rcases (source hm).singular sl wf hg ht hP alt ha hs with cut | ⟨st,sur⟩
  · have h:=charge hm hb (Nat.succ_pos j) hP.isPrime hU (by decide:0 < 2)
      (by norm_num: (0:ℚ) < 4) cut hsub ne inc (fun a hi => ⟨inc a hi hf,reg a hi⟩) t.1
    refine h.trans_eq ?_
    unfold singRate Proof06.mult
    push_cast
    ring
  · have h:=charge_stable (occupancy hm) hsub hb (Nat.succ_pos j) (by omega) hU
      t inc bad sur hf box' ((shape4_b_eq f).le.trans wf.total)
      (wf.index.trans (by omega)) st reg
    have hw: (1:ℝ) ≤ cycleWeight (Ideal.span {g,pderiv 3 g}) P:=by
      exact_mod_cast (show 1 ≤ cycleWeight (Ideal.span {g,pderiv 3 g}) P from pair.positive hP)
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right
      (hrate.trans (le_mul_of_one_le_right hpos hw)) hU.delta_nonneg)

/-- The extra coordinate costs a factor three after the change in the
factorial. Using a larger shift absorbs the exact n+1 copies. -/
theorem free_upper {V:Slices GenericField Jets} {U:Slices GenericField Five}
    {J:Ideal Five} (h:Upper V P 2 B)
    (copies: ∀ n,Part23.H U J n ≤ (n+1)*Part23.H V P n) :
    Upper U J 3 (3*delta V P 2):=by
  rintro a ⟨ha,c,hc⟩
  have hd:Part23.Lower V P 2 (a/3):=by
    refine ⟨by positivity,2*c+1,fun n => ?_⟩
    have h1:=hc (n+c+1)
    rw [show n+c+1+c = n+(2*c+1) by omega] at h1
    have h2:= (Nat.cast_le (α:=ℝ)).mpr (copies (n+(2*c+1)))
    rw [Nat.cast_mul] at h2
    norm_num [Nat.factorial] at h1 h2 ⊢
    have hx: ((n:ℝ) + (2*(c:ℝ)+1) + 1)*n^2 ≤ ((n:ℝ)+c+1)^3:=by
      have h' :0 ≤ (c+1:ℝ)*n^2 + 3*(c+1:ℝ)^2*n + (c+1:ℝ)^3:=by positivity
      linarith only [h']
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+(2*(c:ℝ)+1)+1) by positivity)
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hx ha]
  linarith only [h.at_delta _ hd]

section FreeCoordinate
open Part23 (four five graphCap imageSlice)
open MvPolynomial (monomial rename)
open Proof04 (up)

def pyramid (hb:0 < b) (j:ℕ):Slices GenericField Five:=
  five.along GenericField (graphCap b j) (by
    intro i
    fin_cases i
    · exact hb
    · exact Nat.succ_pos j
    · exact Nat.zero_lt_one)

theorem drop_monomial {n:ℕ} (hb:0 < b) (j:ℕ) (e:Fin 5 →₀ ℕ)
    (h:e ∈ five.lattice (n • graphCap b j)) (r:GenericField) :
    ∃ i:Fin (n+1),∃ x ∈ (plane hb (Nat.succ_pos j)).space n,
      (MvPolynomial.X (Fin.last 4):Five)^i.val * up x = monomial e r:=by
  let m:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun i => e i.castSucc
  obtain ⟨ht,hi,hl⟩:=Proof04.mem_five.mp h
  change Proof04.total e ≤ n • b at ht
  change Proof04.index e ≤ n • (j+1) at hi
  change e 4 ≤ n • (1:ℕ) at hl
  rw [nsmul_eq_mul,mul_one] at hl
  have hm:m ∈ four.lattice (n • (![b,j+1]:Part23.Caps 2)):=by
    intro i
    fin_cases i
    · refine le_trans ?_ ht
      simp [m,four,Proof04.total,Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul] <;> omega
    · refine le_trans ?_ hi
      norm_num [m,four,Proof04.index,Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul,mul_comm]
      <;> omega
  have he:Finsupp.single (Fin.last 4) (e 4) + Finsupp.mapDomain Fin.castSucc m = e:=by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨j,hj⟩; exact Fin.castSucc_ne_last j hj),
        add_zero] <;> rfl
    · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
        zero_add,Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4)]
      simp [m]
  refine ⟨⟨e 4,Nat.lt_succ_of_le hl⟩,monomial m r,
    (MvPolynomial.monomial_mem_restrictSupport GenericField).mpr (Or.inl hm),?_⟩
  change (MvPolynomial.X (Fin.last 4):Five)^(e 4) * rename Fin.castSucc (monomial m r) = _
  rw [MvPolynomial.rename_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial,one_mul,he]

/-- The quotient slice is covered by n+1 copies of the base slice.
The map on each summand descends through P before the rank comparison. -/
theorem cone_rank (hb:0 < b) (j:ℕ) (P:Surface) (n:ℕ) :
    Part23.H (pyramid hb j) (P.map up) n ≤
      (n+1)*Part23.H (plane hb (Nat.succ_pos j)) P n:=by
  let V:=plane hb (Nat.succ_pos j)
  let U:=pyramid hb j
  let J:=P.map up
  let D:=imageSlice P (V.space n)
  let q:=Ideal.Quotient.mkₐ GenericField J
  let r:Jets →ₗ[GenericField] (Five ⧸ J):=
    q.toLinearMap.comp (rename (Fin.castSucc:Fin 4 → Fin 5)).toLinearMap
  let ext: (Jets ⧸ P) →ₗ[GenericField] (Five ⧸ J):=
    (P.restrictScalars GenericField).liftQ r fun x hx =>
      LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem up hx))
  let a (i:Fin (n+1)):=q ((MvPolynomial.X (Fin.last 4):Five)^i.val)
  let sumMap: (Fin (n+1) → D) →ₗ[GenericField] (Five ⧸ J):= {
    toFun z:= ∑ i,a i * ext (z i).val
    map_add' :=by intro x y; simp only [Pi.add_apply,Submodule.coe_add,map_add,mul_add,sum_add_distrib]
    map_smul' :=by
      intro t z
      simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul,smul_sum,
        RingHom.id_apply,mul_smul_comm]
  }
  have sub:imageSlice J (U.space n) ≤ LinearMap.range sumMap:=by
    rintro _ ⟨p,hp,rfl⟩
    change q p ∈ LinearMap.range sumMap
    have supp: (p.support:Set _) ⊆ five.lattice (n • graphCap b j):=
      (MvPolynomial.mem_restrictSupport_iff GenericField).mp hp
    rw [p.as_sum,map_sum]
    apply Submodule.sum_mem
    intro e he
    obtain ⟨i,x,hx,eq⟩:=drop_monomial hb j e (supp he) (p.coeff e)
    let z:D:= ⟨Ideal.Quotient.mk P x,x,hx,rfl⟩
    refine ⟨fun k => if k = i then z else 0,?_⟩
    change (∑ k,a k * ext (if k = i then z else (0:D)).val) = _
    rw [sum_eq_single i]
    · rw [if_pos rfl,← eq,map_mul] <;> rfl
    · intro k _ hk
      rw [if_neg hk]
      simp
    · exact fun h => (h (mem_univ _)).elim
  refine (Submodule.finrank_mono sub).trans (sumMap.finrank_range_le.trans ?_)
  rw [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_rfl

end FreeCoordinate

def Cone (V:Slices GenericField Jets) (P:Surface) (w:Word)
    (s:Messages) (Δ:Finset K):Prop:=
  let J:=P.map Proof04.up
  ∃ (U:Slices GenericField Five) (y:Five),
    1 ∈ U.space 0 ∧ (∀ n,Part23.H U J n ≤ (n+1)*Part23.H V P n) ∧
    y ∉ J ∧ Shift U y 1 ∧ (∀ a ∈ Δ,J ⊔ Ideal.span {y} ≤ at5 s a) ∧
    ∀ Q:Ideal Five,(J ⊔ Ideal.span {y}).IsMinimalPrime Q →
      ∀ L ⊆ Δ,L.Nonempty → (∀ a ∈ L,Q ≤ at5 s a) → DoubleSites U (at5 s) w s Q L

theorem pay_cone {V:Slices GenericField Jets} (hm:Part19.Messages6979 w Δ s)
    (hp:P.IsPrime) (h:Upper V P 2 B) (tests:Cone V P w s Δ) :
    (Δ.card:ℝ) ≤ 3*lambda^2 * delta V P 2:=by
  obtain ⟨U,y,one,copies,hy,cost,inc,site⟩:=tests
  let J:=P.map Proof04.up
  have hj:J.IsPrime:= @map_rename_castSucc_isPrime 4 GenericField _ P hp
  have hu:=free_upper h copies
  have hb:=shift_cut (d:=2) hu hj hy (by decide:0 < 1) cost
  rw [Nat.cast_one,one_mul] at hb
  have hx: (Δ.card:ℝ) ≤ lambda^2 * delta U J 3:=by
    refine cycle_pay hb (at5 s) 1 (fun _ => True) ?_ ?_ (sq_nonneg lambda) ?_
    · intro a ha
      letI:=prime5 s a
      obtain ⟨«Z»,hz,hs⟩:=Ideal.exists_minimalPrimes_le (inc a ha)
      exact ⟨«Z»,hz,trivial,hs⟩
    · intro a _
      exact fun h' => (prime5 s a).ne_top ((at5 s a).eq_top_of_isUnit_mem h' isUnit_one)
    intro Q hQ _ _ L sub ne onQ
    have u:=hb.of_le hQ.le
    have h' :=pay_double (hm.mono sub) one ((inj5 hm).mono sub) (fun _ _ => prime5 _ _)
      hQ.isPrime u onQ (site Q hQ L sub ne onQ)
    exact h'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left u.delta_nonneg
      (by exact_mod_cast weight_pos U hQ)) (sq_nonneg lambda))
  exact hx.trans ((mul_le_mul_of_nonneg_left hu.delta_le (sq_nonneg lambda)).trans_eq (by ring))

theorem slope_at {F:Row 4} {a:K} (reg:pderiv 3 (toGen F) ∉ point s a) :
    atJet (Proof04.slope F) (extend (s a)) ≠ 0:=by
  have hs:atJet (separant F) (extend (s a)) ≠ 0:=by
    intro hzero
    apply reg
    rw [← Proof06.sep_native]
    exact (Proof06.native_mark_row _ _).mpr hzero
  have h4: ((4:ℕ):Polynomial Geom) ≠ 0:=by
    intro e
    exact (by decide:4 < K1.p).not_ge (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p 4).mp e))
  rw [Proof04.slope,atJet,map_mul,MvPolynomial.eval_C]
  exact mul_ne_zero h4 hs

section Cylinder
open Proof04 (up rowMap)
open Koala6978.Jet4 (evalGeneric5 jetPoint5)
open Koala6978.Jet4.AlgGeo (totalDeriv totalDeriv_atJet_eq_zero)
open MvPolynomial (eval₂Hom C)

theorem up_point (s:Messages) (a:K) :
    point s a ≤ (at5 s a).comap up:=by
  have e: (evalGeneric5 (extend (s a))).comp up =
      MvPolynomial.eval (Part26.nativePoint (extend (s a))):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalGeneric5,up]
    · intro i
      simp [evalGeneric5,up,jetPoint5,Part26.nativePoint,K1_13.jet]
  intro x hx
  change ((evalGeneric5 (extend (s a))).comp up) x = 0
  rw [e]
  exact hx

def specializeLast (z:Jets):Five →+* Jets:=
  eval₂Hom C (Fin.lastCases z MvPolynomial.X)

theorem specialize_up (z x:Jets):specializeLast z (up x) = x:=by
  have e: (specializeLast z).comp up = RingHom.id Jets:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [specializeLast,up]
    · intro i
      simp [specializeLast,up]
  exact RingHom.congr_fun e x

theorem proper_over (P:Surface) (a c:Jets) (hc:c ∉ P) :
    Proof04.graphEq a c ∉ P.map up:=by
  intro h
  have hs (z:Jets):a + c*z ∈ P:=by
    have hle:P.map up ≤ P.comap (specializeLast z):=by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change specializeLast z (up x) ∈ P
      rwa [specialize_up]
    have he:specializeLast z (Proof04.graphEq a c) ∈ P:=hle h
    rwa [Proof04.graphEq,map_add,map_mul,specialize_up,specialize_up,
      specializeLast,MvPolynomial.eval₂Hom_X',Fin.lastCases_last] at he
  have ha:a ∈ P:=by simpa using hs 0
  have ha' :a+c ∈ P:=by simpa using hs 1
  exact hc ((P.add_mem_iff_right ha).mp ha')

def ConeSites (hb:0 < b) (j:ℕ) (P:Surface) (w:Word) (s:Messages)
    (L:Finset K) (F:Row 4):Prop:=
  ∀ Q:Ideal Five,
    (P.map up ⊔ Ideal.span {rowMap (totalDeriv F)}).IsMinimalPrime Q →
      ∀ N ⊆ L,N.Nonempty → (∀ a ∈ N,Q ≤ at5 s a) →
        DoubleSites (pyramid hb j) (at5 s) w s Q N

theorem cone_build {L:Finset K} {f:Jets} {F:Row 4}
    (hb:0 < b) (hi:Irreducible f) (hf:Proof05.Represents f F)
    (hd: (shape4 f).b ≤ b) (hj: (shape4 f).j ≤ j)
    (hp:f ∈ P) (ne:L.Nonempty) (inc: ∀ a ∈ L,P ≤ point s a)
    (reg: ∀ a ∈ L,pderiv 3 f ∉ point s a)
    (sites:ConeSites hb j P w s L F) :
    Cone (plane hb (Nat.succ_pos j)) P w s L:=by
  have hs:shape4 (toGen F) = shape4 f:= (Proof05.row_shape _).trans hf.shape_eq
  have eq:Proof04.deg (rowMap F) = (shape4 f).b:=
    (shape4_b_eq (toGen F)).symm.trans (congrArg Shape.b hs)
  have eq' :Proof04.idx (rowMap F) = (shape4 f).j:=congrArg Shape.j hs
  obtain ⟨a,ha⟩:=ne
  have ht:0 < f.degreeOf 3:=by
    by_contra! h
    apply reg a ha
    rw [MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero h)]
    exact (point s a).zero_mem
  have h1:0 < Proof04.deg (rowMap F):=by
    rw [eq]
    exact one_le_totalDegree_of_irreducible hi
  have h2:3 ≤ Proof04.idx (rowMap F):=by
    rw [eq']
    exact (Proof04.support_range ht).1
  have hreg:pderiv 3 (toGen F) ∉ point s a:=by
    obtain ⟨c,nc,he⟩:=hf.eq
    change pderiv 3 (Part25.nativeRow F) ∉ point s a
    rw [he,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C]
    intro h
    simp only [zero_mul,zero_add,add_zero,mul_zero] at h
    exact reg a ha (((point s a).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr nc).map C)).mp h)
  have hsep:rowMap (Proof04.slope F) ∉ P:=by
    intro h
    exact slope_at (F:=F) (s:=s) (a:=a) hreg ((Proof06.native_mark_row _ _).mp (inc a ha h))
  refine ⟨pyramid hb j,rowMap (totalDeriv F),filter_one Part23.five _,
    cone_rank hb j P,?_,?_,?_,sites⟩
  · rw [Proof04.flow_eq]
    exact proper_over _ _ _ hsep
  · rw [Proof04.flow_eq]
    have cost:Part23.graphCap (Proof04.deg (rowMap F)) (Proof04.idx (rowMap F)) ≤
        (1:ℕ) • Part23.graphCap b j:=by
      rw [one_smul]
      intro i
      fin_cases i
      · exact eq.le.trans hd
      · exact Nat.add_le_add_right (eq'.le.trans hj) 1
      · exact le_rfl
    exact Part23.five.shift_box (Proof04.flow_five (f:=F) h1 h2) 1 cost
  · intro a ha
    rw [sup_le_iff,Ideal.map_le_iff_le_comap,Ideal.span_singleton_le_iff_mem,row5]
    exact ⟨(inc a ha).trans (up_point _ _),totalDeriv_atJet_eq_zero
      ((Proof06.native_mark_row _ _).mp (hf.mem (inc a ha hp)))⟩

end Cylinder

def ConeTests (w:Word) (s:Messages) (Δ:Finset K) (g:Jets)
    (hb:0 < b) (hj:3 ≤ j):Prop:=
  ∀ P:Surface,(Ideal.span {g,pderiv 3 g}).IsMinimalPrime P →
    ∀ L ⊆ core s Δ g,L.Nonempty → (∀ a ∈ L,P ≤ point s a) →
      ∀ f:Jets,Proof06.Pair f g → (Ideal.span {f,g}).IsMinimalPrime P →
        f ∈ P → (∀ a ∈ L,pderiv 3 f ∉ point s a) →
          ∀ F:Row 4,Proof05.Represents f F → ConeSites hb j P w s L F

theorem pay_cones (hm:Part19.Messages6979 w Δ s)
    (hb:0 < b) (hc:b ≤ 386) (hj:3 ≤ j)
    (hg:Irreducible g) (ht:0 < (shape4 g).t)
    (deg: (shape4 g).b = b) (idx: (shape4 g).j = j)
    (box:InBox (shape4 g) ⟨386,167,51⟩)
    (here: ∀ a ∈ Δ,g ∈ point s a)
    (tests:ConeTests w s Δ g hb hj) :
    ((core s Δ g).card:ℝ) ≤ 3*lambda^2*singSize b j:=by
  obtain ⟨sl,pair,_,hu⟩:=sing_upper hb hc hj hg ht deg idx
  refine pay_ordered (Ideal.span {g,pderiv 3 g}) hu (fun _ => False)
    (fun _ ha => on_pair ha here) (by positivity) ?_
  intro P hP L hL ne inc _
  obtain ⟨f,wf,alt,ha,hf,_,fj,_,reg⟩:=predecessor sl hg ht box hP hL ne inc
  obtain ⟨F,hF⟩:=Proof05.representative alt.irred
  have hU:=hu.of_le hP.le
  have h:=pay_cone (hm.mono (hL.trans core_sub)) hP.isPrime hU
    (cone_build hb alt.irred hF ((shape4_b_eq f).le.trans wf.total) (fj.trans idx.le)
      hf ne inc reg (tests P hP L hL ne inc f alt ha hf reg F hF))
  exact h.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU.delta_nonneg
    (by exact_mod_cast weight_pos (plane hb (Nat.succ_pos j)) hP)) (by positivity))

end Singular

section Early

open Proof06 (point)
open Proof04 (rowMap deg idx)
variable {seed:Finset K} {F W:Row 4}

theorem represents_shape (hf:Proof05.Represents g F):shape4 (toGen F) = shape4 g:=
  (Proof05.row_shape _).trans hf.shape_eq

theorem represents_prime (hg:Irreducible g) (hf:Proof05.Represents g F) :
    Irreducible (toGen F):=by
  obtain ⟨u,hu,he⟩:=hf.eq
  change Irreducible (Part25.nativeRow F)
  rw [he,mul_comm]
  exact (associated_mul_unit_right g _ ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)).irreducible hg

theorem head_box (H:Head w) (hg:g ∈ H.factors):InBox (shape4 g) ⟨386,167,51⟩:=by
  have hw:ν g ≤ 80:=
    (single_le_sum (f:=ν) (fun _ _ => Nat.zero_le _) hg).trans H.weight_le
  unfold ν at hw
  have ht: (shape4 g).t ≤ (shape4 g).j:=by
    rw [(Join03.shape_eq g).2.2,(Join03.shape_eq g).2.1]
    apply Finset.sup_le
    intro m hm
    refine le_trans ?_ (Finset.le_sup (f:=Part27.idx) hm)
    unfold Part27.topExp Part27.idx
    omega
  change (shape4 g).b ≤ 386 ∧ (shape4 g).j ≤ 167 ∧ (shape4 g).t ≤ 51
  omega

def firstPrice (b j:ℕ):ℕ:=
  if b ≤ 1 then 8 else ⌊boundaryPrice b + 3*lambda^2*singSize b j + graphPrice b j⌋₊

def EarlyTests (w:Word) (s:Messages) (Δ:Finset K) (F:Row 4) (u:Three)
    (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)):Prop:=
  let g:=toGen F
  Ordinary w s (edge s Δ g) (deg (rowMap F)) (boundaryDegrees (deg (rowMap F))) ∧
  ConeTests w s Δ g (show 0 < deg (rowMap F) by omega) hj ∧
  ((∀ a ∈ Δ \ singular s Δ g,Marked s F u a) →
    GraphTests w s (Δ \ singular s Δ g) F u hb hj)

def HeadTests (A:Bank Γ seed s) (H:Head w):Prop:=
  ∀ g ∈ H.factors,∀ F:Row 4,Proof05.Represents g F →
    TrueWeightLE F 33759987 → TrueWeightLE F (K1.p-1) →
    ∀ (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)),
      EarlyTests w s (incident Γ seed s g) F A.u hb hj

/-- The three summands refer to disjoint portions of an individual
incident set, computed on the same primitive representative. -/
theorem pay_head (hm:Part19.Messages6979 w Γ s)
    (A:Bank Γ seed s) (tests:HeadTests A H)
    (hg:g ∈ H.factors) (hw:W ≠ 0) (hW:W ∈ Part21.bank w (Part21.limit 269))
    (hf:Proof05.Represents g F) (dvd:F^255 ∣ W)
    (light:TrueWeightLE F 33759987) (small:TrueWeightLE F (K1.p-1)) :
    (incident Γ seed s g).card ≤ firstPrice (shape4 g).b (shape4 g).j:=by
  let L:=incident Γ seed s g
  have sub:L ⊆ Γ \ seed:=filter_subset _ _
  have sub' :L ⊆ Γ:=sub.trans sdiff_subset
  have onG (a:K) (ha:a ∈ L):g ∈ mark s a:= (mem_filter.mp ha).2
  have hi:=H.irr _ hg
  have ht:= (H.top _ hg).1
  by_cases hlin: (shape4 g).b ≤ 1
  · rw [firstPrice,if_pos hlin]
    exact Proof05.linear_fibre hm sub' hi hlin ht onG
  rw [firstPrice,if_neg hlin]
  apply Nat.le_floor
  let f:=toGen F
  have hs:shape4 f = shape4 g:=represents_shape hf
  have ht' :0 < (shape4 f).t:=by rw [hs]; exact ht
  have top:0 < F.degreeOf 3:=by
    change 0 < (shape F).t
    rwa [hf.shape_eq]
  have hbox:InBox (shape4 f) ⟨386,167,51⟩:=by rw [hs]; exact head_box H hg
  have he: (shape4 f).b = deg (rowMap F):=shape4_b_eq _
  have hi' : (shape4 f).j = idx (rowMap F):=rfl
  have hb:2 ≤ deg (rowMap F):=by rw [← he,hs]; omega
  have hpos:0 < deg (rowMap F):=by omega
  have hj:3 ≤ idx (rowMap F):= (Proof04.support_range (f:=f) ht').1
  have onF (a:K) (ha:a ∈ L):f ∈ point s a:=by
    rw [← prime_mark]
    exact hf.mem (onG a ha)
  obtain ⟨et,ct,gt⟩:=tests _ hg F hf light small hb hj
  have e:=pay_edge (hm.mono sub') hpos et
  have c:=pay_cones (hm.mono sub') hpos (he.ge.trans hbox.1) hj (represents_prime hi hf)
    ht' he hi' hbox onF ct
  obtain ⟨prime,uG,uD⟩:=A.upper hf.irr top hw hW dvd hb hj
  have marked (a:K) (ha:a ∈ L \ singular s L f):Marked s F A.u a:=by
    obtain ⟨hL,hno⟩:=mem_sdiff.mp ha
    exact A.marked (sub hL) ((Proof06.native_mark_row _ _).mp (onF a hL))
      (slope_at (fun h => hno (mem_filter.mpr ⟨hL,h⟩)))
  have r:=graph_payment (hm.mono (sdiff_subset.trans sub')) hb hj prime uG uD marked (gt marked)
  rw [← hs,he,hi',split_singular s L f]
  exact add_le_add (add_le_add e c) r

structure Tariff (H:Head w) where
  price:ℕ → ℕ → ℕ
  factor: ∀ g ∈ H.factors,firstPrice (shape4 g).b (shape4 g).j ≤ price (shape4 g).b (shape4 g).j
  merge: ∀ x y u v,H.state x y → H.state u v → H.state (x+u) (y+v) →
    price x y + price u v ≤ price (x+u) (y+v)
  fee:price (shape4 H.product).b (shape4 H.product).j ≤ Part27.combinedBudget

def headBook (hm:Part19.Messages6979 w Γ s)
    (hseed:seed.card ≤ 59600) (A:Bank Γ seed s) (tests:HeadTests A H)
    (T:Tariff H):HeadBook Γ s H where
  seed:=seed
  bound:=hseed
  price:=T.price
  first:=by
    obtain ⟨W,hn,hW,rep⟩:=leading_rows H
    intro g hg
    obtain ⟨F,hf,dvd,_,light,small⟩:=rep g hg
    exact (pay_head hm A tests hg hn hW hf dvd light small).trans (T.factor g hg)
  merge:=T.merge
  fee:=T.fee

end Early

section Lower
open K1_13_7_2 (liftLower lowerFlow eval_liftLower)
open K1_13 (indexDegree)
open Proof06 (point components)
open Koala6978.Jet4.Subcase2bSing (shape_lowerFlow_le)
open Part23 (four)

theorem lacking_split {L:Finset K} (hL:L ⊆ Δ) (A B:Finset Surface) :
    ((lacking w s Δ (A ∪ B)).card:ℝ) ≤
      (lacking w s L A).card + ((lacking w s (Δ \ L) B).card:ℝ):=by
  have sub:lacking w s Δ (A ∪ B) ⊆ lacking w s L A ∪ lacking w s (Δ \ L) B:=by
    intro a ha
    obtain ⟨hΔ,hn⟩:=mem_filter.mp ha
    by_cases h:a ∈ L
    · refine mem_union_left _ (mem_filter.mpr ⟨h,?_⟩)
      rintro ⟨P,hp,he⟩
      exact hn ⟨P,mem_union_left _ hp,he⟩
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hΔ,h⟩,?_⟩)
      rintro ⟨P,hp,he⟩
      exact hn ⟨P,mem_union_right _ hp,he⟩
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem lacking_delete {L:Finset K} (hL:L ⊆ Δ) (T:Finset Surface) :
    ((lacking w s Δ T).card:ℝ) ≤ L.card + ((lacking w s (Δ \ L) T).card:ℝ):=by
  have h:=lacking_split (w:=w) (s:=s) hL ∅ T
  have eq:lacking w s L ∅ = L:=by simp [lacking]
  rwa [eq,empty_union] at h

theorem lower_exists {F:Row 4} (ht: (shape F).t = 0) :
    ∃ f:Row 3,liftLower f = F:=by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range F Fin.castSucc
    (Fin.castSucc_injective 3)
  intro i hi
  have ne:i ≠ Fin.last 3:=by
    intro h
    subst i
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) ht
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact (ne rfl).elim

theorem lower_shape (F:Row 3) :
    (shape4 (toGen (liftLower F))).b = F.totalDegree ∧
    (shape4 (toGen (liftLower F))).j = indexDegree F:=by
  rw [Koala6978.Jet4.Subcase2b.shape4_toGen]
  constructor
  · change (MvPolynomial.rename Fin.castSucc F).totalDegree = F.totalDegree
    rw [← MvPolynomial.weightedTotalDegree_one,← MvPolynomial.weightedTotalDegree_one]
    exact MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  · change indexDegree (liftLower F) = indexDegree F
    unfold indexDegree liftLower
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3),Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    change (Finsupp.mapDomain Fin.castSucc u).sum (fun i c => i.val * c) =
      u.sum (fun i c => i.val * c)
    rw [Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
    rfl

def lowerSize (b j:ℕ):ℝ:=Proof04.pol4 ![b,j] ![b,j] ![b,j+1]
def lowEdge (s:Messages) (Δ:Finset K) (F:Row 3):=
  Δ.filter fun a => atJet (pderiv 2 F) (extend (s a)) = 0

variable {F:Row 3} {b j:ℕ}

theorem lower_payment (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hb:0 < b) (hc:b ≤ 386) (hj:2 ≤ j) (hcj:j ≤ 167)
    (deg: (shape4 (toGen (liftLower F))).b = b)
    (idx: (shape4 (toGen (liftLower F))).j = j)
    (hi:Irreducible (toGen (liftLower F)))
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0)
    (tests:PairTests w s Δ (toGen (liftLower F)) (toGen (lowerFlow F))
      hb (show 0 < j by omega) 1) :
    ∃ T:Finset Surface,T.card ≤ b*(b+1) ∧
      ((lacking w s Δ T).card:ℝ) ≤ max 0 (lowerRate b j * lowerSize b j):=by
  rcases Δ.eq_empty_or_nonempty with he | ne
  · exact ⟨∅,by simp,by simp [he,lacking]⟩
  let g:=toGen (liftLower F)
  let q:=toGen (lowerFlow F)
  have hj' :0 < j:=by omega
  have hd:F.totalDegree ≤ b:= (lower_shape F).1.ge.trans deg.le
  have hidx:indexDegree F ≤ j:= (lower_shape F).2.ge.trans idx.le
  have box:InBox (shape4 q) ⟨b,j+1,1⟩:=by
    unfold q
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen]
    exact shape_lowerFlow_le hb hj hd hidx
  have qbox:q ∈ four.box GenericField ![b,j+1]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq q).symm.le.trans box.1
    · exact box.2.1
  obtain ⟨a,ha⟩:=ne
  obtain ⟨_,hqa,_,_,hsa,_⟩:=Proof06.lower_row (here a ha) (reg a ha)
  obtain ⟨pair,count,_⟩:= (source hm).lower_row_selection hb hc hj hcj hd hidx hi
    (γ:=a) (here a ha) (reg a ha) (factorial (g:=q) (s:=s) (a:=a) hqa hsa)
  refine ⟨components g q,count,le_max_of_le_right ?_⟩
  have u:=pair_upper hb hj' pair qbox
  rw [deg,idx] at u
  have hrate:= (rate_lower hb hc j).1
  have hpos:0 ≤ lowerRate b j:= (by norm_num: (0:ℝ) ≤ 1069376).trans hrate
  have bq:InBox (shape4 q) ⟨386,168,51⟩:=
    ⟨box.1.trans hc,box.2.1.trans (by change j+1 ≤ 168; omega),box.2.2.trans (by decide:1 ≤ 51)⟩
  obtain ⟨early,htests⟩:=tests
  refine pay_ordered (s:=s) (Ideal.span {g,q}) u early ?_ hpos ?_
  · intro a ha
    have hm' := (mem_filter.mp ha).1
    obtain ⟨hg,hq,_⟩:=Proof06.lower_row (here _ hm') (reg _ hm')
    rw [← Part23.pairIdeal_eq,Part23.pairIdeal,sup_le_iff,
      Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    exact ⟨hg,hq⟩
  intro P hP L hL ne inc fst
  have rest:L ⊆ Δ:=fun _ h => (mem_filter.mp (hL h)).1
  have bad (a:K) (ha:a ∈ L): ¬ Kept w s a P:=
    fun h => (mem_filter.mp (hL ha)).2 ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,h⟩
  have t:=htests P hP L rest ne inc fst bad
  have hU:=u.of_le hP.le
  have hr (a:K) (ha:a ∈ L):q ∈ point s a ∧ pderiv 3 q ∉ point s a:=by
    obtain ⟨_,hq,_,_,hs,_⟩:=Proof06.lower_row (here a (rest ha)) (reg a (rest ha))
    exact ⟨hq,hs⟩
  obtain ⟨a,ha⟩:=ne
  obtain ⟨_,_,h₃,h₂,hs,eq⟩:=Proof06.lower_row (here a (rest ha)) (reg a (rest ha))
  obtain ⟨one,route⟩:= (source hm).graph pair hP (inc a ha) h₃ eq bq h₂ hs
    (factorial (hr a ha).1 (hr a ha).2) hb hc hj'
  change Proof06.mult g q P = 1 at one
  change (L.card:ℝ) ≤ lowerRate b j * ((Proof06.mult g q P:ℝ)*_)
  rw [one,Nat.cast_one,one_mul]
  rcases route with cut | ⟨sur,_,f,hf,_,hsf,st⟩
  · have h:=charge hm hb hj' hP.isPrime hU (by decide:0 < 1)
      (by norm_num: (0:ℚ) < 4) cut (rest.trans sub) ⟨a,ha⟩ inc hr t.1
    push_cast at h
    simpa only [lowerRate,one_mul] using h
  · have hq:q ∈ P:=hP.le (Ideal.subset_span (by simp))
    have st' :=Proof06.transfer_stable hP.isPrime st (fun e => hsf (inc a ha e)) hq
    have h:=charge_stable (occupancy hm) (rest.trans sub) hb hj' hj hU t inc bad sur hq bq
      box.1 box.2.1 st' (fun a ha => (hr a ha).2)
    exact h.trans (mul_le_mul_of_nonneg_right hrate hU.delta_nonneg)

end Lower

section Factors
open Proof06 (point components)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower)
variable {seed:Finset K} {F Q:Row 4} {b j:ℕ}

theorem min_fee (hb:0 < (shape4 g).b):1000000000000 ≤ rate w g:=by
  refine le_trans ?_ (Nat.le_add_right (baseFee g) _)
  unfold baseFee
  omega

theorem small_fee (hb:0 < (shape4 g).b) (hc: (shape4 g).b ≤ 386) :
    «Y» (shape4 g).b ≤ (rate w g:ℝ):=by
  have h: ((shape4 g).b:ℝ) ≤ 386:=by exact_mod_cast hc
  have h' : (1000000000000:ℝ) ≤ rate w g:=by exact_mod_cast min_fee (w:=w) hb
  have h2:=pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  unfold «Y» lambda
  linarith only [h2,h']

def BottomTests (w:Word) (s:Messages) (Δ:Finset K) (g:Jets) (F:Row 3)
    (hb:0 < b) (j:ℕ):Prop:=
  Ordinary w s Δ b b ∨
    ∃ hj:2 ≤ j,
      Ordinary w s (lowEdge s Δ F) b ((b:ℝ)*((b:ℝ)-1)) ∧
      PairTests w s (Δ \ lowEdge s Δ F) (toGen (liftLower F)) (toGen (lowerFlow F))
        hb (show 0 < j by omega) 1 ∧
      ((b:ℝ)-1)*«Y» b + max 0 (lowerRate b j * lowerSize b j) ≤ rate w g

def PositiveTests (w:Word) (s:Messages) (Δ:Finset K) (g:Jets) (F Q:Row 4)
    (hb:0 < b) (j:ℕ):Prop:=
  let f:=toGen F
  Ordinary w s (edge s Δ f) b (boundaryDegrees b) ∧
  PairTests w s (core s Δ f) f (pderiv 3 f) hb (Nat.succ_pos j) 2 ∧
  PairTests w s (Δ \ singular s Δ f) f (toGen Q) hb (Nat.succ_pos j) 2 ∧
  boundaryPrice b + singRate b j * singSize b j +
    directRate b j (delay w g) * regSize b j ≤ rate w g

/-- Neither deletion sets nor lists of primes are parameters. Tests apply
only outside the head, and only to representatives of radical factors. -/
def PointTests (Γ seed:Finset K) (s:Messages) (H:Head w) (S:Finset Jets):Prop:=
  ∀ g ∈ S,
    let L:=outside Γ seed s H g
    L.Nonempty → ∀ hb:0 < (shape4 g).b,
    (((shape4 g).t = 0 → ∀ F:Row 3,Proof05.Represents g (liftLower F) →
      BottomTests w s L g F hb (shape4 g).j) ∧
    (0 < (shape4 g).t → 2 ≤ (shape4 g).b → 5 ≤ delay w g →
      ∀ F Q:Row 4,Proof05.Represents g F → TrueWeightLE F (K1.p-1) →
      Proof05.Companion Γ s (delay w g) F Q →
      Proof06.RegularPair (toGen F) (toGen Q) Γ s (delay w g) →
      PositiveTests w s L g F Q hb (shape4 g).j))

theorem cover_bottom {F:Row 3} (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hi:Irreducible g) (hf:Proof05.Represents g (liftLower F))
    (box:InBox (shape4 g) ⟨386,167,51⟩) (hb:0 < (shape4 g).b)
    (here: ∀ a ∈ Δ,g ∈ mark s a)
    (tests:BottomTests w s Δ g F hb (shape4 g).j) :
    Covered w s Δ g:=by
  let b:= (shape4 g).b
  let j:= (shape4 g).j
  rcases tests with small | ⟨hj,edgeTests,regularTests,price⟩
  · have h:=ordinary (hm.mono sub) hb small
    have hy: (Δ.card:ℝ) ≤ «Y» b:=h.trans_eq (by unfold «Y» b; ring)
    exact covered_full_delete (Nat.cast_le.mp (hy.trans (small_fee hb box.1)))
  have hF (a:K) (ha:a ∈ Δ):atJet F (extend (s a)) = 0:=by
    have h:=Proof05.row_mem.mp (hf.mem (here a ha))
    rwa [eval_liftLower] at h
  have hE:lowEdge s Δ F ⊆ Δ:=filter_subset _ _
  have hR:Δ \ lowEdge s Δ F ⊆ Δ:=sdiff_subset
  have reg (a:K) (ha:a ∈ Δ \ lowEdge s Δ F):atJet (pderiv 2 F) (extend (s a)) ≠ 0:=
    fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hR ha,h⟩)
  have e:=ordinary (hm.mono (hE.trans sub)) hb edgeTests
  have e' : ((lowEdge s Δ F).card:ℝ) ≤ ((b:ℝ)-1)*«Y» b:=
    e.trans_eq (by unfold «Y» b; ring)
  have shapeEq:=represents_shape hf
  obtain ⟨T,count,pay⟩:=lower_payment hm (hR.trans sub) hb box.1 hj box.2.1
    (congrArg Shape.b shapeEq) (congrArg Shape.j shapeEq) (represents_prime hi hf)
    (fun a ha => hF a (hR ha)) reg regularTests
  refine ⟨T,count.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  exact Nat.cast_le.mp ((lacking_delete (s:=s) (w:=w) hE T).trans
    ((add_le_add e' pay).trans price))

theorem cover_positive (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hf:Proof05.Represents g F)
    (box:InBox (shape4 g) ⟨386,167,51⟩) (hb:0 < (shape4 g).b)
    (ht:0 < (shape4 g).t) (he:5 ≤ delay w g)
    (here: ∀ a ∈ Δ,g ∈ mark s a)
    (pair:Proof06.RegularPair (toGen F) (toGen Q) Γ s (delay w g))
    (tests:PositiveTests w s Δ g F Q hb (shape4 g).j) :
    Covered w s Δ g:=by
  let f:=toGen F
  let q:=toGen Q
  let b:= (shape4 g).b
  let j:= (shape4 g).j
  have eq:shape4 f = shape4 g:=represents_shape hf
  have hd: (shape4 f).b = b:=congrArg Shape.b eq
  have hi: (shape4 f).j = j:=congrArg Shape.j eq
  have ht' :0 < (shape4 f).t:=by rwa [eq]
  have hj:3 ≤ j:= (Proof04.support_range (f:=f) ht').1.trans hi.le
  have hbox:InBox (shape4 f) ⟨386,167,51⟩:=by rwa [eq]
  have onF (a:K) (ha:a ∈ Δ):f ∈ point s a:=by
    rw [← prime_mark]
    exact hf.mem (here a ha)
  have he1:edge s Δ f ⊆ singular s Δ f:=filter_subset _ _
  have hs:singular s Δ f ⊆ Δ:=filter_subset _ _
  have hr:Δ \ singular s Δ f ⊆ Δ:=sdiff_subset
  have reg (a:K) (ha:a ∈ Δ \ singular s Δ f):f ∈ point s a ∧ pderiv 3 f ∉ point s a:=
    ⟨onF a (hr ha),fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hr ha,h⟩)⟩
  obtain ⟨et,st,rt,price⟩:=tests
  have e:=pay_edge (hm.mono sub) hb et
  have p:=pay_singular hm sub hb box.1 hj pair.irred ht' hd hi hbox onF st
  have r:=regular_payment hm pair hb box.1 hj hd hi hbox he (hr.trans sub) reg rt
  let A:=components f (pderiv 3 f)
  let B:=components f q
  have countA:A.card ≤ b*(b-1):=
    (sing_upper hb box.1 hj pair.irred ht' hd hi).2.2.1
  have countB:B.card ≤ b*32160:=
    pair.toPair.count.trans (Nat.mul_le_mul hd.le pair.box.1)
  refine ⟨A ∪ B,?_,?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add countA countB).trans ?_)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left b (by omega)
  have sing:= (lacking_delete (s:=s) (w:=w) he1 A).trans (add_le_add e p)
  exact Nat.cast_le.mp ((lacking_split (s:=s) (w:=w) hs A B).trans
    ((add_le_add sing r).trans price))

theorem factor_cover (hm:Part19.Messages6979 w Γ s)
    (hp:Point Γ s R) (full:H.Full) (hs:RadicalFactors (Part21.generic R) S)
    (tests:PointTests Γ seed s H S) (hg:g ∈ S) :
    Covered w s (outside Γ seed s H g) g:=by
  let L:=outside Γ seed s H g
  rcases L.eq_empty_or_nonempty with he | ne
  · rw [show outside Γ seed s H g = ∅ from he]
    exact covered_empty _ _ _
  have sub:L ⊆ Γ:= (filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)
  have here (a:K) (ha:a ∈ L):g ∈ mark s a:= (mem_filter.mp (mem_filter.mp ha).1).2
  obtain ⟨hi,_,box⟩:=factor_box hp hs hg
  have hb:0 < (shape4 g).b:=one_le_totalDegree_of_irreducible hi
  obtain ⟨lo,up⟩:=tests g hg ne hb
  by_cases ht:0 < (shape4 g).t
  · by_cases lin: (shape4 g).b ≤ 1
    · exact covered_full_delete ((Proof05.linear_fibre hm sub hi lin ht here).trans
        ((by decide:8 ≤ 1000000000000).trans (min_fee hb)))
    obtain ⟨a,ha⟩:=ne
    have hd:=full.delay_of_incidence (mem_filter.mp ha).2 hi ht (here a ha)
    obtain ⟨F,Q,hf,light,c,pair⟩:=companion hm hp hs hg ht hd
    exact cover_positive hm sub hf box hb ht hd here pair
      (up ht (by omega) hd F Q hf light c pair)
  · have zero: (shape4 g).t = 0:=by omega
    obtain ⟨F,hf⟩:=Proof05.representative hi
    obtain ⟨f,rfl⟩:=lower_exists (F:=F) (by rwa [hf.shape_eq])
    exact cover_bottom hm sub hi hf box hb here (lo zero f hf)

end Factors

section Completion
open Koala6978.Jet4.Subcase2bCore (B_A)

/-- Single-factor checks in the prefix calculation. The lower lift and
the delay comparison are supplied by the proof, for the actual bins. -/
def NumericSmall (H:Head w) (u:ℕ) (f:Jets) (cost:ℕ):Prop:=
  ((shape4 f).t = 0 ∧ (shape4 f).b < K1.p ∧
    u * B_A (Part41.chart (Part41.lowerBox (shape4 f))) (Part41.ch (shape4 f))
      (Part41.clip (Part41.lowerBox (shape4 f))) ≤ cost) ∨
  (0 < (shape4 f).t ∧ (shape4 f).t < K1.p ∧
    ∃ e,10 < e ∧ DelayCheck H f e ∧
      u * B_A (Part41.chart (shape4 f)) (shape4 f)
        (Part41.clip (Part41.residual (shape4 H.product) (e-14))) ≤ (e-3)*cost)

theorem small_of_numeric {hm:Part19.Messages6979 w Γ s}
    (D:Proof07.Retained hm) (full:H.Full)
    (ha: ∀ P ∈ D.T,H.product ∉ P)
    {f:Jets} (hi:Irreducible f) {u cost:ℕ} (h:NumericSmall H u f cost) :
    Small H D.T u f cost:=by
  rcases h with ⟨zero,hp,price⟩ | ⟨top,hp,e,he,test,price⟩
  · by_cases inc: ∃ P ∈ D.T,f ∈ P
    · obtain ⟨L,_,ht,box,hL⟩:=D.lower_lift hi zero hp inc
      exact Or.inr (Or.inl ⟨zero,⟨L,ht,box,hL⟩,price⟩)
    exact Or.inl (fun P hP hf => inc ⟨P,hP,hf⟩)
  exact Small.of_test full ha hi top hp he test price

def PrefixCheck (H:Head w) (box:Shape) (cap:ℕ):Prop:=
  ∃ fee:Jets → ℕ,∀ f:Jets,Irreducible f → Part27.Fits box.b box.j box.t f →
    2 ≤ Part27.wd Part27.idx f →
    NumericSmall H 1 f (1920 * fee f + 1919) ∧ box.j * fee f / Part27.wd Part27.idx f ≤ cap

theorem prefix_plan (hm:Part19.Messages6979 w Γ s) (full:H.Full)
    (top:1 ≤ (shape4 H.product).t) {n cap:ℕ}
    (short:Part27.prefixBound (shape4 H.product).b (shape4 H.product).j n < Part27.mass)
    (tests:PrefixCheck H (Part27.rootBox (shape4 H.product).b (shape4 H.product).j n) cap) :
    Plan hm H cap:=by
  intro D _ hb ha
  obtain ⟨fee,price⟩:=tests
  refine Or.inr (Or.inr ⟨top,D.free,n,short,Or.inl ⟨fee,?_⟩⟩)
  intro f hi hbox hj
  obtain ⟨small,rate'⟩:=price f hi hbox hj
  exact ⟨small_of_numeric D full ha hi small,rate'⟩

/-- This interface contains no sets of deleted or retained labels and
no incidence assignment. The head and radical are the supplied ones. -/
def Inputs (hm:Part19.Messages6979 w Γ s) (H:Head w) (S:Finset Jets):Prop:=
  ∃ seed:Finset K,seed.card ≤ 59600 ∧
    ∃ (A:Bank Γ seed s) (T:Tariff H),
      HeadTests A H ∧ PointTests Γ seed s H S ∧
      Plan hm H (Part27.combinedBudget - T.price (shape4 H.product).b (shape4 H.product).j)

theorem populate (hm:Part19.Messages6979 w Γ s)
    (hp:Point Γ s R) (full:H.Full) (hs:RadicalFactors (Part21.generic R) S)
    (hc: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a) (inputs:Inputs hm H S) :
    ∃ D:Removal w Γ s R,D.Payable:=by
  obtain ⟨seed,hsd,A,T,early,pointTests,plan⟩:=inputs
  exact assemble hm hs hc (headBook hm hsd A early T)
    (fun _ hg => factor_cover hm hp full hs pointTests hg) plan

def LocalInput:Prop:=
  ∀ (u:P1.Words) (del:Finset I) (M:P1.ModelAt 34221 u del) (Γ:Finset K)
    (F:P1.FamilyAt 179497 M Γ),1 ≤ M.overhead → M.overhead ≤ 2403 →
    ∀ hm:Part19.Messages6979 M.word Γ F.scalar,Occupancy M.word Γ F.scalar →
    ∀ P:K1_13.PoleData Γ F.scalar,Part20.Aligned M P → Restored M.word P →
    ∀ R:Row 4,Point Γ F.scalar R →
    ∀ H:Head M.word,H.Full →
    ∀ S,RadicalFactors (Part21.generic R) S →
    (∀ a ∈ Γ,∃ f ∈ S,f ∈ mark F.scalar a) →
    Inputs hm H S

theorem geometric (h:LocalInput):Join03.GeometricInput:=by
  intro u del M Γ F lo hi hm occ pole al res R hp H full S hs hc
  exact populate hm hp full hs hc (h u del M Γ F lo hi hm occ pole al res R hp H full S hs hc)

theorem low_window (h:LocalInput):Koala6993.LowPart01.WindowBound 1 2403 274662973133441317:=by
  intro u del M Γ F lo hi
  exact (Join03.low (geometric h) u del M Γ F lo hi).trans (by decide)

end Completion


end
end Koala6979.Crit02
