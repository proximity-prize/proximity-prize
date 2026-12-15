import ProximityPrize.SubmissionLower.R6966ProofTerminalBanks
import ProximityPrize.SubmissionLower.Far6978Chart
import ProximityPrize.SubmissionLower.R6960PrefixReceipt

/-!
Middle window of the 6980 lower construction. The incidence count and the
bank tests use the full agreement on the original supports. All losses
are charged on the incoming set of ambient ideals.
-/

namespace Koala6980.Part31
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
open K1 (K I p node)
open K1_14 (FX L Jet Shape liftPoly jetAt graphEval seedEmbedding)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (Ambient OnJet toJet jetMarkHom eval_toJet CoordinateRing RootAmbient
  OnRoot SmallRootCurve)
open K1_14_2_2 (Active dual Fits mass mass_mono fits_mono sectionDegree RowCaps
  weight dot sum_dot CurveGeometry)
open K1_14_2_2_7 (cutComponents constantComponents movingComponents
  ConstantSeed cutComponent_curve seed_value_eq)
open K1_14_2_3 (seedLength yLength SeedSlice seedImage rootImage DefinedOverConstants
  on_seed on_root moving_graph_count seed_graph_count equal_image_degree)
open K1_14_2_4 (RegularChart taylorPower ordinateBound)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_3 (persistentNodes hits_persistent persistent_taylor section_bounds regular_chart)
open Research6966.TerminalBanks (Pass inside failed_cutter retained_order)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency false

abbrev hits:ℕ:=179584
abbrev degreeCap:ℕ:=133957
abbrev nodes:ℕ:=262144
abbrev terminal:Shape:= ⟨2103,2921,644,277280⟩
abbrev Box:=Fin 4 → ℕ
abbrev Ideals:=Finset (Ideal Ambient)

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34047 u del}
  {Γ:Finset K}

def word (M:P1.ModelAt 34047 u del) (i:I):L:=algebraMap K L (M.word i)

def incident (F:P1.FamilyAt 179584 M Γ) (J:Ideal Ambient):Finset K:=
  Γ.filter fun γ => OnJet J (M.label γ) (F.scalar γ)

private theorem label_inj (M:P1.ModelAt 34047 u del):Function.Injective M.label:=
  fun _ _ eq => sub_left_inj.mp eq

private theorem scalar_bound (F:P1.FamilyAt 179584 M Γ) {γ:K} (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with h | h
  · rw [h,natDegree_zero]
    exact Nat.zero_le _
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at h
    omega

private theorem degree_on (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {γ:K} (hγ:γ ∈ Γ): (F.scalar γ).natDegree ≤ degreeCap:=
  (scalar_bound F hγ).trans (Nat.add_le_add_left hi 131071)

/- Count on the current regular subset. A common hit is recomputed here,
   even when some original marks were removed on a preceding visit. -/
private theorem common_bound (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {T:Finset K} (sub:T ⊆ Γ) (many:1 < T.card) :
    (persistentNodes M.word T F.scalar).card ≤ degreeCap:=by
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp many
  have nz:F.scalar a - F.scalar b ≠ 0:=
    sub_ne_zero.mpr fun e => ne (F.distinct (sub ha) (sub hb) e)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node
    ProximityPrize.Benchmark.IRSProfile.domain.injective _ nz _ ?_).trans
    ((natDegree_sub_le _ _).trans
      (max_le (degree_on F hi (sub ha)) (degree_on F hi (sub hb))))
  intro i h
  rw [Polynomial.eval_sub,hits_persistent ha h,hits_persistent hb h,sub_self]

private theorem incidence (F:P1.FamilyAt 179584 M Γ) {T:Finset K} (sub:T ⊆ Γ)
    (b:ℕ) (localBound: ∀ i:I,(∃ γ ∈ T,(F.scalar γ).eval (node i) ≠ M.word i) →
      (T.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card ≤ b) :
    (hits - (persistentNodes M.word T F.scalar).card) * T.card ≤
      (nodes - (persistentNodes M.word T F.scalar).card) * b:=by
  let common:=persistentNodes M.word T F.scalar
  let free:Finset I:=univ \ common
  let agrees (γ:K) (i:I):= (F.scalar γ).eval (node i) = M.word i
  have lower (γ:K) (hγ:γ ∈ T):hits - common.card ≤ (free.filter (agrees γ)).card:=by
    let B:=F.mark γ (sub hγ)
    have hB:hits ≤ B.bad.support.card:=B.bad.agreement
    have incl:B.bad.support \ common ⊆ free.filter (agrees γ):=by
      intro i h
      obtain ⟨mem,miss⟩:=mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,miss⟩,B.scalar_hits i mem⟩
    have hcut:=card_sdiff_add_card_inter B.bad.support common
    have hsize: (B.bad.support ∩ common).card ≤ common.card:=card_le_card inter_subset_right
    exact le_trans (by omega:hits - common.card ≤ (B.bad.support \ common).card)
      (card_le_card incl)
  have upper (i:I) (hi:i ∈ free): (T.filter fun γ => agrees γ i).card ≤ b:=by
    apply localBound i
    by_contra! allHit
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,allHit⟩)
  have size:free.card = nodes - common.card:=by
    rw [card_sdiff_of_subset (subset_univ common),card_univ,
      ProximityPrize.Benchmark.IRSProfile.card_index]
  calc
    _ = ∑ _γ ∈ T,(hits - common.card):=by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ γ ∈ T,(free.filter (agrees γ)).card:=sum_le_sum lower
    _ = ∑ i ∈ free,(T.filter fun γ => agrees γ i).card:=by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ free,b:=sum_le_sum upper
    _ = _:=by rw [sum_const,smul_eq_mul,size]

private theorem regular_bound (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {T:Finset K} (sub:T ⊆ Γ) {g H n:ℕ} (hg:0 < g)
    (chart:RegularChart T F.scalar g H n) :
    hits * T.card ≤ 2 * nodes * degreeCap * taylorPower g * H + hits * g:=by
  by_cases many:1 < T.card
  · let common:=persistentNodes M.word T F.scalar
    let t:=max 1 (degreeCap - common.card)
    have hc:common.card ≤ degreeCap:=common_bound F hi sub many
    have ht:0 < t:=lt_of_lt_of_le (by decide:0 < 1) (le_max_left _ _)
    have hp:t < p:=lt_of_le_of_lt
      (max_le (by decide:1 ≤ degreeCap) (Nat.sub_le _ _)) (by decide)
    have hd:degreeCap ≤ common.card + t:=by
      have:=le_max_right 1 (degreeCap - common.card)
      dsimp only [t]
      omega
    obtain ⟨C,recovers⟩:=persistent_taylor common M.word hd hp hg
      chart.equation chart.equation_degree
    let b:=taylorPower t * (g * H) + ordinateBound t g * H
    have cnt:=incidence F sub b (section_bounds (w:=M.word) chart ht (F.distinct.mono sub) C
      fun γ hγ => recovers _ _ (degree_on F hi (sub hγ)) (fun _ h => hits_persistent hγ h)
        (chart.root γ hγ) (chart.simple γ hγ))
    have small:b ≤ 2 * t * taylorPower g * H:=by
      have geq:taylorPower g = g + (g - 1):=by unfold taylorPower; omega
      have teq:2 * t = taylorPower t + 1:=by unfold taylorPower; omega
      have one:1 ≤ taylorPower g:=by unfold taylorPower; omega
      calc
        b = (taylorPower t * taylorPower g + 1) * H:=by
          rw [geq]
          unfold b ordinateBound
          ring
        _ ≤ (taylorPower t * taylorPower g + taylorPower g) * H:=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left one _)
        _ = _:=by rw [teq]; ring
    have slope:hits * t ≤ degreeCap * (hits - common.card):=by
      change common.card ≤ 133957 at hc
      change 179584 * max 1 (133957 - common.card) ≤ 133957 * (179584 - common.card)
      by_cases short:133957 - common.card ≤ 1
      · rw [max_eq_left short]
        omega
      · rw [max_eq_right (le_of_not_ge short)]
        omega
    have pos:0 < hits - common.card:=
      Nat.sub_pos_of_lt (lt_of_le_of_lt hc (by decide:degreeCap < hits))
    refine le_add_of_le_of_nonneg ?_ (Nat.zero_le _)
    refine Nat.le_of_mul_le_mul_left ?_ pos
    calc
      _ = hits * ((hits - common.card) * T.card):=by ring
      _ ≤ hits * (nodes * (2 * t * taylorPower g * H)):=
        Nat.mul_le_mul_left _ (cnt.trans (Nat.mul_le_mul (Nat.sub_le _ _) small))
      _ = (hits * t) * (2 * nodes * taylorPower g * H):=by ring
      _ ≤ (degreeCap * (hits - common.card)) * (2 * nodes * taylorPower g * H):=
        Nat.mul_le_mul_right _ slope
      _ = _:=by ring
  · exact le_add_of_nonneg_of_le (Nat.zero_le _) (Nat.mul_le_mul_left _ (by omega))

/-- The +1 in each section bound is absorbed by the positive Taylor power.
The rate here is the numerator with denominator 179584. -/
def rateNum (g:ℕ):ℕ:= (hits + 2 * nodes * degreeCap) * taylorPower g

theorem root_bound (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {T:Finset K} (sub:T ⊆ Γ) {J:Ideal RootAmbient} {g H:ℕ}
    (hg:0 < g) (small:g ≤ 80) (curve:SmallRootCurve J g H)
    (marks: ∀ γ ∈ T,OnRoot J (M.label γ) (F.scalar γ)) :
    hits * T.card ≤ rateNum g * H + hits * g:=by
  obtain ⟨V,hv,exc,n,⟨chart⟩⟩:=regular_chart T M.label F.scalar J g H hg
    (small.trans_lt (by decide)) curve (label_inj M).injOn marks
  have reg:=regular_bound F hi (hv.trans sub) hg chart
  calc
    _ = hits * (T \ V).card + hits * V.card:=by
      rw [← Nat.mul_add,card_sdiff_add_card_eq_card hv]
    _ ≤ hits * (taylorPower g * H) + (2 * nodes * degreeCap * taylorPower g * H + hits * g):=
      Nat.add_le_add (Nat.mul_le_mul_left _ exc) reg
    _ = _:=by unfold rateNum; ring

private def ceiling (x d:ℕ):ℕ:= (x + d - 1) / d

private theorem ceiling_spec (x d:ℕ) (hd:0 < d):x ≤ d * ceiling x d:=by
  have hm:=Nat.mod_lt (x + d - 1) hd
  have he:=Nat.mod_add_div (x + d - 1) d
  unfold ceiling
  omega

/-- The middle ledger clears the denominator hits * (hits - degreeCap).
Its extra term accounts for sites outside the degree bound. -/
private def scaledRateNum (g:ℕ):ℕ:=
  rateNum g * (hits - degreeCap) + (nodes - degreeCap) * hits

/-- Price grades 1 through 80. Larger grades use only the seed bound. -/
def beta (a:ℕ):ℕ:=
  (range 80).sup fun i =>
    ceiling ((p + 1 - (i + 1) * a) * scaledRateNum (i + 1))
      ((p + 1) * hits * (hits - degreeCap))

theorem beta_spec (a g:ℕ) (small:g ≤ 80) :
    (p + 1 - g * a) * rateNum g ≤ (p + 1) * hits * beta a:=by
  cases g with
  | zero => simp [rateNum,taylorPower]
  | succ i =>
    have rounded: (p + 1 - (i + 1) * a) * scaledRateNum (i + 1) ≤
        (p + 1) * hits * (hits - degreeCap) * beta a:=by
      exact (ceiling_spec _ _ (by decide:0 < (p + 1) * hits * (hits - degreeCap))).trans
        (Nat.mul_le_mul_left _ (Finset.le_sup
          (f:=fun j =>
            ceiling ((p + 1 - (j + 1) * a) * scaledRateNum (j + 1))
              ((p + 1) * hits * (hits - degreeCap)))
          (mem_range.mpr (show i < 80 by omega))))
    change (p + 1 - (i + 1) * a) * rateNum (i + 1) ≤ _
    refine Nat.le_of_mul_le_mul_left ?_ (by decide:0 < hits - degreeCap)
    calc
      _ = (p + 1 - (i + 1) * a) * (rateNum (i + 1) * (hits - degreeCap)):=by ring
      _ ≤ (p + 1 - (i + 1) * a) * scaledRateNum (i + 1):=by
        unfold scaledRateNum
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ (p + 1) * hits * (hits - degreeCap) * beta a:=rounded
      _ = _:=by ring

/-- Interpolate on one curve, with the weights cleared before addition. -/
private theorem mix_counts {a g d H n:ℕ} (ha:p + 1 ≤ 81 * a)
    (direct:n ≤ (p + 1) * d)
    (regular:g ≤ 80 → hits * n ≤ rateNum g * H + hits * g) :
    n ≤ a * (d * g) + beta a * H + g:=by
  let q:=p + 1
  by_cases large:q ≤ g * a
  · have hc:n ≤ a * (d * g):=calc
      _ ≤ q * d:=direct
      _ ≤ g * a * d:=Nat.mul_le_mul_right _ large
      _ = _:=by ring
    exact (hc.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have small:g ≤ 80:=by
    by_contra h
    exact large (ha.trans (Nat.mul_le_mul_right a (show 81 ≤ g by omega)))
  let r:=q - g * a
  have split:g * a + r = q:=Nat.add_sub_of_le (le_of_not_ge large)
  have hb:r * rateNum g ≤ q * hits * beta a:=beta_spec a g small
  refine Nat.le_of_mul_le_mul_left ?_ (by decide:0 < (p + 1) * hits)
  calc
    _ = (g * a + r) * hits * n:=by rw [split]
    _ = (g * a * hits) * n + r * (hits * n):=by ring
    _ ≤ (g * a * hits) * (q * d) + r * (rateNum g * H + hits * g):=
      Nat.add_le_add (Nat.mul_le_mul_left _ direct) (Nat.mul_le_mul_left _ (regular small))
    _ = q * hits * (a * (d * g)) + (r * rateNum g) * H + r * (hits * g):=by ring
    _ ≤ q * hits * (a * (d * g)) + (q * hits * beta a) * H + q * (hits * g):=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right H hb) _)
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ = _:=by dsimp only [q]; ring

/-- Price a moving component on its actual incident labels. -/
theorem curve_bound (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {J:Ideal Ambient} (geom:CurveGeometry J) {a:ℕ} (ha:p + 1 ≤ 81 * a)
    (bound:seedLength J ≤ a) (hp:seedLength J < p) :
    (incident F J).card ≤ (a + 1) * seedLength J + beta a * yLength J:=by
  let T:=incident F J
  have slice:SeedSlice J:= ⟨geom.1,geom.2.1,geom.2.2.1,geom.2.2.2.1⟩
  obtain ⟨f,irr,imageEq,pos,deg⟩:=K1_14_2_3_1.proof J slice
  have onGraph: ∀ z ∈ T.image M.label,graphEval z f = 0:=by
    intro z hz
    obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hz
    apply on_seed (mem_filter.mp hγ).2
    rw [imageEq]
    exact Ideal.mem_span_singleton_self _
  have size: (T.image M.label).card = T.card:=card_image_of_injective _ (label_inj M)
  by_cases const:DefinedOverConstants (seedImage J)
  · obtain ⟨C,irrC,spanC⟩:=const
    have eq:=equal_image_degree f irr.ne_zero C (imageEq.symm.trans spanC)
    obtain ⟨g,hg,curve,mult⟩:=K1_14_2_3_2.of_children K1_14_2_3_2_1.proof
      K1_14_2_3_2_2.proof J C slice geom.2.2.2.2 irrC spanC
    have direct:=seed_graph_count f irr.ne_zero (deg.trans_lt hp) (T.image M.label) onGraph
    rw [size,eq] at direct
    have reg (sg:g ≤ 80):hits * T.card ≤ rateNum g * yLength J + hits * g:=
      root_bound F hi (T:=T) (filter_subset _ _) hg sg curve fun _ h => on_root (mem_filter.mp h).2
    have gle:g ≤ seedLength J:=
      (Nat.le_mul_of_pos_left g (show 0 < C.totalDegree by rw [← eq]; exact pos)).trans mult
    calc
      _ ≤ a * (C.totalDegree * g) + beta a * yLength J + g:=mix_counts ha direct reg
      _ ≤ a * seedLength J + beta a * yLength J + seedLength J:=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left a mult) _) gle
      _ = _:=by ring
  · have moving: ¬DefinedOverConstants (Ideal.span {f}):=by rw [← imageEq]; exact const
    have count:=moving_graph_count p f irr moving (T.image M.label) onGraph
    rw [size,pow_two] at count
    exact (count.trans (Nat.mul_le_mul ((deg.trans bound).trans (Nat.le_succ _)) deg)).trans
      (Nat.le_add_right _ _)

/-- The visit charges section coordinates by X, Y, Z in the public ordering. -/
def cutPrice (s:Shape) (a:ℕ):Box:=
  fun k => (a + 1) * weight s 0 k + beta a * weight s 1 k + weight s 2 k

private theorem price_eq (s:Shape) (a:ℕ) (v:Box) :
    dot (cutPrice s a) v =
      (a + 1) * dot (weight s 0) v + beta a * dot (weight s 1) v + dot (weight s 2) v:=by
  unfold dot
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold cutPrice
  ring

private theorem dot_mono {x y:Box} (w:Box) (le: ∀ k,x k ≤ y k):dot w x ≤ dot w y:=
  sum_le_sum fun k _ => Nat.mul_le_mul_left _ (le k)

/-- The actual minimal prime at a cut is below the same mark kernel. -/
private theorem through_cut {J:Ideal Ambient} {P:Jet} {z:K} {S:Polynomial K}
    (onJ:OnJet J z S) (zero:jetAt P z S = 0) :
    ∃ Q ∈ cutComponents J P,OnJet Q z S:=by
  have incl:J ⊔ Ideal.span {toJet P} ≤ RingHom.ker (jetMarkHom z S):=
    sup_le onJ ((Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr ((eval_toJet _ _ _).trans zero)))
  have: (RingHom.ker (jetMarkHom z S)).IsPrime:=RingHom.ker_isPrime _
  obtain ⟨Q,minimal,below⟩:=Ideal.exists_minimalPrimes_le incl
  exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr minimal,below⟩

/-- Local cost before summing over failed parents. Only incident marks
need to vanish, so this also applies at an earlier derivative visit. -/
theorem proper_cut_bound (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {s:Shape} (sl:s.J ≤ s.B) {J:Ideal Ambient} (act:Active J)
    {P:Jet} (caps:RowCaps P s) (proper:toJet P ∉ J)
    (zero: ∀ γ ∈ incident F J,jetAt P (M.label γ) (F.scalar γ) = 0)
    {a:ℕ} (ha:p + 1 ≤ 81 * a)
    (bound:dot (weight s 0) (sectionDegree J) ≤ a)
    (hp:dot (weight s 0) (sectionDegree J) < p) :
    (incident F J).card ≤ dot (cutPrice s a) (sectionDegree J):=by
  let C:=constantComponents J P
  let R:=movingComponents J P
  have cover:incident F J ⊆ C.biUnion (incident F) ∪ R.biUnion (incident F):=by
    intro γ hγ
    obtain ⟨mem,onJ⟩:=mem_filter.mp hγ
    obtain ⟨Q,comp,onQ⟩:=through_cut onJ (zero γ hγ)
    have hQ:γ ∈ incident F Q:=mem_filter.mpr ⟨mem,onQ⟩
    by_cases c:ConstantSeed Q
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨comp,c⟩,hQ⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨comp,c⟩,hQ⟩))
  have single (Q:Ideal Ambient) (hQ:Q ∈ C): (incident F Q).card ≤ 1:=by
    obtain ⟨comp,c⟩:=mem_filter.mp hQ
    let _:Q.IsPrime:= (cutComponent_curve act proper comp).1
    apply card_le_one.mpr
    intro γ hγ δ hδ
    apply label_inj M
    apply seedEmbedding.injective
    apply (algebraMap FX (CoordinateRing Q)).injective
    exact (seed_value_eq c (mem_filter.mp hγ).2).trans (seed_value_eq c (mem_filter.mp hδ).2).symm
  have direct: (C.biUnion (incident F)).card ≤ dot (weight s 2) (sectionDegree J):=calc
    _ ≤ ∑ Q ∈ C,(incident F Q).card:=card_biUnion_le
    _ ≤ ∑ _Q ∈ C,1:=sum_le_sum single
    _ = C.card:=by simp
    _ ≤ _:=P0_10R.Bridge.cut_constant_count s J P sl act caps proper
  have seedSum: (∑ Q ∈ R,seedLength Q) ≤ dot (weight s 0) (sectionDegree J):=
    P0_10R.Bridge.cut_seed_mass s J P sl act caps proper
  have ordinateSum: (∑ Q ∈ R,yLength Q) ≤ dot (weight s 1) (sectionDegree J):=
    P0_10R.Bridge.cut_ordinate_mass s J P sl act caps proper
  have each (Q:Ideal Ambient) (hQ:Q ∈ R) :
      (incident F Q).card ≤ (a + 1) * seedLength Q + beta a * yLength Q:=by
    obtain ⟨comp,moving⟩:=mem_filter.mp hQ
    obtain ⟨pr,dim⟩:=cutComponent_curve act proper comp
    have geom:CurveGeometry Q:= ⟨pr,dim,K1_14_2_2_7_1.proof Q pr dim moving⟩
    have oneSeed:seedLength Q ≤ ∑ T ∈ R,seedLength T:=
      Finset.single_le_sum (f:=seedLength) (fun _ _ => Nat.zero_le _) hQ
    have lim:=oneSeed.trans seedSum
    exact curve_bound F hi geom ha (lim.trans bound) (lim.trans_lt hp)
  have curves: (R.biUnion (incident F)).card ≤
      (a + 1) * dot (weight s 0) (sectionDegree J) + beta a * dot (weight s 1) (sectionDegree J):=calc
    _ ≤ ∑ Q ∈ R,(incident F Q).card:=card_biUnion_le
    _ ≤ ∑ Q ∈ R,((a + 1) * seedLength Q + beta a * yLength Q):=sum_le_sum each
    _ = (a + 1) * (∑ Q ∈ R,seedLength Q) + beta a * (∑ Q ∈ R,yLength Q):=by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _:=Nat.add_le_add (Nat.mul_le_mul_left (a + 1) seedSum)
      (Nat.mul_le_mul_left (beta a) ordinateSum)
  calc
    _ ≤ (C.biUnion (incident F)).card + (R.biUnion (incident F)).card:=
      (card_le_card cover).trans (card_union_le _ _)
    _ = (R.biUnion (incident F)).card + (C.biUnion (incident F)).card:=Nat.add_comm _ _
    _ ≤ (a + 1) * dot (weight s 0) (sectionDegree J) +
        beta a * dot (weight s 1) (sectionDegree J) + dot (weight s 2) (sectionDegree J):=
      Nat.add_le_add curves direct
    _ = _:= (price_eq s a (sectionDegree J)).symm

def carry (w v:Box):Box:=fun k => max (w k) (v k)
def increase (w v:Box):Box:=fun k => carry w v k - w k

/-- Pay on the old box, then restrict. The credit on successes is retained. -/
theorem reprice {A B:Ideals} (sub:B ⊆ A) {cap:Box} (fit:Fits A cap)
    (w v:Box) :
    dot v (mass (A \ B)) + dot (carry w v) (mass B) ≤
      dot w (mass A) + dot (increase w v) cap:=by
  calc
    _ ≤ dot (carry w v) (mass (A \ B)) + dot (carry w v) (mass B):=
      Nat.add_le_add_right (sum_le_sum fun k _ =>
        Nat.mul_le_mul_right _ (show v k ≤ carry w v k from le_max_right _ _)) _
    _ = dot (carry w v) (mass A):=by
      unfold dot
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have split:mass (A \ B) k + mass B k = mass A k:=sum_sdiff sub
      rw [← Nat.mul_add,split]
    _ = dot w (mass A) + dot (increase w v) (mass A):=by
      unfold dot
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have eq:w k + increase w v k = carry w v k:=Nat.add_sub_of_le (le_max_left _ _)
      rw [← Nat.add_mul,eq]
    _ ≤ _:=Nat.add_le_add_left (dot_mono _ fit) _

def losses (F:P1.FamilyAt 179584 M Γ) (A B:Ideals):Finset K:=
  (A \ B).biUnion (incident F)

/-- A single proper cutter is required per failed ideal, not per label. -/
theorem visit_bound (F:P1.FamilyAt 179584 M Γ) (hi:M.overhead.toNat ≤ 2886)
    {A B:Ideals} (sub:B ⊆ A) (active: ∀ J ∈ A,Active J)
    {cap:Box} (fit:Fits A cap) {s:Shape} (sl:s.J ≤ s.B)
    {a:ℕ} (ha:p + 1 ≤ 81 * a)
    (bound:dot (weight s 0) cap ≤ a) (hp:dot (weight s 0) cap < p)
    (cut: ∀ J ∈ A \ B,∃ P:Jet,RowCaps P s ∧ toJet P ∉ J ∧
      ∀ γ ∈ incident F J,jetAt P (M.label γ) (F.scalar γ) = 0)
    (w:Box) :
    (losses F A B).card + dot (carry w (cutPrice s a)) (mass B) ≤
      dot w (mass A) + dot (increase w (cutPrice s a)) cap:=by
  have each (J:Ideal Ambient) (mem:J ∈ A \ B) :
      (incident F J).card ≤ dot (cutPrice s a) (sectionDegree J):=by
    have orig:= (mem_sdiff.mp mem).1
    have le:dot (weight s 0) (sectionDegree J) ≤ dot (weight s 0) cap:=
      dot_mono _ fun k => (K1_14_2_2_2.length_le_mass orig k).trans (fit k)
    obtain ⟨P,caps,proper,zero⟩:=cut J mem
    exact proper_cut_bound F hi sl (active J orig) caps proper zero ha
      (le.trans bound) (le.trans_lt hp)
  have count: (losses F A B).card ≤ dot (cutPrice s a) (mass (A \ B)):=calc
    _ ≤ ∑ J ∈ A \ B,(incident F J).card:=card_biUnion_le
    _ ≤ ∑ J ∈ A \ B,dot (cutPrice s a) (sectionDegree J):=sum_le_sum each
    _ = _:=sum_dot _ _
  exact (Nat.add_le_add_right count _).trans (reprice sub fit w _)

open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)

/-- Recover the ambient ideal by the inverse of the actual coordinate change. -/
def origin (q:Surface):Ideal Ambient:=q.asIdeal.comap jetEquiv.symm.toRingHom
def sources (S:Finset Surface):Ideals:=S.image origin

theorem origin_mem (q:Surface) (P:Jet):toJet P ∈ origin q ↔ P ∈ q.asIdeal:=by
  change jetEquiv.symm (toJet P) ∈ q.asIdeal ↔ _
  rw [← jetEquiv_apply,RingEquiv.symm_apply_apply]

theorem origin_comap (q:Surface):q.asIdeal = (origin q).comap toJet:=by
  ext P
  exact (origin_mem q P).symm

theorem origin_unique {q:Surface} {J:Ideal Ambient} (eq:q.asIdeal = J.comap toJet) :
    origin q = J:=by
  ext x
  obtain ⟨P,rfl⟩:=jetEquiv.surjective x
  rw [jetEquiv_apply,origin_mem,eq,Ideal.mem_comap]

theorem origin_injective:Function.Injective origin:=by
  intro q r eq
  apply PrimeSpectrum.ext
  exact (origin_comap q).trans ((congrArg (fun J:Ideal Ambient => J.comap toJet) eq).trans
    (origin_comap r).symm)

theorem source_mem {q:Surface} {S:Finset Surface}:origin q ∈ sources S ↔ q ∈ S:=by
  constructor
  · intro h
    obtain ⟨r,hr,eq⟩:=mem_image.mp h
    exact (origin_injective eq) ▸ hr
  · exact fun h => mem_image.mpr ⟨q,h,rfl⟩

/-- Vanishing on the surface is equivalent to containment of its *original*
ideal in this very mark kernel. -/
theorem incident_iff (q:Surface) (z:K) (S:Polynomial K) :
    OnJet (origin q) z S ↔ ∀ P ∈ q.asIdeal,jetAt P z S = 0:=by
  constructor
  · intro onJ P hP
    rw [← eval_toJet]
    exact RingHom.mem_ker.mp (onJ ((origin_mem q P).mpr hP))
  · intro vanish x hx
    obtain ⟨P,rfl⟩:=jetEquiv.surjective x
    rw [jetEquiv_apply] at hx ⊢
    exact RingHom.mem_ker.mpr ((eval_toJet _ _ _).trans (vanish P ((origin_mem q P).mp hx)))

def Genuine (J:Ideal Ambient):Prop:=Active J ∧ dual J ∧ J.height = 2

variable {h:ℕ} {D:PoleData h}

/-- The multiplier runs over all positive naturals, also beyond terminal.m. -/
def bankTest (Crt:CRTLift D) (w:I → L) (J:Ideal Ambient):Prop:=
  ∀ s:Shape,inside s terminal → ∀ P ∈ evaluated Crt w s (s.m * hits - 1),toJet P ∈ J

def kept (Crt:CRTLift D) (w:I → L) (A:Ideals):Ideals:=
  A.filter (bankTest Crt w)

structure Parents (Crt:CRTLift D) (w:I → L) (A:Ideals) (S:Finset Surface):Prop where
  genuine: ∀ J ∈ A,Genuine J
  exact_sources:sources S = kept Crt w A
  good: ∀ q ∈ S,Parent q ∧ Pass Crt w hits terminal q

theorem make_parents (Crt:CRTLift D) (w:I → L) (A:Ideals)
    (geo: ∀ J ∈ A,Genuine J): ∃ S,Parents Crt w A S:=by
  let B:=kept Crt w A
  have orig (j: ↥B):Genuine j.val:=geo j.val (mem_filter.mp j.property).1
  let f (j: ↥B):=surfaceOf j.val (orig j).1.prime
  have back (j: ↥B):origin (f j) = j.val:=origin_unique rfl
  refine ⟨B.attach.image f,⟨geo,?_,?_⟩⟩
  · ext J
    constructor
    · intro mem
      obtain ⟨q,hq,rfl⟩:=mem_image.mp mem
      obtain ⟨j,_,rfl⟩:=mem_image.mp hq
      rw [back]
      exact j.property
    · intro mem
      let j: ↥B:= ⟨J,mem⟩
      exact mem_image.mpr ⟨f j,mem_image.mpr ⟨j,mem_attach _ _,rfl⟩,back j⟩
  · intro q hq
    obtain ⟨j,_,rfl⟩:=mem_image.mp hq
    have g:=orig j
    exact ⟨parent_of_dual g.1 g.2.2 g.2.1,(mem_filter.mp j.property).2⟩

variable {Crt:CRTLift D} {w:I → L} {A:Ideals} {S:Finset Surface}

/-- Any later restriction has its own set of exact ambient sources. The
active and comap fields can be passed directly to JointProjection.measures. -/
theorem Parents.restrict (R:Parents Crt w A S) {T:Finset Surface} (sub:T ⊆ S)
    {cap:Box} (fit:Fits A cap) :
    sources T ⊆ A ∧ Fits (sources T) cap ∧
    (∀ J ∈ sources T,Active J) ∧ (∀ q ∈ T,∃ J ∈ sources T,q.asIdeal = J.comap toJet) ∧
    Parents Crt w (sources T) T:=by
  have pass:sources T ⊆ kept Crt w A:=by
    rw [← R.exact_sources]
    intro J hJ
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hJ
    exact source_mem.mpr (sub hq)
  have incl:sources T ⊆ A:=pass.trans (filter_subset _ _)
  refine ⟨incl,fits_mono incl fit,fun J hJ => (R.genuine J (incl hJ)).1,
    fun q hq => ⟨origin q,source_mem.mpr hq,origin_comap q⟩,
    ⟨fun J hJ => R.genuine J (incl hJ),?_,fun q hq => R.good q (sub hq)⟩⟩
  exact Finset.Subset.antisymm (fun _ hJ => mem_filter.mpr ⟨hJ,(mem_filter.mp (pass hJ)).2⟩)
    (filter_subset _ _)

/-- Membership in any row ideal, including an exceptional factor from the
very first proper pair, persists through a surface restriction. -/
theorem Parents.row_mem (R:Parents Crt w A S) {T:Finset Surface} (sub:T ⊆ S)
    {P:Jet} (member: ∀ J ∈ A,toJet P ∈ J): ∀ q ∈ T,P ∈ q.asIdeal:=by
  intro q hq
  have mem:=source_mem.mpr (sub hq)
  rw [R.exact_sources] at mem
  exact (origin_mem q P).mp (member _ (mem_filter.mp mem).1)

/-- The order statement uses the bank on the parent, without any mark-order
hypothesis. It can be used on every retained subshape. -/
theorem Parents.order (R:Parents Crt w A S) {q:Surface} (hq:q ∈ S)
    {s:Shape} (fits:inside s terminal) {W r:ℕ} (small:r + 1 < p)
    (cut:W + 2 * h * r < s.m * hits) {P:Jet} (mem:P ∈ evaluated Crt w s W) :
    K1_14_3.OrderAt q P (r + 1):=
  retained_order Crt w (R.good q hq).1 (R.good q hq).2 fits small cut mem

/-- The middle bank supplies the order at every row below its full cutoff. -/
theorem Parents.sheet_order (R:Parents Crt w A S) {q:Surface} (hq:q ∈ S)
    {W:ℕ} (hw:W < terminal.m * hits) {P:Jet} (mem:P ∈ evaluated Crt w terminal W) :
    K1_14_3.OrderAt q P ((terminal.m * hits - 1 - W) / (2 * h) + 1):=by
  have fit:inside terminal terminal:= ⟨by decide,le_rfl,le_rfl,le_rfl⟩
  let r:= (terminal.m * hits - 1 - W) / (2 * h)
  have bound:r ≤ terminal.m * hits - 1 - W:=Nat.div_le_self _ _
  have small:r + 1 < p:=by
    have room:terminal.m * hits + 1 < p:=by decide
    omega
  have mul:r * (2 * h) ≤ terminal.m * hits - 1 - W:=Nat.div_mul_le_self _ _
  have cut:W + 2 * h * r < terminal.m * hits:=by
    rw [Nat.mul_comm (2 * h) r]
    omega
  exact R.order hq fit small cut mem

abbrev ownerBank:Shape:= { terminal with U:=45000 }

/-- The affine tail has 34 - 9 required sheets. Reserve 116 gives
order 117, with 25 * 117 > 2921. -/
theorem Parents.owner_order (R:Parents Crt w A S) {q:Surface} (hq:q ∈ S)
    (hi:h ≤ 2886) {P:Jet}
    (mem:P ∈ evaluated Crt w ownerBank (ownerBank.m * hits - 1 - 2 * h * 116)) :
    K1_14_3.OrderAt q P 117:=by
  have fit:inside ownerBank terminal:= ⟨by decide,le_rfl,le_rfl,by decide⟩
  have room:2 * h * 116 < ownerBank.m * hits:=
    lt_of_le_of_lt (Nat.mul_le_mul_right 116 (Nat.mul_le_mul_left 2 hi)) (by decide)
  have cut: (ownerBank.m * hits - 1 - 2 * h * 116) + 2 * h * 116 < ownerBank.m * hits:=by
    omega
  exact R.order hq fit (by decide:116 + 1 < p) cut mem

/-- One adjacent chart for the full family. All restricted groups use it. -/
structure Chart (F:P1.FamilyAt 179584 M Γ) where
  poles:PoleData M.overhead.toNat
  crt:CRTLift poles
  regular: ∀ j i,(poles.block j).eval (nodeL i) ≠ 0
  residues: ∀ γ ∈ Γ,MarkResidues poles (M.label γ) (F.scalar γ)

theorem chart_exists (F:P1.FamilyAt 179584 M Γ):Nonempty (Chart F):=by
  obtain ⟨poles,⟨crt⟩,regular,res⟩:=Lower6960.Far6978PoleChart.of_family M F
  exact ⟨⟨poles,crt,regular,res⟩⟩

variable {F:P1.FamilyAt 179584 M Γ}

/-- Lift a failure at the full cutoff on the original chart and supports. -/
theorem failed_on_family (C:Chart F) {J:Ideal Ambient} (pr:J.IsPrime)
    (fail: ¬bankTest C.crt (word M) J) :
    ∃ P:Jet,RowCaps P terminal ∧ toJet P ∉ J ∧
      ∀ γ ∈ Γ,jetAt P (M.label γ) (F.scalar γ) = 0:=by
  have bad: ¬Pass C.crt (word M) hits terminal (surfaceOf J pr):=fail
  obtain ⟨P,caps,proper,vanishes⟩:=failed_cutter C.crt (word M)
    (by decide:0 < hits) C.regular bad
  refine ⟨P,caps,proper,?_⟩
  intro γ mem
  let B:=F.mark γ mem
  have deg: (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat:=by
    rw [liftPoly,Polynomial.natDegree_map]
    exact scalar_bound F mem
  apply vanishes _ _ (C.residues γ mem) deg B.bad.support B.bad.agreement
  intro i hi
  rw [word,liftPoly,nodeL,Polynomial.eval_map,Polynomial.eval₂_hom]
  exact congrArg (algebraMap K L) (B.scalar_hits i hi)

/-- Input after the earlier pair or rescue visits. The upper seed-length
guard is checked on the incoming box. No terminal pass is required. -/
structure Group where
  live:Ideals
  cap:Box
  prior:Box
  geom: ∀ J ∈ live,Genuine J
  fits:Fits live cap
  small:dot (weight terminal 0) cap < p

def Group.alpha (G:Group):ℕ:=max 100000000 (dot (weight terminal 0) G.cap)
def Group.price (G:Group):Box:=cutPrice terminal G.alpha
def Group.extra (G:Group):ℕ:=dot (increase G.prior G.price) G.cap
def Group.credit (G:Group) (S:Finset Surface):ℕ:=
  dot (carry G.prior G.price) (mass (sources S))

/-- Each group's charge is the increase on its incoming cap. The remaining
credit refers to the precise set of passing ideals, even for an empty set. -/
theorem terminal_group (C:Chart F) (hi:M.overhead.toNat ≤ 2886) (G:Group) :
    ∃ S:Finset Surface,Parents C.crt (word M) G.live S ∧
      (losses F G.live (sources S)).card + G.credit S ≤ dot G.prior (mass G.live) + G.extra:=by
  obtain ⟨S,R⟩:=make_parents C.crt (word M) G.live G.geom
  have big:p + 1 ≤ 81 * G.alpha:=
    (by decide:p + 1 ≤ 81 * 100000000).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  refine ⟨S,R,?_⟩
  unfold Group.credit
  rw [R.exact_sources]
  refine visit_bound F hi (filter_subset _ _) (fun J hJ => (G.geom J hJ).1)
    G.fits (by decide:terminal.J ≤ terminal.B) big (le_max_right _ _) G.small ?_ G.prior
  intro J hJ
  obtain ⟨mem,lost⟩:=mem_sdiff.mp hJ
  have fail: ¬bankTest C.crt (word M) J:=fun test => lost (mem_filter.mpr ⟨mem,test⟩)
  obtain ⟨P,caps,proper,zero⟩:=failed_on_family C (G.geom J mem).1.prime fail
  exact ⟨P,caps,proper,fun γ hγ => zero γ (mem_filter.mp hγ).1⟩

/-- Coverage records the identity of the incident ideal as well as its
polynomial consequences. -/
def OnSurface (F:P1.FamilyAt 179584 M Γ) (q:Surface) (γ:K):Prop:=
  OnJet (origin q) (M.label γ) (F.scalar γ) ∧
    ∀ P ∈ q.asIdeal,jetAt P (M.label γ) (F.scalar γ) = 0

private theorem pay_or_keep {γ:K} (hγ:γ ∈ Γ) {J:Ideal Ambient}
    (mem:J ∈ A) (onJ:OnJet J (M.label γ) (F.scalar γ)) (S:Finset Surface) :
    γ ∈ losses F A (sources S) ∨ ∃ q ∈ S,OnSurface F q γ:=by
  by_cases good:J ∈ sources S
  · obtain ⟨q,hq,rfl⟩:=mem_image.mp good
    exact Or.inr ⟨q,hq,onJ,(incident_iff _ _ _).mp onJ⟩
  · exact Or.inl (mem_biUnion.mpr
      ⟨J,mem_sdiff.mpr ⟨mem,good⟩,mem_filter.mpr ⟨hγ,onJ⟩⟩)

/-- Merge main and rescue without discarding the group-specific sources.
Both incoming masses have already been paid at their respective old prices.
The same ideal or label can occur in both groups. -/
theorem paid_surfaces (C:Chart F) (hi:M.overhead.toNat ≤ 2886)
    (left right:Group) (old:Finset K) {budget:ℕ}
    (prepaid:old.card + dot left.prior (mass left.live) +
      dot right.prior (mass right.live) ≤ budget)
    (cover: ∀ γ ∈ Γ,γ ∈ old ∨
      ∃ J ∈ left.live ∪ right.live,OnJet J (M.label γ) (F.scalar γ)) :
    ∃ (paid:Finset K) (S T:Finset Surface),
      paid ⊆ Γ ∧ paid.card + left.credit S + right.credit T ≤ budget + left.extra + right.extra ∧
      Parents C.crt (word M) left.live S ∧ Parents C.crt (word M) right.live T ∧
      (∀ q ∈ S ∪ T,Parent q ∧ Pass C.crt (word M) hits terminal q) ∧
      ∀ γ ∈ Γ,γ ∈ paid ∨ ∃ q ∈ S ∪ T,OnSurface F q γ:=by
  obtain ⟨S,ls,lc⟩:=terminal_group C hi left
  obtain ⟨T,rs,rc⟩:=terminal_group C hi right
  let U:=losses F left.live (sources S)
  let V:=losses F right.live (sources T)
  let paid:=Γ ∩ (old ∪ U ∪ V)
  have price:paid.card ≤ old.card + U.card + V.card:=
    (card_le_card (show paid ⊆ old ∪ U ∪ V from inter_subset_right)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  refine ⟨paid,S,T,inter_subset_left,?_,ls,rs,?_,?_⟩
  · change U.card + left.credit S ≤ _ at lc
    change V.card + right.credit T ≤ _ at rc
    omega
  · intro q hq
    exact (mem_union.mp hq).elim (ls.good q) (rs.good q)
  · intro γ hγ
    have pay (hm:γ ∈ old ∪ U ∪ V):γ ∈ paid:=mem_inter.mpr ⟨hγ,hm⟩
    rcases cover γ hγ with ex | ⟨J,mem,onJ⟩
    · exact Or.inl (pay (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ex)))))
    rcases mem_union.mp mem with jl | jr
    · rcases pay_or_keep hγ jl onJ S with lost | ⟨q,hq,hit⟩
      · exact Or.inl (pay (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr lost)))))
      · exact Or.inr ⟨q,mem_union.mpr (Or.inl hq),hit⟩
    · rcases pay_or_keep hγ jr onJ T with lost | ⟨q,hq,hit⟩
      · exact Or.inl (pay (mem_union.mpr (Or.inr lost)))
      · exact Or.inr ⟨q,mem_union.mpr (Or.inr hq),hit⟩

/-- Restrict the actual ideal set before or after the test. Both operations
select the same surfaces, including when the new group is empty. -/
theorem Parents.restrict_ideals (R:Parents Crt w A S) {B:Ideals} (sub:B ⊆ A) :
    Parents Crt w B (S.filter fun q => origin q ∈ B):=by
  refine ⟨fun J hJ => R.genuine J (sub hJ),?_,fun q hq => R.good q (mem_filter.mp hq).1⟩
  ext J
  constructor
  · intro mem
    obtain ⟨q,hq,rfl⟩:=mem_image.mp mem
    obtain ⟨s,b⟩:=mem_filter.mp hq
    have pass:=source_mem.mpr s
    rw [R.exact_sources] at pass
    exact mem_filter.mpr ⟨b,(mem_filter.mp pass).2⟩
  · intro mem
    obtain ⟨b,pass⟩:=mem_filter.mp mem
    have source:J ∈ sources S:=by
      rw [R.exact_sources]
      exact mem_filter.mpr ⟨sub b,pass⟩
    obtain ⟨q,hq,rfl⟩:=mem_image.mp source
    exact source_mem.mpr (mem_filter.mpr ⟨hq,b⟩)

theorem Parents.union (R:Parents Crt w A S)
    {B:Ideals} {T:Finset Surface} (R' :Parents Crt w B T) :
    Parents Crt w (A ∪ B) (S ∪ T):=by
  refine ⟨fun J hJ => (mem_union.mp hJ).elim (R.genuine J) (R'.genuine J),?_,
    fun q hq => (mem_union.mp hq).elim (R.good q) (R'.good q)⟩
  have merge:sources (S ∪ T) = sources S ∪ sources T:=by
    unfold sources
    rw [Finset.image_union]
  rw [merge,R.exact_sources,R'.exact_sources]
  ext J
  simp only [kept,mem_filter,mem_union]
  tauto

/-- Apply to either side of any ownership partition of the combined group.
A shared parent contributes a single original ideal in the restricted mass. -/
theorem union_origins {left right:Group} {T U:Finset Surface}
    (ls:Parents Crt w left.live S) (rs:Parents Crt w right.live T)
    (sub:U ⊆ S ∪ T) :
    sources U ⊆ left.live ∪ right.live ∧
    Fits (sources U) (fun k => left.cap k + right.cap k) ∧
    (∀ J ∈ sources U,Active J) ∧ (∀ q ∈ U,∃ J ∈ sources U,q.asIdeal = J.comap toJet) ∧
    Parents Crt w (sources U) U:=by
  apply (ls.union rs).restrict sub
  intro k
  exact (K1_14_2_2.sum_union_le (fun J => sectionDegree J k) left.live right.live).trans
    (Nat.add_le_add (left.fits k) (right.fits k))

theorem sources_sdiff (S T:Finset Surface) :
    sources (S \ T) = sources S \ sources T:=by
  ext J
  constructor
  · intro mem
    obtain ⟨q,hq,rfl⟩:=mem_image.mp mem
    obtain ⟨s,t⟩:=mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨source_mem.mpr s,fun h => t (source_mem.mp h)⟩
  · intro mem
    obtain ⟨s,t⟩:=mem_sdiff.mp mem
    obtain ⟨q,hq,rfl⟩:=mem_image.mp s
    exact source_mem.mpr (mem_sdiff.mpr ⟨hq,fun h => t (source_mem.mpr h)⟩)

theorem mass_partition {T:Finset Surface} (sub:T ⊆ S) (k:Fin 4) :
    mass (sources (S \ T)) k + mass (sources T) k = mass (sources S) k:=by
  rw [sources_sdiff]
  have incl:sources T ⊆ sources S:=by
    intro J hJ
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hJ
    exact source_mem.mpr (sub hq)
  exact sum_sdiff incl

open K1_14_2 (ODE fixedAt)
open K1_14_2_2 (ODECaps ordinateIncl fixedOn eval_fixed)
open K1_14_2_2_2 (ComponentsOn length_le_mass ordinate_eq)
open K1_14_2_2_4 (pairCap)
open K1_14_3_2 (ProperPair)
open P1_7_4_1 (SectionGeometry)

/-- Input from the fixed-equation estimate. Only scalar equations occur
here, without any hypothesis about the terminal surfaces. -/
structure FixedCosts (F:P1.FamilyAt 179584 M Γ) (cap v:Box):Prop where
  point:1 ≤ v 0
  seed:p + 1 ≤ v 2
  direct:1 ≤ v 3
  ode: ∀ b j,b ≤ cap 2 → j ≤ cap 1 → ∀ f:ODE,ODECaps f b j →
    (Γ.filter fun γ => fixedAt f (F.scalar γ) = 0).card ≤ v 1 * j + v 2 * b

/-- An incoming section that cannot produce a parent is handled by exactly
one of seed projection, a constant ordinate, and a fixed equation. -/
theorem fixed_exit {cap v:Box} (cost:FixedCosts F cap v)
    (geom:SectionGeometry A) (fit:Fits A cap) (small: ∀ k,cap k < p)
    {J:Ideal Ambient} (mem:J ∈ A) (lost: ¬ Genuine J) :
    (incident F J).card ≤ dot v (sectionDegree J):=by
  obtain ⟨pr,dim,height,finite⟩:=geom J mem
  have le (k:Fin 4):= (length_le_mass mem k).trans (fit k)
  have lt (k:Fin 4):= (le k).trans_lt (small k)
  rw [dot,Fin.sum_univ_four]
  by_cases zero:sectionDegree J 0 = 0
  · obtain ⟨C,hc,hp,cover⟩:=P0_10R_1.seed_projection J pr dim finite zero
    have count:=K1_14_3.seed_count (T:=incident F J) (label_inj M).injOn C
      (hc.trans_lt (lt 2)) (fun _ m => cover _ _ (mem_filter.mp m).2)
    have one:=hp.trans (Nat.le_mul_of_pos_left (sectionDegree J 3) cost.direct)
    have paid:=count.trans (Nat.add_le_add (Nat.mul_le_mul cost.seed hc) one)
    omega
  have pos:=Nat.pos_of_ne_zero zero
  by_cases ord:Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
  · have act:Active J:=
      ⟨pr,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
        ⟨pos,lt 0⟩,lt 2,lt 3,ord⟩
    have nondual: ¬dual J:=fun d => lost ⟨act,d,height⟩
    have single: ∀ I' ∈ ({J}:Ideals),Active I' ∧ ¬dual I' :=by
      intro I' hI
      obtain rfl:=mem_singleton.mp hI
      exact ⟨act,nondual⟩
    have size (k:Fin 4):mass {J} k ≤ sectionDegree J k:=by simp [mass]
    obtain ⟨f,caps,eq⟩:=P1_7_4.rank_equation {J} single (size 1) (size 2)
    have covered:incident F J ⊆ Γ.filter (fun γ => fixedAt f (F.scalar γ) = 0):=by
      intro γ m
      obtain ⟨hγ,onJ⟩:=mem_filter.mp m
      refine mem_filter.mpr ⟨hγ,?_⟩
      rw [← eval_fixed (M.label γ)]
      exact RingHom.mem_ker.mp (onJ (eq J (mem_singleton_self _)))
    have paid:= (card_le_card covered).trans (cost.ode _ _ (le 2) (le 1) f caps)
    omega
  · have one: (incident F J).card ≤ 1:=by
      apply card_le_one.mpr
      intro γ hg δ hd
      obtain ⟨mg,og⟩:=mem_filter.mp hg
      obtain ⟨md,od⟩:=mem_filter.mp hd
      exact F.distinct mg md (K1_14_3.scalar_atX_injective (ordinate_eq pr ord og od))
    have paid:=one.trans (Nat.mul_pos cost.point pos)
    omega

/-- The retained ambient ideals still contain both members of the proper
pair. The total price covers all three fixed exits and the retained mass. -/
theorem proper_introduction {P Q:Jet} {s t:Shape} (proper:ProperPair P Q)
    (js:s.J ≤ s.B) (jt:t.J ≤ t.B) (cp:RowCaps P s) (cq:RowCaps Q t)
    (small: ∀ k,pairCap s t k < p) {v:Box} (cost:FixedCosts F (pairCap s t) v) :
    ∃ (A:Ideals) (paid:Finset K),
      ComponentsOn P Q A ∧ SectionGeometry A ∧ Fits A (pairCap s t) ∧
      (∀ J ∈ A,Genuine J) ∧ paid.card + dot v (mass A) ≤ dot v (pairCap s t) ∧
      ∀ γ ∈ Γ,jetAt P (M.label γ) (F.scalar γ) = 0 → jetAt Q (M.label γ) (F.scalar γ) = 0 →
        γ ∈ paid ∨ ∃ J ∈ A,OnJet J (M.label γ) (F.scalar γ):=by
  obtain ⟨B,components,cover⟩:=K1_14_2_2_2_3.proof P Q proper
  obtain ⟨finite,cap⟩:=P0_10R_1.section_bound P Q proper s t js jt cp cq B components
  have fit:Fits B (pairCap s t):=cap
  have geom:SectionGeometry B:=by
    intro J mem
    obtain ⟨pr,dim,pJ,qJ⟩:=components J mem
    exact ⟨pr,dim,P0_10R_1.component_height proper pr dim pJ qJ,finite J mem⟩
  let live:=B.filter Genuine
  have sub:live ⊆ B:=filter_subset _ _
  refine ⟨live,losses F B live,fun J m => components J (sub m),
    fun J m => geom J (sub m),fits_mono sub fit,fun _ m => (mem_filter.mp m).2,?_,?_⟩
  · have charge (J:Ideal Ambient) (m:J ∈ B \ live) :
        (incident F J).card ≤ dot v (sectionDegree J):=by
      obtain ⟨inB,out⟩:=mem_sdiff.mp m
      exact fixed_exit cost geom fit small inB (fun g => out (mem_filter.mpr ⟨inB,g⟩))
    have bound: (losses F B live).card ≤ ∑ J ∈ B \ live,dot v (sectionDegree J):=
      card_biUnion_le.trans (sum_le_sum charge)
    calc
      _ ≤ (∑ J ∈ B \ live,dot v (sectionDegree J)) + ∑ J ∈ live,dot v (sectionDegree J):=
        Nat.add_le_add bound (sum_dot live v).symm.le
      _ = ∑ J ∈ B,dot v (sectionDegree J):=sum_sdiff sub
      _ = dot v (mass B):=sum_dot B v
      _ ≤ _:=dot_mono v fit
  · intro γ hγ zp zq
    obtain ⟨J,m,onJ⟩:=cover _ _ zp zq
    by_cases keep:J ∈ live
    · exact Or.inr ⟨J,keep,onJ⟩
    · exact Or.inl (mem_biUnion.mpr
        ⟨J,mem_sdiff.mpr ⟨m,keep⟩,mem_filter.mpr ⟨hγ,onJ⟩⟩)

/-- A restricted proper-pair group has both original rows at its exact
source. The witness is in the surviving subset itself. -/
theorem Parents.proper_origins (R:Parents Crt w A S)
    {P Q:Jet} {B:Ideals} (components:ComponentsOn P Q B) (fromB:A ⊆ B)
    {T:Finset Surface} (sub:T ⊆ S) :
    ∀ q ∈ T,∃ J ∈ sources T,J ∈ B ∧ Genuine J ∧ q.asIdeal = J.comap toJet ∧
      toJet P ∈ J ∧ toJet Q ∈ J ∧ P ∈ q.asIdeal ∧ Q ∈ q.asIdeal:=by
  intro q hq
  have hk:=source_mem.mpr (sub hq)
  rw [R.exact_sources] at hk
  have orig:= (mem_filter.mp hk).1
  obtain ⟨pJ,qJ⟩:= (components _ (fromB orig)).2.2
  exact ⟨origin q,source_mem.mpr hq,fromB orig,R.genuine _ orig,origin_comap q,pJ,qJ,
    (origin_mem q _).mp pJ,(origin_mem q _).mp qJ⟩

open K1_14_2_2 (FixedPart fixedIncl orderOn)
open K1_14_2_2R (chainCompatible)
open K1_14_2_2_3 (shiftedWord)
open K1_14_3 (NoMovingCommon)
open Lower6960.DifferentialContact (Native native_power)
open Lower6960.HelperPrefix (dual_order_of_tests exceptional_history timesShape)
open Lower6960.PrefixRows (power_caps contact_of_crt)

/-- Keep precisely the original witnesses on a subset such as the
complement of the exceptional graph. -/
def restrictFamily (F:P1.FamilyAt 179584 M Γ) {U:Finset K} (sub:U ⊆ Γ) :
    P1.FamilyAt 179584 M U:=
  ⟨F.scalar,fun γ m => F.mark γ (sub m),F.distinct.mono sub⟩

def Chart.restrict (C:Chart F) {U:Finset K} (sub:U ⊆ Γ) :
    Chart (restrictFamily F sub):=
  ⟨C.poles,C.crt,C.regular,fun γ m => C.residues γ (sub m)⟩

theorem Chart.contact (C:Chart F) {s:Shape} {W r:ℕ} {P:Jet}
    (row:P ∈ evaluated C.crt (word M) s W)
    (cut:W + 2 * M.overhead.toNat * r < s.m * hits) {γ:K} (hγ:γ ∈ Γ) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r + 1) P:=by
  let B:=F.mark γ hγ
  refine contact_of_crt C.crt (word M) s P row cut C.regular _ _ (C.residues γ hγ)
    ?_ B.bad.support B.bad.agreement ?_
  · rw [liftPoly,Polynomial.natDegree_map]
    exact scalar_bound F hγ
  · intro i hi
    rw [word,liftPoly,nodeL,Polynomial.eval_map,Polynomial.eval₂_hom]
    exact congrArg (algebraMap K L) (B.scalar_hits i hi)

def MarkContact (F:P1.FamilyAt 179584 M Γ) (P:Jet) (l:ℕ):Prop:=
  ∀ γ ∈ Γ,Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) l P

theorem derivative_loss {J:Ideal Ambient} {P:Jet} {s:Shape} {l:ℕ}
    (caps:RowCaps P s) (marks:MarkContact F P l) (fail: ¬Native J l P) :
    ∃ R:Jet,RowCaps R s ∧ toJet R ∉ J ∧
      ∀ γ ∈ incident F J,jetAt R (M.label γ) (F.scalar γ) = 0:=by
  unfold Native at fail
  push Not at fail
  obtain ⟨path,len,outside⟩:=fail
  have bound (v:List (Fin 2)):RowCaps (shiftedWord P v) s:=by
    induction v with
    | nil => exact caps
    | cons i v ih => exact P1_7_4_1_2.proof s _ ih i 1
  refine ⟨shiftedWord P path,bound path,outside,?_⟩
  intro γ m
  rw [← eval_toJet]
  exact RingHom.mem_ker.mp (marks γ (mem_filter.mp m).1 path len)

/-- Rescue at a further avoiding row. The membership of G is inherited
from the actual first pair. Native is tested afresh on every prime. -/
theorem rescue_visit (C:Chart F) (hi:M.overhead.toNat ≤ 2886)
    {G Q:Jet} {s t:Shape} {r W:ℕ} (irr:Irreducible G) (avoid: ¬G ∣ Q)
    (gs:RowCaps G s) (js:s.J ≤ s.B) (jt:t.J ≤ t.B)
    (row:Q ∈ evaluated C.crt (word M) t W)
    (cut:W + 2 * M.overhead.toNat * r < t.m * hits) (small:r < p)
    (onG: ∀ J ∈ A,Genuine J ∧ toJet G ∈ J)
    {cap:Box} (fit:Fits A cap) {a:ℕ} (ha:p + 1 ≤ 81 * a)
    (bound:dot (weight t 0) cap ≤ a) (hp:dot (weight t 0) cap < p) (prior:Box) :
    ∃ B ⊆ A,B = A.filter (fun J => Native J (r + 1) Q) ∧
      (∀ J ∈ B,Genuine J ∧ toJet G ∈ J ∧ Native J (r + 1) Q) ∧
      Fits B (fun k => min (cap k) (pairCap s t k / (r + 1))) ∧
      (losses F A B).card + dot (carry prior (cutPrice t a)) (mass B) ≤
        dot prior (mass A) + dot (increase prior (cutPrice t a)) cap:=by
  let B:=A.filter fun J => Native J (r + 1) Q
  have sub:B ⊆ A:=filter_subset _ _
  have qt:RowCaps Q t:=K1_14_1.evaluated_shape C.crt (word M) row
  have contact:MarkContact F Q (r + 1):=fun _ m => C.contact row cut m
  have data (J:Ideal Ambient) (mem:J ∈ B) :
      Genuine J ∧ toJet G ∈ J ∧ Native J (r + 1) Q:=
    ⟨(onG J (sub mem)).1,(onG J (sub mem)).2,(mem_filter.mp mem).2⟩
  refine ⟨B,sub,rfl,data,?_,?_⟩
  · have prime:Irreducible (toJet G):=by
      rw [← jetEquiv_apply]
      exact (MulEquiv.irreducible_iff jetEquiv).mpr irr
    have cop:IsRelPrime (toJet G) (toJet Q):=by
      apply prime.isRelPrime_iff_not_dvd.mpr
      rwa [← jetEquiv_apply,← jetEquiv_apply,map_dvd_iff]
    have ne:Q ≠ 0:=fun e => avoid (by rw [e]; exact dvd_zero _)
    intro k
    apply le_min (fits_mono sub fit k)
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr
    rw [Nat.mul_comm]
    apply exceptional_history G Q s t B (r + 1) (Nat.succ_pos _) k irr.ne_zero ne
      cop js jt (power_caps irr.ne_zero gs _) qt
    intro J m
    obtain ⟨geo,gJ,ok⟩:=data J m
    exact ⟨geo.1,geo.2.1,gJ,dual_order_of_tests geo.1 geo.2.1 Q r small
      (fun v len => ok v (Nat.lt_succ_of_le len))⟩
  · refine visit_bound F hi sub (fun J m => (onG J m).1.1) fit jt ha bound hp ?_ prior
    intro J m
    obtain ⟨orig,lost⟩:=mem_sdiff.mp m
    exact derivative_loss qt contact (fun ok => lost (mem_filter.mpr ⟨orig,ok⟩))

def PairTest (P Q:Jet) (l n:ℕ) (J:Ideal Ambient):Prop:=
  Native J l P ∧ Native J n Q ∧ chainCompatible P Q J

/-- Produce the witness required by Visits.fail, at the unpowered row caps. -/
theorem pair_failure {P Q:Jet} {l n:ℕ}
    (marksP:MarkContact F P l) (marksQ:MarkContact F Q n)
    {s:Shape} (cp:RowCaps P s) (np:P ≠ 0) (positive:1 ≤ s.J)
    (helper:RowCaps Q s ∨ ∀ J ∈ A,Native J n Q)
    (J:Ideal Ambient) (m:J ∈ A \ A.filter (PairTest P Q l n)) :
    ∃ R:Jet,RowCaps R s ∧ toJet R ∉ J ∧
      ∀ γ ∈ incident F J,jetAt R (M.label γ) (F.scalar γ) = 0:=by
  obtain ⟨orig,lost⟩:=mem_sdiff.mp m
  by_cases hP:Native J l P
  · by_cases hQ:Native J n Q
    · have incompatible: ¬chainCompatible P Q J:=
        fun ok => lost (mem_filter.mpr ⟨orig,hP,hQ,ok⟩)
      unfold chainCompatible at incompatible
      push Not at incompatible
      obtain ⟨f,_,_,divP,_,mem,g,c,clear,outside⟩:=incompatible
      refine ⟨K1_14_3R.chainCutter g,
        K1_14_3R.chainCutter_caps_of_dvd np cp positive divP clear,outside,?_⟩
      intro γ hγ
      apply K1_14_3R.chainCutter_zero clear
      have hz:=RingHom.mem_ker.mp ((mem_filter.mp hγ).2 mem)
      simpa only [eval_toJet,jetAt,eval₂_C,coe_eval₂RingHom,K1_14.atMark] using hz
    · exact derivative_loss (helper.resolve_right fun h => hQ (h J orig)) marksQ hQ
  · exact derivative_loss cp marksP hP

/-- Charge the first pair at a shape containing both rows. On later pairs
the helper can already have passed on the entire incoming set. -/
theorem pair_visit (hi:M.overhead.toNat ≤ 2886) {P Q:Jet} {l n:ℕ}
    (marksP:MarkContact F P l) (marksQ:MarkContact F Q n)
    {s:Shape} (cp:RowCaps P s) (np:P ≠ 0) (positive:1 ≤ s.J) (sl:s.J ≤ s.B)
    (helper:RowCaps Q s ∨ ∀ J ∈ A,Native J n Q)
    (geo: ∀ J ∈ A,Genuine J) {cap:Box} (fit:Fits A cap)
    {a:ℕ} (ha:p + 1 ≤ 81 * a) (bound:dot (weight s 0) cap ≤ a)
    (hp:dot (weight s 0) cap < p) (prior:Box) :
    let B:=A.filter (PairTest P Q l n)
    (losses F A B).card + dot (carry prior (cutPrice s a)) (mass B) ≤
      dot prior (mass A) + dot (increase prior (cutPrice s a)) cap:=
  visit_bound F hi (filter_subset (PairTest P Q l n) A) (fun J m => (geo J m).1)
    fit sl ha bound hp (pair_failure marksP marksQ cp np positive helper) prior

/- On success scale the *two different* orders to a common value. No
agreement of their original reserves is needed. -/
private theorem dvd_power_row {D P:Jet} {k:ℕ} (irr:Irreducible D)
    (dvd:D ∣ P ^ k):D ∣ P:=by
  let:UniqueFactorizationMonoid K1_14.Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let:UniqueFactorizationMonoid K1_14.Equation:=
    Polynomial.uniqueFactorizationMonoid (D:=K1_14.Seeds)
  let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=K1_14.Equation)
  exact irr.prime.dvd_of_dvd_pow dvd

private theorem dvd_power_ordinary {f:K1_14.Equation} {P:Jet} {k:ℕ}
    (irr:Irreducible f) (dvd:Polynomial.C f ∣ P ^ k):Polynomial.C f ∣ P:=by
  let:UniqueFactorizationMonoid K1_14.Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let:UniqueFactorizationMonoid K1_14.Equation:=
    Polynomial.uniqueFactorizationMonoid (D:=K1_14.Seeds)
  let J:Ideal K1_14.Equation:=Ideal.span {f}
  let _:J.IsPrime:= (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let π:=Ideal.Quotient.mk J
  have van:P.map π = 0:=by
    by_contra nz
    apply pow_ne_zero k nz
    rw [← Polynomial.map_pow]
    ext i
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ((C_dvd_iff_dvd_coeff _ _).mp dvd i))
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have z:π (P.coeff i) = 0:=by rw [← Polynomial.coeff_map,van,Polynomial.coeff_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp z)

def powerPart {P:Jet} {s:Shape} (E:FixedPart P s) (x:ℕ) :
    FixedPart (P ^ x) (timesShape x s) where
  equation:=E.equation ^ x
  equation_caps:=by
    have h:=K1_14_2_2_5.product_caps (range x) (fun _ => E.equation)
      (fun _ => s.B) (fun _ => s.J) (fun _ _ => E.equation_caps)
    simpa only [Finset.prod_const,card_range,Finset.sum_const,smul_eq_mul,timesShape] using h
  residual:=E.residual ^ x
  factorization:=by rw [map_pow,← mul_pow,← E.factorization]
  stripped:=fun g irr div => E.stripped g irr (dvd_power_row irr div)

private theorem power_clean {J:Ideal Ambient} (pr:J.IsPrime)
    {P:Jet} {s:Shape} {E:FixedPart P s} (clean: ¬ fixedOn E.equation J)
    (x:ℕ): ¬ fixedOn (powerPart E x).equation J:=by
  intro bad
  change toJet (fixedIncl (E.equation ^ x)) ∈ J at bad
  rw [map_pow,map_pow] at bad
  exact clean (pr.mem_of_pow_mem _ bad)

/-- The square version of PairedMass applies on the actual passing subset.
Choose x and y to reach r+1, for example by the least common multiple. -/
theorem pair_mass {P Q:Jet} {s t:Shape} {l n:ℕ}
    (pne:P ≠ 0) (qne:Q ≠ 0) (cp:RowCaps P s) (cq:RowCaps Q t)
    (js:s.J ≤ s.B) (jt:t.J ≤ t.B) (nc:NoMovingCommon P Q)
    (E:FixedPart P s) (D' :FixedPart Q t)
    (geo: ∀ J ∈ A,Genuine J)
    (clean: ∀ J ∈ A,¬fixedOn E.equation J ∧ ¬fixedOn D'.equation J)
    (pass: ∀ J ∈ A,PairTest P Q l n J)
    (x y r:ℕ) (pos:0 < r) (small:r < p) (px:r + 1 ≤ x * l) (qy:r + 1 ≤ y * n)
    (xb:x * s.B < p) (yb:y * t.B < p) (xu:x * s.U < p) (yu:y * t.U < p) :
    ∀ k,P1_7_4.massQ A k ≤ P1_7_4.pairedCap (timesShape x s) (timesShape y t) r true k:=by
  have noCommon:NoMovingCommon (P ^ x) (Q ^ y):=fun f irr dp dq =>
    nc f irr (dvd_power_row irr dp) (dvd_power_row irr dq)
  refine P1_7_4_2.proof (timesShape x s) (timesShape y t) r true (P ^ x) (Q ^ y)
    pos small xb yb xu yu (Nat.mul_le_mul_left x js) (Nat.mul_le_mul_left y jt)
    (pow_ne_zero _ pne) (pow_ne_zero _ qne) (power_caps pne cp x) (power_caps qne cq y)
    noCommon (powerPart E x) (powerPart D' y) A (fun _ J hJ => (geo J hJ).2.1) ?_
  intro J hJ
  obtain ⟨act,dj,_⟩:=geo J hJ
  obtain ⟨hp,hq,compat⟩:=pass J hJ
  have pOrder:=native_power hp px
  have qOrder:=native_power hq qy
  refine ⟨act,?_,power_clean (E:=E) act.prime (clean J hJ).1 x,
    power_clean (E:=D') act.prime (clean J hJ).2 y,
    dual_order_of_tests act dj _ r small (fun v hv => pOrder v (Nat.lt_succ_of_le hv)),
    dual_order_of_tests act dj _ r small (fun v hv => qOrder v (Nat.lt_succ_of_le hv))⟩
  intro f irr deg left right
  exact compat f irr deg (dvd_power_ordinary irr left) (dvd_power_ordinary irr right)

/-- A finite history of parent tests. The earlier main and rescue
histories may have different lengths and different mark sets. -/
structure Visits (F:P1.FamilyAt 179584 M Γ) where
  count:ℕ
  live:ℕ → Ideals
  cap:ℕ → Box
  prior:ℕ → Box
  shape:ℕ → Shape
  alpha:ℕ → ℕ
  start: ∀ J ∈ live 0,Genuine J
  shrink: ∀ i < count,live (i + 1) ⊆ live i
  fits: ∀ i ≤ count,Fits (live i) (cap i)
  slope: ∀ i < count,(shape i).J ≤ (shape i).B
  big: ∀ i < count,p + 1 ≤ 81 * alpha i
  bound: ∀ i < count,dot (weight (shape i) 0) (cap i) ≤ alpha i
  small: ∀ i < count,dot (weight (shape i) 0) (cap i) < p
  update: ∀ i < count,prior (i + 1) = carry (prior i) (cutPrice (shape i) (alpha i))
  fail: ∀ i < count,∀ J ∈ live i \ live (i + 1),
    ∃ P:Jet,RowCaps P (shape i) ∧ toJet P ∉ J ∧
      ∀ γ ∈ incident F J,jetAt P (M.label γ) (F.scalar γ) = 0
  final_small:dot (weight terminal 0) (cap count) < p

namespace Visits

theorem sub_start (R:Visits F) {n:ℕ} (hn:n ≤ R.count):R.live n ⊆ R.live 0:=by
  induction n with
  | zero => exact fun _ m => m
  | succ n ih => exact (R.shrink n hn).trans (ih (Nat.le_of_succ_le hn))

def result (R:Visits F):Group where
  live:=R.live R.count
  cap:=R.cap R.count
  prior:=R.prior R.count
  geom:=fun J hJ => R.start J (R.sub_start le_rfl hJ)
  fits:=R.fits _ le_rfl
  small:=R.final_small

def stepFee (R:Visits F) (i:ℕ):ℕ:=
  dot (increase (R.prior i) (cutPrice (R.shape i) (R.alpha i))) (R.cap i)

def initialFee (R:Visits F):ℕ:=dot (R.prior 0) (mass (R.live 0))
def fee (R:Visits F):ℕ:=R.initialFee + (∑ i ∈ range R.count,R.stepFee i)
def deleted (R:Visits F):Finset K:=losses F (R.live 0) R.result.live

private theorem split_losses (F:P1.FamilyAt 179584 M Γ) (A B C:Ideals) :
    (losses F A C).card ≤ (losses F A B).card + (losses F B C).card:=by
  refine (card_le_card ?_).trans (card_union_le (losses F A B) (losses F B C))
  intro γ mem
  obtain ⟨J,m,mark⟩:=mem_biUnion.mp mem
  obtain ⟨a,c⟩:=mem_sdiff.mp m
  by_cases b:J ∈ B
  · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨b,c⟩,mark⟩))
  · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨a,b⟩,mark⟩))

theorem account (R:Visits F) (hi:M.overhead.toNat ≤ 2886) :
    R.deleted.card + dot R.result.prior (mass R.result.live) ≤ R.fee:=by
  have prefixBound (n:ℕ) (hn:n ≤ R.count) :
      (losses F (R.live 0) (R.live n)).card + dot (R.prior n) (mass (R.live n)) ≤
        R.initialFee + (∑ i ∈ range n,R.stepFee i):=by
    induction n with
    | zero => simp [losses,initialFee]
    | succ n ih =>
      have prev:=ih (Nat.le_of_succ_le hn)
      have step:=visit_bound F hi (R.shrink n hn)
        (fun J m => (R.start J (R.sub_start (Nat.le_of_succ_le hn) m)).1)
        (R.fits n (Nat.le_of_succ_le hn)) (R.slope n hn) (R.big n hn)
        (R.bound n hn) (R.small n hn) (R.fail n hn) (R.prior n)
      rw [← R.update n hn] at step
      change (losses F (R.live n) (R.live (n + 1))).card +
        dot (R.prior (n + 1)) (mass (R.live (n + 1))) ≤
        dot (R.prior n) (mass (R.live n)) + R.stepFee n at step
      have both:=split_losses F (R.live 0) (R.live n) (R.live (n + 1))
      rw [sum_range_succ]
      omega
  exact prefixBound R.count le_rfl

theorem covers (R:Visits F) {γ:K} (mem:γ ∈ Γ)
    (orig: ∃ J ∈ R.live 0,OnJet J (M.label γ) (F.scalar γ)) :
    γ ∈ R.deleted ∨ ∃ J ∈ R.result.live,OnJet J (M.label γ) (F.scalar γ):=by
  obtain ⟨J,hj,mark⟩:=orig
  by_cases ok:J ∈ R.result.live
  · exact Or.inr ⟨J,ok,mark⟩
  · exact Or.inl (mem_biUnion.mpr
      ⟨J,mem_sdiff.mpr ⟨hj,ok⟩,mem_filter.mpr ⟨mem,mark⟩⟩)

end Visits

/-- Start with an initial incident-ideal cover on two possibly overlapping
subfamilies. Run their histories, then impose the universal terminal bank on
the common chart. The input cover has no Pass or projected-product premise. -/
theorem paid_of_visits (C:Chart F) (hi:M.overhead.toNat ≤ 2886)
    {U V:Finset K} (su:U ⊆ Γ) (sv:V ⊆ Γ)
    (left:Visits (restrictFamily F su)) (right:Visits (restrictFamily F sv))
    (old:Finset K)
    (cover: ∀ γ ∈ Γ,γ ∈ old ∨
      (γ ∈ U ∧ ∃ J ∈ left.live 0,OnJet J (M.label γ) (F.scalar γ)) ∨
      (γ ∈ V ∧ ∃ J ∈ right.live 0,OnJet J (M.label γ) (F.scalar γ))) :
    ∃ (paid:Finset K) (S T:Finset Surface),
      paid ⊆ Γ ∧ paid.card + left.result.credit S + right.result.credit T ≤
        old.card + left.fee + right.fee + left.result.extra + right.result.extra ∧
      Parents C.crt (word M) left.result.live S ∧ Parents C.crt (word M) right.result.live T ∧
      (∀ q ∈ S ∪ T,Parent q ∧ Pass C.crt (word M) hits terminal q) ∧
      ∀ γ ∈ Γ,γ ∈ paid ∨ ∃ q ∈ S ∪ T,OnSurface F q γ:=by
  let out:=old ∪ left.deleted ∪ right.deleted
  refine paid_surfaces C hi left.result right.result out
    (budget:=old.card + left.fee + right.fee) ?_ ?_
  · have count:out.card ≤ old.card + left.deleted.card + right.deleted.card:=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have a:=left.account hi
    have b:=right.account hi
    omega
  · intro γ hγ
    rcases cover γ hγ with gone | ⟨mem,src⟩ | ⟨mem,src⟩
    · exact Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl gone))))
    · rcases left.covers mem src with paid | ⟨J,m,onJ⟩
      · exact Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr paid))))
      · exact Or.inr ⟨J,mem_union.mpr (Or.inl m),onJ⟩
    · rcases right.covers mem src with paid | ⟨J,m,onJ⟩
      · exact Or.inl (mem_union.mpr (Or.inr paid))
      · exact Or.inr ⟨J,mem_union.mpr (Or.inr m),onJ⟩


end
end Koala6980.Part31
